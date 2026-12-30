//! Isolated fleet worker client, per-worker crash-safe local job store + spend limit,
//! loopback TCP client (`WFL1`), profile privacy firewall, and independently administered
//! installation local verification & uninterrupted serving (`AU-M4`, Design Contract G).
//!
//! Hard invariants:
//! - Every worker maintains its own independent [`WorkerLocalStore`] strictly outside
//!   `.cas/` and enforces its own [`WorkerLocalSpendConfig`] and lease expiry locally so a
//!   coordinator kill or network partition NEVER causes unbounded work.
//! - Each [`IndependentInstallation`] holds its own local `.cas/` store, its own host
//!   credentials (never shared!), its own local policy & budget, and its own pinned active
//!   serving selection (`InstallationActivePin`).
//! - Discoveries arriving from the fleet are validated locally for scope, generation,
//!   input privacy (rejecting unapproved production profiles & secret canaries!), target,
//!   local budget, and actual 6/6 sandboxed receipts — and NEVER auto-mutate `.cas/heads/`.
//! - Local serving remains 100% intact across coordinator kills, worker partitions, and
//!   active anti-DoS floods.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::net::{SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use wrela_admit::cas::{
    CasStore, ChecksummedHead, HeadSlot, InstallRecord, atomic_write,
    canonicalize_with_existing_ancestor, reject_path_overlapping_cas, sync_dir,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{BehaviorId, Digest, Hasher, sha256};

use crate::fleet::anti_dos::PreWorkProposalEnvelope;
use crate::fleet::coordinator::{
    FLEET_WIRE_MAGIC, FleetDedupEntry, FleetProposalSubmission, FleetResultVerdict,
    FleetStatusSnapshot, LeaseIssueRequest, ReconcileSummary, compute_wfl1_request_mac,
    now_unix_secs, read_wfl1_response, write_wfl1_frame,
};
use crate::fleet::lease::{LeaseScope, ProfileExportMode, SearchRangeLease};
use crate::fleet::{FleetError, FleetRejectionBoundary, validate_fleet_id};
use crate::search::{
    AdmissionGateway, AdmissionOutcome, AdmittedCandidateRef, ProposalContentDigest,
    PureAdmissionRequest,
};

pub const WORKER_STORE_SCHEMA_KIND: &str = "wrela.fleet.worker_local_store";
pub const WORKER_STORE_SCHEMA_VERSION: u64 = 1;
pub const LOOPBACK_TIMING_SCOPE_LABEL: &str = "loopback_local_only_not_wan_performance";
pub const MAX_CLIENT_RESPONSE_BYTES: u64 = 16 * 1024 * 1024;

static NEXT_WFL1_NONCE_SEQ: AtomicU64 = AtomicU64::new(1);

fn generate_wfl1_nonce(owner_id: &str, worker_id: &str, op: &str) -> String {
    let seq = NEXT_WFL1_NONCE_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let mut h = Hasher::new();
    h.update_domain("wrela.fleet.wfl1.nonce.v1");
    h.update(&pid.to_be_bytes());
    h.update(&seq.to_be_bytes());
    h.update(&nanos.to_be_bytes());
    h.update_len_prefixed(owner_id.as_bytes());
    h.update_len_prefixed(worker_id.as_bytes());
    h.update_len_prefixed(op.as_bytes());
    let hex = h.finalize().to_hex();
    format!("n{seq}-{}", &hex[..32])
}

// ---------------------------------------------------------------------------
// Isolated Worker Local Spend & Crash-Safe Job Store
// ---------------------------------------------------------------------------

/// Hard local spend ceiling enforced inside an isolated worker node even when the
/// coordinator is killed or partitioned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WorkerLocalSpendConfig {
    pub max_local_compute_units: u64,
    pub max_local_proposals: u64,
    pub max_local_wall_ms: u64,
}

impl Default for WorkerLocalSpendConfig {
    fn default() -> Self {
        Self {
            max_local_compute_units: 1_000,
            max_local_proposals: 64,
            max_local_wall_ms: 120_000,
        }
    }
}

impl WorkerLocalSpendConfig {
    pub fn validate(&self) -> Result<(), FleetError> {
        if self.max_local_compute_units == 0
            || self.max_local_proposals == 0
            || self.max_local_wall_ms == 0
        {
            return Err(FleetError::LeaseFormat(
                "WorkerLocalSpendConfig limits must all be >= 1".into(),
            ));
        }
        Ok(())
    }
}

/// Persisted independent per-worker state (surviving worker restarts NEVER refills local spend!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerLocalSpendState {
    pub worker_id: String,
    pub owner_id: String,
    pub spent_compute_units: u64,
    pub emitted_proposals: u64,
    pub spent_wall_ms: u64,
    pub active_lease_spent_compute_units: u64,
    pub active_lease_spent_wall_ms: u64,
    pub leases_acquired: u64,
    pub leases_submitted: u64,
    pub halted_due_to_local_limit: u64,
    pub halted_due_to_lease_expiry: u64,
    pub last_fencing_epoch_seen: u64,
    pub active_lease: Option<SearchRangeLease>,
}

impl WorkerLocalSpendState {
    pub fn new(owner_id: &str, worker_id: &str) -> Self {
        Self {
            worker_id: worker_id.to_string(),
            owner_id: owner_id.to_string(),
            spent_compute_units: 0,
            emitted_proposals: 0,
            spent_wall_ms: 0,
            active_lease_spent_compute_units: 0,
            active_lease_spent_wall_ms: 0,
            leases_acquired: 0,
            leases_submitted: 0,
            halted_due_to_local_limit: 0,
            halted_due_to_lease_expiry: 0,
            last_fencing_epoch_seen: 0,
            active_lease: None,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("schema_kind", JsonValue::from(WORKER_STORE_SCHEMA_KIND)),
            (
                "schema_version",
                JsonValue::Uint(WORKER_STORE_SCHEMA_VERSION),
            ),
            ("worker_id", JsonValue::from(self.worker_id.as_str())),
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            (
                "spent_compute_units",
                JsonValue::Uint(self.spent_compute_units),
            ),
            ("emitted_proposals", JsonValue::Uint(self.emitted_proposals)),
            ("spent_wall_ms", JsonValue::Uint(self.spent_wall_ms)),
            (
                "active_lease_spent_compute_units",
                JsonValue::Uint(self.active_lease_spent_compute_units),
            ),
            (
                "active_lease_spent_wall_ms",
                JsonValue::Uint(self.active_lease_spent_wall_ms),
            ),
            ("leases_acquired", JsonValue::Uint(self.leases_acquired)),
            ("leases_submitted", JsonValue::Uint(self.leases_submitted)),
            (
                "halted_due_to_local_limit",
                JsonValue::Uint(self.halted_due_to_local_limit),
            ),
            (
                "halted_due_to_lease_expiry",
                JsonValue::Uint(self.halted_due_to_lease_expiry),
            ),
            (
                "last_fencing_epoch_seen",
                JsonValue::Uint(self.last_fencing_epoch_seen),
            ),
            (
                "active_lease",
                self.active_lease
                    .as_ref()
                    .map_or(JsonValue::Null, SearchRangeLease::to_json),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let kind = val
            .req_str("schema_kind")
            .map_err(FleetError::CorruptState)?;
        if kind != WORKER_STORE_SCHEMA_KIND {
            return Err(FleetError::CorruptState(format!(
                "unexpected worker store schema_kind '{kind}'"
            )));
        }
        let ver = val
            .req_u64("schema_version")
            .map_err(FleetError::CorruptState)?;
        if ver != WORKER_STORE_SCHEMA_VERSION {
            return Err(FleetError::CorruptState(format!(
                "unsupported worker store schema_version {ver}"
            )));
        }
        let active_lease = match val.get("active_lease") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(SearchRangeLease::from_json(v)?),
        };
        let active_lease_spent_compute_units = match val.get("active_lease_spent_compute_units") {
            None | Some(JsonValue::Null) => 0,
            Some(v) => v.as_u64().ok_or_else(|| {
                FleetError::CorruptState("active_lease_spent_compute_units must be u64".into())
            })?,
        };
        let active_lease_spent_wall_ms = match val.get("active_lease_spent_wall_ms") {
            None | Some(JsonValue::Null) => 0,
            Some(v) => v.as_u64().ok_or_else(|| {
                FleetError::CorruptState("active_lease_spent_wall_ms must be u64".into())
            })?,
        };
        Ok(Self {
            worker_id: val
                .req_str("worker_id")
                .map_err(FleetError::CorruptState)?
                .to_string(),
            owner_id: val
                .req_str("owner_id")
                .map_err(FleetError::CorruptState)?
                .to_string(),
            spent_compute_units: val
                .req_u64("spent_compute_units")
                .map_err(FleetError::CorruptState)?,
            emitted_proposals: val
                .req_u64("emitted_proposals")
                .map_err(FleetError::CorruptState)?,
            spent_wall_ms: val
                .req_u64("spent_wall_ms")
                .map_err(FleetError::CorruptState)?,
            active_lease_spent_compute_units,
            active_lease_spent_wall_ms,
            leases_acquired: val
                .req_u64("leases_acquired")
                .map_err(FleetError::CorruptState)?,
            leases_submitted: val
                .req_u64("leases_submitted")
                .map_err(FleetError::CorruptState)?,
            halted_due_to_local_limit: val
                .req_u64("halted_due_to_local_limit")
                .map_err(FleetError::CorruptState)?,
            halted_due_to_lease_expiry: val
                .req_u64("halted_due_to_lease_expiry")
                .map_err(FleetError::CorruptState)?,
            last_fencing_epoch_seen: val
                .req_u64("last_fencing_epoch_seen")
                .map_err(FleetError::CorruptState)?,
            active_lease,
        })
    }
}

/// Independent crash-safe job store owned by a single isolated worker strictly outside `.cas/`.
#[derive(Debug, Clone)]
pub struct WorkerLocalStore {
    root: PathBuf,
    cas_guard: PathBuf,
}

impl WorkerLocalStore {
    pub fn open(
        worker_root: impl AsRef<Path>,
        cas_guard: impl AsRef<Path>,
    ) -> Result<Self, FleetError> {
        let w_path = worker_root.as_ref();
        let c_path = cas_guard.as_ref();
        if let Ok(meta) = fs::symlink_metadata(w_path)
            && meta.file_type().is_symlink()
        {
            return Err(FleetError::QuarantineIsolation(format!(
                "refusing symlink worker store '{}'",
                w_path.display()
            )));
        }
        let canon_w =
            reject_path_overlapping_cas(w_path, "isolated worker job store", c_path, true)
                .map_err(FleetError::QuarantineIsolation)?;
        let canon_c =
            canonicalize_with_existing_ancestor(c_path).map_err(FleetError::QuarantineIsolation)?;
        fs::create_dir_all(&canon_w).map_err(|e| {
            FleetError::StorageIo(format!(
                "failed creating worker store '{}': {e}",
                canon_w.display()
            ))
        })?;
        Ok(Self {
            root: canon_w,
            cas_guard: canon_c,
        })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn state_path(&self) -> Result<PathBuf, FleetError> {
        let p = self.root.join("worker_state.json");
        let canon = reject_path_overlapping_cas(&p, "worker state file", &self.cas_guard, false)
            .map_err(FleetError::QuarantineIsolation)?;
        if !canon.starts_with(&self.root) {
            return Err(FleetError::QuarantineIsolation(
                "worker state file escapes worker root".into(),
            ));
        }
        Ok(canon)
    }

    pub fn save(&self, state: &WorkerLocalSpendState) -> Result<(), FleetError> {
        let path = self.state_path()?;
        let bytes = state.to_json().to_pretty_string().into_bytes();
        atomic_write(&path, &bytes).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        sync_dir(&self.root).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        Ok(())
    }

    pub fn load(&self) -> Result<Option<WorkerLocalSpendState>, FleetError> {
        let path = self.state_path()?;
        if !path.exists() {
            return Ok(None);
        }
        let raw = fs::read_to_string(&path).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        let val = parse_json(&raw)
            .map_err(|e| FleetError::CorruptState(format!("corrupt worker state JSON: {e}")))?;
        WorkerLocalSpendState::from_json(&val).map(Some)
    }
}

// ---------------------------------------------------------------------------
// Loopback TCP Client (WFL1)
// ---------------------------------------------------------------------------

/// Reproducible discovery record returned by coordinator `poll_discoveries`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetDiscoveryRecord {
    pub entry: FleetDedupEntry,
    pub envelope: PreWorkProposalEnvelope,
}

/// Real loopback TCP client speaking the `WFL1` framed protocol to [`crate::fleet::FleetTcpServer`].
#[derive(Debug, Clone)]
pub struct WorkerTcpClient {
    server_addr: SocketAddr,
    owner_id: String,
    worker_id: String,
    credential_digest: Digest,
    connect_timeout: Duration,
    io_timeout: Duration,
}

impl WorkerTcpClient {
    pub fn new(
        server_addr: SocketAddr,
        owner_id: impl Into<String>,
        worker_id: impl Into<String>,
        credential_digest: Digest,
    ) -> Result<Self, FleetError> {
        if !server_addr.ip().is_loopback() {
            return Err(FleetError::TransportFraming(format!(
                "refusing non-loopback fleet endpoint '{server_addr}'"
            )));
        }
        let owner_id = owner_id.into();
        let worker_id = worker_id.into();
        validate_fleet_id(&owner_id, "owner_id").map_err(FleetError::AuthenticationFailed)?;
        validate_fleet_id(&worker_id, "worker_id").map_err(FleetError::AuthenticationFailed)?;
        Ok(Self {
            server_addr,
            owner_id,
            worker_id,
            credential_digest,
            connect_timeout: Duration::from_secs(2),
            io_timeout: Duration::from_secs(5),
        })
    }

    pub const fn server_addr(&self) -> SocketAddr {
        self.server_addr
    }

    pub fn with_server_addr(&self, new_addr: SocketAddr) -> Result<Self, FleetError> {
        if !new_addr.ip().is_loopback() {
            return Err(FleetError::TransportFraming(format!(
                "refusing non-loopback fleet endpoint '{new_addr}'"
            )));
        }
        let mut copy = self.clone();
        copy.server_addr = new_addr;
        Ok(copy)
    }

    pub fn with_timeouts(mut self, connect_timeout: Duration, io_timeout: Duration) -> Self {
        self.connect_timeout = connect_timeout;
        self.io_timeout = io_timeout;
        self
    }

    fn connect(&self) -> Result<TcpStream, FleetError> {
        let stream =
            TcpStream::connect_timeout(&self.server_addr, self.connect_timeout).map_err(|e| {
                FleetError::TransportFraming(format!(
                    "failed connecting to fleet coordinator {}: {e}",
                    self.server_addr
                ))
            })?;
        let _ = stream.set_read_timeout(Some(self.io_timeout));
        let _ = stream.set_write_timeout(Some(self.io_timeout));
        Ok(stream)
    }

    fn header_bytes_with_hmac(
        &self,
        op: &str,
        auth_key: Digest,
        nonce: &str,
        timestamp_unix: u64,
        body_sha256: Digest,
    ) -> Vec<u8> {
        let auth_mac = compute_wfl1_request_mac(
            auth_key,
            op,
            &self.owner_id,
            &self.worker_id,
            nonce,
            timestamp_unix,
            body_sha256,
        );
        JsonValue::object(vec![
            ("op", JsonValue::from(op)),
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("worker_id", JsonValue::from(self.worker_id.as_str())),
            ("nonce", JsonValue::from(nonce)),
            ("timestamp_unix", JsonValue::Uint(timestamp_unix)),
            ("body_sha256", JsonValue::Str(body_sha256.to_hex())),
            ("auth_mac", JsonValue::Str(auth_mac.to_hex())),
        ])
        .to_canonical_string()
        .into_bytes()
    }

    /// Builds a complete HMAC-authenticated `WFL1` frame with explicit nonce and timestamp
    /// (never transmits raw `credential_digest` on the wire).
    pub fn build_signed_wfl1_frame_at(
        &self,
        op: &str,
        body_bytes: &[u8],
        nonce: &str,
        timestamp_unix: u64,
    ) -> Result<Vec<u8>, FleetError> {
        self.build_signed_wfl1_frame_with_key(
            op,
            body_bytes,
            self.credential_digest,
            nonce,
            timestamp_unix,
        )
    }

    fn build_signed_wfl1_frame_with_key(
        &self,
        op: &str,
        body_bytes: &[u8],
        auth_key: Digest,
        nonce: &str,
        timestamp_unix: u64,
    ) -> Result<Vec<u8>, FleetError> {
        let body_sha = sha256(body_bytes);
        let header = self.header_bytes_with_hmac(op, auth_key, nonce, timestamp_unix, body_sha);
        let hlen = u32::try_from(header.len())
            .map_err(|_| FleetError::TransportFraming("header exceeds u32".into()))?;
        let blen = u32::try_from(body_bytes.len())
            .map_err(|_| FleetError::TransportFraming("body exceeds u32".into()))?;
        let mut frame = Vec::with_capacity(12 + header.len() + body_bytes.len());
        frame.extend_from_slice(&FLEET_WIRE_MAGIC);
        frame.extend_from_slice(&hlen.to_be_bytes());
        frame.extend_from_slice(&blen.to_be_bytes());
        frame.extend_from_slice(&header);
        frame.extend_from_slice(body_bytes);
        Ok(frame)
    }

    /// Builds a complete fresh HMAC-authenticated `WFL1` wire frame (useful for live wire
    /// capture and replay-protection verification).
    pub fn build_signed_wfl1_frame(
        &self,
        op: &str,
        body_bytes: &[u8],
    ) -> Result<Vec<u8>, FleetError> {
        let nonce = generate_wfl1_nonce(&self.owner_id, &self.worker_id, op);
        let ts = now_unix_secs();
        self.build_signed_wfl1_frame_at(op, body_bytes, &nonce, ts)
    }

    /// Sends pre-built or captured raw `WFL1` wire bytes over loopback TCP and parses the
    /// framed coordinator response.
    pub fn send_raw_wire_bytes(&self, raw_frame: &[u8]) -> Result<JsonValue, FleetError> {
        let mut stream = self.connect()?;
        stream
            .write_all(raw_frame)
            .map_err(|e| FleetError::TransportFraming(e.to_string()))?;
        stream
            .flush()
            .map_err(|e| FleetError::TransportFraming(e.to_string()))?;
        let _ = stream.shutdown(std::net::Shutdown::Write);
        read_wfl1_response(&mut stream, MAX_CLIENT_RESPONSE_BYTES, self.io_timeout)
    }

    fn send_rpc_with_cred(
        &self,
        op: &str,
        body_bytes: &[u8],
        auth_key: Digest,
    ) -> Result<JsonValue, FleetError> {
        let mut stream = self.connect()?;
        let nonce = generate_wfl1_nonce(&self.owner_id, &self.worker_id, op);
        let ts = now_unix_secs();
        let body_sha = sha256(body_bytes);
        let header = self.header_bytes_with_hmac(op, auth_key, &nonce, ts, body_sha);
        write_wfl1_frame(&mut stream, &header, body_bytes)?;
        let _ = stream.shutdown(std::net::Shutdown::Write);
        read_wfl1_response(&mut stream, MAX_CLIENT_RESPONSE_BYTES, self.io_timeout)
    }

    /// Sends raw wire bytes under this worker's HMAC-authenticated header (used for both
    /// normal RPCs and adversarial framing/complexity tests).
    pub fn send_raw_framed(&self, op: &str, body_bytes: &[u8]) -> Result<JsonValue, FleetError> {
        self.send_rpc_with_cred(op, body_bytes, self.credential_digest)
    }

    /// Sends ONLY the 12-byte `WFL1` prefix + small HMAC-authenticated header declaring an
    /// oversized `body_len` without streaming gigabytes of junk, proving the coordinator
    /// rejects BEFORE allocating `body_len` bytes!
    pub fn send_oversized_length_attack(
        &self,
        op: &str,
        declared_body_len: u32,
    ) -> Result<JsonValue, FleetError> {
        let mut stream = self.connect()?;
        let nonce = generate_wfl1_nonce(&self.owner_id, &self.worker_id, op);
        let ts = now_unix_secs();
        let header =
            self.header_bytes_with_hmac(op, self.credential_digest, &nonce, ts, sha256(b""));
        let hlen = u32::try_from(header.len())
            .map_err(|_| FleetError::TransportFraming("header exceeds u32".into()))?;
        let mut prefix = [0u8; 12];
        prefix[0..4].copy_from_slice(&FLEET_WIRE_MAGIC);
        prefix[4..8].copy_from_slice(&hlen.to_be_bytes());
        prefix[8..12].copy_from_slice(&declared_body_len.to_be_bytes());
        stream
            .write_all(&prefix)
            .map_err(|e| FleetError::TransportFraming(e.to_string()))?;
        stream
            .write_all(&header)
            .map_err(|e| FleetError::TransportFraming(e.to_string()))?;
        stream
            .flush()
            .map_err(|e| FleetError::TransportFraming(e.to_string()))?;
        let _ = stream.shutdown(std::net::Shutdown::Write);
        read_wfl1_response(&mut stream, MAX_CLIENT_RESPONSE_BYTES, self.io_timeout)
    }

    pub fn request_lease(&self, req: &LeaseIssueRequest) -> Result<SearchRangeLease, FleetError> {
        let body = req.to_json().to_canonical_string().into_bytes();
        let resp = self.send_raw_framed("request_lease", &body)?;
        check_rpc_ok(&resp)?;
        SearchRangeLease::from_json(
            resp.req_object("lease")
                .map_err(FleetError::TransportFraming)?,
        )
    }

    pub fn submit_result(
        &self,
        sub: &FleetProposalSubmission,
    ) -> Result<FleetResultVerdict, FleetError> {
        let body = sub.to_json()?.to_canonical_string().into_bytes();
        let resp = self.send_raw_framed("submit_result", &body)?;
        check_rpc_ok(&resp)?;
        FleetResultVerdict::from_json(
            resp.req_object("verdict")
                .map_err(FleetError::TransportFraming)?,
        )
    }

    pub fn reconcile_expired(&self) -> Result<ReconcileSummary, FleetError> {
        let resp = self.send_raw_framed("reconcile_expired", b"{}")?;
        check_rpc_ok(&resp)?;
        ReconcileSummary::from_json(
            resp.req_object("summary")
                .map_err(FleetError::TransportFraming)?,
        )
    }

    pub fn poll_discoveries(
        &self,
        behavior_id: Option<BehaviorId>,
        max_decoded_bytes: u64,
    ) -> Result<Vec<FleetDiscoveryRecord>, FleetError> {
        let body = JsonValue::object(vec![(
            "behavior_id",
            behavior_id.map_or(JsonValue::Null, |b| JsonValue::Str(b.to_hex())),
        )])
        .to_canonical_string()
        .into_bytes();
        let resp = self.send_raw_framed("poll_discoveries", &body)?;
        check_rpc_ok(&resp)?;
        let arr = resp
            .req_array("discoveries")
            .map_err(FleetError::TransportFraming)?;
        let mut out = Vec::with_capacity(arr.len());
        for item in arr {
            let entry = FleetDedupEntry::from_json(
                item.req_object("entry")
                    .map_err(FleetError::TransportFraming)?,
            )?;
            let envelope = PreWorkProposalEnvelope::from_json(
                item.req_object("envelope")
                    .map_err(FleetError::TransportFraming)?,
                max_decoded_bytes,
            )?;
            out.push(FleetDiscoveryRecord { entry, envelope });
        }
        Ok(out)
    }

    pub fn status(&self) -> Result<FleetStatusSnapshot, FleetError> {
        let resp = self.send_raw_framed("status", b"{}")?;
        check_rpc_ok(&resp)?;
        FleetStatusSnapshot::from_json(
            resp.req_object("status")
                .map_err(FleetError::TransportFraming)?,
        )
    }

    pub fn advance_test_clock(
        &self,
        control_credential: Digest,
        unix_secs: u64,
    ) -> Result<(), FleetError> {
        let body = JsonValue::object(vec![("unix_secs", JsonValue::Uint(unix_secs))])
            .to_canonical_string()
            .into_bytes();
        let resp = self.send_rpc_with_cred("advance_test_clock", &body, control_credential)?;
        check_rpc_ok(&resp)?;
        Ok(())
    }

    pub fn shutdown_server(&self, control_credential: Digest) -> Result<(), FleetError> {
        let resp = self.send_rpc_with_cred("shutdown", b"{}", control_credential)?;
        check_rpc_ok(&resp)?;
        Ok(())
    }
}

pub fn check_rpc_ok(resp: &JsonValue) -> Result<(), FleetError> {
    if resp.req_bool("ok").unwrap_or(false) {
        return Ok(());
    }
    let boundary_str = resp.req_str("boundary").unwrap_or("transport_framing");
    let message = resp
        .req_str("message")
        .unwrap_or("coordinator rejected request")
        .to_string();
    let boundary = FleetRejectionBoundary::parse(boundary_str)
        .unwrap_or(FleetRejectionBoundary::TransportFraming);
    Err(reconstruct_rpc_error(boundary, message))
}

fn reconstruct_rpc_error(boundary: FleetRejectionBoundary, message: String) -> FleetError {
    match boundary {
        FleetRejectionBoundary::LeaseFormat => FleetError::LeaseFormat(message),
        FleetRejectionBoundary::LeaseOverlap => FleetError::LeaseOverlap {
            requested_start: 0,
            requested_end: 0,
            existing_lease_id: message,
            existing_start: 0,
            existing_end: 0,
        },
        FleetRejectionBoundary::LeaseExpired => FleetError::LeaseExpired {
            lease_id: message,
            expires_at_unix: 0,
            observed_unix: 0,
        },
        FleetRejectionBoundary::FencingEpochStale => FleetError::FencingEpochStale {
            lease_id: String::new(),
            presented_epoch: 0,
            expected_epoch: 0,
            reason: message,
        },
        FleetRejectionBoundary::CreditAllowanceExhausted => FleetError::CreditAllowanceExhausted {
            subject: "remote_coordinator".into(),
            needed_units: 0,
            available_units: 0,
            detail: message,
        },
        FleetRejectionBoundary::PreWorkRateLimit => FleetError::PreWorkRateLimit {
            subject: message,
            limit_per_window: 0,
            observed_count: 0,
        },
        FleetRejectionBoundary::PreWorkPayloadLimit => FleetError::PreWorkPayloadLimit {
            limit_name: message,
            observed: 0,
            limit: 0,
        },
        FleetRejectionBoundary::PreWorkComplexityLimit => FleetError::PreWorkComplexityLimit {
            limit_name: message,
            observed: 0,
            limit: 0,
        },
        FleetRejectionBoundary::QuarantineIsolation => FleetError::QuarantineIsolation(message),
        FleetRejectionBoundary::DuplicateResult => FleetError::DuplicateResult {
            content_digest: Digest::from_bytes([0u8; 32]),
            first_lease_id: message,
        },
        FleetRejectionBoundary::CoordinatorAuthorityViolation => {
            FleetError::CoordinatorAuthorityViolation(message)
        }
        FleetRejectionBoundary::ProfilePrivacyViolation => {
            FleetError::ProfilePrivacyViolation(message)
        }
        FleetRejectionBoundary::LocalScopeMismatch => FleetError::LocalScopeMismatch(message),
        FleetRejectionBoundary::LocalReceiptVerification => {
            FleetError::LocalReceiptVerification(message)
        }
        FleetRejectionBoundary::LocalSpendLimitExceeded => FleetError::LocalSpendLimitExceeded {
            worker_id: message,
            spent_units: 0,
            limit_units: 0,
        },
        FleetRejectionBoundary::AuthenticationFailed => FleetError::AuthenticationFailed(message),
        FleetRejectionBoundary::TransportFraming => FleetError::TransportFraming(message),
        FleetRejectionBoundary::StorageIntegrity => FleetError::CorruptState(message),
    }
}

// ---------------------------------------------------------------------------
// Isolated Worker Node
// ---------------------------------------------------------------------------

/// Configuration for a single isolated fleet worker node.
#[derive(Debug, Clone)]
pub struct WorkerNodeConfig {
    pub owner_id: String,
    pub worker_id: String,
    pub credential_digest: Digest,
    pub coordinator_addr: SocketAddr,
    pub local_spend: WorkerLocalSpendConfig,
}

/// Summary of bounded execution performed by an isolated worker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerExecutionSummary {
    pub worker_id: String,
    pub owner_id: String,
    pub pid: u32,
    pub store_root: String,
    pub spent_compute_units: u64,
    pub leases_acquired: u64,
    pub leases_submitted: u64,
    pub halted_due_to_local_limit: u64,
    pub halted_due_to_lease_expiry: u64,
}

/// Isolated worker node maintaining its own local job store strictly outside `.cas/`,
/// enforcing local spend limits & local lease expiry even when disconnected or when the
/// coordinator is killed.
pub struct IsolatedWorkerNode {
    config: WorkerNodeConfig,
    store: WorkerLocalStore,
    client: WorkerTcpClient,
    state: WorkerLocalSpendState,
}

impl IsolatedWorkerNode {
    pub fn open(
        config: WorkerNodeConfig,
        worker_store_root: impl AsRef<Path>,
        cas_guard: impl AsRef<Path>,
    ) -> Result<Self, FleetError> {
        config.local_spend.validate()?;
        let store = WorkerLocalStore::open(worker_store_root, cas_guard)?;
        let client = WorkerTcpClient::new(
            config.coordinator_addr,
            &config.owner_id,
            &config.worker_id,
            config.credential_digest,
        )?;
        let state = match store.load()? {
            Some(loaded) => {
                if loaded.worker_id != config.worker_id || loaded.owner_id != config.owner_id {
                    return Err(FleetError::CorruptState(format!(
                        "worker store identity ({}, {}) != configured ({}, {})",
                        loaded.owner_id, loaded.worker_id, config.owner_id, config.worker_id
                    )));
                }
                loaded
            }
            None => WorkerLocalSpendState::new(&config.owner_id, &config.worker_id),
        };
        store.save(&state)?;
        Ok(Self {
            config,
            store,
            client,
            state,
        })
    }

    pub fn client(&self) -> &WorkerTcpClient {
        &self.client
    }

    pub fn reconnect_to(&mut self, new_addr: SocketAddr) -> Result<(), FleetError> {
        self.client = self.client.with_server_addr(new_addr)?;
        self.config.coordinator_addr = new_addr;
        Ok(())
    }

    pub fn state(&self) -> &WorkerLocalSpendState {
        &self.state
    }

    pub fn store_root(&self) -> &Path {
        self.store.root()
    }

    pub fn summary(&self) -> WorkerExecutionSummary {
        WorkerExecutionSummary {
            worker_id: self.state.worker_id.clone(),
            owner_id: self.state.owner_id.clone(),
            pid: std::process::id(),
            store_root: self.store.root().to_string_lossy().into_owned(),
            spent_compute_units: self.state.spent_compute_units,
            leases_acquired: self.state.leases_acquired,
            leases_submitted: self.state.leases_submitted,
            halted_due_to_local_limit: self.state.halted_due_to_local_limit,
            halted_due_to_lease_expiry: self.state.halted_due_to_lease_expiry,
        }
    }

    /// Requests a disjoint expiring lease over loopback TCP and persists it in this worker's
    /// independent job store. Refuses if any local spend ceiling is already exhausted!
    pub fn acquire_lease(
        &mut self,
        req: &LeaseIssueRequest,
    ) -> Result<SearchRangeLease, FleetError> {
        if self.state.spent_compute_units >= self.config.local_spend.max_local_compute_units {
            self.state.halted_due_to_local_limit =
                self.state.halted_due_to_local_limit.saturating_add(1);
            self.store.save(&self.state)?;
            return Err(FleetError::LocalSpendLimitExceeded {
                worker_id: self.config.worker_id.clone(),
                spent_units: self.state.spent_compute_units,
                limit_units: self.config.local_spend.max_local_compute_units,
            });
        }
        if self.state.emitted_proposals >= self.config.local_spend.max_local_proposals {
            self.state.halted_due_to_local_limit =
                self.state.halted_due_to_local_limit.saturating_add(1);
            self.store.save(&self.state)?;
            return Err(FleetError::LocalSpendLimitExceeded {
                worker_id: self.config.worker_id.clone(),
                spent_units: self.state.emitted_proposals,
                limit_units: self.config.local_spend.max_local_proposals,
            });
        }
        if self.state.spent_wall_ms >= self.config.local_spend.max_local_wall_ms {
            self.state.halted_due_to_local_limit =
                self.state.halted_due_to_local_limit.saturating_add(1);
            self.store.save(&self.state)?;
            return Err(FleetError::LocalSpendLimitExceeded {
                worker_id: self.config.worker_id.clone(),
                spent_units: self.state.spent_wall_ms,
                limit_units: self.config.local_spend.max_local_wall_ms,
            });
        }
        let lease = self.client.request_lease(req)?;
        if lease.owner_id != self.config.owner_id || lease.worker_id != self.config.worker_id {
            return Err(FleetError::AuthenticationFailed(format!(
                "coordinator returned lease bound to ({}, {}), not ({}, {})",
                lease.owner_id, lease.worker_id, self.config.owner_id, self.config.worker_id
            )));
        }
        if lease.fencing_epoch <= self.state.last_fencing_epoch_seen {
            return Err(FleetError::FencingEpochStale {
                lease_id: lease.lease_id.clone(),
                presented_epoch: lease.fencing_epoch,
                expected_epoch: self.state.last_fencing_epoch_seen.saturating_add(1),
                reason: "worker observed non-monotonic fencing epoch from coordinator".into(),
            });
        }
        self.state.last_fencing_epoch_seen = lease.fencing_epoch;
        self.state.leases_acquired = self.state.leases_acquired.saturating_add(1);
        self.state.active_lease_spent_compute_units = 0;
        self.state.active_lease_spent_wall_ms = 0;
        self.state.active_lease = Some(lease.clone());
        self.store.save(&self.state)?;
        Ok(lease)
    }

    /// Executes one bounded unit of local search work against the active lease, strictly
    /// enforcing BOTH local lease expiry (`now_unix >= lease.expires_at_unix`) AND local +
    /// per-lease spend limits (`spent + step_units <= max_local_compute_units`,
    /// `<= lease.quota_reservation.compute_units`, `spent_wall_ms <= max_local_wall_ms`,
    /// and `<= lease.quota_reservation.max_wall_ms`) even when disconnected from a killed coordinator!
    pub fn execute_bounded_local_step(
        &mut self,
        step_compute_units: u64,
        step_wall_ms: u64,
        now_unix: u64,
    ) -> Result<(), FleetError> {
        let lease = self
            .state
            .active_lease
            .clone()
            .ok_or_else(|| FleetError::LeaseExpired {
                lease_id: "<none>".into(),
                expires_at_unix: 0,
                observed_unix: now_unix,
            })?;
        if lease.is_expired_at(now_unix) {
            self.state.halted_due_to_lease_expiry =
                self.state.halted_due_to_lease_expiry.saturating_add(1);
            self.state.active_lease = None;
            self.state.active_lease_spent_compute_units = 0;
            self.state.active_lease_spent_wall_ms = 0;
            self.store.save(&self.state)?;
            return Err(FleetError::LeaseExpired {
                lease_id: lease.lease_id,
                expires_at_unix: lease.expires_at_unix,
                observed_unix: now_unix,
            });
        }
        let next_compute = self
            .state
            .spent_compute_units
            .saturating_add(step_compute_units);
        if next_compute > self.config.local_spend.max_local_compute_units {
            self.state.halted_due_to_local_limit =
                self.state.halted_due_to_local_limit.saturating_add(1);
            self.state.active_lease = None;
            self.state.active_lease_spent_compute_units = 0;
            self.state.active_lease_spent_wall_ms = 0;
            self.store.save(&self.state)?;
            return Err(FleetError::LocalSpendLimitExceeded {
                worker_id: self.config.worker_id.clone(),
                spent_units: next_compute,
                limit_units: self.config.local_spend.max_local_compute_units,
            });
        }
        let next_lease_compute = self
            .state
            .active_lease_spent_compute_units
            .saturating_add(step_compute_units);
        if next_lease_compute > lease.quota_reservation.compute_units {
            self.state.halted_due_to_local_limit =
                self.state.halted_due_to_local_limit.saturating_add(1);
            self.state.active_lease = None;
            self.state.active_lease_spent_compute_units = 0;
            self.state.active_lease_spent_wall_ms = 0;
            self.store.save(&self.state)?;
            return Err(FleetError::LocalSpendLimitExceeded {
                worker_id: self.config.worker_id.clone(),
                spent_units: next_lease_compute,
                limit_units: lease.quota_reservation.compute_units,
            });
        }
        let next_wall = self.state.spent_wall_ms.saturating_add(step_wall_ms);
        if next_wall > self.config.local_spend.max_local_wall_ms {
            self.state.halted_due_to_local_limit =
                self.state.halted_due_to_local_limit.saturating_add(1);
            self.state.active_lease = None;
            self.state.active_lease_spent_compute_units = 0;
            self.state.active_lease_spent_wall_ms = 0;
            self.store.save(&self.state)?;
            return Err(FleetError::LocalSpendLimitExceeded {
                worker_id: self.config.worker_id.clone(),
                spent_units: next_wall,
                limit_units: self.config.local_spend.max_local_wall_ms,
            });
        }
        let next_lease_wall = self
            .state
            .active_lease_spent_wall_ms
            .saturating_add(step_wall_ms);
        if next_lease_wall > lease.quota_reservation.max_wall_ms {
            self.state.halted_due_to_local_limit =
                self.state.halted_due_to_local_limit.saturating_add(1);
            self.state.active_lease = None;
            self.state.active_lease_spent_compute_units = 0;
            self.state.active_lease_spent_wall_ms = 0;
            self.store.save(&self.state)?;
            return Err(FleetError::LocalSpendLimitExceeded {
                worker_id: self.config.worker_id.clone(),
                spent_units: next_lease_wall,
                limit_units: lease.quota_reservation.max_wall_ms,
            });
        }
        self.state.spent_compute_units = next_compute;
        self.state.spent_wall_ms = next_wall;
        self.state.active_lease_spent_compute_units = next_lease_compute;
        self.state.active_lease_spent_wall_ms = next_lease_wall;
        self.store.save(&self.state)?;
        Ok(())
    }

    /// Submits a proposal (or empty search completion) for the currently held lease over
    /// real loopback TCP, enforcing local proposal/spend caps and per-lease resource bounds.
    pub fn submit_lease_result(
        &mut self,
        lease: &SearchRangeLease,
        actual_compute_units: u64,
        actual_verification_credits: u64,
        envelope: Option<PreWorkProposalEnvelope>,
    ) -> Result<FleetResultVerdict, FleetError> {
        if actual_compute_units > lease.quota_reservation.compute_units {
            self.state.halted_due_to_local_limit =
                self.state.halted_due_to_local_limit.saturating_add(1);
            self.store.save(&self.state)?;
            return Err(FleetError::LocalSpendLimitExceeded {
                worker_id: self.config.worker_id.clone(),
                spent_units: actual_compute_units,
                limit_units: lease.quota_reservation.compute_units,
            });
        }
        if let Some(ref env) = envelope {
            let next_proposals = self.state.emitted_proposals.saturating_add(1);
            if next_proposals > self.config.local_spend.max_local_proposals {
                self.state.halted_due_to_local_limit =
                    self.state.halted_due_to_local_limit.saturating_add(1);
                self.state.active_lease = None;
                self.state.active_lease_spent_compute_units = 0;
                self.state.active_lease_spent_wall_ms = 0;
                self.store.save(&self.state)?;
                return Err(FleetError::LocalSpendLimitExceeded {
                    worker_id: self.config.worker_id.clone(),
                    spent_units: next_proposals,
                    limit_units: self.config.local_spend.max_local_proposals,
                });
            }
            let out_bytes = env.actual_decoded_bytes().max(env.complexity.decoded_bytes);
            if out_bytes > lease.quota_reservation.max_output_bytes {
                return Err(FleetError::PreWorkPayloadLimit {
                    limit_name: "lease_max_output_bytes".into(),
                    observed: out_bytes,
                    limit: lease.quota_reservation.max_output_bytes,
                });
            }
            if env.complexity.estimated_wall_ms > lease.quota_reservation.max_wall_ms {
                return Err(FleetError::PreWorkComplexityLimit {
                    limit_name: "lease_max_wall_ms".into(),
                    observed: env.complexity.estimated_wall_ms,
                    limit: lease.quota_reservation.max_wall_ms,
                });
            }
            if env.complexity.estimated_memory_kib > lease.quota_reservation.max_memory_kib {
                return Err(FleetError::PreWorkComplexityLimit {
                    limit_name: "lease_max_memory_kib".into(),
                    observed: env.complexity.estimated_memory_kib,
                    limit: lease.quota_reservation.max_memory_kib,
                });
            }
        }
        let sub = FleetProposalSubmission {
            lease_id: lease.lease_id.clone(),
            fencing_epoch: lease.fencing_epoch,
            owner_id: self.config.owner_id.clone(),
            worker_id: self.config.worker_id.clone(),
            credential_digest: self.config.credential_digest,
            actual_compute_units,
            actual_verification_credits,
            envelope,
        };
        let verdict = self.client.submit_result(&sub)?;
        if verdict.activated || verdict.installed || verdict.cas_written {
            return Err(FleetError::CoordinatorAuthorityViolation(
                "coordinator unlawfully claimed activation/installation/CAS write".into(),
            ));
        }
        self.state.leases_submitted = self.state.leases_submitted.saturating_add(1);
        if verdict.content_digest.is_some() {
            self.state.emitted_proposals = self.state.emitted_proposals.saturating_add(1);
        }
        if self
            .state
            .active_lease
            .as_ref()
            .is_some_and(|l| l.lease_id == lease.lease_id)
        {
            self.state.active_lease = None;
            self.state.active_lease_spent_compute_units = 0;
            self.state.active_lease_spent_wall_ms = 0;
        }
        self.store.save(&self.state)?;
        Ok(verdict)
    }
}

// ---------------------------------------------------------------------------
// Profile Privacy Guard & Independently Administered Installations
// ---------------------------------------------------------------------------

/// Installation-local export & import policy for workload profiles.
/// Defaults to `ForbidAllProductionProfiles` (Design Contract G: "Default to no data export").
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProfileExportPolicy {
    ForbidAllProductionProfiles,
    AllowApprovedPublicAggregateDigestsOnly(BTreeSet<Digest>),
}

/// Fail-closed privacy guard rejecting unapproved production profiles and secret canaries
/// from entering fleet messages or crossing between installations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfilePrivacyGuard {
    pub policy: ProfileExportPolicy,
    pub forbidden_secret_canaries: Vec<String>,
}

impl ProfilePrivacyGuard {
    pub fn check_scope(&self, scope: &LeaseScope) -> Result<(), FleetError> {
        scope.validate()?;
        match (&self.policy, scope.profile_export_mode) {
            (
                ProfileExportPolicy::ForbidAllProductionProfiles,
                ProfileExportMode::NoProfileExport,
            ) => Ok(()),
            (
                ProfileExportPolicy::ForbidAllProductionProfiles,
                ProfileExportMode::ApprovedPublicAggregateDigestOnly,
            ) => Err(FleetError::ProfilePrivacyViolation(
                "local installation policy forbids all external profile references".into(),
            )),
            (
                ProfileExportPolicy::AllowApprovedPublicAggregateDigestsOnly(_),
                ProfileExportMode::NoProfileExport,
            ) => Ok(()),
            (
                ProfileExportPolicy::AllowApprovedPublicAggregateDigestsOnly(allowed),
                ProfileExportMode::ApprovedPublicAggregateDigestOnly,
            ) => {
                let d = scope.approved_profile_digest.ok_or_else(|| {
                    FleetError::ProfilePrivacyViolation("missing approved_profile_digest".into())
                })?;
                if !allowed.contains(&d) {
                    return Err(FleetError::ProfilePrivacyViolation(format!(
                        "unapproved production profile digest {d} rejected locally"
                    )));
                }
                Ok(())
            }
        }
    }

    pub fn check_discovery(&self, discovery: &FleetDiscoveryRecord) -> Result<(), FleetError> {
        self.check_scope(&discovery.entry.scope)?;
        if discovery.envelope.proposal.attribution.is_some() {
            return Err(FleetError::ProfilePrivacyViolation(
                "fleet discovery must strip worker attribution/transcript metadata before cross-installation transport".into(),
            ));
        }
        let env_json = discovery.envelope.to_json()?;
        let entry_json = discovery.entry.to_json()?;
        if json_contains_any_canary(&env_json, &self.forbidden_secret_canaries)
            || json_contains_any_canary(&entry_json, &self.forbidden_secret_canaries)
        {
            return Err(FleetError::ProfilePrivacyViolation(
                "detected forbidden production secret/profile canary inside fleet discovery JSON leaf"
                    .into(),
            ));
        }
        let json_str = env_json.to_canonical_string();
        for canary in &self.forbidden_secret_canaries {
            if !canary.is_empty()
                && (json_str.contains(canary.as_str())
                    || discovery
                        .envelope
                        .proof_bytes
                        .windows(canary.len())
                        .any(|w| w == canary.as_bytes())
                    || discovery
                        .envelope
                        .candidate_bytes
                        .windows(canary.len())
                        .any(|w| w == canary.as_bytes()))
            {
                return Err(FleetError::ProfilePrivacyViolation(
                    "detected forbidden production secret/profile canary inside fleet discovery"
                        .into(),
                ));
            }
        }
        Ok(())
    }
}

/// Stack-safe iterative scan over all unescaped JSON string leaves and object keys so
/// JSON escape sequences (`\"`, `\\`, `\n`, `\uXXXX`) cannot hide forbidden secret canaries.
fn json_contains_any_canary(val: &JsonValue, canaries: &[String]) -> bool {
    if canaries.iter().all(String::is_empty) {
        return false;
    }
    let mut stack = vec![val];
    while let Some(cur) = stack.pop() {
        match cur {
            JsonValue::Str(s) => {
                if canaries
                    .iter()
                    .any(|c| !c.is_empty() && s.contains(c.as_str()))
                {
                    return true;
                }
            }
            JsonValue::Array(items) => {
                for item in items {
                    stack.push(item);
                }
            }
            JsonValue::Object(entries) => {
                for (k, v) in entries {
                    if canaries
                        .iter()
                        .any(|c| !c.is_empty() && k.contains(c.as_str()))
                    {
                        return true;
                    }
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
    false
}

/// Independently administered installation policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallationPolicy {
    pub installation_id: String,
    pub owner_id: String,
    /// Installation-local host credential digest — strictly distinct per installation!
    pub host_credential_digest: Digest,
    pub allowed_behaviors: BTreeSet<BehaviorId>,
    pub allowed_generations: BTreeSet<Digest>,
    pub allowed_targets: BTreeSet<String>,
    pub expected_core_kernel_id: CoreKernelId,
    pub local_verification_budget_units: u64,
    pub verification_cost_per_discovery: u64,
    pub privacy_guard: ProfilePrivacyGuard,
    pub require_six_kernel_sandboxed_quorum: bool,
}

impl InstallationPolicy {
    pub fn validate(&self) -> Result<(), FleetError> {
        validate_fleet_id(&self.installation_id, "installation_id")
            .map_err(FleetError::LocalScopeMismatch)?;
        validate_fleet_id(&self.owner_id, "owner_id").map_err(FleetError::LocalScopeMismatch)?;
        if !self.require_six_kernel_sandboxed_quorum {
            return Err(FleetError::LocalReceiptVerification(
                "installation policy cannot disable six-kernel sandboxed quorum".into(),
            ));
        }
        if self.local_verification_budget_units == 0 || self.verification_cost_per_discovery == 0 {
            return Err(FleetError::LocalScopeMismatch(
                "installation local verification budget and per-discovery cost must be >= 1".into(),
            ));
        }
        Ok(())
    }
}

/// Pinned active serving selection owned strictly by an [`IndependentInstallation`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallationActivePin {
    pub head_slot: HeadSlot,
    pub expected_install_record_digest: Digest,
    pub pinned_receipt_id: Digest,
    pub pinned_behavior_id: BehaviorId,
    pub pinned_artifact_sha256: Digest,
}

/// Receipt proving an uninterrupted local serving check succeeded directly from local `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalServingReceipt {
    pub installation_id: String,
    pub request_seq: u64,
    pub pinned_receipt_id: Digest,
    pub artifact_sha256: Digest,
    pub artifact_len: u64,
    pub kernels_ok: u64,
    pub sandboxed: bool,
}

/// Report returned after an installation validates and locally admits a fleet discovery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalVerificationReport {
    pub installation_id: String,
    pub content_digest: ProposalContentDigest,
    pub already_admitted_locally: bool,
    pub admitted_receipt_id: Digest,
    pub local_budget_charged: u64,
    pub local_budget_remaining: u64,
    pub active_pin_unchanged: bool,
    pub activated: bool,
}

/// Independently administered Wrela installation with its own local `.cas/` store,
/// distinct host credentials, local policy & budget, and pinned active serving selection.
///
/// Shares ZERO writable store, ZERO host credentials, and ZERO production profiles with
/// the coordinator, fleet workers, or any other installation.
pub struct IndependentInstallation {
    policy: InstallationPolicy,
    cas: CasStore,
    active_pin: InstallationActivePin,
    local_budget_spent: u64,
    locally_admitted: BTreeMap<ProposalContentDigest, Digest>,
    serving_requests_served: u64,
}

impl IndependentInstallation {
    pub fn open(
        policy: InstallationPolicy,
        cas: CasStore,
        active_pin: InstallationActivePin,
    ) -> Result<Self, FleetError> {
        policy.validate()?;
        let inst = Self {
            policy,
            cas,
            active_pin,
            local_budget_spent: 0,
            locally_admitted: BTreeMap::new(),
            serving_requests_served: 0,
        };
        inst.verify_active_pin_intact()?;
        Ok(inst)
    }

    pub fn policy(&self) -> &InstallationPolicy {
        &self.policy
    }

    pub fn cas(&self) -> &CasStore {
        &self.cas
    }

    pub fn active_pin(&self) -> &InstallationActivePin {
        &self.active_pin
    }

    pub const fn local_budget_spent(&self) -> u64 {
        self.local_budget_spent
    }

    pub const fn local_budget_remaining(&self) -> u64 {
        self.policy
            .local_verification_budget_units
            .saturating_sub(self.local_budget_spent)
    }

    pub const fn serving_requests_served(&self) -> u64 {
        self.serving_requests_served
    }

    pub fn locally_admitted_receipts(&self) -> &BTreeMap<ProposalContentDigest, Digest> {
        &self.locally_admitted
    }

    /// Cryptographically verifies that this installation's pinned `.cas/heads/` slot,
    /// `InstallRecord`, and 6/6 sandboxed `AppAdmission` receipt remain 100% intact.
    pub fn verify_active_pin_intact(&self) -> Result<AdmittedCandidateRef, FleetError> {
        let head_path = self.cas.head_path(&self.active_pin.head_slot);
        let head_bytes = fs::read(&head_path).map_err(|e| {
            FleetError::LocalReceiptVerification(format!(
                "failed reading pinned head '{}': {e}",
                head_path.display()
            ))
        })?;
        let slot_key = self.active_pin.head_slot.canonical_slot_key();
        let head = ChecksummedHead::parse_and_verify(&slot_key, &head_bytes, &head_path)
            .map_err(|e| FleetError::LocalReceiptVerification(e.to_string()))?;
        if head.record_digest != self.active_pin.expected_install_record_digest {
            return Err(FleetError::CoordinatorAuthorityViolation(format!(
                "active pin mutated unexpectedly: expected head {}, found {}",
                self.active_pin.expected_install_record_digest, head.record_digest
            )));
        }
        let rec_bytes = self
            .cas
            .get_verified_object(head.record_digest)
            .map_err(|e| FleetError::LocalReceiptVerification(e.to_string()))?;
        let rec_str = std::str::from_utf8(&rec_bytes)
            .map_err(|e| FleetError::LocalReceiptVerification(e.to_string()))?;
        let rec_val =
            parse_json(rec_str).map_err(|e| FleetError::LocalReceiptVerification(e.to_string()))?;
        let install_rec = InstallRecord::from_json(&rec_val)
            .map_err(|e| FleetError::LocalReceiptVerification(e.to_string()))?;
        if install_rec.core_kernel_id != self.policy.expected_core_kernel_id {
            return Err(FleetError::LocalReceiptVerification(format!(
                "pinned InstallRecord core_kernel_id {} != expected {}",
                install_rec.core_kernel_id, self.policy.expected_core_kernel_id
            )));
        }
        if install_rec.target_digest != self.active_pin.pinned_receipt_id {
            return Err(FleetError::LocalReceiptVerification(format!(
                "pinned InstallRecord target_digest {} != pinned_receipt_id {}",
                install_rec.target_digest, self.active_pin.pinned_receipt_id
            )));
        }
        let admitted = AdmittedCandidateRef::from_verified_cas_receipt(
            &self.cas,
            self.active_pin.pinned_receipt_id,
            Some(self.policy.expected_core_kernel_id),
        )?;
        if admitted.behavior_id() != self.active_pin.pinned_behavior_id
            || admitted.artifact_sha256() != self.active_pin.pinned_artifact_sha256
        {
            return Err(FleetError::LocalReceiptVerification(
                "pinned receipt behavior_id/artifact mismatch".into(),
            ));
        }
        Ok(admitted)
    }

    /// Serves a local request directly against this installation's locally pinned `.cas/`
    /// receipt with ZERO dependency on the fleet coordinator or worker processes.
    pub fn serve_pinned_request(&mut self) -> Result<LocalServingReceipt, FleetError> {
        let admitted = self.verify_active_pin_intact()?;
        self.serving_requests_served = self.serving_requests_served.saturating_add(1);
        Ok(LocalServingReceipt {
            installation_id: self.policy.installation_id.clone(),
            request_seq: self.serving_requests_served,
            pinned_receipt_id: admitted.receipt_id(),
            artifact_sha256: admitted.artifact_sha256(),
            artifact_len: admitted.artifact_len(),
            kernels_ok: admitted.kernels_ok(),
            sandboxed: admitted.sandboxed(),
        })
    }

    /// Validates scope, generation, input privacy, target, local budget, and actual 6/6
    /// sandboxed receipts locally against THIS installation's own `.cas/` store.
    /// NEVER mutates `.cas/heads/` or active serving pins.
    pub fn verify_and_admit_discovery(
        &mut self,
        discovery: &FleetDiscoveryRecord,
        local_gateway: &dyn AdmissionGateway,
    ) -> Result<LocalVerificationReport, FleetError> {
        // 1. Input privacy guard (rejects unapproved production profiles & secret canaries).
        self.policy.privacy_guard.check_discovery(discovery)?;

        // 2. Scope, generation, target, core_kernel_id validation.
        let scope = &discovery.entry.scope;
        scope.validate()?;
        if !self.policy.allowed_behaviors.contains(&scope.behavior_id) {
            return Err(FleetError::LocalScopeMismatch(format!(
                "installation '{}' does not allow behavior {}",
                self.policy.installation_id, scope.behavior_id
            )));
        }
        if !self
            .policy
            .allowed_generations
            .contains(&scope.generation_id)
        {
            return Err(FleetError::LocalScopeMismatch(format!(
                "installation '{}' does not allow generation {}",
                self.policy.installation_id, scope.generation_id
            )));
        }
        if !self.policy.allowed_targets.contains(&scope.target_name) {
            return Err(FleetError::LocalScopeMismatch(format!(
                "installation '{}' does not allow target '{}'",
                self.policy.installation_id, scope.target_name
            )));
        }
        if scope.core_kernel_id != self.policy.expected_core_kernel_id {
            return Err(FleetError::LocalScopeMismatch(format!(
                "discovery core_kernel_id {} != installation expected {}",
                scope.core_kernel_id, self.policy.expected_core_kernel_id
            )));
        }

        // Cross-check proposal against scope (including memory_mode, plan_kind, deploy_id, kernel).
        let prop = &discovery.envelope.proposal;
        if prop.behavior_id != scope.behavior_id
            || prop.spec_digest != scope.spec_digest
            || prop.target_name != scope.target_name
            || prop.target_id != scope.target_id
            || prop.memory_mode != scope.memory_mode
            || prop.plan_kind != scope.plan_kind
            || prop.deploy_id != scope.deploy_id
            || prop
                .core_kernel_id
                .is_some_and(|kid| kid != scope.core_kernel_id)
        {
            return Err(FleetError::LocalScopeMismatch(
                "discovery proposal does not match declared LeaseScope".into(),
            ));
        }

        let bundle = discovery.envelope.as_bundle();
        let content_digest = bundle.validate()?;
        if content_digest != discovery.entry.content_digest {
            return Err(FleetError::LocalReceiptVerification(format!(
                "discovery content_digest {} != recomputed {}",
                discovery.entry.content_digest, content_digest
            )));
        }

        // 3. Local deduplication: never admit the same discovery twice!
        if let Some(&existing_rid) = self.locally_admitted.get(&content_digest) {
            let _ = self.verify_active_pin_intact()?;
            return Ok(LocalVerificationReport {
                installation_id: self.policy.installation_id.clone(),
                content_digest,
                already_admitted_locally: true,
                admitted_receipt_id: existing_rid,
                local_budget_charged: 0,
                local_budget_remaining: self.local_budget_remaining(),
                active_pin_unchanged: true,
                activated: false,
            });
        }

        // 4. Local budget check & reservation BEFORE invoking local admission!
        let cost = self.policy.verification_cost_per_discovery;
        let remaining = self.local_budget_remaining();
        if remaining < cost {
            return Err(FleetError::CreditAllowanceExhausted {
                subject: format!("installation:{}", self.policy.installation_id),
                needed_units: cost,
                available_units: remaining,
                detail: "local installation verification budget exhausted".into(),
            });
        }
        self.local_budget_spent = self.local_budget_spent.saturating_add(cost);

        // 5. Ordinary pure local admission into THIS installation's own `.cas/`.
        let pure_req = PureAdmissionRequest::from_bundle(&bundle)?;
        let outcome = local_gateway.admit(&pure_req)?;
        let admitted_ref = match outcome {
            AdmissionOutcome::Admitted(r) => *r,
            AdmissionOutcome::Rejected {
                boundary,
                diagnostic,
            } => {
                return Err(FleetError::LocalReceiptVerification(format!(
                    "local admission rejected at {}: {}",
                    boundary.as_str(),
                    diagnostic
                )));
            }
        };

        // 6. Independently re-verify the actual 6/6 sandboxed receipt directly from local `.cas/`.
        let verified_live = AdmittedCandidateRef::from_verified_cas_receipt(
            &self.cas,
            admitted_ref.receipt_id(),
            Some(self.policy.expected_core_kernel_id),
        )?;
        if !verified_live.sandboxed() || verified_live.kernels_ok() < 6 {
            return Err(FleetError::LocalReceiptVerification(format!(
                "local receipt {} failed 6/6 sandboxed quorum check (sandboxed={}, kernels={}/{})",
                verified_live.receipt_id(),
                verified_live.sandboxed(),
                verified_live.kernels_ok(),
                verified_live.kernels_total()
            )));
        }
        if verified_live.artifact_sha256() != prop.candidate_artifact_sha256
            || verified_live.behavior_id() != prop.behavior_id
            || verified_live.target_id() != prop.target_id
            || verified_live.memory_mode() != prop.memory_mode
            || verified_live.plan_kind() != prop.plan_kind
            || verified_live.deploy_id() != prop.deploy_id
        {
            return Err(FleetError::LocalReceiptVerification(
                "local receipt artifact/behavior/target/mode/plan/deploy does not match proposal"
                    .into(),
            ));
        }

        // 7. Confirm local active serving pin was NOT touched!
        let _ = self.verify_active_pin_intact()?;
        self.locally_admitted
            .insert(content_digest, verified_live.receipt_id());

        Ok(LocalVerificationReport {
            installation_id: self.policy.installation_id.clone(),
            content_digest,
            already_admitted_locally: false,
            admitted_receipt_id: verified_live.receipt_id(),
            local_budget_charged: cost,
            local_budget_remaining: self.local_budget_remaining(),
            active_pin_unchanged: true,
            activated: false,
        })
    }
}

/// Explicitly labeled loopback timing report (NEVER claims cross-host WAN performance).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetLoopbackTimingReport {
    pub network_scope: String,
    pub transport: String,
    pub worker_process_count: usize,
    pub installation_count: usize,
    pub elapsed_ms: u64,
    pub leases_issued: u64,
    pub discoveries_locally_verified: usize,
}

impl FleetLoopbackTimingReport {
    pub fn new_loopback(
        worker_process_count: usize,
        installation_count: usize,
        elapsed_ms: u64,
        leases_issued: u64,
        discoveries_locally_verified: usize,
    ) -> Self {
        Self {
            network_scope: LOOPBACK_TIMING_SCOPE_LABEL.to_string(),
            transport: "tcp_127.0.0.1_ephemeral_loopback".to_string(),
            worker_process_count,
            installation_count,
            elapsed_ms,
            leases_issued,
            discoveries_locally_verified,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "network_scope",
                JsonValue::from(self.network_scope.as_str()),
            ),
            ("transport", JsonValue::from(self.transport.as_str())),
            (
                "worker_process_count",
                JsonValue::from(self.worker_process_count),
            ),
            (
                "installation_count",
                JsonValue::from(self.installation_count),
            ),
            ("elapsed_ms", JsonValue::Uint(self.elapsed_ms)),
            ("leases_issued", JsonValue::Uint(self.leases_issued)),
            (
                "discoveries_locally_verified",
                JsonValue::from(self.discoveries_locally_verified),
            ),
        ])
    }
}
