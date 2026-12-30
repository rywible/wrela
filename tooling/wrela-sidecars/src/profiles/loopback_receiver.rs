#![forbid(unsafe_code)]

//! Tier 2A real isolated TCP loopback (`127.0.0.1:0`) validating receiving endpoint
//! and command adapter for the expiring leased-command interaction profile (AU-I4).
//!
//! IMPORTANT SCOPE BOUNDARY:
//! This module verifies the **bounded loopback device protocol** over a real local
//! TCP socket with persistent authoritative receiver state. It does **NOT** make
//! physical hardware timing, real-time silicon, or physical actuator claims.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::io::{ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, Hasher, ct_eq_digest};
use wrela_serve_core::profiles::expiring::{
    BindingDecision, BindingPolicy, ClockSample, CommandDecision, DEFAULT_DEDUP_RING_CAPACITY,
    DEFAULT_MAX_SKEW_TICKS, DiscontinuityKind, EnforcementCheck, EpochEvidence, ExpiringCommand,
    ExpiringCommandGuard, OpenAssumption, ReceiverEnforcementCaps, RejectReason, SafeResponse,
};
use wrela_serve_core::{
    CapabilityManifest, ExclusiveFileLock, atomic_write_private, parse_loopback_addr,
    reject_symlink_or_non_regular,
};

/// Explicit scope notice emitted in every binding report, call log, and metrics summary.
pub const LOOPBACK_PROTOCOL_SCOPE_NOTICE: &str =
    "bounded_loopback_device_protocol_only_not_physical_hardware_timing";

/// 4-byte wire framing magic for bounded expiring-command loopback frames (`WEX1`).
pub const LOOPBACK_WIRE_MAGIC: [u8; 4] = *b"WEX1";
/// Strict upper bound on a single framed request or response payload (64 KiB).
pub const MAX_WIRE_FRAME_BYTES: usize = 64 * 1024;
/// Persisted state format tag for authoritative receiver state across restarts.
pub const RECEIVER_STATE_FORMAT: &str = "wrela.sidecars.expiring_receiver.state.v1";
/// Domain separation tag for persisted receiver state SHA-256 integrity digest.
pub const RECEIVER_STATE_DIGEST_DOMAIN: &str = "wrela.sidecars.expiring_receiver.state.digest.v1";
/// Upper bound on concurrent in-flight loopback TCP connection handlers.
pub const MAX_CONCURRENT_LOOPBACK_CONNS: usize = 16;

const SOCKET_IO_TIMEOUT: Duration = Duration::from_secs(3);
const FRAME_READ_DEADLINE: Duration = Duration::from_secs(2);
const FRAME_READ_SLICE: Duration = Duration::from_millis(100);
const ACCEPT_POLL_SLICE: Duration = Duration::from_millis(10);

const STATE_FILE_KEYS: &[&str] = &[
    "schema_version",
    "format",
    "timing_claim_scope",
    "physical_hardware_timing_claimed",
    "next_call_index",
    "guard",
    "state_sha256",
];
const GUARD_STATE_KEYS: &[&str] = &[
    "owner_id",
    "allowed_capabilities",
    "clock_origin_id",
    "epoch",
    "last_authorized_epoch",
    "max_observed_epoch",
    "last_tick",
    "stall_count",
    "max_stall_ticks",
    "max_skew_ticks",
    "authority_valid",
    "discontinuity",
    "last_executed_seq",
    "dedup_ring",
    "dedup_capacity",
    "executed_count",
];
const WIRE_REQUEST_KEYS: &[&str] = &["schema_version", "enqueue_valid_hint", "command"];
const COMMAND_WIRE_KEYS: &[&str] = &[
    "owner_id",
    "epoch",
    "request_id",
    "sequence",
    "capability",
    "clock_origin_id",
    "issued_tick",
    "deadline_tick",
    "inclusive",
    "max_skew_ticks",
    "payload_digest",
    "compensation_code",
];

/// Startup binding error when a target receiver lacks required enforcement checks
/// under `BindingPolicy::StrictRefuseGaps` or fails loopback/persistence checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReceiverBindingError {
    RefusedMissingCapabilities {
        missing_checks: Vec<EnforcementCheck>,
        timing_claim_scope: &'static str,
    },
    InvalidState(String),
    Io(String),
}

impl std::fmt::Display for ReceiverBindingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::RefusedMissingCapabilities {
                missing_checks,
                timing_claim_scope,
            } => write!(
                f,
                "refused expiring-command receiver binding due to missing checks {:?} (scope={timing_claim_scope})",
                missing_checks
            ),
            Self::InvalidState(msg) => write!(f, "invalid receiver state: {msg}"),
            Self::Io(msg) => write!(f, "receiver I/O error: {msg}"),
        }
    }
}

impl std::error::Error for ReceiverBindingError {}

/// Configuration for launching a real loopback validating receiver (`127.0.0.1:0`).
#[derive(Debug, Clone)]
pub struct LoopbackReceiverConfig {
    pub owner_id: u64,
    pub allowed_capabilities: BTreeSet<String>,
    pub initial_clock: ClockSample,
    pub max_stall_ticks: u64,
    pub max_skew_ticks: u64,
    pub dedup_capacity: usize,
    pub enforcement_caps: ReceiverEnforcementCaps,
    pub binding_policy: BindingPolicy,
    pub state_file: PathBuf,
}

impl LoopbackReceiverConfig {
    pub fn full_enforced(
        owner_id: u64,
        allowed_capabilities: impl IntoIterator<Item = String>,
        initial_clock: ClockSample,
        state_file: impl Into<PathBuf>,
    ) -> Self {
        Self {
            owner_id,
            allowed_capabilities: allowed_capabilities.into_iter().collect(),
            initial_clock,
            max_stall_ticks: 1,
            max_skew_ticks: DEFAULT_MAX_SKEW_TICKS,
            dedup_capacity: DEFAULT_DEDUP_RING_CAPACITY,
            enforcement_caps: ReceiverEnforcementCaps::full(),
            binding_policy: BindingPolicy::StrictRefuseGaps,
            state_file: state_file.into(),
        }
    }
}

/// Recorded authoritative receiver decision for one inbound framed command call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiverCallLogEntry {
    pub call_index: u64,
    pub request_id: u64,
    pub sequence: u64,
    pub enqueue_valid_hint: Option<bool>,
    pub receipt_epoch: u64,
    pub receipt_tick: u64,
    pub decision: CommandDecision,
    pub validation_ns: u64,
    pub persisted_before_ack: bool,
    pub ack_sent: bool,
    pub open_assumptions: Vec<OpenAssumption>,
    pub timing_claim_scope: &'static str,
}

impl ReceiverCallLogEntry {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("call_index", JsonValue::Uint(self.call_index)),
            ("request_id", JsonValue::Uint(self.request_id)),
            ("sequence", JsonValue::Uint(self.sequence)),
            (
                "enqueue_valid_hint",
                self.enqueue_valid_hint
                    .map_or(JsonValue::Null, JsonValue::Bool),
            ),
            ("receipt_epoch", JsonValue::Uint(self.receipt_epoch)),
            ("receipt_tick", JsonValue::Uint(self.receipt_tick)),
            ("decision", decision_to_json(&self.decision)),
            ("validation_ns", JsonValue::Uint(self.validation_ns)),
            (
                "persisted_before_ack",
                JsonValue::Bool(self.persisted_before_ack),
            ),
            ("ack_sent", JsonValue::Bool(self.ack_sent)),
            (
                "open_assumptions",
                JsonValue::Array(
                    self.open_assumptions
                        .iter()
                        .map(open_assumption_to_json)
                        .collect(),
                ),
            ),
            (
                "timing_claim_scope",
                JsonValue::from(self.timing_claim_scope),
            ),
            ("physical_hardware_timing_claimed", JsonValue::Bool(false)),
        ])
    }
}

/// Snapshot of live authoritative receiver status and counters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiverStatusSnapshot {
    pub endpoint: SocketAddr,
    pub owner_id: u64,
    pub clock_origin_id: String,
    pub epoch: u64,
    pub last_authorized_epoch: u64,
    pub max_observed_epoch: u64,
    pub last_tick: u64,
    pub authority_valid: bool,
    pub discontinuity: DiscontinuityKind,
    pub last_executed_seq: u64,
    pub executed_count: u64,
    pub dedup_len: usize,
    pub total_calls: u64,
    pub binding_decision: BindingDecision,
    pub open_assumptions: Vec<OpenAssumption>,
    pub timing_claim_scope: &'static str,
}

struct SharedReceiverState {
    guard: ExpiringCommandGuard,
    state_file: PathBuf,
    binding_decision: BindingDecision,
    open_assumptions: Vec<OpenAssumption>,
    call_log: Vec<ReceiverCallLogEntry>,
    next_call_index: u64,
    drop_next_ack: bool,
}

fn state_body_json(next_call_index: u64, guard: &ExpiringCommandGuard) -> JsonValue {
    JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("format", JsonValue::from(RECEIVER_STATE_FORMAT)),
        (
            "timing_claim_scope",
            JsonValue::from(LOOPBACK_PROTOCOL_SCOPE_NOTICE),
        ),
        ("physical_hardware_timing_claimed", JsonValue::Bool(false)),
        ("next_call_index", JsonValue::Uint(next_call_index)),
        ("guard", guard_to_json(guard)),
    ])
}

fn compute_state_sha256(body: &JsonValue) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(RECEIVER_STATE_DIGEST_DOMAIN);
    h.update(body.to_canonical_string().as_bytes());
    h.finalize()
}

fn check_allowed_keys(v: &JsonValue, allowed: &[&str], label: &str) -> Result<(), String> {
    let entries = v
        .as_object()
        .ok_or_else(|| format!("{label} must be a JSON object"))?;
    let mut seen = BTreeSet::new();
    for (k, _) in entries {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("unknown key '{k}' in {label}"));
        }
        if !seen.insert(k.as_str()) {
            return Err(format!("duplicate key '{k}' in {label}"));
        }
    }
    Ok(())
}

impl SharedReceiverState {
    fn persist(&self) -> Result<(), String> {
        let body = state_body_json(self.next_call_index, &self.guard);
        let digest = compute_state_sha256(&body);
        let doc = JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("format", JsonValue::from(RECEIVER_STATE_FORMAT)),
            (
                "timing_claim_scope",
                JsonValue::from(LOOPBACK_PROTOCOL_SCOPE_NOTICE),
            ),
            ("physical_hardware_timing_claimed", JsonValue::Bool(false)),
            ("next_call_index", JsonValue::Uint(self.next_call_index)),
            ("guard", guard_to_json(&self.guard)),
            ("state_sha256", JsonValue::Str(digest.to_hex())),
        ]);
        atomic_write_private(&self.state_file, doc.to_canonical_string().as_bytes())
    }
}

/// Real isolated TCP loopback (`127.0.0.1:0`) validating receiving endpoint.
/// Validates commands at the **authoritative receiver boundary** (receipt time) using
/// Tier 1 `ExpiringCommandGuard` and persists epoch/discontinuity/dedup state across restarts.
pub struct LoopbackExpiringReceiver {
    endpoint: SocketAddr,
    shared: Arc<Mutex<SharedReceiverState>>,
    stop: Arc<AtomicBool>,
    worker: Option<JoinHandle<()>>,
    _state_lock: ExclusiveFileLock,
}

impl LoopbackExpiringReceiver {
    /// Starts a live TCP loopback receiver bound strictly to `127.0.0.1:0`.
    /// Acquires `ExclusiveFileLock` on `cfg.state_file`, loads and integrity-verifies
    /// existing persisted authoritative state if present, and resumes cleanly via
    /// `guard.resume_after_restart(&cfg.initial_clock)`.
    pub fn start(cfg: LoopbackReceiverConfig) -> Result<Self, ReceiverBindingError> {
        let binding_decision = cfg.enforcement_caps.evaluate_binding(cfg.binding_policy);
        let open_assumptions = match &binding_decision {
            BindingDecision::FullyEnforced => Vec::new(),
            BindingDecision::BoundWithOpenAssumptions(assumptions) => assumptions.clone(),
            BindingDecision::Refuse(missing_checks) => {
                return Err(ReceiverBindingError::RefusedMissingCapabilities {
                    missing_checks: missing_checks.clone(),
                    timing_claim_scope: LOOPBACK_PROTOCOL_SCOPE_NOTICE,
                });
            }
        };

        let state_lock = ExclusiveFileLock::acquire(&cfg.state_file, "expiring receiver state")
            .map_err(ReceiverBindingError::Io)?;

        let exists = reject_symlink_or_non_regular(&cfg.state_file, "expiring receiver state")
            .map_err(ReceiverBindingError::InvalidState)?;
        let (guard, next_call_index) = if exists {
            let text = fs::read_to_string(&cfg.state_file)
                .map_err(|e| ReceiverBindingError::Io(format!("read persisted state: {e}")))?;
            let doc = parse_json(&text)
                .map_err(|e| ReceiverBindingError::InvalidState(format!("malformed json: {e}")))?;
            check_allowed_keys(&doc, STATE_FILE_KEYS, "persisted receiver state")
                .map_err(ReceiverBindingError::InvalidState)?;
            if doc
                .req_u64("schema_version")
                .map_err(ReceiverBindingError::InvalidState)?
                != 1
            {
                return Err(ReceiverBindingError::InvalidState(
                    "persisted receiver state schema_version must equal 1".into(),
                ));
            }
            if doc
                .req_str("format")
                .map_err(ReceiverBindingError::InvalidState)?
                != RECEIVER_STATE_FORMAT
            {
                return Err(ReceiverBindingError::InvalidState(
                    "unexpected persisted receiver state format".into(),
                ));
            }
            if doc
                .req_str("timing_claim_scope")
                .map_err(ReceiverBindingError::InvalidState)?
                != LOOPBACK_PROTOCOL_SCOPE_NOTICE
            {
                return Err(ReceiverBindingError::InvalidState(
                    "unexpected persisted timing_claim_scope".into(),
                ));
            }
            if doc
                .req_bool("physical_hardware_timing_claimed")
                .map_err(ReceiverBindingError::InvalidState)?
            {
                return Err(ReceiverBindingError::InvalidState(
                    "physical_hardware_timing_claimed must be false".into(),
                ));
            }
            let next_idx = doc
                .req_u64("next_call_index")
                .map_err(ReceiverBindingError::InvalidState)?;
            if next_idx == 0 {
                return Err(ReceiverBindingError::InvalidState(
                    "persisted next_call_index must be >= 1".into(),
                ));
            }
            let stored_digest = Digest::from_hex(
                doc.req_str("state_sha256")
                    .map_err(ReceiverBindingError::InvalidState)?,
            )
            .map_err(|e| {
                ReceiverBindingError::InvalidState(format!("invalid state_sha256 hex: {e}"))
            })?;
            let raw_body_entries: Vec<(String, JsonValue)> = doc
                .as_object()
                .ok_or_else(|| {
                    ReceiverBindingError::InvalidState("persisted state must be JSON object".into())
                })?
                .iter()
                .filter(|(k, _)| k != "state_sha256")
                .cloned()
                .collect();
            let raw_digest = compute_state_sha256(&JsonValue::Object(raw_body_entries));
            if !ct_eq_digest(stored_digest, raw_digest) {
                return Err(ReceiverBindingError::InvalidState(
                    "persisted state_sha256 digest mismatch".into(),
                ));
            }

            let mut loaded = guard_from_json(
                doc.req_object("guard")
                    .map_err(ReceiverBindingError::InvalidState)?,
            )
            .map_err(ReceiverBindingError::InvalidState)?;
            let canon_digest = compute_state_sha256(&state_body_json(next_idx, &loaded));
            if !ct_eq_digest(stored_digest, canon_digest) {
                return Err(ReceiverBindingError::InvalidState(
                    "persisted state_sha256 canonical guard digest mismatch".into(),
                ));
            }
            loaded
                .validate_invariants()
                .map_err(ReceiverBindingError::InvalidState)?;
            if loaded.owner_id != cfg.owner_id {
                return Err(ReceiverBindingError::InvalidState(format!(
                    "persisted owner_id ({}) does not match configured owner_id ({})",
                    loaded.owner_id, cfg.owner_id
                )));
            }
            if loaded.allowed_capabilities != cfg.allowed_capabilities {
                return Err(ReceiverBindingError::InvalidState(
                    "persisted allowed_capabilities does not match receiver config".into(),
                ));
            }
            if loaded.max_stall_ticks != cfg.max_stall_ticks {
                return Err(ReceiverBindingError::InvalidState(format!(
                    "persisted max_stall_ticks ({}) does not match configured ({})",
                    loaded.max_stall_ticks, cfg.max_stall_ticks
                )));
            }
            if loaded.max_skew_ticks != cfg.max_skew_ticks {
                return Err(ReceiverBindingError::InvalidState(format!(
                    "persisted max_skew_ticks ({}) does not match configured ({})",
                    loaded.max_skew_ticks, cfg.max_skew_ticks
                )));
            }
            loaded.resume_after_restart(&cfg.initial_clock);
            (loaded, next_idx)
        } else {
            let mut g = ExpiringCommandGuard::new(
                cfg.owner_id,
                cfg.allowed_capabilities,
                cfg.initial_clock,
                cfg.max_stall_ticks,
                cfg.dedup_capacity,
            );
            g.max_skew_ticks = cfg.max_skew_ticks;
            g.validate_invariants()
                .map_err(ReceiverBindingError::InvalidState)?;
            (g, 1)
        };

        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| ReceiverBindingError::Io(format!("bind 127.0.0.1:0 failed: {e}")))?;
        let endpoint = listener
            .local_addr()
            .map_err(|e| ReceiverBindingError::Io(format!("local_addr failed: {e}")))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| ReceiverBindingError::Io(format!("set_nonblocking failed: {e}")))?;

        let shared_state = SharedReceiverState {
            guard,
            state_file: cfg.state_file,
            binding_decision,
            open_assumptions,
            call_log: Vec::new(),
            next_call_index,
            drop_next_ack: false,
        };
        shared_state.persist().map_err(ReceiverBindingError::Io)?;

        let shared = Arc::new(Mutex::new(shared_state));
        let stop = Arc::new(AtomicBool::new(false));
        let shared_bg = Arc::clone(&shared);
        let stop_bg = Arc::clone(&stop);

        let worker = thread::Builder::new()
            .name("wrela-expiring-loopback-rx".into())
            .spawn(move || run_receiver_loop(listener, shared_bg, stop_bg))
            .map_err(|e| ReceiverBindingError::Io(format!("spawn receiver thread failed: {e}")))?;

        Ok(Self {
            endpoint,
            shared,
            stop,
            worker: Some(worker),
            _state_lock: state_lock,
        })
    }

    pub const fn endpoint(&self) -> SocketAddr {
        self.endpoint
    }

    /// Feeds a new authoritative clock observation to the live receiver and persists it.
    pub fn observe_clock(&self, sample: &ClockSample) -> Result<(), String> {
        let mut st = self
            .shared
            .lock()
            .map_err(|_| "receiver lock poisoned".to_string())?;
        st.guard.observe_clock(sample);
        st.persist()
    }

    /// Supplies fresh monotonic `EpochEvidence` to clear a discontinuity latch and persists it.
    pub fn revalidate_epoch(&self, ev: &EpochEvidence) -> Result<(), String> {
        let mut st = self
            .shared
            .lock()
            .map_err(|_| "receiver lock poisoned".to_string())?;
        st.guard.revalidate_epoch(ev)?;
        st.persist()
    }

    /// Injects a real wire lost-ACK fault on the next inbound command: the receiver executes
    /// and atomically persists state to disk, then closes the TCP connection without writing ACK.
    pub fn inject_drop_next_ack(&self) -> Result<(), String> {
        let mut st = self
            .shared
            .lock()
            .map_err(|_| "receiver lock poisoned".to_string())?;
        st.drop_next_ack = true;
        Ok(())
    }

    pub fn call_log(&self) -> Vec<ReceiverCallLogEntry> {
        self.shared
            .lock()
            .map(|st| st.call_log.clone())
            .unwrap_or_default()
    }

    pub fn status(&self) -> ReceiverStatusSnapshot {
        let st = self.shared.lock().expect("receiver lock");
        ReceiverStatusSnapshot {
            endpoint: self.endpoint,
            owner_id: st.guard.owner_id,
            clock_origin_id: st.guard.clock_origin_id.clone(),
            epoch: st.guard.epoch,
            last_authorized_epoch: st.guard.last_authorized_epoch,
            max_observed_epoch: st.guard.max_observed_epoch,
            last_tick: st.guard.last_tick,
            authority_valid: st.guard.authority_valid,
            discontinuity: st.guard.discontinuity.clone(),
            last_executed_seq: st.guard.last_executed_seq,
            executed_count: st.guard.executed_count,
            dedup_len: st.guard.dedup_ring.len(),
            total_calls: st.call_log.len() as u64,
            binding_decision: st.binding_decision.clone(),
            open_assumptions: st.open_assumptions.clone(),
            timing_claim_scope: LOOPBACK_PROTOCOL_SCOPE_NOTICE,
        }
    }

    /// Cleanly stops the loopback listener thread and flushes persisted state.
    pub fn shutdown(mut self) {
        self.stop_inner();
    }

    fn stop_inner(&mut self) {
        self.stop.store(true, Ordering::Release);
        if let Some(handle) = self.worker.take() {
            let _ = handle.join();
        }
    }
}

impl Drop for LoopbackExpiringReceiver {
    fn drop(&mut self) {
        self.stop_inner();
    }
}

struct ActiveConnGuard {
    active: Arc<AtomicUsize>,
}

impl Drop for ActiveConnGuard {
    fn drop(&mut self) {
        self.active.fetch_sub(1, Ordering::AcqRel);
    }
}

fn reap_finished_handles(handles: &mut Vec<JoinHandle<()>>) {
    let mut i = 0;
    while i < handles.len() {
        if handles[i].is_finished() {
            let handle = handles.swap_remove(i);
            let _ = handle.join();
        } else {
            i += 1;
        }
    }
}

fn run_receiver_loop(
    listener: TcpListener,
    shared: Arc<Mutex<SharedReceiverState>>,
    stop: Arc<AtomicBool>,
) {
    let active_conns = Arc::new(AtomicUsize::new(0));
    let mut conn_handles: Vec<JoinHandle<()>> = Vec::new();

    while !stop.load(Ordering::Acquire) {
        reap_finished_handles(&mut conn_handles);
        match listener.accept() {
            Ok((mut stream, _peer)) => {
                let prev = active_conns.fetch_add(1, Ordering::AcqRel);
                if prev >= MAX_CONCURRENT_LOOPBACK_CONNS {
                    active_conns.fetch_sub(1, Ordering::AcqRel);
                    let _ = stream.shutdown(std::net::Shutdown::Both);
                    continue;
                }
                let conn_guard = ActiveConnGuard {
                    active: Arc::clone(&active_conns),
                };
                let shared_conn = Arc::clone(&shared);
                let stop_conn = Arc::clone(&stop);
                if let Ok(handle) = thread::Builder::new()
                    .name("wrela-expiring-loopback-conn".into())
                    .spawn(move || {
                        let _conn_guard = conn_guard;
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_write_timeout(Some(SOCKET_IO_TIMEOUT));
                        handle_connection(&mut stream, &shared_conn, &stop_conn);
                    })
                {
                    conn_handles.push(handle);
                }
            }
            Err(e) if e.kind() == ErrorKind::WouldBlock => {
                thread::sleep(ACCEPT_POLL_SLICE);
            }
            Err(_) => break,
        }
    }

    drop(listener);
    for handle in conn_handles {
        let _ = handle.join();
    }
}

fn handle_connection(
    stream: &mut TcpStream,
    shared: &Arc<Mutex<SharedReceiverState>>,
    stop: &AtomicBool,
) {
    let deadline = Instant::now() + FRAME_READ_DEADLINE;
    let Ok(payload) = read_wire_frame(stream, deadline, Some(stop)) else {
        return;
    };
    let Ok(text) = std::str::from_utf8(&payload) else {
        return;
    };
    let Ok(req_doc) = parse_json(text) else {
        return;
    };
    if check_allowed_keys(&req_doc, WIRE_REQUEST_KEYS, "wire request").is_err() {
        return;
    }
    if req_doc.req_u64("schema_version") != Ok(1) {
        return;
    }
    let Ok(cmd_obj) = req_doc.req_object("command") else {
        return;
    };
    if check_allowed_keys(cmd_obj, COMMAND_WIRE_KEYS, "wire command").is_err() {
        return;
    }
    let Ok(cmd) = command_from_json(cmd_obj) else {
        return;
    };
    let enqueue_valid_hint = match req_doc.get("enqueue_valid_hint") {
        None | Some(JsonValue::Null) => None,
        Some(JsonValue::Bool(b)) => Some(*b),
        Some(_) => return,
    };

    let (resp_json, drop_ack) = {
        let Ok(mut st) = shared.lock() else {
            return;
        };
        let t0 = Instant::now();
        let pre_guard = st.guard.clone();
        let receipt_epoch = st.guard.epoch;
        let receipt_tick = st.guard.last_tick;
        let decision = st.guard.validate_and_accept(&cmd);
        let validation_ns = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);

        let call_index = st.next_call_index;
        st.next_call_index = st.next_call_index.saturating_add(1);
        let persisted_before_ack = match st.persist() {
            Ok(()) => true,
            Err(_) => {
                // Fail closed: restore pre-call guard & call counter if durable persistence fails.
                st.guard = pre_guard;
                st.next_call_index = call_index;
                return;
            }
        };
        let drop_ack = std::mem::take(&mut st.drop_next_ack);

        let entry = ReceiverCallLogEntry {
            call_index,
            request_id: cmd.request_id,
            sequence: cmd.sequence,
            enqueue_valid_hint,
            receipt_epoch,
            receipt_tick,
            decision: decision.clone(),
            validation_ns,
            persisted_before_ack,
            ack_sent: !drop_ack,
            open_assumptions: st.open_assumptions.clone(),
            timing_claim_scope: LOOPBACK_PROTOCOL_SCOPE_NOTICE,
        };
        st.call_log.push(entry);

        let resp = JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("call_index", JsonValue::Uint(call_index)),
            ("receipt_epoch", JsonValue::Uint(receipt_epoch)),
            ("receipt_tick", JsonValue::Uint(receipt_tick)),
            ("validation_ns", JsonValue::Uint(validation_ns)),
            (
                "persisted_before_ack",
                JsonValue::Bool(persisted_before_ack),
            ),
            ("decision", decision_to_json(&decision)),
            (
                "open_assumptions",
                JsonValue::Array(
                    st.open_assumptions
                        .iter()
                        .map(open_assumption_to_json)
                        .collect(),
                ),
            ),
            (
                "timing_claim_scope",
                JsonValue::from(LOOPBACK_PROTOCOL_SCOPE_NOTICE),
            ),
            ("physical_hardware_timing_claimed", JsonValue::Bool(false)),
        ]);
        (resp, drop_ack)
    };

    if drop_ack {
        // Real wire lost-ACK: command was validated & persisted, but socket closes with no ACK.
        let _ = stream.shutdown(std::net::Shutdown::Both);
        return;
    }

    let _ = write_wire_frame(stream, resp_json.to_canonical_string().as_bytes());
}

/// Outcome of one real loopback TCP dispatch from `LoopbackCommandAdapter`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdapterDispatchOutcome {
    Responded {
        call_index: u64,
        receipt_epoch: u64,
        receipt_tick: u64,
        decision: CommandDecision,
        receiver_validation_ns: u64,
        wire_rtt_ns: u64,
        enqueue_valid: bool,
        open_assumptions: Vec<OpenAssumption>,
        timing_claim_scope: &'static str,
    },
    LostAck {
        request_id: u64,
        sequence: u64,
        wire_rtt_ns: u64,
        enqueue_valid: bool,
        detail: String,
        timing_claim_scope: &'static str,
    },
}

/// Aggregated call-count, decision, and measured latency overhead summary across
/// live loopback adapter sends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdapterMetricsSummary {
    pub total_attempts: u64,
    pub accepted_count: u64,
    pub rejected_count: u64,
    pub lost_ack_count: u64,
    pub rejection_reason_counts: BTreeMap<String, u64>,
    pub min_wire_rtt_ns: u64,
    pub p50_wire_rtt_ns: u64,
    pub p95_wire_rtt_ns: u64,
    pub max_wire_rtt_ns: u64,
    pub max_receiver_validation_ns: u64,
    pub timing_claim_scope: &'static str,
    pub physical_hardware_timing_claimed: bool,
}

impl AdapterMetricsSummary {
    pub fn to_json(&self) -> JsonValue {
        let reasons = self
            .rejection_reason_counts
            .iter()
            .map(|(k, &v)| (k.clone(), JsonValue::Uint(v)))
            .collect();
        JsonValue::object(vec![
            ("total_attempts", JsonValue::Uint(self.total_attempts)),
            ("accepted_count", JsonValue::Uint(self.accepted_count)),
            ("rejected_count", JsonValue::Uint(self.rejected_count)),
            ("lost_ack_count", JsonValue::Uint(self.lost_ack_count)),
            ("rejection_reason_counts", JsonValue::Object(reasons)),
            ("min_wire_rtt_ns", JsonValue::Uint(self.min_wire_rtt_ns)),
            ("p50_wire_rtt_ns", JsonValue::Uint(self.p50_wire_rtt_ns)),
            ("p95_wire_rtt_ns", JsonValue::Uint(self.p95_wire_rtt_ns)),
            ("max_wire_rtt_ns", JsonValue::Uint(self.max_wire_rtt_ns)),
            (
                "max_receiver_validation_ns",
                JsonValue::Uint(self.max_receiver_validation_ns),
            ),
            (
                "timing_claim_scope",
                JsonValue::from(self.timing_claim_scope),
            ),
            (
                "physical_hardware_timing_claimed",
                JsonValue::Bool(self.physical_hardware_timing_claimed),
            ),
        ])
    }
}

/// Real TCP loopback adapter client sending framed `ExpiringCommand` envelopes to
/// `LoopbackExpiringReceiver` with capability gating and end-to-end overhead accounting.
pub struct LoopbackCommandAdapter {
    endpoint: SocketAddr,
    manifest: CapabilityManifest,
    history: Vec<AdapterDispatchOutcome>,
}

impl LoopbackCommandAdapter {
    pub fn new(raw_loopback_addr: &str, manifest: CapabilityManifest) -> Result<Self, String> {
        let endpoint = parse_loopback_addr(raw_loopback_addr)?;
        if !manifest.allow_tcp_send {
            return Err(format!(
                "loopback command adapter for '{endpoint}' requires allow_tcp_send=true"
            ));
        }
        Ok(Self {
            endpoint,
            manifest,
            history: Vec::new(),
        })
    }

    pub fn from_addr(endpoint: SocketAddr, manifest: CapabilityManifest) -> Result<Self, String> {
        Self::new(&endpoint.to_string(), manifest)
    }

    pub fn set_endpoint(&mut self, endpoint: SocketAddr) -> Result<(), String> {
        let verified = parse_loopback_addr(&endpoint.to_string())?;
        self.endpoint = verified;
        Ok(())
    }

    pub fn preflight(&self, cmd: &ExpiringCommand) -> Result<(), String> {
        if !self.manifest.allow_tcp_send {
            return Err("loopback command adapter requires allow_tcp_send=true".into());
        }
        if !self
            .manifest
            .allowed_effects
            .iter()
            .any(|c| c == &cmd.capability)
        {
            return Err(format!(
                "expiring command capability '{}' is not in allowed_effects",
                cmd.capability
            ));
        }
        Ok(())
    }

    /// Sends `cmd` immediately over TCP loopback after computing enqueue-time validity.
    pub fn send_command(
        &mut self,
        cmd: &ExpiringCommand,
        enqueue_clock: &ClockSample,
    ) -> Result<AdapterDispatchOutcome, String> {
        self.send_command_with_transit_hook(cmd, enqueue_clock, || Ok(()))
    }

    /// Computes advisory enqueue-time validity, executes `before_wire_send` (e.g., transit
    /// delay during which the receiver's authoritative clock advances), then transmits the
    /// framed command over the real loopback TCP socket so validation happens at receipt!
    pub fn send_command_with_transit_hook<F>(
        &mut self,
        cmd: &ExpiringCommand,
        enqueue_clock: &ClockSample,
        before_wire_send: F,
    ) -> Result<AdapterDispatchOutcome, String>
    where
        F: FnOnce() -> Result<(), String>,
    {
        self.preflight(cmd)?;
        let enqueue_valid = cmd.enqueue_valid(enqueue_clock);
        before_wire_send()?;

        let req_doc = JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("enqueue_valid_hint", JsonValue::Bool(enqueue_valid)),
            ("command", command_to_json(cmd)),
        ]);
        let req_bytes = req_doc.to_canonical_string();

        let t0 = Instant::now();
        let mut stream = TcpStream::connect_timeout(&self.endpoint, SOCKET_IO_TIMEOUT)
            .map_err(|e| format!("loopback connect {} failed: {e}", self.endpoint))?;
        stream
            .set_read_timeout(Some(SOCKET_IO_TIMEOUT))
            .map_err(|e| format!("set_read_timeout failed: {e}"))?;
        stream
            .set_write_timeout(Some(SOCKET_IO_TIMEOUT))
            .map_err(|e| format!("set_write_timeout failed: {e}"))?;
        write_wire_frame(&mut stream, req_bytes.as_bytes())?;

        let outcome = match read_wire_frame(&mut stream, Instant::now() + SOCKET_IO_TIMEOUT, None) {
            Ok(resp_bytes) => {
                let wire_rtt_ns = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
                let text = std::str::from_utf8(&resp_bytes)
                    .map_err(|e| format!("non-utf8 receiver response: {e}"))?;
                let doc = parse_json(text).map_err(|e| format!("malformed response json: {e}"))?;
                let decision = decision_from_json(doc.req_object("decision")?)?;
                let mut open_assumptions = Vec::new();
                for item in doc.req_array("open_assumptions")? {
                    open_assumptions.push(open_assumption_from_json(item)?);
                }
                AdapterDispatchOutcome::Responded {
                    call_index: doc.req_u64("call_index")?,
                    receipt_epoch: doc.req_u64("receipt_epoch")?,
                    receipt_tick: doc.req_u64("receipt_tick")?,
                    decision,
                    receiver_validation_ns: doc.req_u64("validation_ns")?,
                    wire_rtt_ns,
                    enqueue_valid,
                    open_assumptions,
                    timing_claim_scope: LOOPBACK_PROTOCOL_SCOPE_NOTICE,
                }
            }
            Err(detail) => {
                let wire_rtt_ns = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
                AdapterDispatchOutcome::LostAck {
                    request_id: cmd.request_id,
                    sequence: cmd.sequence,
                    wire_rtt_ns,
                    enqueue_valid,
                    detail,
                    timing_claim_scope: LOOPBACK_PROTOCOL_SCOPE_NOTICE,
                }
            }
        };
        self.history.push(outcome.clone());
        Ok(outcome)
    }

    pub fn history(&self) -> &[AdapterDispatchOutcome] {
        &self.history
    }

    pub fn metrics_summary(&self) -> AdapterMetricsSummary {
        let mut accepted = 0u64;
        let mut rejected = 0u64;
        let mut lost_ack = 0u64;
        let mut reasons: BTreeMap<String, u64> = BTreeMap::new();
        let mut rtts: Vec<u64> = Vec::with_capacity(self.history.len());
        let mut max_val_ns = 0u64;

        for ev in &self.history {
            match ev {
                AdapterDispatchOutcome::Responded {
                    decision,
                    receiver_validation_ns,
                    wire_rtt_ns,
                    ..
                } => {
                    rtts.push(*wire_rtt_ns);
                    max_val_ns = max_val_ns.max(*receiver_validation_ns);
                    match decision {
                        CommandDecision::Accepted(..) => accepted += 1,
                        CommandDecision::Rejected(resp) => {
                            rejected += 1;
                            let key = match resp {
                                SafeResponse::RejectStale(_, _, r)
                                | SafeResponse::Compensate(_, _, _, r) => r.as_str().to_string(),
                                SafeResponse::HoldUntilFreshEpoch(_, k) => {
                                    format!("hold_until_fresh_epoch:{}", k.tag())
                                }
                            };
                            *reasons.entry(key).or_insert(0) += 1;
                        }
                    }
                }
                AdapterDispatchOutcome::LostAck { wire_rtt_ns, .. } => {
                    lost_ack += 1;
                    rtts.push(*wire_rtt_ns);
                }
            }
        }
        rtts.sort_unstable();
        let pct = |p: usize| -> u64 {
            if rtts.is_empty() {
                0
            } else {
                let idx = (rtts.len().saturating_mul(p)).saturating_sub(1) / 100;
                rtts[idx.min(rtts.len() - 1)]
            }
        };
        AdapterMetricsSummary {
            total_attempts: self.history.len() as u64,
            accepted_count: accepted,
            rejected_count: rejected,
            lost_ack_count: lost_ack,
            rejection_reason_counts: reasons,
            min_wire_rtt_ns: rtts.first().copied().unwrap_or(0),
            p50_wire_rtt_ns: pct(50),
            p95_wire_rtt_ns: pct(95),
            max_wire_rtt_ns: rtts.last().copied().unwrap_or(0),
            max_receiver_validation_ns: max_val_ns,
            timing_claim_scope: LOOPBACK_PROTOCOL_SCOPE_NOTICE,
            physical_hardware_timing_claimed: false,
        }
    }
}

/* ============================================================================
Bounded Wire Framing (`WEX1` | BE u32 len <= 64 KiB | UTF-8 JSON) & Codecs
============================================================================ */

fn write_wire_frame(stream: &mut TcpStream, payload: &[u8]) -> Result<(), String> {
    if payload.len() > MAX_WIRE_FRAME_BYTES {
        return Err(format!(
            "wire frame payload {} exceeds MAX_WIRE_FRAME_BYTES ({MAX_WIRE_FRAME_BYTES})",
            payload.len()
        ));
    }
    let len = payload.len() as u32;
    let mut header = [0u8; 8];
    header[..4].copy_from_slice(&LOOPBACK_WIRE_MAGIC);
    header[4..].copy_from_slice(&len.to_be_bytes());
    stream
        .write_all(&header)
        .map_err(|e| format!("wire frame header write failed: {e}"))?;
    stream
        .write_all(payload)
        .map_err(|e| format!("wire frame payload write failed: {e}"))?;
    stream
        .flush()
        .map_err(|e| format!("wire frame flush failed: {e}"))
}

fn read_exact_with_deadline(
    stream: &mut TcpStream,
    buf: &mut [u8],
    deadline: Instant,
    stop: Option<&AtomicBool>,
) -> Result<(), String> {
    let mut read_so_far = 0usize;
    while read_so_far < buf.len() {
        if stop.is_some_and(|flag| flag.load(Ordering::Acquire)) {
            return Err("wire frame read aborted by receiver shutdown".into());
        }
        let now = Instant::now();
        if now >= deadline {
            return Err("wire frame total read deadline exceeded".into());
        }
        let remaining = deadline.saturating_duration_since(now);
        let slice = remaining
            .min(FRAME_READ_SLICE)
            .max(Duration::from_millis(1));
        stream
            .set_read_timeout(Some(slice))
            .map_err(|e| format!("set_read_timeout failed: {e}"))?;
        match stream.read(&mut buf[read_so_far..]) {
            Ok(0) => return Err("unexpected EOF while reading wire frame (lost ACK / EOF)".into()),
            Ok(n) => read_so_far += n,
            Err(e)
                if matches!(
                    e.kind(),
                    ErrorKind::WouldBlock | ErrorKind::TimedOut | ErrorKind::Interrupted
                ) =>
            {
                continue;
            }
            Err(e) => return Err(format!("wire frame read failed: {e}")),
        }
    }
    Ok(())
}

fn read_wire_frame(
    stream: &mut TcpStream,
    deadline: Instant,
    stop: Option<&AtomicBool>,
) -> Result<Vec<u8>, String> {
    let mut header = [0u8; 8];
    read_exact_with_deadline(stream, &mut header, deadline, stop)?;
    if header[..4] != LOOPBACK_WIRE_MAGIC {
        return Err("invalid loopback wire frame magic".into());
    }
    let len = u32::from_be_bytes([header[4], header[5], header[6], header[7]]) as usize;
    if len == 0 || len > MAX_WIRE_FRAME_BYTES {
        return Err(format!(
            "wire frame length {len} outside 1..={MAX_WIRE_FRAME_BYTES}"
        ));
    }
    let mut buf = vec![0u8; len];
    read_exact_with_deadline(stream, &mut buf, deadline, stop)?;
    Ok(buf)
}

pub fn command_to_json(c: &ExpiringCommand) -> JsonValue {
    JsonValue::object(vec![
        ("owner_id", JsonValue::Uint(c.owner_id)),
        ("epoch", JsonValue::Uint(c.epoch)),
        ("request_id", JsonValue::Uint(c.request_id)),
        ("sequence", JsonValue::Uint(c.sequence)),
        ("capability", JsonValue::from(c.capability.as_str())),
        (
            "clock_origin_id",
            JsonValue::from(c.clock_origin_id.as_str()),
        ),
        ("issued_tick", JsonValue::Uint(c.issued_tick)),
        ("deadline_tick", JsonValue::Uint(c.deadline_tick)),
        ("inclusive", JsonValue::Bool(c.inclusive)),
        ("max_skew_ticks", JsonValue::Uint(c.max_skew_ticks)),
        ("payload_digest", JsonValue::Str(c.payload_digest.to_hex())),
        (
            "compensation_code",
            c.compensation_code.map_or(JsonValue::Null, JsonValue::Uint),
        ),
    ])
}

pub fn command_from_json(v: &JsonValue) -> Result<ExpiringCommand, String> {
    let comp = match v.get("compensation_code") {
        None | Some(JsonValue::Null) => None,
        Some(c) => Some(c.as_u64().ok_or("compensation_code must be u64 or null")?),
    };
    Ok(ExpiringCommand {
        owner_id: v.req_u64("owner_id")?,
        epoch: v.req_u64("epoch")?,
        request_id: v.req_u64("request_id")?,
        sequence: v.req_u64("sequence")?,
        capability: v.req_str("capability")?.into(),
        clock_origin_id: v.req_str("clock_origin_id")?.into(),
        issued_tick: v.req_u64("issued_tick")?,
        deadline_tick: v.req_u64("deadline_tick")?,
        inclusive: v.req_bool("inclusive")?,
        max_skew_ticks: v.req_u64("max_skew_ticks")?,
        payload_digest: Digest::from_hex(v.req_str("payload_digest")?)
            .map_err(|e| e.to_string())?,
        compensation_code: comp,
    })
}

fn discontinuity_to_json(d: &DiscontinuityKind) -> JsonValue {
    match d {
        DiscontinuityKind::None => JsonValue::object(vec![("kind", JsonValue::from("none"))]),
        DiscontinuityKind::StalledClock => {
            JsonValue::object(vec![("kind", JsonValue::from("stalled_clock"))])
        }
        DiscontinuityKind::RegressedClock => {
            JsonValue::object(vec![("kind", JsonValue::from("regressed_clock"))])
        }
        DiscontinuityKind::EpochJumped(old_epoch, new_epoch) => JsonValue::object(vec![
            ("kind", JsonValue::from("epoch_jumped")),
            ("old_epoch", JsonValue::Uint(*old_epoch)),
            ("new_epoch", JsonValue::Uint(*new_epoch)),
        ]),
        DiscontinuityKind::UnrelatedOrigin(expected, observed) => JsonValue::object(vec![
            ("kind", JsonValue::from("unrelated_origin")),
            ("expected", JsonValue::from(expected.as_str())),
            ("observed", JsonValue::from(observed.as_str())),
        ]),
    }
}

fn discontinuity_from_json(v: &JsonValue) -> Result<DiscontinuityKind, String> {
    match v.req_str("kind")? {
        "none" => {
            check_allowed_keys(v, &["kind"], "discontinuity")?;
            Ok(DiscontinuityKind::None)
        }
        "stalled_clock" => {
            check_allowed_keys(v, &["kind"], "discontinuity")?;
            Ok(DiscontinuityKind::StalledClock)
        }
        "regressed_clock" => {
            check_allowed_keys(v, &["kind"], "discontinuity")?;
            Ok(DiscontinuityKind::RegressedClock)
        }
        "epoch_jumped" => {
            check_allowed_keys(v, &["kind", "old_epoch", "new_epoch"], "discontinuity")?;
            Ok(DiscontinuityKind::EpochJumped(
                v.req_u64("old_epoch")?,
                v.req_u64("new_epoch")?,
            ))
        }
        "unrelated_origin" => {
            check_allowed_keys(v, &["kind", "expected", "observed"], "discontinuity")?;
            Ok(DiscontinuityKind::UnrelatedOrigin(
                v.req_str("expected")?.into(),
                v.req_str("observed")?.into(),
            ))
        }
        other => Err(format!("unknown discontinuity kind '{other}'")),
    }
}

fn reject_reason_from_str(raw: &str) -> Result<RejectReason, String> {
    RejectReason::ALL
        .iter()
        .copied()
        .find(|r| r.as_str() == raw)
        .ok_or_else(|| format!("unknown reject reason '{raw}'"))
}

fn enforcement_check_from_str(raw: &str) -> Result<EnforcementCheck, String> {
    EnforcementCheck::ALL
        .iter()
        .copied()
        .find(|c| c.assumption_name() == raw)
        .ok_or_else(|| format!("unknown open assumption '{raw}'"))
}

fn open_assumption_to_json(oa: &OpenAssumption) -> JsonValue {
    JsonValue::object(vec![(
        "assumption_name",
        JsonValue::from(oa.assumption_name),
    )])
}

fn open_assumption_from_json(v: &JsonValue) -> Result<OpenAssumption, String> {
    let chk = enforcement_check_from_str(v.req_str("assumption_name")?)?;
    Ok(OpenAssumption {
        missing_check: chk,
        assumption_name: chk.assumption_name(),
    })
}

fn decision_to_json(d: &CommandDecision) -> JsonValue {
    match d {
        CommandDecision::Accepted(req, seq, tick, dig) => JsonValue::object(vec![
            ("kind", JsonValue::from("accepted")),
            ("request_id", JsonValue::Uint(*req)),
            ("sequence", JsonValue::Uint(*seq)),
            ("receipt_tick", JsonValue::Uint(*tick)),
            ("command_digest", JsonValue::Str(dig.to_hex())),
        ]),
        CommandDecision::Rejected(SafeResponse::RejectStale(req, seq, reason)) => {
            JsonValue::object(vec![
                ("kind", JsonValue::from("reject_stale")),
                ("request_id", JsonValue::Uint(*req)),
                ("sequence", JsonValue::Uint(*seq)),
                ("reason", JsonValue::from(reason.as_str())),
            ])
        }
        CommandDecision::Rejected(SafeResponse::Compensate(req, seq, code, reason)) => {
            JsonValue::object(vec![
                ("kind", JsonValue::from("compensate")),
                ("request_id", JsonValue::Uint(*req)),
                ("sequence", JsonValue::Uint(*seq)),
                ("compensation_code", JsonValue::Uint(*code)),
                ("reason", JsonValue::from(reason.as_str())),
            ])
        }
        CommandDecision::Rejected(SafeResponse::HoldUntilFreshEpoch(req, kind)) => {
            JsonValue::object(vec![
                ("kind", JsonValue::from("hold_until_fresh_epoch")),
                ("request_id", JsonValue::Uint(*req)),
                ("discontinuity", discontinuity_to_json(kind)),
            ])
        }
    }
}

fn decision_from_json(v: &JsonValue) -> Result<CommandDecision, String> {
    match v.req_str("kind")? {
        "accepted" => Ok(CommandDecision::Accepted(
            v.req_u64("request_id")?,
            v.req_u64("sequence")?,
            v.req_u64("receipt_tick")?,
            Digest::from_hex(v.req_str("command_digest")?).map_err(|e| e.to_string())?,
        )),
        "reject_stale" => Ok(CommandDecision::Rejected(SafeResponse::RejectStale(
            v.req_u64("request_id")?,
            v.req_u64("sequence")?,
            reject_reason_from_str(v.req_str("reason")?)?,
        ))),
        "compensate" => Ok(CommandDecision::Rejected(SafeResponse::Compensate(
            v.req_u64("request_id")?,
            v.req_u64("sequence")?,
            v.req_u64("compensation_code")?,
            reject_reason_from_str(v.req_str("reason")?)?,
        ))),
        "hold_until_fresh_epoch" => Ok(CommandDecision::Rejected(
            SafeResponse::HoldUntilFreshEpoch(
                v.req_u64("request_id")?,
                discontinuity_from_json(v.req_object("discontinuity")?)?,
            ),
        )),
        other => Err(format!("unknown decision kind '{other}'")),
    }
}

fn guard_to_json(g: &ExpiringCommandGuard) -> JsonValue {
    let caps = g
        .allowed_capabilities
        .iter()
        .map(|s| JsonValue::from(s.as_str()))
        .collect();
    let dedup = g
        .dedup_ring
        .iter()
        .map(|&(r, s)| JsonValue::Array(vec![JsonValue::Uint(r), JsonValue::Uint(s)]))
        .collect();
    JsonValue::object(vec![
        ("owner_id", JsonValue::Uint(g.owner_id)),
        ("allowed_capabilities", JsonValue::Array(caps)),
        (
            "clock_origin_id",
            JsonValue::from(g.clock_origin_id.as_str()),
        ),
        ("epoch", JsonValue::Uint(g.epoch)),
        (
            "last_authorized_epoch",
            JsonValue::Uint(g.last_authorized_epoch),
        ),
        ("max_observed_epoch", JsonValue::Uint(g.max_observed_epoch)),
        ("last_tick", JsonValue::Uint(g.last_tick)),
        ("stall_count", JsonValue::Uint(g.stall_count)),
        ("max_stall_ticks", JsonValue::Uint(g.max_stall_ticks)),
        ("max_skew_ticks", JsonValue::Uint(g.max_skew_ticks)),
        ("authority_valid", JsonValue::Bool(g.authority_valid)),
        ("discontinuity", discontinuity_to_json(&g.discontinuity)),
        ("last_executed_seq", JsonValue::Uint(g.last_executed_seq)),
        ("dedup_ring", JsonValue::Array(dedup)),
        ("dedup_capacity", JsonValue::from(g.dedup_capacity)),
        ("executed_count", JsonValue::Uint(g.executed_count)),
    ])
}

fn guard_from_json(v: &JsonValue) -> Result<ExpiringCommandGuard, String> {
    check_allowed_keys(v, GUARD_STATE_KEYS, "persisted guard")?;
    let mut caps = BTreeSet::new();
    for item in v.req_array("allowed_capabilities")? {
        caps.insert(
            item.as_str()
                .ok_or("allowed_capabilities entry must be string")?
                .to_string(),
        );
    }
    let dedup_capacity = usize::try_from(v.req_u64("dedup_capacity")?)
        .map_err(|_| "dedup_capacity overflow".to_string())?;
    let mut dedup_ring = VecDeque::new();
    for pair in v.req_array("dedup_ring")? {
        let arr = pair.as_array().ok_or("dedup entry must be [req, seq]")?;
        if arr.len() != 2 {
            return Err("dedup entry must have length 2".into());
        }
        dedup_ring.push_back((
            arr[0].as_u64().ok_or("dedup req_id must be u64")?,
            arr[1].as_u64().ok_or("dedup seq must be u64")?,
        ));
    }
    Ok(ExpiringCommandGuard {
        owner_id: v.req_u64("owner_id")?,
        allowed_capabilities: caps,
        clock_origin_id: v.req_str("clock_origin_id")?.into(),
        epoch: v.req_u64("epoch")?,
        last_authorized_epoch: v.req_u64("last_authorized_epoch")?,
        max_observed_epoch: v.req_u64("max_observed_epoch")?,
        last_tick: v.req_u64("last_tick")?,
        stall_count: v.req_u64("stall_count")?,
        max_stall_ticks: v.req_u64("max_stall_ticks")?,
        max_skew_ticks: v.req_u64("max_skew_ticks")?,
        authority_valid: v.req_bool("authority_valid")?,
        discontinuity: discontinuity_from_json(v.req_object("discontinuity")?)?,
        last_executed_seq: v.req_u64("last_executed_seq")?,
        dedup_ring,
        dedup_capacity,
        executed_count: v.req_u64("executed_count")?,
    })
}

/// Validates that a receiver state path does not overlap `.cas/` (wrapper for callers).
pub fn validate_receiver_state_path(path: &Path, cas_root: &Path) -> Result<(), String> {
    let _ = reject_symlink_or_non_regular(path, "expiring receiver state")?;
    let _ = wrela_admit::cas::reject_path_overlapping_cas(
        path,
        "expiring receiver state",
        cas_root,
        false,
    )?;
    Ok(())
}
