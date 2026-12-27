//! Audited external service adapters (`extern` Postgres / RabbitMQ / HTTP / TCP).
//!
//! All outbound adapter dispatches are:
//! - strictly gated by `CapabilityManifest` allowlists (`pg_commit`, `rmq_ack`, `tcp_send`,
//!   `set_timer`, etc.) BEFORE durable commit,
//! - validated not to overlap `.cas/` or follow symlinks,
//! - rolled back with ZERO external effects on capability denial or transition reject, and
//! - executed in exact emitted effect order with monotonically increasing `dispatch_order`
//!   (guaranteeing commit-before-ACK ordering when specs emit `pg_commit` before `rmq_ack`).

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::net::{SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::time::Duration;

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};

use wrela_admit::cas::reject_path_overlapping_cas;
use wrela_admit::json::{JsonValue, parse_json};

use wrela_serve_core::{
    CapabilityManifest, DispatchedEffect, REDACTED_SECRET_MARKER, atomic_write_private,
    parse_loopback_addr,
};

use crate::domain::SecretScrubber;

const ADAPTER_TCP_TIMEOUT: Duration = Duration::from_secs(3);

/// Default bounded ring capacity for `RabbitMqAdapter::acked_deliveries`.
pub const MAX_ACKED_DELIVERIES_RING: usize = 4096;

/// Encodes a PostgreSQL Frontend/Backend Protocol v3.0 `StartupMessage` frame
/// (`Int32 len | Int32 0x00030000 | "user\0<user>\0database\0<db>\0\0"`).
pub fn encode_pg_v3_startup_message(user: &str, database: &str) -> Vec<u8> {
    let mut body = Vec::new();
    body.extend_from_slice(&196_608u32.to_be_bytes()); // Protocol 3.0 (0x00030000)
    body.extend_from_slice(b"user\0");
    body.extend_from_slice(user.as_bytes());
    body.push(0);
    body.extend_from_slice(b"database\0");
    body.extend_from_slice(database.as_bytes());
    body.push(0);
    body.push(0);
    let len = (4 + body.len()) as u32;
    let mut frame = Vec::with_capacity(4 + body.len());
    frame.extend_from_slice(&len.to_be_bytes());
    frame.extend_from_slice(&body);
    frame
}

/// Encodes a PostgreSQL Protocol v3.0 `SimpleQuery` (`'Q'`) wire frame
/// (`Byte1('Q') | Int32 len | sql\0`).
pub fn encode_pg_v3_simple_query(sql: &str) -> Vec<u8> {
    let len = (4 + sql.len() + 1) as u32;
    let mut frame = Vec::with_capacity(1 + 4 + sql.len() + 1);
    frame.push(b'Q');
    frame.extend_from_slice(&len.to_be_bytes());
    frame.extend_from_slice(sql.as_bytes());
    frame.push(0);
    frame
}

/// Encodes a PostgreSQL Protocol v3.0 `Terminate` (`'X'`) wire frame.
pub fn encode_pg_v3_terminate() -> [u8; 5] {
    [b'X', 0, 0, 0, 4]
}

/// Encodes the canonical 8-byte AMQP 0-9-1 protocol header (`AMQP\x00\x00\x09\x01`).
pub const fn encode_amqp_protocol_header() -> [u8; 8] {
    [b'A', b'M', b'Q', b'P', 0, 0, 9, 1]
}

fn encode_amqp_method_frame(channel: u16, class_id: u16, method_id: u16, args: &[u8]) -> Vec<u8> {
    let payload_len = (4 + args.len()) as u32;
    let mut frame = Vec::with_capacity(1 + 2 + 4 + 4 + args.len() + 1);
    frame.push(1u8); // Method frame type = 1
    frame.extend_from_slice(&channel.to_be_bytes());
    frame.extend_from_slice(&payload_len.to_be_bytes());
    frame.extend_from_slice(&class_id.to_be_bytes());
    frame.extend_from_slice(&method_id.to_be_bytes());
    frame.extend_from_slice(args);
    frame.push(0xCE); // Frame-end octet
    frame
}

/// Encodes an AMQP 0-9-1 `Basic.Ack` method frame (class 60, method 80).
pub fn encode_amqp_basic_ack_frame(channel: u16, delivery_tag: u64, multiple: bool) -> Vec<u8> {
    let mut args = Vec::with_capacity(9);
    args.extend_from_slice(&delivery_tag.to_be_bytes());
    args.push(u8::from(multiple));
    encode_amqp_method_frame(channel, 60, 80, &args)
}

/// Encodes an AMQP 0-9-1 `Basic.Nack` method frame (class 60, method 120).
pub fn encode_amqp_basic_nack_frame(
    channel: u16,
    delivery_tag: u64,
    multiple: bool,
    requeue: bool,
) -> Vec<u8> {
    let mut args = Vec::with_capacity(9);
    args.extend_from_slice(&delivery_tag.to_be_bytes());
    let flags = u8::from(multiple) | (u8::from(requeue) << 1);
    args.push(flags);
    encode_amqp_method_frame(channel, 60, 120, &args)
}

/// Encodes an AMQP 0-9-1 `Basic.Publish` method frame (class 60, method 40).
pub fn encode_amqp_basic_publish_frame(
    channel: u16,
    exchange: &str,
    routing_key: &str,
    mandatory: bool,
    immediate: bool,
) -> Vec<u8> {
    let ex_bytes = &exchange.as_bytes()[..exchange.len().min(255)];
    let rk_bytes = &routing_key.as_bytes()[..routing_key.len().min(255)];
    let mut args = Vec::with_capacity(2 + 1 + ex_bytes.len() + 1 + rk_bytes.len() + 1);
    args.extend_from_slice(&0u16.to_be_bytes()); // reserved1
    args.push(ex_bytes.len() as u8);
    args.extend_from_slice(ex_bytes);
    args.push(rk_bytes.len() as u8);
    args.extend_from_slice(rk_bytes);
    let flags = u8::from(mandatory) | (u8::from(immediate) << 1);
    args.push(flags);
    encode_amqp_method_frame(channel, 60, 40, &args)
}

/// Receipt returned after an audited external adapter executes one ordered effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdapterReceipt {
    pub adapter: String,
    pub port: String,
    pub seq: u64,
    pub effect_index: usize,
    pub dispatch_order: u64,
    pub detail: String,
}

impl AdapterReceipt {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("adapter", JsonValue::from(self.adapter.as_str())),
            ("port", JsonValue::from(self.port.as_str())),
            ("seq", JsonValue::Uint(self.seq)),
            ("effect_index", JsonValue::from(self.effect_index)),
            ("dispatch_order", JsonValue::Uint(self.dispatch_order)),
            ("detail", JsonValue::from(self.detail.as_str())),
        ])
    }
}

/// Audited host-side external service adapter for declared `extern` effect ports.
pub trait ExternAdapter: Send {
    /// Human-readable adapter name (e.g. `"postgres"`, `"rabbitmq"`, `"loopback_tcp"`).
    fn name(&self) -> &str;

    /// Declared effect port names owned by this adapter.
    fn handled_ports(&self) -> &[String];

    /// Validates any filesystem backing paths against `.cas/` overlap and symlinks.
    fn validate_paths(&self, cas_root: &Path) -> Result<(), String> {
        let _ = cas_root;
        Ok(())
    }

    /// Validates adapter transport capabilities against the active `CapabilityManifest`
    /// at registration time (e.g. requiring `allow_tcp_send=true` for TCP-enabled adapters).
    fn validate_manifest(&self, manifest: &CapabilityManifest) -> Result<(), String> {
        let _ = manifest;
        Ok(())
    }

    /// Dry-run capability and parameter check executed strictly BEFORE durable commit and
    /// BEFORE any effect in the batch is dispatched.
    fn preflight(
        &self,
        effect: &DispatchedEffect,
        manifest: &CapabilityManifest,
    ) -> Result<(), String>;

    /// Attaches the active Core #3 `SecretScrubber` so secret-tainted effect arguments are
    /// redacted BEFORE touching adapter journals or external logs.
    fn set_scrubber(&mut self, _scrubber: SecretScrubber) {}

    /// Executes one ordered outbound effect strictly AFTER `durable_on_ack` fsync and
    /// all capability checks succeed.
    fn dispatch(
        &mut self,
        effect: &DispatchedEffect,
        dispatch_order: u64,
    ) -> Result<AdapterReceipt, String>;
}

/// Registry dispatching ordered effects across audited external adapters with a global
/// monotonic `dispatch_order` sequence.
#[derive(Default)]
pub struct AdapterRegistry {
    adapters: Vec<Box<dyn ExternAdapter>>,
    port_to_adapter: BTreeMap<String, usize>,
    next_dispatch_order: u64,
    scrubber: SecretScrubber,
}

impl AdapterRegistry {
    pub fn new() -> Self {
        Self {
            adapters: Vec::new(),
            port_to_adapter: BTreeMap::new(),
            next_dispatch_order: 1,
            scrubber: SecretScrubber::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.adapters.is_empty()
    }

    pub fn has_adapter_for_port(&self, port: &str) -> bool {
        self.port_to_adapter.contains_key(port)
    }

    pub fn set_scrubber(&mut self, scrubber: SecretScrubber) {
        self.scrubber = scrubber.clone();
        for adapter in &mut self.adapters {
            adapter.set_scrubber(scrubber.clone());
        }
    }

    /// Validates adapter backing paths against `cas_root` and registers its effect ports.
    pub fn register(
        &mut self,
        mut adapter: Box<dyn ExternAdapter>,
        cas_root: &Path,
    ) -> Result<(), String> {
        adapter.validate_paths(cas_root)?;
        adapter.set_scrubber(self.scrubber.clone());
        let ports: Vec<String> = adapter.handled_ports().to_vec();
        if ports.is_empty() {
            return Err(format!(
                "adapter '{}' must declare at least one handled effect port",
                adapter.name()
            ));
        }
        for port in &ports {
            if self.port_to_adapter.contains_key(port) {
                return Err(format!(
                    "duplicate adapter registration for effect port '{port}'"
                ));
            }
        }
        let idx = self.adapters.len();
        self.adapters.push(adapter);
        for port in ports {
            self.port_to_adapter.insert(port, idx);
        }
        Ok(())
    }

    /// Runs `preflight` across EVERY effect in `effects` BEFORE durable persistence or any
    /// dispatch occurs, ensuring fail-closed atomic rollback on any capability or adapter error.
    pub fn preflight_all(
        &self,
        effects: &[DispatchedEffect],
        manifest: &CapabilityManifest,
    ) -> Result<(), (String, String)> {
        for eff in effects {
            if let Some(&idx) = self.port_to_adapter.get(&eff.port)
                && let Err(reason) = self.adapters[idx].preflight(eff, manifest)
            {
                return Err((eff.port.clone(), reason));
            }
        }
        Ok(())
    }

    /// Dispatches a single effect through its registered adapter (if any) with a monotonic `dispatch_order`.
    pub fn dispatch_single(
        &mut self,
        eff: &DispatchedEffect,
    ) -> Result<Option<AdapterReceipt>, String> {
        if let Some(&idx) = self.port_to_adapter.get(&eff.port) {
            let order = self.next_dispatch_order;
            let next_order = order
                .checked_add(1)
                .ok_or_else(|| "adapter dispatch_order overflow".to_string())?;
            let receipt = self.adapters[idx].dispatch(eff, order)?;
            self.next_dispatch_order = next_order;
            return Ok(Some(receipt));
        }
        Ok(None)
    }

    /// Dispatches `effects` in exact emitted index order, assigning globally monotonic
    /// `dispatch_order` numbers across all adapters.
    pub fn dispatch_ordered(
        &mut self,
        effects: &[DispatchedEffect],
    ) -> Result<Vec<AdapterReceipt>, String> {
        let mut receipts = Vec::new();
        for eff in effects {
            if let Some(receipt) = self.dispatch_single(eff)? {
                receipts.push(receipt);
            }
        }
        Ok(receipts)
    }
}

fn validate_adapter_file_path(path: &Path, label: &str, cas_root: &Path) -> Result<(), String> {
    if path.as_os_str().is_empty() || path.file_name().is_none() {
        return Err(format!(
            "invalid {label} path '{}' (must be a regular file path)",
            path.display()
        ));
    }
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("refusing symlink for {label} {}", path.display()));
            }
            if !meta.file_type().is_file() {
                return Err(format!(
                    "refusing non-regular file for {label} {}",
                    path.display()
                ));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!("failed to inspect {label} {}: {e}", path.display()));
        }
    }
    let _ = reject_path_overlapping_cas(path, label, cas_root, false)?;
    Ok(())
}

fn append_durable_ndjson_line(path: &Path, label: &str, val: &JsonValue) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("refusing symlink for {label} {}", path.display()));
            }
            if !meta.file_type().is_file() {
                return Err(format!(
                    "refusing non-regular file for {label} {}",
                    path.display()
                ));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!("failed to inspect {label} {}: {e}", path.display()));
        }
    }
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create parent directory for {label} {}: {e}",
                path.display()
            )
        })?;
    }
    let mut opts = OpenOptions::new();
    opts.create(true).append(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let mut file: File = opts
        .open(path)
        .map_err(|e| format!("failed to open {label} {}: {e}", path.display()))?;
    #[cfg(unix)]
    let _ = file.set_permissions(fs::Permissions::from_mode(0o600));
    let line = format!("{}\n", val.to_canonical_string());
    file.write_all(line.as_bytes())
        .map_err(|e| format!("failed to write {label} {}: {e}", path.display()))?;
    file.sync_all()
        .map_err(|e| format!("failed to fsync {label} {}: {e}", path.display()))?;
    Ok(())
}

fn send_loopback_bytes(addr: SocketAddr, payload: &[u8]) -> Result<(), String> {
    if !addr.ip().is_loopback() {
        return Err(format!(
            "refusing non-loopback adapter TCP endpoint '{addr}'"
        ));
    }
    let mut stream = TcpStream::connect_timeout(&addr, ADAPTER_TCP_TIMEOUT)
        .map_err(|e| format!("adapter loopback TCP connect to {addr} failed: {e}"))?;
    stream
        .set_write_timeout(Some(ADAPTER_TCP_TIMEOUT))
        .map_err(|e| format!("adapter TCP set_write_timeout failed: {e}"))?;
    stream
        .write_all(payload)
        .map_err(|e| format!("adapter loopback TCP write to {addr} failed: {e}"))?;
    stream
        .flush()
        .map_err(|e| format!("adapter loopback TCP flush to {addr} failed: {e}"))?;
    Ok(())
}

fn send_loopback_ndjson(addr: SocketAddr, val: &JsonValue) -> Result<(), String> {
    let line = format!("{}\n", val.to_canonical_string());
    send_loopback_bytes(addr, line.as_bytes())
}

/// Built-in file-transactional / NDJSON / Postgres v3 wire-frame adapter (`pg_*` ports).
///
/// Buffers staged writes (`pg_write`), atomically persists committed table snapshots via
/// `atomic_write_private` (`0600` + fsync + rename + dir_fsync) on `pg_commit`, reloads
/// committed rows from disk/journal across restarts, appends every operation to a scrubbed
/// durable NDJSON journal, and emits real PostgreSQL Protocol v3.0 Startup + SimpleQuery
/// frames when a loopback TCP endpoint is configured.
pub struct PostgresAdapter {
    journal_path: PathBuf,
    snapshot_path: Option<PathBuf>,
    shared_order_log: Option<PathBuf>,
    loopback_endpoint: Option<SocketAddr>,
    ports: Vec<String>,
    staged_rows: BTreeMap<u64, u64>,
    committed_rows: BTreeMap<u64, u64>,
    scrubber: SecretScrubber,
}

impl PostgresAdapter {
    pub fn new(journal_path: impl Into<PathBuf>) -> Self {
        let mut adapter = Self {
            journal_path: journal_path.into(),
            snapshot_path: None,
            shared_order_log: None,
            loopback_endpoint: None,
            ports: vec![
                "pg_begin".to_string(),
                "pg_query".to_string(),
                "pg_write".to_string(),
                "pg_commit".to_string(),
                "pg_rollback".to_string(),
            ],
            staged_rows: BTreeMap::new(),
            committed_rows: BTreeMap::new(),
            scrubber: SecretScrubber::new(),
        };
        let _ = adapter.reload_from_disk();
        adapter
    }

    pub fn with_snapshot_path(mut self, path: impl Into<PathBuf>) -> Self {
        self.snapshot_path = Some(path.into());
        let _ = self.reload_from_disk();
        self
    }

    pub fn with_shared_order_log(mut self, path: impl Into<PathBuf>) -> Self {
        self.shared_order_log = Some(path.into());
        self
    }

    pub fn with_loopback_endpoint(mut self, raw_addr: &str) -> Result<Self, String> {
        self.loopback_endpoint = Some(parse_loopback_addr(raw_addr)?);
        Ok(self)
    }

    pub fn with_ports(mut self, ports: Vec<String>) -> Self {
        self.ports = ports;
        self
    }

    pub fn committed_rows(&self) -> &BTreeMap<u64, u64> {
        &self.committed_rows
    }

    /// Reloads persisted `committed_rows` from `snapshot_path` (if present) and replays any
    /// committed journal entries from `journal_path` (strictly rejecting symlinks).
    pub fn reload_from_disk(&mut self) -> Result<(), String> {
        let mut rows = BTreeMap::new();
        let mut last_snap_order = 0u64;

        if let Some(ref snap) = self.snapshot_path {
            match fs::symlink_metadata(snap) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    return Err(format!(
                        "refusing symlink for postgres snapshot {}",
                        snap.display()
                    ));
                }
                Ok(meta) if meta.file_type().is_file() => {
                    let text = fs::read_to_string(snap).map_err(|e| {
                        format!("failed to read postgres snapshot {}: {e}", snap.display())
                    })?;
                    let doc = parse_json(&text).map_err(|e| {
                        format!("malformed postgres snapshot {}: {e}", snap.display())
                    })?;
                    last_snap_order = doc
                        .get("last_dispatch_order")
                        .and_then(JsonValue::as_u64)
                        .unwrap_or(0);
                    if let Some(row_obj) = doc.get("rows").and_then(JsonValue::as_object) {
                        for (k_str, v_val) in row_obj {
                            if let (Ok(k), Some(v)) = (k_str.parse::<u64>(), v_val.as_u64()) {
                                rows.insert(k, v);
                            }
                        }
                    }
                }
                Ok(_) => {}
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(format!(
                        "failed to inspect postgres snapshot {}: {e}",
                        snap.display()
                    ));
                }
            }
        }

        match fs::symlink_metadata(&self.journal_path) {
            Ok(meta) if meta.file_type().is_symlink() => {
                return Err(format!(
                    "refusing symlink for postgres journal {}",
                    self.journal_path.display()
                ));
            }
            Ok(meta) if meta.file_type().is_file() => {
                let text = fs::read_to_string(&self.journal_path).map_err(|e| {
                    format!(
                        "failed to read postgres journal {}: {e}",
                        self.journal_path.display()
                    )
                })?;
                let mut staged: BTreeMap<u64, u64> = BTreeMap::new();
                for line in text.lines() {
                    let trimmed = line.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let Ok(val) = parse_json(trimmed) else {
                        continue;
                    };
                    let order = val
                        .get("dispatch_order")
                        .and_then(JsonValue::as_u64)
                        .unwrap_or(0);
                    if order <= last_snap_order && last_snap_order > 0 {
                        continue;
                    }
                    let port = val.get("port").and_then(JsonValue::as_str).unwrap_or("");
                    let seq = val.get("seq").and_then(JsonValue::as_u64).unwrap_or(0);
                    let args: Vec<Option<u64>> = val
                        .get("args")
                        .and_then(JsonValue::as_array)
                        .map(|arr| arr.iter().map(JsonValue::as_u64).collect())
                        .unwrap_or_default();
                    match port {
                        "pg_begin" | "pg_rollback" => staged.clear(),
                        "pg_write" => {
                            if let (Some(Some(k)), Some(Some(v))) = (args.first(), args.get(1)) {
                                staged.insert(*k, *v);
                            }
                        }
                        "pg_commit" => {
                            if !staged.is_empty() {
                                for (k, v) in std::mem::take(&mut staged) {
                                    rows.insert(k, v);
                                }
                            } else if let Some(Some(k)) = args.first() {
                                let v = args.get(1).and_then(|opt| *opt).unwrap_or(seq);
                                rows.insert(*k, v);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => {
                return Err(format!(
                    "failed to inspect postgres journal {}: {e}",
                    self.journal_path.display()
                ));
            }
        }

        self.committed_rows = rows;
        self.staged_rows.clear();
        Ok(())
    }

    fn persist_snapshot(&self, dispatch_order: u64, seq: u64) -> Result<(), String> {
        let Some(ref snap_path) = self.snapshot_path else {
            return Ok(());
        };
        let row_entries: Vec<(String, JsonValue)> = self
            .committed_rows
            .iter()
            .map(|(k, &v)| (k.to_string(), JsonValue::Uint(v)))
            .collect();
        let doc = JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("adapter", JsonValue::from("postgres")),
            ("last_dispatch_order", JsonValue::Uint(dispatch_order)),
            ("last_seq", JsonValue::Uint(seq)),
            ("rows", JsonValue::Object(row_entries)),
        ]);
        atomic_write_private(snap_path, doc.to_pretty_string().as_bytes())
            .map_err(|e| format!("postgres snapshot atomic_write failed: {e}"))?;
        Ok(())
    }

    fn build_pg_v3_wire_payload(&self, effect: &DispatchedEffect) -> Vec<u8> {
        let mut wire = encode_pg_v3_startup_message("wrela", "wrela");
        let sql = match effect.port.as_str() {
            "pg_begin" => "BEGIN;".to_string(),
            "pg_write" => {
                let k = effect.args.first().copied().unwrap_or(0);
                let v = effect.args.get(1).copied().unwrap_or(0);
                format!(
                    "INSERT INTO wrela_kv(k, v) VALUES ({k}, {v}) ON CONFLICT (k) DO UPDATE SET v = EXCLUDED.v;"
                )
            }
            "pg_commit" => "COMMIT;".to_string(),
            "pg_rollback" => "ROLLBACK;".to_string(),
            "pg_query" => {
                let k = effect.args.first().copied().unwrap_or(0);
                format!("SELECT v FROM wrela_kv WHERE k = {k};")
            }
            other => format!("-- wrela:{other} seq={}", effect.seq),
        };
        wire.extend_from_slice(&encode_pg_v3_simple_query(&sql));
        wire.extend_from_slice(&encode_pg_v3_terminate());
        wire
    }
}

impl ExternAdapter for PostgresAdapter {
    fn name(&self) -> &str {
        "postgres"
    }

    fn handled_ports(&self) -> &[String] {
        &self.ports
    }

    fn validate_paths(&self, cas_root: &Path) -> Result<(), String> {
        validate_adapter_file_path(&self.journal_path, "postgres journal", cas_root)?;
        if let Some(ref snap) = self.snapshot_path {
            validate_adapter_file_path(snap, "postgres snapshot", cas_root)?;
        }
        if let Some(ref order_log) = self.shared_order_log {
            validate_adapter_file_path(order_log, "shared adapter order log", cas_root)?;
        }
        Ok(())
    }

    fn validate_manifest(&self, manifest: &CapabilityManifest) -> Result<(), String> {
        if let Some(addr) = self.loopback_endpoint {
            if !manifest.allow_tcp_send {
                return Err(format!(
                    "postgres adapter TCP endpoint '{addr}' requires allow_tcp_send=true"
                ));
            }
            if !addr.ip().is_loopback() {
                return Err(format!(
                    "postgres adapter refuses non-loopback endpoint '{addr}'"
                ));
            }
        }
        Ok(())
    }

    fn preflight(
        &self,
        effect: &DispatchedEffect,
        manifest: &CapabilityManifest,
    ) -> Result<(), String> {
        if !manifest.allowed_effects.iter().any(|p| p == &effect.port) {
            return Err(format!(
                "postgres effect port '{}' is not in allowed_effects",
                effect.port
            ));
        }
        self.validate_manifest(manifest)
    }

    fn set_scrubber(&mut self, scrubber: SecretScrubber) {
        self.scrubber = scrubber;
    }

    fn dispatch(
        &mut self,
        effect: &DispatchedEffect,
        dispatch_order: u64,
    ) -> Result<AdapterReceipt, String> {
        let mut committed = false;
        match effect.port.as_str() {
            "pg_begin" => {
                self.staged_rows.clear();
            }
            "pg_write" => {
                let key = effect.args.first().copied().unwrap_or(0);
                let val = effect.args.get(1).copied().unwrap_or(0);
                self.staged_rows.insert(key, val);
            }
            "pg_commit" => {
                if !self.staged_rows.is_empty() {
                    for (k, v) in std::mem::take(&mut self.staged_rows) {
                        self.committed_rows.insert(k, v);
                    }
                } else if !effect.args.is_empty() {
                    let key = effect.args[0];
                    let val = effect.args.get(1).copied().unwrap_or(effect.seq);
                    self.committed_rows.insert(key, val);
                }
                self.persist_snapshot(dispatch_order, effect.seq)?;
                committed = true;
            }
            "pg_rollback" => {
                self.staged_rows.clear();
            }
            _ => {}
        }

        let rec = JsonValue::object(vec![
            ("adapter", JsonValue::from("postgres")),
            ("dispatch_order", JsonValue::Uint(dispatch_order)),
            ("seq", JsonValue::Uint(effect.seq)),
            ("effect_index", JsonValue::from(effect.index)),
            ("port", JsonValue::from(effect.port.as_str())),
            (
                "args",
                effect
                    .to_json_with_mask(self.scrubber.as_mask())
                    .get("args")
                    .cloned()
                    .unwrap_or(JsonValue::Array(Vec::new())),
            ),
            ("committed", JsonValue::Bool(committed)),
        ]);

        append_durable_ndjson_line(&self.journal_path, "postgres journal", &rec)?;
        if let Some(ref order_log) = self.shared_order_log {
            append_durable_ndjson_line(order_log, "shared adapter order log", &rec)?;
        }
        if let Some(addr) = self.loopback_endpoint {
            let wire = self.build_pg_v3_wire_payload(effect);
            send_loopback_bytes(addr, &wire)?;
        }

        Ok(AdapterReceipt {
            adapter: "postgres".to_string(),
            port: effect.port.clone(),
            seq: effect.seq,
            effect_index: effect.index,
            dispatch_order,
            detail: if committed {
                format!("committed rows={}", self.committed_rows.len())
            } else {
                format!("executed {}", effect.port)
            },
        })
    }
}

/// Built-in durable NDJSON / AMQP 0-9-1 wire-frame RabbitMQ adapter (`rmq_ack`, `rmq_nack`, `rmq_publish`).
pub struct RabbitMqAdapter {
    journal_path: PathBuf,
    shared_order_log: Option<PathBuf>,
    loopback_endpoint: Option<SocketAddr>,
    ports: Vec<String>,
    acked_deliveries: Vec<u64>,
    max_acked_ring: usize,
    total_acked_count: u64,
    scrubber: SecretScrubber,
}

impl RabbitMqAdapter {
    pub fn new(journal_path: impl Into<PathBuf>) -> Self {
        Self {
            journal_path: journal_path.into(),
            shared_order_log: None,
            loopback_endpoint: None,
            ports: vec![
                "rmq_ack".to_string(),
                "rmq_nack".to_string(),
                "rmq_publish".to_string(),
            ],
            acked_deliveries: Vec::new(),
            max_acked_ring: MAX_ACKED_DELIVERIES_RING,
            total_acked_count: 0,
            scrubber: SecretScrubber::new(),
        }
    }

    pub fn with_shared_order_log(mut self, path: impl Into<PathBuf>) -> Self {
        self.shared_order_log = Some(path.into());
        self
    }

    pub fn with_loopback_endpoint(mut self, raw_addr: &str) -> Result<Self, String> {
        self.loopback_endpoint = Some(parse_loopback_addr(raw_addr)?);
        Ok(self)
    }

    pub fn with_ports(mut self, ports: Vec<String>) -> Self {
        self.ports = ports;
        self
    }

    pub fn with_max_acked_ring(mut self, capacity: usize) -> Self {
        self.max_acked_ring = capacity.max(1);
        self
    }

    pub fn acked_deliveries(&self) -> &[u64] {
        &self.acked_deliveries
    }

    pub fn total_acked_count(&self) -> u64 {
        self.total_acked_count
    }

    fn build_amqp_wire_payload(&self, effect: &DispatchedEffect, delivery_tag: u64) -> Vec<u8> {
        let mut wire = Vec::new();
        wire.extend_from_slice(&encode_amqp_protocol_header());
        match effect.port.as_str() {
            "rmq_ack" => {
                wire.extend_from_slice(&encode_amqp_basic_ack_frame(1, delivery_tag, false));
            }
            "rmq_nack" => {
                let requeue = effect.args.get(1).copied().unwrap_or(1) != 0;
                wire.extend_from_slice(&encode_amqp_basic_nack_frame(
                    1,
                    delivery_tag,
                    false,
                    requeue,
                ));
            }
            _ => {
                let routing_key = format!("wrela.{}", effect.port);
                wire.extend_from_slice(&encode_amqp_basic_publish_frame(
                    1,
                    "",
                    &routing_key,
                    false,
                    false,
                ));
            }
        }
        wire
    }
}

impl ExternAdapter for RabbitMqAdapter {
    fn name(&self) -> &str {
        "rabbitmq"
    }

    fn handled_ports(&self) -> &[String] {
        &self.ports
    }

    fn validate_paths(&self, cas_root: &Path) -> Result<(), String> {
        validate_adapter_file_path(&self.journal_path, "rabbitmq journal", cas_root)?;
        if let Some(ref order_log) = self.shared_order_log {
            validate_adapter_file_path(order_log, "shared adapter order log", cas_root)?;
        }
        Ok(())
    }

    fn validate_manifest(&self, manifest: &CapabilityManifest) -> Result<(), String> {
        if let Some(addr) = self.loopback_endpoint {
            if !manifest.allow_tcp_send {
                return Err(format!(
                    "rabbitmq adapter TCP endpoint '{addr}' requires allow_tcp_send=true"
                ));
            }
            if !addr.ip().is_loopback() {
                return Err(format!(
                    "rabbitmq adapter refuses non-loopback endpoint '{addr}'"
                ));
            }
        }
        Ok(())
    }

    fn preflight(
        &self,
        effect: &DispatchedEffect,
        manifest: &CapabilityManifest,
    ) -> Result<(), String> {
        if !manifest.allowed_effects.iter().any(|p| p == &effect.port) {
            return Err(format!(
                "rabbitmq effect port '{}' is not in allowed_effects",
                effect.port
            ));
        }
        self.validate_manifest(manifest)
    }

    fn set_scrubber(&mut self, scrubber: SecretScrubber) {
        self.scrubber = scrubber;
    }

    fn dispatch(
        &mut self,
        effect: &DispatchedEffect,
        dispatch_order: u64,
    ) -> Result<AdapterReceipt, String> {
        let delivery_tag = effect.args.first().copied().unwrap_or(effect.seq);
        if effect.port == "rmq_ack" {
            self.total_acked_count = self.total_acked_count.saturating_add(1);
            if self.acked_deliveries.len() >= self.max_acked_ring {
                let excess = self.acked_deliveries.len() + 1 - self.max_acked_ring;
                self.acked_deliveries.drain(0..excess);
            }
            self.acked_deliveries.push(delivery_tag);
        }

        let delivery_tag_val = if (effect.secret_arg_mask & 1) != 0
            || self.scrubber.is_secret_effect_arg(&effect.port, 0)
        {
            JsonValue::from(REDACTED_SECRET_MARKER)
        } else {
            JsonValue::Uint(delivery_tag)
        };
        let rec = JsonValue::object(vec![
            ("adapter", JsonValue::from("rabbitmq")),
            ("dispatch_order", JsonValue::Uint(dispatch_order)),
            ("seq", JsonValue::Uint(effect.seq)),
            ("effect_index", JsonValue::from(effect.index)),
            ("port", JsonValue::from(effect.port.as_str())),
            ("delivery_tag", delivery_tag_val),
            (
                "args",
                effect
                    .to_json_with_mask(self.scrubber.as_mask())
                    .get("args")
                    .cloned()
                    .unwrap_or(JsonValue::Array(Vec::new())),
            ),
        ]);

        append_durable_ndjson_line(&self.journal_path, "rabbitmq journal", &rec)?;
        if let Some(ref order_log) = self.shared_order_log {
            append_durable_ndjson_line(order_log, "shared adapter order log", &rec)?;
        }
        if let Some(addr) = self.loopback_endpoint {
            let wire = self.build_amqp_wire_payload(effect, delivery_tag);
            send_loopback_bytes(addr, &wire)?;
        }

        Ok(AdapterReceipt {
            adapter: "rabbitmq".to_string(),
            port: effect.port.clone(),
            seq: effect.seq,
            effect_index: effect.index,
            dispatch_order,
            detail: format!("{} delivery_tag={delivery_tag}", effect.port),
        })
    }
}

/// Built-in loopback-only TCP / HTTP NDJSON adapter (`tcp_send`, `http_post`, `http_get`).
pub struct LoopbackTcpAdapter {
    endpoint: SocketAddr,
    journal_path: Option<PathBuf>,
    ports: Vec<String>,
    scrubber: SecretScrubber,
}

impl LoopbackTcpAdapter {
    pub fn new(raw_loopback_addr: &str) -> Result<Self, String> {
        let endpoint = parse_loopback_addr(raw_loopback_addr)?;
        Ok(Self {
            endpoint,
            journal_path: None,
            ports: vec![
                "tcp_send".to_string(),
                "http_post".to_string(),
                "http_get".to_string(),
            ],
            scrubber: SecretScrubber::new(),
        })
    }

    pub fn with_journal_path(mut self, path: impl Into<PathBuf>) -> Self {
        self.journal_path = Some(path.into());
        self
    }

    pub fn with_ports(mut self, ports: Vec<String>) -> Self {
        self.ports = ports;
        self
    }
}

impl ExternAdapter for LoopbackTcpAdapter {
    fn name(&self) -> &str {
        "loopback_tcp"
    }

    fn handled_ports(&self) -> &[String] {
        &self.ports
    }

    fn validate_paths(&self, cas_root: &Path) -> Result<(), String> {
        if let Some(ref jp) = self.journal_path {
            validate_adapter_file_path(jp, "loopback_tcp journal", cas_root)?;
        }
        Ok(())
    }

    fn validate_manifest(&self, manifest: &CapabilityManifest) -> Result<(), String> {
        if !manifest.allow_tcp_send {
            return Err(format!(
                "loopback_tcp adapter '{}' requires allow_tcp_send=true",
                self.endpoint
            ));
        }
        if !self.endpoint.ip().is_loopback() {
            return Err(format!(
                "loopback_tcp adapter refuses non-loopback endpoint '{}'",
                self.endpoint
            ));
        }
        Ok(())
    }

    fn preflight(
        &self,
        effect: &DispatchedEffect,
        manifest: &CapabilityManifest,
    ) -> Result<(), String> {
        if !manifest.allowed_effects.iter().any(|p| p == &effect.port) {
            return Err(format!(
                "loopback_tcp effect port '{}' is not in allowed_effects",
                effect.port
            ));
        }
        if !manifest.allow_tcp_send {
            return Err(format!(
                "effect port '{}' requires allow_tcp_send=true",
                effect.port
            ));
        }
        Ok(())
    }

    fn set_scrubber(&mut self, scrubber: SecretScrubber) {
        self.scrubber = scrubber;
    }

    fn dispatch(
        &mut self,
        effect: &DispatchedEffect,
        dispatch_order: u64,
    ) -> Result<AdapterReceipt, String> {
        let rec = JsonValue::object(vec![
            ("adapter", JsonValue::from("loopback_tcp")),
            ("dispatch_order", JsonValue::Uint(dispatch_order)),
            ("seq", JsonValue::Uint(effect.seq)),
            ("effect_index", JsonValue::from(effect.index)),
            ("port", JsonValue::from(effect.port.as_str())),
            (
                "args",
                effect
                    .to_json_with_mask(self.scrubber.as_mask())
                    .get("args")
                    .cloned()
                    .unwrap_or(JsonValue::Array(Vec::new())),
            ),
        ]);
        if let Some(ref jp) = self.journal_path {
            append_durable_ndjson_line(jp, "loopback_tcp journal", &rec)?;
        }
        send_loopback_ndjson(self.endpoint, &rec)?;
        Ok(AdapterReceipt {
            adapter: "loopback_tcp".to_string(),
            port: effect.port.clone(),
            seq: effect.seq,
            effect_index: effect.index,
            dispatch_order,
            detail: format!("sent to {}", self.endpoint),
        })
    }
}
