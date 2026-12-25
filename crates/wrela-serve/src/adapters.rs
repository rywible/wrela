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

use wrela_gate::cas::atomic_write;
use wrela_gate::json::JsonValue;
use wrela_gate::scratch::reject_path_overlapping_cas;

use crate::{CapabilityManifest, DispatchedEffect, parse_loopback_addr};

const ADAPTER_TCP_TIMEOUT: Duration = Duration::from_secs(3);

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

    /// Dry-run capability and parameter check executed strictly BEFORE durable commit and
    /// BEFORE any effect in the batch is dispatched.
    fn preflight(
        &self,
        effect: &DispatchedEffect,
        manifest: &CapabilityManifest,
    ) -> Result<(), String>;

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
}

impl AdapterRegistry {
    pub fn new() -> Self {
        Self {
            adapters: Vec::new(),
            port_to_adapter: BTreeMap::new(),
            next_dispatch_order: 1,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.adapters.is_empty()
    }

    /// Validates adapter backing paths against `cas_root` and registers its effect ports.
    pub fn register(
        &mut self,
        adapter: Box<dyn ExternAdapter>,
        cas_root: &Path,
    ) -> Result<(), String> {
        adapter.validate_paths(cas_root)?;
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

    /// Dispatches `effects` in exact emitted index order, assigning globally monotonic
    /// `dispatch_order` numbers across all adapters.
    pub fn dispatch_ordered(
        &mut self,
        effects: &[DispatchedEffect],
    ) -> Result<Vec<AdapterReceipt>, String> {
        let mut receipts = Vec::new();
        for eff in effects {
            if let Some(&idx) = self.port_to_adapter.get(&eff.port) {
                let order = self.next_dispatch_order;
                self.next_dispatch_order = self
                    .next_dispatch_order
                    .checked_add(1)
                    .ok_or_else(|| "adapter dispatch_order overflow".to_string())?;
                let receipt = self.adapters[idx].dispatch(eff, order)?;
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
    let mut file: File = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("failed to open {label} {}: {e}", path.display()))?;
    let line = format!("{}\n", val.to_canonical_string());
    file.write_all(line.as_bytes())
        .map_err(|e| format!("failed to write {label} {}: {e}", path.display()))?;
    file.sync_all()
        .map_err(|e| format!("failed to fsync {label} {}: {e}", path.display()))?;
    Ok(())
}

fn send_loopback_ndjson(addr: SocketAddr, val: &JsonValue) -> Result<(), String> {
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
    let line = format!("{}\n", val.to_canonical_string());
    stream
        .write_all(line.as_bytes())
        .map_err(|e| format!("adapter loopback TCP write to {addr} failed: {e}"))?;
    stream
        .flush()
        .map_err(|e| format!("adapter loopback TCP flush to {addr} failed: {e}"))?;
    Ok(())
}

/// Built-in file-transactional / NDJSON / loopback Postgres adapter (`pg_*` ports).
///
/// Buffers staged writes (`pg_write`), atomically persists committed table snapshots via
/// `atomic_write` (`write + fsync + rename + dir_fsync`) on `pg_commit`, appends every
/// committed operation to a durable NDJSON journal (and optional shared ordering ledger),
/// and optionally forwards frames to a loopback TCP endpoint.
pub struct PostgresAdapter {
    journal_path: PathBuf,
    snapshot_path: Option<PathBuf>,
    shared_order_log: Option<PathBuf>,
    loopback_endpoint: Option<SocketAddr>,
    ports: Vec<String>,
    staged_rows: BTreeMap<u64, u64>,
    committed_rows: BTreeMap<u64, u64>,
}

impl PostgresAdapter {
    pub fn new(journal_path: impl Into<PathBuf>) -> Self {
        Self {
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
        }
    }

    pub fn with_snapshot_path(mut self, path: impl Into<PathBuf>) -> Self {
        self.snapshot_path = Some(path.into());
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
        atomic_write(snap_path, doc.to_pretty_string().as_bytes())
            .map_err(|e| format!("postgres snapshot atomic_write failed: {e}"))?;
        Ok(())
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
        if let Some(addr) = self.loopback_endpoint
            && !addr.ip().is_loopback()
        {
            return Err(format!(
                "postgres adapter refuses non-loopback endpoint '{addr}'"
            ));
        }
        Ok(())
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
            ("effect_index", JsonValue::from(effect.effect_index_compat())),
            ("port", JsonValue::from(effect.port.as_str())),
            (
                "args",
                JsonValue::Array(effect.args.iter().copied().map(JsonValue::Uint).collect()),
            ),
            ("committed", JsonValue::Bool(committed)),
        ]);

        append_durable_ndjson_line(&self.journal_path, "postgres journal", &rec)?;
        if let Some(ref order_log) = self.shared_order_log {
            append_durable_ndjson_line(order_log, "shared adapter order log", &rec)?;
        }
        if let Some(addr) = self.loopback_endpoint {
            send_loopback_ndjson(addr, &rec)?;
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

/// Built-in durable NDJSON / loopback RabbitMQ adapter (`rmq_ack`, `rmq_nack`, `rmq_publish`).
pub struct RabbitMqAdapter {
    journal_path: PathBuf,
    shared_order_log: Option<PathBuf>,
    loopback_endpoint: Option<SocketAddr>,
    ports: Vec<String>,
    acked_deliveries: Vec<u64>,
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

    pub fn acked_deliveries(&self) -> &[u64] {
        &self.acked_deliveries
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
        if let Some(addr) = self.loopback_endpoint
            && !addr.ip().is_loopback()
        {
            return Err(format!(
                "rabbitmq adapter refuses non-loopback endpoint '{addr}'"
            ));
        }
        Ok(())
    }

    fn dispatch(
        &mut self,
        effect: &DispatchedEffect,
        dispatch_order: u64,
    ) -> Result<AdapterReceipt, String> {
        let delivery_tag = effect.args.first().copied().unwrap_or(effect.seq);
        if effect.port == "rmq_ack" {
            self.acked_deliveries.push(delivery_tag);
        }

        let rec = JsonValue::object(vec![
            ("adapter", JsonValue::from("rabbitmq")),
            ("dispatch_order", JsonValue::Uint(dispatch_order)),
            ("seq", JsonValue::Uint(effect.seq)),
            ("effect_index", JsonValue::from(effect.effect_index_compat())),
            ("port", JsonValue::from(effect.port.as_str())),
            ("delivery_tag", JsonValue::Uint(delivery_tag)),
            (
                "args",
                JsonValue::Array(effect.args.iter().copied().map(JsonValue::Uint).collect()),
            ),
        ]);

        append_durable_ndjson_line(&self.journal_path, "rabbitmq journal", &rec)?;
        if let Some(ref order_log) = self.shared_order_log {
            append_durable_ndjson_line(order_log, "shared adapter order log", &rec)?;
        }
        if let Some(addr) = self.loopback_endpoint {
            send_loopback_ndjson(addr, &rec)?;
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
        if effect.port == "tcp_send" && !manifest.allow_tcp_send {
            return Err("effect port 'tcp_send' requires allow_tcp_send=true".to_string());
        }
        Ok(())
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
            ("effect_index", JsonValue::from(effect.effect_index_compat())),
            ("port", JsonValue::from(effect.port.as_str())),
            (
                "args",
                JsonValue::Array(effect.args.iter().copied().map(JsonValue::Uint).collect()),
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

impl DispatchedEffect {
    pub(crate) const fn effect_index_compat(&self) -> usize {
        self.index
    }
}
