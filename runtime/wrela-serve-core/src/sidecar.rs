//! Versioned `SidecarFrame` wire format and non-blocking `SidecarSink::try_emit` publishers.
//! Strictly carries ONLY public `PUBLIC_OUT_BASE` / redacted frames — NEVER `OpaqueSecretBlob` or secrets.
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::net::{SocketAddr, TcpStream};
#[cfg(unix)]
use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
#[cfg(unix)]
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::sync::mpsc::{SyncSender, TrySendError};
use std::time::Duration;

use crate::outbox::DispatchedEffect;
use crate::parse_loopback_addr;
use wrela_admit::cas::{CostBound, CostVec};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{BehaviorId, DeployId, Digest};

pub const SIDECAR_FRAME_SCHEMA_VERSION: u64 = 1;
pub const MAX_SIDECAR_FRAME_BYTES: usize = 256 * 1024;
const SIDECAR_CONNECT_TIMEOUT: Duration = Duration::from_secs(2);
#[cfg(unix)]
const O_NONBLOCK: i32 = if cfg!(not(target_os = "linux")) {
    0x0004
} else if cfg!(any(target_arch = "mips", target_arch = "mips64")) {
    0x0080
} else {
    0x0800
};
#[cfg(unix)]
const O_NOFOLLOW_PIPE: i32 = if cfg!(not(target_os = "linux")) {
    0x0100
} else if cfg!(any(
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "powerpc",
    target_arch = "powerpc64"
)) {
    0x10000
} else {
    0x20000
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SidecarRunMeta {
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub receipt_id: Digest,
    pub bin_digest: Digest,
    pub kernel_id: CoreKernelId,
    pub state_word_count: usize,
    pub representative_cost: CostVec,
    pub cost_bound: CostBound,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SidecarEventFrame {
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub receipt_id: Digest,
    pub kernel_id: CoreKernelId,
    pub event_seq: u64,
    pub cmd: u64,
    pub handler_name: String,
    pub handler_by_name: Option<String>,
    pub handler_arity: usize,
    pub public_args: [u64; 3],
    pub redacted_arg_indices: Vec<usize>,
    pub explicit_entropy_seed: Option<u64>,
    pub decision: String,
    pub status: u64,
    pub reply: u64,
    pub reply_redacted: bool,
    pub durable_seq: u64,
    pub public_pre_state: Vec<u64>,
    pub public_post_state: Vec<u64>,
    pub redacted_word_indices: Vec<usize>,
    pub effects: Vec<DispatchedEffect>,
    pub primary_exec_us: u64,
    pub total_latency_us: u64,
    pub fsync_us: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SidecarFrame {
    RunStart(Box<SidecarRunMeta>),
    Event(Box<SidecarEventFrame>),
    RunEnd {
        spec_name: String,
        total_events: u64,
        accepted_events: u64,
        rejected_events: u64,
        capability_denials: u64,
        effects_dispatched: u64,
        durable_seq: u64,
    },
}

fn u64_arr(vals: &[u64]) -> JsonValue {
    JsonValue::Array(vals.iter().copied().map(JsonValue::Uint).collect())
}
fn usize_arr(vals: &[usize]) -> JsonValue {
    JsonValue::Array(vals.iter().copied().map(JsonValue::from).collect())
}

impl SidecarFrame {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::RunStart(m) => JsonValue::object(vec![
                (
                    "schema_version",
                    JsonValue::Uint(SIDECAR_FRAME_SCHEMA_VERSION),
                ),
                ("kind", JsonValue::from("run_start")),
                ("spec_name", JsonValue::from(m.spec_name.as_str())),
                ("behavior_id", JsonValue::Str(m.behavior_id.to_hex())),
                ("deploy_id", JsonValue::Str(m.deploy_id.to_hex())),
                ("receipt_id", JsonValue::Str(m.receipt_id.to_hex())),
                ("bin_digest", JsonValue::Str(m.bin_digest.to_hex())),
                ("kernel_id", JsonValue::Str(m.kernel_id.to_hex())),
                ("state_word_count", JsonValue::from(m.state_word_count)),
                (
                    "representative_cost",
                    u64_arr(&[
                        m.representative_cost.alu,
                        m.representative_cost.mem,
                        m.representative_cost.branch,
                        m.representative_cost.mul_div,
                    ]),
                ),
                ("cost_bound_csv", JsonValue::Str(m.cost_bound.to_csv())),
            ]),
            Self::Event(e) => JsonValue::object(vec![
                (
                    "schema_version",
                    JsonValue::Uint(SIDECAR_FRAME_SCHEMA_VERSION),
                ),
                ("kind", JsonValue::from("event")),
                ("spec_name", JsonValue::from(e.spec_name.as_str())),
                ("behavior_id", JsonValue::Str(e.behavior_id.to_hex())),
                ("deploy_id", JsonValue::Str(e.deploy_id.to_hex())),
                ("receipt_id", JsonValue::Str(e.receipt_id.to_hex())),
                ("kernel_id", JsonValue::Str(e.kernel_id.to_hex())),
                ("event_seq", JsonValue::Uint(e.event_seq)),
                ("cmd", JsonValue::Uint(e.cmd)),
                ("handler_name", JsonValue::from(e.handler_name.as_str())),
                (
                    "handler_by_name",
                    e.handler_by_name
                        .as_deref()
                        .map_or(JsonValue::Null, JsonValue::from),
                ),
                ("handler_arity", JsonValue::from(e.handler_arity)),
                ("public_args", u64_arr(&e.public_args)),
                ("redacted_arg_indices", usize_arr(&e.redacted_arg_indices)),
                (
                    "explicit_entropy_seed",
                    e.explicit_entropy_seed
                        .map_or(JsonValue::Null, JsonValue::Uint),
                ),
                ("decision", JsonValue::from(e.decision.as_str())),
                ("status", JsonValue::Uint(e.status)),
                (
                    "reply",
                    JsonValue::Uint(if e.reply_redacted { 0 } else { e.reply }),
                ),
                ("reply_redacted", JsonValue::Bool(e.reply_redacted)),
                ("durable_seq", JsonValue::Uint(e.durable_seq)),
                ("public_pre_state", u64_arr(&e.public_pre_state)),
                ("public_post_state", u64_arr(&e.public_post_state)),
                ("redacted_word_indices", usize_arr(&e.redacted_word_indices)),
                (
                    "effects",
                    JsonValue::Array(e.effects.iter().map(DispatchedEffect::to_json).collect()),
                ),
                ("primary_exec_us", JsonValue::Uint(e.primary_exec_us)),
                ("total_latency_us", JsonValue::Uint(e.total_latency_us)),
                ("fsync_us", JsonValue::Uint(e.fsync_us)),
            ]),
            Self::RunEnd {
                spec_name,
                total_events,
                accepted_events,
                rejected_events,
                capability_denials,
                effects_dispatched,
                durable_seq,
            } => JsonValue::object(vec![
                (
                    "schema_version",
                    JsonValue::Uint(SIDECAR_FRAME_SCHEMA_VERSION),
                ),
                ("kind", JsonValue::from("run_end")),
                ("spec_name", JsonValue::from(spec_name.as_str())),
                ("total_events", JsonValue::Uint(*total_events)),
                ("accepted_events", JsonValue::Uint(*accepted_events)),
                ("rejected_events", JsonValue::Uint(*rejected_events)),
                ("capability_denials", JsonValue::Uint(*capability_denials)),
                ("effects_dispatched", JsonValue::Uint(*effects_dispatched)),
                ("durable_seq", JsonValue::Uint(*durable_seq)),
            ]),
        }
    }
    pub fn to_wire_line(&self) -> String {
        format!("{}\n", self.to_json().to_canonical_string())
    }
}

pub trait SidecarSink: Send {
    fn try_emit(&mut self, frame: &SidecarFrame) -> bool;
    fn emitted_count(&self) -> u64;
    fn dropped_count(&self) -> u64;
    fn error_count(&self) -> u64 {
        0
    }
}

pub struct NonBlockingStreamSink<W: Write + Send> {
    writer: W,
    pending: Vec<u8>,
    pending_offset: usize,
    disconnected: bool,
    emitted: u64,
    dropped: u64,
    errors: u64,
}
impl<W: Write + Send> NonBlockingStreamSink<W> {
    pub fn new(writer: W) -> Self {
        Self {
            writer,
            pending: Vec::new(),
            pending_offset: 0,
            disconnected: false,
            emitted: 0,
            dropped: 0,
            errors: 0,
        }
    }
    pub fn is_disconnected(&self) -> bool {
        self.disconnected
    }
    fn mark_disconnected(&mut self) {
        self.disconnected = true;
        self.pending.clear();
        self.pending_offset = 0;
        self.errors += 1;
    }
    fn flush_pending(&mut self) -> bool {
        if self.pending_offset >= self.pending.len() {
            self.pending.clear();
            self.pending_offset = 0;
            return true;
        }
        match self.writer.write(&self.pending[self.pending_offset..]) {
            Ok(0) => {
                self.mark_disconnected();
                false
            }
            Ok(n) => {
                self.pending_offset += n;
                if self.pending_offset >= self.pending.len() {
                    self.pending.clear();
                    self.pending_offset = 0;
                    true
                } else {
                    false
                }
            }
            Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => false,
            Err(_) => {
                self.mark_disconnected();
                false
            }
        }
    }
}
impl<W: Write + Send> SidecarSink for NonBlockingStreamSink<W> {
    fn try_emit(&mut self, frame: &SidecarFrame) -> bool {
        if self.disconnected || !self.flush_pending() {
            self.dropped += 1;
            return false;
        }
        let line = frame.to_wire_line();
        let bytes = line.as_bytes();
        if bytes.len() > MAX_SIDECAR_FRAME_BYTES {
            self.dropped += 1;
            return false;
        }
        match self.writer.write(bytes) {
            Ok(n) if n == bytes.len() => {
                self.emitted += 1;
                true
            }
            Ok(n) if n > 0 => {
                self.pending.clear();
                self.pending.extend_from_slice(&bytes[n..]);
                self.pending_offset = 0;
                self.emitted += 1;
                true
            }
            Ok(_) => {
                self.mark_disconnected();
                self.dropped += 1;
                false
            }
            Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {
                self.dropped += 1;
                false
            }
            Err(_) => {
                self.mark_disconnected();
                self.dropped += 1;
                false
            }
        }
    }
    fn emitted_count(&self) -> u64 {
        self.emitted
    }
    fn dropped_count(&self) -> u64 {
        self.dropped
    }
    fn error_count(&self) -> u64 {
        self.errors
    }
}

pub type NonBlockingTcpSink = NonBlockingStreamSink<TcpStream>;
impl NonBlockingStreamSink<TcpStream> {
    pub fn connect_loopback(raw_addr: &str) -> Result<Self, String> {
        Self::connect_addr(parse_loopback_addr(raw_addr)?)
    }
    pub fn connect_addr(addr: SocketAddr) -> Result<Self, String> {
        if !addr.ip().is_loopback() {
            return Err(format!(
                "refusing non-loopback sidecar TCP address '{addr}'"
            ));
        }
        let s = TcpStream::connect_timeout(&addr, SIDECAR_CONNECT_TIMEOUT)
            .map_err(|e| format!("failed to connect to sidecar TCP {addr}: {e}"))?;
        let _ = s.set_nodelay(true);
        s.set_nonblocking(true)
            .map_err(|e| format!("failed to set sidecar TCP nonblocking: {e}"))?;
        Ok(Self::new(s))
    }
}
#[cfg(unix)]
pub type NonBlockingUnixSink = NonBlockingStreamSink<UnixStream>;
#[cfg(unix)]
impl NonBlockingStreamSink<UnixStream> {
    pub fn connect_unix(path: &Path) -> Result<Self, String> {
        let s = UnixStream::connect(path).map_err(|e| {
            format!(
                "failed to connect to sidecar unix socket {}: {e}",
                path.display()
            )
        })?;
        s.set_nonblocking(true)
            .map_err(|e| format!("failed to set sidecar unix nonblocking: {e}"))?;
        Ok(Self::new(s))
    }
}
#[cfg(unix)]
pub type NonBlockingPipeSink = NonBlockingStreamSink<File>;
#[cfg(unix)]
impl NonBlockingStreamSink<File> {
    pub fn open_fifo(path: &Path) -> Result<Self, String> {
        let pre_meta = std::fs::symlink_metadata(path)
            .map_err(|e| format!("failed to inspect sidecar pipe {}: {e}", path.display()))?;
        if pre_meta.file_type().is_symlink() {
            return Err(format!(
                "refusing symlink for sidecar pipe {}",
                path.display()
            ));
        }
        if !pre_meta.file_type().is_fifo() {
            return Err(format!(
                "refusing non-FIFO sidecar pipe {} (expected named FIFO)",
                path.display()
            ));
        }
        let mut opts = OpenOptions::new();
        opts.write(true).custom_flags(O_NONBLOCK | O_NOFOLLOW_PIPE);
        let file = opts.open(path).map_err(|e| {
            format!(
                "failed to open non-blocking sidecar pipe {}: {e}",
                path.display()
            )
        })?;
        let post_meta = file
            .metadata()
            .map_err(|e| format!("failed to stat opened sidecar pipe {}: {e}", path.display()))?;
        if !post_meta.file_type().is_fifo() {
            return Err(format!(
                "refusing non-FIFO sidecar pipe {} after open (expected named FIFO)",
                path.display()
            ));
        }
        Ok(Self::new(file))
    }
}

pub struct ChannelSidecarSink {
    tx: SyncSender<SidecarFrame>,
    emitted: u64,
    dropped: u64,
    errors: u64,
}
impl ChannelSidecarSink {
    pub fn new(tx: SyncSender<SidecarFrame>) -> Self {
        Self {
            tx,
            emitted: 0,
            dropped: 0,
            errors: 0,
        }
    }
}
impl SidecarSink for ChannelSidecarSink {
    fn try_emit(&mut self, frame: &SidecarFrame) -> bool {
        match self.tx.try_send(frame.clone()) {
            Ok(()) => {
                self.emitted += 1;
                true
            }
            Err(TrySendError::Full(_)) => {
                self.dropped += 1;
                false
            }
            Err(TrySendError::Disconnected(_)) => {
                self.dropped += 1;
                self.errors += 1;
                false
            }
        }
    }
    fn emitted_count(&self) -> u64 {
        self.emitted
    }
    fn dropped_count(&self) -> u64 {
        self.dropped
    }
    fn error_count(&self) -> u64 {
        self.errors
    }
}

#[derive(Default)]
pub struct SidecarSinkHub {
    sinks: Vec<Box<dyn SidecarSink>>,
}
impl SidecarSinkHub {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn add(&mut self, sink: Box<dyn SidecarSink>) {
        self.sinks.push(sink);
    }
    pub fn is_empty(&self) -> bool {
        self.sinks.is_empty()
    }
    pub fn len(&self) -> usize {
        self.sinks.len()
    }
    pub fn try_emit_all(&mut self, frame: &SidecarFrame) {
        for s in &mut self.sinks {
            let _ = s.try_emit(frame);
        }
    }
    pub fn emitted_total(&self) -> u64 {
        self.sinks.iter().map(|s| s.emitted_count()).sum()
    }
    pub fn dropped_total(&self) -> u64 {
        self.sinks.iter().map(|s| s.dropped_count()).sum()
    }
    pub fn error_total(&self) -> u64 {
        self.sinks.iter().map(|s| s.error_count()).sum()
    }
}
