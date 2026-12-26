#![forbid(unsafe_code)]

//! Audited host runtime (`wrela serve`) enforcing:
//! - verified-only binary loading from `.cas/heads/app/<behavior_id>`,
//! - strict JSON capability allowlists (`CapabilityManifest`),
//! - atomic `durable_on_ack` persistence (`write + fsync + rename + dir_fsync` strictly BEFORE
//!   outbound effect dispatch),
//! - durable vs ephemeral state field separation across restarts,
//! - fail-closed atomic rollback on rejected transitions and capability denials,
//! - zero-side-effect `CAPTURE_ONLY` production shadow specs (`--shadow`, `ShadowRuntime`),
//! - automatic Core #3 `secret` scrubbing (`SecretScrubber`) BEFORE any telemetry byte hits disk,
//! - built-in bounded content-addressed zstd telemetry (`--telemetry-dir`, `TelemetryPolicy`),
//! - audited `extern` Postgres / RabbitMQ / HTTP / TCP adapters (`ExternAdapter`),
//! - `deploy topology` placement & transport binding (`TopologyBinding`),
//! - strict `.cas/` path-overlap rejection for `--state-file`, `--out-log`, and `--telemetry-dir`
//!   (default `.wrela-runtime/telemetry/`), and
//! - NDJSON batch streams (`--events`) and loopback-only TCP serving (`--tcp 127.0.0.1:0`).
//!
//! Audited Tier 1 production host runner (`wrela serve`), hashed separately into `RuntimeId`
//! (`wrela.runtime_id.v1`, distinct from Tier 0A `CoreKernelId`) so runtime hardening never
//! invalidates `.cas/` admission proofs:
//! `durable_on_ack` and capability TCB.

pub mod adapters;
pub mod outbox;
pub mod scrub;
pub mod shadow;
pub mod telemetry;
pub mod topology;

pub use adapters::{
    AdapterReceipt, AdapterRegistry, ExternAdapter, LoopbackTcpAdapter, MAX_ACKED_DELIVERIES_RING,
    PostgresAdapter, RabbitMqAdapter, encode_amqp_basic_ack_frame, encode_amqp_basic_nack_frame,
    encode_amqp_basic_publish_frame, encode_amqp_protocol_header, encode_pg_v3_simple_query,
    encode_pg_v3_startup_message, encode_pg_v3_terminate,
};
pub use outbox::{
    ExclusiveFileLock, OutboxEntry, OutboxWal, PersistedShadowState, ShadowStateFile,
    advisory_lock_path, atomic_write_private, atomic_write_private_pair,
    atomic_write_private_unsynced, outbox_wal_path, shadow_state_path,
};
pub use scrub::{
    OpaqueSecretBlob, PUBLIC_OUT_BASE, PublicOutSlice, REDACTED_SECRET_MARKER, SECRET_STATE_BASE,
    SecretScrubber, ServeRunRegions, parse_secret_fields_csv, secret_state_path,
};
pub use shadow::{
    CapturedEffect, CriticComparison, CriticContext, EffectSequenceDiff, FnCritic,
    PrimaryExecutionSnapshot, SHADOW_CAPTURE_ONLY_MODE, SHADOW_QUEUE_CAPACITY, ShadowArg,
    ShadowCritic, ShadowDiffRecord, ShadowInstance, ShadowInstanceSummary, ShadowRuntime,
    ShadowStepOutput, ShadowTarget, StateWordDiff,
};
pub use telemetry::{
    CostHeadroom, DEFAULT_TELEMETRY_FLUSH_BATCH_SIZE, DEFAULT_TELEMETRY_MAX_SIZE_BYTES,
    DEFAULT_TELEMETRY_RETENTION_SECS, HandlerMetrics, HandlerOutcomeKind, LatencyHistogram,
    MAX_IN_MEMORY_TELEMETRY_RECORDS, MAX_TELEMETRY_HANDLERS, PrimaryTelemetryMeta,
    ReplayCapturePolicy, TelemetryInitConfig, TelemetryPolicy, TelemetryPruneReport,
    TelemetrySink, TelemetryWriter, UNKNOWN_HANDLER_BUCKET, UNKNOWN_HANDLER_CMD_ID,
    enforce_telemetry_bounds, enforce_telemetry_bounds_at, enforce_telemetry_bounds_at_with_cas,
    nearest_rank_percentile, prom_escape, read_replay_slice, read_zst_ndjson,
    telemetry_dir_size_bytes, validate_telemetry_tree,
};
pub use topology::{
    FailureDomainPolicy, PlacementRule, TopologyBinding, TransportBinding, TransportKind,
};

use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};

use wrela_admit::cas::{CasStore, reject_path_overlapping_cas};
use wrela_admit::elf::{
    EffectRecord, ElfMode, VerifiedRunOutput, run_ext_machine_qemu, run_verified_binary,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::CoreKernelId;

pub(crate) const fn admit_to_spec_digest(d: wrela_admit::sha256::Digest) -> Digest {
    Digest::from_bytes(*d.as_bytes())
}

pub(crate) const fn admit_to_spec_cost_vec(c: wrela_admit::cas::CostVec) -> wrela_spec::CostVec {
    wrela_spec::CostVec {
        alu: c.alu,
        mem: c.mem,
        branch: c.branch,
        mul_div: c.mul_div,
    }
}

pub(crate) const fn admit_to_spec_cost_bound(c: wrela_admit::cas::CostBound) -> wrela_spec::CostBound {
    const fn ax(a: wrela_admit::cas::AxisBound) -> wrela_spec::AxisBound {
        wrela_spec::AxisBound {
            lin_num: a.lin_num,
            lin_den: a.lin_den,
            log_mul: a.log_mul,
            quad_mul: a.quad_mul,
            const_val: a.const_val,
        }
    }
    wrela_spec::CostBound {
        alu: ax(c.alu),
        mem: ax(c.mem),
        branch: ax(c.branch),
        mul_div: ax(c.mul_div),
    }
}
use wrela_spec::{
    ArithOp, BehaviorId, CheckedSpec, CmpOp, Digest, Durability, EffectMeta, Hasher,
    LoweredMachineSpec, LoweredSpec, MAX_ARRAY_LEN, MAX_EFFECTS, MAX_HOPS_LIMIT, StateFieldMeta,
    Type, WExpr, WPred,
};

use crate::shadow::{AsyncShadowWorker, CompletedShadowJob, OwnedShadowStepJob};

/// Default runtime telemetry directory relative to repository root (strictly outside `.cas/`).
pub const DEFAULT_TELEMETRY_DIR: &str = ".wrela-runtime/telemetry";

/// Maximum permitted byte length for a single newline-delimited TCP JSON event line.
pub const MAX_TCP_LINE_BYTES: usize = 64 * 1024;

/// Maximum permitted byte length for a single newline-delimited `--events` NDJSON file line.
pub const MAX_EVENTS_LINE_BYTES: usize = 1024 * 1024;

/// Maximum concurrent active TCP client connections accepted by `run_tcp_server`.
pub const MAX_CONCURRENT_TCP_CONNECTIONS: usize = 16;

/// Strict per-line read timeout enforced on TCP client streams (mitigates Slowloris DoS).
pub const TCP_LINE_READ_TIMEOUT: Duration = Duration::from_millis(500);

/// Maximum consecutive blank/whitespace-only lines permitted on a TCP client stream before
/// disconnecting (mitigates blank-line Slowloris slot pinning).
pub const MAX_CONSECUTIVE_BLANK_LINES: usize = 4;

/// Maximum elapsed time a TCP client may hold a connection slot without completing a valid
/// JSON event (mitigates slow blank-line / malformed-line trickling DoS).
pub const TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT: Duration = Duration::from_secs(2);

/// Socket poll slice used inside TCP connection readers so shutdown completes rapidly while
/// still enforcing `TCP_LINE_READ_TIMEOUT` per line.
const TCP_POLL_SLICE: Duration = Duration::from_millis(100);

/// Maximum expression/predicate recursion depth for `validate_state_domain`.
const MAX_DOMAIN_EVAL_DEPTH: usize = 128;

/// Maximum evaluation steps / loop iterations for `validate_state_domain`.
const MAX_DOMAIN_EVAL_STEPS: usize = 1_000_000;

static SERVE_RUN_SEQ: AtomicU64 = AtomicU64::new(0);

/// Resolves the default telemetry directory under `repo_root` (`<repo_root>/.wrela-runtime/telemetry`).
pub fn default_telemetry_dir(repo_root: &Path) -> PathBuf {
    repo_root.join(DEFAULT_TELEMETRY_DIR)
}

/// Strict capability allowlist governing outbound effects and TCP binding for `wrela serve`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityManifest {
    pub allowed_effects: Vec<String>,
    pub allow_tcp_send: bool,
    pub max_timer_delay_ms: Option<u64>,
    pub tcp_bind: Option<String>,
}

impl CapabilityManifest {
    /// Parses a `CapabilityManifest` from JSON, strictly rejecting unknown keys and malformed fields.
    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let entries = val
            .as_object()
            .ok_or_else(|| "capability manifest must be a JSON object".to_string())?;

        const ALLOWED_KEYS: &[&str] = &[
            "allowed_effects",
            "allow_tcp_send",
            "max_timer_delay_ms",
            "tcp_bind",
        ];
        for (k, _) in entries {
            if !ALLOWED_KEYS.contains(&k.as_str()) {
                return Err(format!(
                    "unknown key '{k}' in capability manifest (permitted keys: {ALLOWED_KEYS:?})"
                ));
            }
        }

        let eff_arr = val.req_array("allowed_effects")?;
        let mut allowed_effects = Vec::with_capacity(eff_arr.len());
        let mut seen = BTreeSet::new();
        for item in eff_arr {
            let port = item
                .as_str()
                .ok_or_else(|| "allowed_effects entries must be strings".to_string())?;
            if port.is_empty() {
                return Err("allowed_effects entries must be non-empty".to_string());
            }
            if seen.insert(port.to_string()) {
                allowed_effects.push(port.to_string());
            }
        }

        let allow_tcp_send = match val.get("allow_tcp_send") {
            None => false,
            Some(v) => v
                .as_bool()
                .ok_or_else(|| "field 'allow_tcp_send' must be a boolean".to_string())?,
        };

        let max_timer_delay_ms = match val.get("max_timer_delay_ms") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                v.as_u64()
                    .ok_or_else(|| "field 'max_timer_delay_ms' must be a u64 or null".to_string())?,
            ),
        };

        let tcp_bind = match val.get("tcp_bind") {
            None | Some(JsonValue::Null) => None,
            Some(v) => {
                let s = v
                    .as_str()
                    .ok_or_else(|| "field 'tcp_bind' must be a string or null".to_string())?;
                let parsed = parse_loopback_addr(s)?;
                Some(parsed.to_string())
            }
        };

        Ok(Self {
            allowed_effects,
            allow_tcp_send,
            max_timer_delay_ms,
            tcp_bind,
        })
    }

    pub fn from_file(path: &Path) -> Result<Self, String> {
        let text = fs::read_to_string(path)
            .map_err(|e| format!("failed to read capability manifest {}: {e}", path.display()))?;
        let val = parse_json(&text)
            .map_err(|e| format!("malformed capability manifest {}: {e}", path.display()))?;
        Self::from_json(&val)
    }

    /// Validates one emitted effect record against the capability manifest.
    pub fn check_effect(&self, port: &EffectMeta, rec: &EffectRecord) -> Result<(), String> {
        if !self.allowed_effects.iter().any(|p| p == &port.name) {
            return Err(format!(
                "effect port '{}' is not in allowed_effects",
                port.name
            ));
        }
        if matches!(port.name.as_str(), "tcp_send" | "http_post" | "http_get")
            && !self.allow_tcp_send
        {
            return Err(format!(
                "effect port '{}' requires allow_tcp_send=true",
                port.name
            ));
        }
        if port.name == "set_timer"
            && let Some(max_ms) = self.max_timer_delay_ms
            && rec.arg0 > max_ms
        {
            return Err(format!(
                "set_timer delay {} ms exceeds max_timer_delay_ms ({max_ms} ms)",
                rec.arg0
            ));
        }
        Ok(())
    }

    /// Validates that a requested `--tcp` bind address is strictly loopback AND allowed by `tcp_bind`.
    pub fn validate_tcp_bind(&self, raw_addr: &str) -> Result<SocketAddr, String> {
        let requested = parse_loopback_addr(raw_addr)?;
        if let Some(ref allowed_str) = self.tcp_bind {
            let allowed = parse_loopback_addr(allowed_str)?;
            let ip_matches = requested.ip() == allowed.ip();
            let port_matches = allowed.port() == 0 || requested.port() == allowed.port();
            if !ip_matches || !port_matches {
                return Err(format!(
                    "requested --tcp address '{requested}' violates capability tcp_bind allowlist '{allowed}'"
                ));
            }
        }
        Ok(requested)
    }

    /// Validates that a remote `wrela_collector:<addr>` telemetry sink is authorized by
    /// `allow_tcp_send=true` and strictly targets a loopback address.
    pub fn validate_collector_addr(&self, addr: SocketAddr) -> Result<(), String> {
        if !self.allow_tcp_send {
            return Err(format!(
                "wrela_collector sink '{addr}' requires capability allow_tcp_send=true"
            ));
        }
        if !addr.ip().is_loopback() {
            return Err(format!(
                "refusing non-loopback wrela_collector address '{addr}'; only 127.0.0.1:* or [::1]:* is permitted"
            ));
        }
        Ok(())
    }
}

/// Parses an address string and enforces strictly loopback IP (`127.0.0.1` or `::1`).
pub fn parse_loopback_addr(raw: &str) -> Result<SocketAddr, String> {
    let addr: SocketAddr = raw.trim().parse().map_err(|e| {
        format!("invalid socket address '{raw}' (expected loopback IP:port such as 127.0.0.1:0): {e}")
    })?;
    if !addr.ip().is_loopback() {
        return Err(format!(
            "refusing non-loopback --tcp bind address '{addr}'; only 127.0.0.1:* or [::1]:* is permitted"
        ));
    }
    Ok(addr)
}

/// Computes the default initial flattened state vector from `StateFieldMeta` declarations.
pub fn default_init_state(fields: &[StateFieldMeta]) -> Vec<u64> {
    let total_words: usize = fields.iter().map(|f| f.word_count).sum();
    let mut state = vec![0u64; total_words];
    for f in fields {
        if f.init_words.len() == f.word_count {
            state[f.offset..f.offset + f.word_count].copy_from_slice(&f.init_words);
        }
    }
    state
}

/// Extracts only the `Durability::Durable` words in canonical field order (bounds-checked
/// so callers passing a short slice never panic).
pub fn extract_durable_words(state: &[u64], fields: &[StateFieldMeta]) -> Vec<u64> {
    let mut out = Vec::new();
    for f in fields {
        if f.durability == Durability::Durable {
            let Some(end) = f.offset.checked_add(f.word_count) else {
                continue;
            };
            if let Some(slice) = state.get(f.offset..end) {
                out.extend_from_slice(slice);
            } else if let Some(partial) = state.get(f.offset..) {
                out.extend_from_slice(partial);
            }
        }
    }
    out
}

/// Reconstructs the full flattened state vector from persisted `durable_words`,
/// ALWAYS re-initializing every `Durability::Ephemeral` field to its `init_words` (or `0`s).
pub fn reconstruct_state_from_durable(
    durable_words: &[u64],
    fields: &[StateFieldMeta],
) -> Result<Vec<u64>, String> {
    let expected_durable: usize = fields
        .iter()
        .filter(|f| f.durability == Durability::Durable)
        .map(|f| f.word_count)
        .sum();
    if durable_words.len() != expected_durable {
        return Err(format!(
            "state file durable_words length ({}) does not match spec durable word count ({expected_durable})",
            durable_words.len()
        ));
    }

    let mut state = default_init_state(fields);
    let mut cursor = 0usize;
    for f in fields {
        if f.durability == Durability::Durable {
            state[f.offset..f.offset + f.word_count]
                .copy_from_slice(&durable_words[cursor..cursor + f.word_count]);
            cursor += f.word_count;
        }
    }
    Ok(state)
}

fn eval_arith_u64(op: ArithOp, a: u64, b: u64) -> u64 {
    match op {
        ArithOp::Add => a.wrapping_add(b),
        ArithOp::Sub => a.wrapping_sub(b),
        ArithOp::Mul => a.wrapping_mul(b),
        ArithOp::Div => a.checked_div(b).unwrap_or(0),
        ArithOp::Mod => a.checked_rem(b).unwrap_or(a),
        ArithOp::BitAnd => a & b,
        ArithOp::BitOr => a | b,
        ArithOp::BitXor => a ^ b,
        ArithOp::Shl => a.wrapping_shl((b % 64) as u32),
        ArithOp::Shr => a.wrapping_shr((b % 64) as u32),
        ArithOp::Min => a.min(b),
        ArithOp::Max => a.max(b),
    }
}

const fn eval_cmp_u64(op: CmpOp, a: u64, b: u64) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Gt => a > b,
        CmpOp::Ge => a >= b,
    }
}

struct StateEvalCtx<'a> {
    fields: &'a [StateFieldMeta],
    state: &'a [u64],
    bvars: Vec<u64>,
    steps_remaining: usize,
}

impl<'a> StateEvalCtx<'a> {
    fn new(fields: &'a [StateFieldMeta], state: &'a [u64]) -> Self {
        Self {
            fields,
            state,
            bvars: Vec::new(),
            steps_remaining: MAX_DOMAIN_EVAL_STEPS,
        }
    }

    fn tick(&mut self) -> Result<(), String> {
        if self.steps_remaining == 0 {
            return Err(format!(
                "state invariant evaluation exceeded step limit ({MAX_DOMAIN_EVAL_STEPS})"
            ));
        }
        self.steps_remaining -= 1;
        Ok(())
    }

    fn read_state_field(&self, field_idx: usize, elem_idx: u64) -> u64 {
        let Some(f) = self.fields.get(field_idx) else {
            return 0;
        };
        let Ok(idx) = usize::try_from(elem_idx) else {
            return 0;
        };
        if idx < f.word_count {
            self.state.get(f.offset + idx).copied().unwrap_or(0)
        } else {
            0
        }
    }

    fn eval_expr(&mut self, expr: &WExpr, depth: usize) -> Result<u64, String> {
        if depth > MAX_DOMAIN_EVAL_DEPTH {
            return Err(format!(
                "state invariant expression exceeded recursion depth limit ({MAX_DOMAIN_EVAL_DEPTH})"
            ));
        }
        self.tick()?;
        match expr {
            WExpr::Lit(v) => Ok(*v),
            WExpr::Scalar(_) | WExpr::ArrLen(_) | WExpr::OutWord(_) => Ok(0),
            WExpr::ArrElem { idx, .. } => {
                let _ = self.eval_expr(idx, depth + 1)?;
                Ok(0)
            }
            WExpr::State { field_idx, idx } | WExpr::OldState { field_idx, idx } => {
                let elem = self.eval_expr(idx, depth + 1)?;
                Ok(self.read_state_field(*field_idx, elem))
            }
            WExpr::BVar(bvar_depth) => {
                let len = self.bvars.len();
                if *bvar_depth < len {
                    Ok(self.bvars[len - 1 - *bvar_depth])
                } else {
                    Ok(0)
                }
            }
            WExpr::BinOp { op, lhs, rhs } => {
                let a = self.eval_expr(lhs, depth + 1)?;
                let b = self.eval_expr(rhs, depth + 1)?;
                Ok(eval_arith_u64(*op, a, b))
            }
            WExpr::Bit { word, bit_idx } => {
                let w = self.eval_expr(word, depth + 1)?;
                let b = self.eval_expr(bit_idx, depth + 1)?;
                Ok(if b < 64 && ((w >> b) & 1) != 0 { 1 } else { 0 })
            }
            WExpr::SetBit { word, bit_idx } => {
                let w = self.eval_expr(word, depth + 1)?;
                let b = self.eval_expr(bit_idx, depth + 1)?;
                Ok(if b < 64 { w | (1u64 << b) } else { w })
            }
            WExpr::ClearBit { word, bit_idx } => {
                let w = self.eval_expr(word, depth + 1)?;
                let b = self.eval_expr(bit_idx, depth + 1)?;
                Ok(if b < 64 { w & !(1u64 << b) } else { w })
            }
            WExpr::Popcount(word) => {
                let w = self.eval_expr(word, depth + 1)?;
                Ok(u64::from(w.count_ones()))
            }
            WExpr::Ite {
                cond,
                then_expr,
                else_expr,
            } => {
                if self.eval_pred(cond, depth + 1)? {
                    self.eval_expr(then_expr, depth + 1)
                } else {
                    self.eval_expr(else_expr, depth + 1)
                }
            }
            WExpr::LetIn { val, body } => {
                let v = self.eval_expr(val, depth + 1)?;
                self.bvars.push(v);
                let res = self.eval_expr(body, depth + 1);
                self.bvars.pop();
                res
            }
            WExpr::SumRange { lo, hi, body } => {
                let l = self.eval_expr(lo, depth + 1)?;
                let h = self.eval_expr(hi, depth + 1)?;
                let mut acc = 0u64;
                if l < h {
                    let count = h - l;
                    if count > self.steps_remaining as u64 {
                        return Err(format!(
                            "state invariant sumRange iteration count ({count}) exceeds remaining step limit ({})",
                            self.steps_remaining
                        ));
                    }
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let val = self.eval_expr(body, depth + 1);
                        self.bvars.pop();
                        acc = acc.wrapping_add(val?);
                    }
                }
                Ok(acc)
            }
            WExpr::CountRange { lo, hi, body } => {
                let l = self.eval_expr(lo, depth + 1)?;
                let h = self.eval_expr(hi, depth + 1)?;
                let mut acc = 0u64;
                if l < h {
                    let count = h - l;
                    if count > self.steps_remaining as u64 {
                        return Err(format!(
                            "state invariant countRange iteration count ({count}) exceeds remaining step limit ({})",
                            self.steps_remaining
                        ));
                    }
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let matched = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if matched? {
                            acc = acc.wrapping_add(1);
                        }
                    }
                }
                Ok(acc)
            }
        }
    }

    fn eval_pred(&mut self, pred: &WPred, depth: usize) -> Result<bool, String> {
        if depth > MAX_DOMAIN_EVAL_DEPTH {
            return Err(format!(
                "state invariant predicate exceeded recursion depth limit ({MAX_DOMAIN_EVAL_DEPTH})"
            ));
        }
        self.tick()?;
        match pred {
            WPred::Tt => Ok(true),
            WPred::Ff => Ok(false),
            WPred::Cmp { op, lhs, rhs } => {
                let a = self.eval_expr(lhs, depth + 1)?;
                let b = self.eval_expr(rhs, depth + 1)?;
                Ok(eval_cmp_u64(*op, a, b))
            }
            WPred::Not(p) => Ok(!self.eval_pred(p, depth + 1)?),
            WPred::And(p, q) => Ok(self.eval_pred(p, depth + 1)? && self.eval_pred(q, depth + 1)?),
            WPred::Or(p, q) => Ok(self.eval_pred(p, depth + 1)? || self.eval_pred(q, depth + 1)?),
            WPred::Imp(p, q) => Ok(!self.eval_pred(p, depth + 1)? || self.eval_pred(q, depth + 1)?),
            WPred::Iff(p, q) => Ok(self.eval_pred(p, depth + 1)? == self.eval_pred(q, depth + 1)?),
            WPred::ForallR { lo, hi, body } => {
                let l = self.eval_expr(lo, depth + 1)?;
                let h = self.eval_expr(hi, depth + 1)?;
                if l < h {
                    let count = h - l;
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let ok = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if !ok? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            WPred::ExistsR { lo, hi, body } => {
                let l = self.eval_expr(lo, depth + 1)?;
                let h = self.eval_expr(hi, depth + 1)?;
                if l < h {
                    let count = h - l;
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let ok = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if ok? {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
            WPred::LetIn { val, body } => {
                let v = self.eval_expr(val, depth + 1)?;
                self.bvars.push(v);
                let res = self.eval_pred(body, depth + 1);
                self.bvars.pop();
                res
            }
        }
    }
}

fn validate_field_type_bounds(
    fields: &[StateFieldMeta],
    state: &[u64],
    domain_label: &str,
    scrubber: &SecretScrubber,
    word_offset: usize,
) -> Result<(), String> {
    for field in fields {
        let Some(&w) = state.get(field.offset) else {
            continue;
        };
        let is_secret = scrubber.is_secret_word(word_offset.saturating_add(field.offset));
        match field.ty {
            Type::Bitset { width } if width < 64 && (w >> width) != 0 => {
                if is_secret {
                    return Err(format!(
                        "input {REDACTED_SECRET_MARKER} for field '{}' violates {domain_label}: bit >= width ({width}) is set",
                        field.name
                    ));
                }
                return Err(format!(
                    "input 0x{w:x} for field '{}' violates {domain_label}: bit >= width ({width}) is set",
                    field.name
                ));
            }
            Type::Bool if w > 1 => {
                if is_secret {
                    return Err(format!(
                        "input {REDACTED_SECRET_MARKER} for Bool field '{}' violates {domain_label}: expected 0 or 1",
                        field.name
                    ));
                }
                return Err(format!(
                    "input {w} for Bool field '{}' violates {domain_label}: expected 0 or 1",
                    field.name
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

fn validate_machine_domain(
    m: &LoweredMachineSpec,
    state: &[u64],
    domain_label: &str,
    scope_name: &str,
    scrubber: &SecretScrubber,
    word_offset: usize,
) -> Result<(), String> {
    if state.len() != m.state_word_count {
        return Err(format!(
            "input violates {domain_label}: expected exactly {} state word(s) for '{scope_name}', got {}",
            m.state_word_count,
            state.len()
        ));
    }
    if m.state_word_count > MAX_ARRAY_LEN as usize {
        return Err(format!(
            "{domain_label} violation: state_word_count ({}) exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})",
            m.state_word_count
        ));
    }
    if m.max_effects > MAX_EFFECTS {
        return Err(format!(
            "{domain_label} violation: max_effects ({}) exceeds MAX_EFFECTS ({MAX_EFFECTS})",
            m.max_effects
        ));
    }
    validate_field_type_bounds(&m.fields, state, domain_label, scrubber, word_offset)?;
    for (idx, inv) in m.invariants.iter().enumerate() {
        let mut ctx = StateEvalCtx::new(&m.fields, state);
        if !ctx.eval_pred(inv, 0)? {
            return Err(format!(
                "state violates {domain_label} invariant #{idx} of '{scope_name}'"
            ));
        }
    }
    Ok(())
}

/// Deterministically validates that `state` lies in `machineDomain` / `composeDomain`,
/// mirroring `Wrela.Semantics.evalExpr` and `evalPredBool`:
/// - checks exact `state.len() == state_word_count` and ABI bounds,
/// - checks `Bitset<W>` upper bits (`width < 64 => (w >> width) == 0`) and `Bool` bounds (`w <= 1`),
/// - evaluates ALL lowered `WPred` invariants (`LoweredMachineSpec::invariants` for `Machine`,
///   AND every child's `invariants` on its child slice plus `LoweredComposeSpec::invariants`
///   on the product state for `Compose`).
pub fn validate_state_domain(lowered: &LoweredSpec, state: &[u64]) -> Result<(), String> {
    validate_state_domain_with_scrubber(lowered, state, &SecretScrubber::new())
}

/// Variant of `validate_state_domain` redacting any Core #3 `secret` state word value to
/// `"[REDACTED_SECRET]"` in diagnostic error messages.
pub fn validate_state_domain_with_scrubber(
    lowered: &LoweredSpec,
    state: &[u64],
    scrubber: &SecretScrubber,
) -> Result<(), String> {
    match lowered {
        LoweredSpec::Pure(p) => Err(format!(
            "state domain validation requires a `machine` or `compose` specification; '{}' is a pure `spec`",
            p.name
        )),
        LoweredSpec::Machine(m) => {
            validate_machine_domain(m, state, "machineDomain", &m.name, scrubber, 0)
        }
        LoweredSpec::Compose(c) => {
            if state.len() != c.state_word_count {
                return Err(format!(
                    "input violates composeDomain: expected exactly {} state word(s) for '{}', got {}",
                    c.state_word_count,
                    c.name,
                    state.len()
                ));
            }
            if c.state_word_count > MAX_ARRAY_LEN as usize {
                return Err(format!(
                    "composeDomain violation: state_word_count ({}) exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})",
                    c.state_word_count
                ));
            }
            if c.max_hops > MAX_HOPS_LIMIT {
                return Err(format!(
                    "composeDomain violation: max_hops ({}) exceeds MAX_HOPS_LIMIT ({MAX_HOPS_LIMIT})",
                    c.max_hops
                ));
            }
            if c.max_effects > MAX_EFFECTS {
                return Err(format!(
                    "composeDomain violation: max_effects ({}) exceeds MAX_EFFECTS ({MAX_EFFECTS})",
                    c.max_effects
                ));
            }
            validate_field_type_bounds(&c.flattened_fields, state, "composeDomain", scrubber, 0)?;
            let mut offset = 0usize;
            for (child_idx, child) in c.children.iter().enumerate() {
                let end = offset.checked_add(child.state_word_count).ok_or_else(|| {
                    "composeDomain violation: child slice offset overflow".to_string()
                })?;
                if end > state.len() {
                    return Err(format!(
                        "composeDomain violation: child #{child_idx} slice [{offset}..{end}) exceeds state length {}",
                        state.len()
                    ));
                }
                let alias = c
                    .child_aliases
                    .get(child_idx)
                    .map(String::as_str)
                    .unwrap_or(&child.name);
                let scope = format!("{}.{alias}", c.name);
                validate_machine_domain(
                    child,
                    &state[offset..end],
                    "composeDomain",
                    &scope,
                    scrubber,
                    offset,
                )?;
                offset = end;
            }
            for (idx, inv) in c.invariants.iter().enumerate() {
                let mut ctx = StateEvalCtx::new(&c.flattened_fields, state);
                if !ctx.eval_pred(inv, 0)? {
                    return Err(format!(
                        "state violates composeDomain invariant #{idx} of '{}'",
                        c.name
                    ));
                }
            }
            Ok(())
        }
    }
}

/// Persisted durable state snapshot written atomically (`write + sync_all + rename + dir_fsync`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurableStateFile {
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub seq: u64,
    pub durable_words: Vec<u64>,
}

impl DurableStateFile {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("seq", JsonValue::Uint(self.seq)),
            (
                "durable_words",
                JsonValue::Array(self.durable_words.iter().copied().map(JsonValue::Uint).collect()),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let entries = val
            .as_object()
            .ok_or_else(|| "durable state file must be a JSON object".to_string())?;
        const ALLOWED_KEYS: &[&str] = &["schema_version", "behavior_id", "seq", "durable_words"];
        for (k, _) in entries {
            if !ALLOWED_KEYS.contains(&k.as_str()) {
                return Err(format!(
                    "unknown key '{k}' in durable state file (permitted keys: {ALLOWED_KEYS:?})"
                ));
            }
        }
        let schema_version = val.req_u64("schema_version")?;
        if schema_version != 1 {
            return Err(format!(
                "unsupported durable state file schema_version {schema_version} (expected 1)"
            ));
        }
        let behavior_id = BehaviorId::from_hex(val.req_str("behavior_id")?)
            .map_err(|e| format!("invalid behavior_id in state file: {e}"))?;
        let seq = val.req_u64("seq")?;
        let arr = val.req_array("durable_words")?;
        let mut durable_words = Vec::with_capacity(arr.len());
        for item in arr {
            let w = item
                .as_u64()
                .ok_or_else(|| "durable_words entries must be u64".to_string())?;
            durable_words.push(w);
        }
        Ok(Self {
            schema_version,
            behavior_id,
            seq,
            durable_words,
        })
    }

    pub fn load_and_verify(path: &Path, expected_behavior_id: BehaviorId) -> Result<Self, String> {
        let _ = reject_symlink_or_non_regular(path, "durable state file")?;
        let text = fs::read_to_string(path)
            .map_err(|e| format!("failed to read state file {}: {e}", path.display()))?;
        let val = parse_json(&text)
            .map_err(|e| format!("malformed state file {}: {e}", path.display()))?;
        let state_file = Self::from_json(&val)?;
        if state_file.behavior_id != expected_behavior_id {
            return Err(format!(
                "state file {} behavior_id ({}) does not match spec behavior_id ({expected_behavior_id})",
                path.display(),
                state_file.behavior_id
            ));
        }
        Ok(state_file)
    }

    pub fn save_atomic(&self, path: &Path) -> Result<(), String> {
        let bytes = self.to_json().to_pretty_string().into_bytes();
        atomic_write_private(path, &bytes)
            .map_err(|e| format!("atomic state persistence failed: {e}"))
    }
}

/// Configuration for initializing an audited `ServeRuntime`.
#[derive(Debug, Clone)]
pub struct ServeConfig {
    pub state_file: Option<PathBuf>,
    pub init_state: Option<Vec<u64>>,
    pub out_log: Option<PathBuf>,
    pub telemetry_dir: Option<PathBuf>,
    pub allow_budget_mismatch: bool,
}

/// Single dispatched outbound effect with resolved port name and declared-arity arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DispatchedEffect {
    pub seq: u64,
    pub index: usize,
    pub tag: u64,
    pub port: String,
    pub args: Vec<u64>,
    pub secret_arg_mask: u8,
}

impl DispatchedEffect {
    /// Raw serialization strictly for private `0600` `OutboxWal` crash recovery.
    pub(crate) fn to_wal_json(&self) -> JsonValue {
        let mut fields = vec![
            ("seq", JsonValue::Uint(self.seq)),
            ("index", JsonValue::from(self.index)),
            ("tag", JsonValue::Uint(self.tag)),
            ("port", JsonValue::from(self.port.as_str())),
            (
                "args",
                JsonValue::Array(self.args.iter().copied().map(JsonValue::Uint).collect()),
            ),
        ];
        if self.secret_arg_mask != 0 {
            fields.push(("secret_arg_mask", JsonValue::Uint(u64::from(self.secret_arg_mask))));
        }
        JsonValue::object(fields)
    }

    pub fn redacted_public_copy(&self, mask: u8) -> Self {
        let combined = self.secret_arg_mask | mask;
        let args = self
            .args
            .iter()
            .enumerate()
            .map(|(i, &a)| if i < 8 && ((combined >> i) & 1) != 0 { 0 } else { a })
            .collect();
        Self {
            seq: self.seq,
            index: self.index,
            tag: self.tag,
            port: self.port.clone(),
            args,
            secret_arg_mask: combined,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let args = JsonValue::Array(
            self.args
                .iter()
                .enumerate()
                .map(|(i, &a)| {
                    if i < 8 && ((self.secret_arg_mask >> i) & 1) != 0 {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(a)
                    }
                })
                .collect(),
        );
        JsonValue::object(vec![
            ("seq", JsonValue::Uint(self.seq)),
            ("index", JsonValue::from(self.index)),
            ("tag", JsonValue::Uint(self.tag)),
            ("port", JsonValue::from(self.port.as_str())),
            ("args", args),
        ])
    }

    pub fn to_json_scrubbed(&self, scrubber: &SecretScrubber) -> JsonValue {
        let args = JsonValue::Array(
            self.args
                .iter()
                .enumerate()
                .map(|(i, &a)| {
                    if (i < 8 && ((self.secret_arg_mask >> i) & 1) != 0)
                        || scrubber.is_secret_effect_arg(&self.port, i)
                    {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(a)
                    }
                })
                .collect(),
        );
        JsonValue::object(vec![
            ("seq", JsonValue::Uint(self.seq)),
            ("index", JsonValue::from(self.index)),
            ("tag", JsonValue::Uint(self.tag)),
            ("port", JsonValue::from(self.port.as_str())),
            ("args", args),
        ])
    }
}

/// Outcome of processing a single event through `ServeRuntime`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EventOutcome {
    Accepted {
        reply: u64,
        reply_redacted: bool,
        durable_seq: u64,
        effects: Vec<DispatchedEffect>,
    },
    /// State transition committed durably (`durable_seq`), but one or more outbound effects
    /// (`--out-log` or external adapters) remain queued in `OutboxWal` for strict-FIFO retry/drain.
    /// Returned instead of `Err` so a committed transaction is NEVER misreported as a pre-commit error.
    CommittedOutboxPending {
        reply: u64,
        reply_redacted: bool,
        durable_seq: u64,
        effects: Vec<DispatchedEffect>,
        dispatched_effects: Vec<DispatchedEffect>,
        pending_outbox_entries: usize,
        warning: String,
    },
    Rejected {
        durable_seq: u64,
    },
    CapabilityDenied {
        denied_effect: String,
        reason: String,
        durable_seq: u64,
    },
}

impl EventOutcome {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Accepted {
                reply,
                reply_redacted,
                durable_seq,
                effects,
            } => {
                let effs: Vec<JsonValue> = effects.iter().map(DispatchedEffect::to_json).collect();
                let reply_val = if *reply_redacted {
                    JsonValue::from(REDACTED_SECRET_MARKER)
                } else {
                    JsonValue::Uint(*reply)
                };
                JsonValue::object(vec![
                    ("status", JsonValue::from("ok")),
                    ("reply", reply_val),
                    ("durable_seq", JsonValue::Uint(*durable_seq)),
                    ("effects", JsonValue::Array(effs.clone())),
                    ("dispatched_effects", JsonValue::Array(effs)),
                ])
            }
            Self::CommittedOutboxPending {
                reply,
                reply_redacted,
                durable_seq,
                effects,
                dispatched_effects,
                pending_outbox_entries,
                warning,
            } => {
                let effs: Vec<JsonValue> = effects.iter().map(DispatchedEffect::to_json).collect();
                let disp: Vec<JsonValue> = dispatched_effects
                    .iter()
                    .map(DispatchedEffect::to_json)
                    .collect();
                let reply_val = if *reply_redacted {
                    JsonValue::from(REDACTED_SECRET_MARKER)
                } else {
                    JsonValue::Uint(*reply)
                };
                JsonValue::object(vec![
                    ("status", JsonValue::from("committed_outbox_pending")),
                    ("committed", JsonValue::Bool(true)),
                    ("outbox_pending", JsonValue::Bool(true)),
                    ("warning", JsonValue::from(warning.as_str())),
                    (
                        "pending_outbox_entries",
                        JsonValue::from(*pending_outbox_entries),
                    ),
                    ("reply", reply_val),
                    ("durable_seq", JsonValue::Uint(*durable_seq)),
                    ("effects", JsonValue::Array(effs)),
                    ("dispatched_effects", JsonValue::Array(disp)),
                ])
            }
            Self::Rejected { durable_seq } => JsonValue::object(vec![
                ("status", JsonValue::from("reject")),
                ("reply", JsonValue::Uint(0)),
                ("durable_seq", JsonValue::Uint(*durable_seq)),
                ("effects", JsonValue::Array(Vec::new())),
                ("dispatched_effects", JsonValue::Array(Vec::new())),
            ]),
            Self::CapabilityDenied {
                denied_effect,
                reason,
                durable_seq,
            } => JsonValue::object(vec![
                ("status", JsonValue::from("capability_denied")),
                ("denied_effect", JsonValue::from(denied_effect.as_str())),
                ("reason", JsonValue::from(reason.as_str())),
                ("durable_seq", JsonValue::Uint(*durable_seq)),
                ("effects_dispatched", JsonValue::Uint(0)),
                ("effects", JsonValue::Array(Vec::new())),
                ("dispatched_effects", JsonValue::Array(Vec::new())),
            ]),
        }
    }
}

/// Summary statistics emitted by `wrela serve`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServeSummary {
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub receipt_id: Digest,
    pub kernel_id: CoreKernelId,
    pub total_events: u64,
    pub accepted_events: u64,
    pub rejected_events: u64,
    pub capability_denials: u64,
    pub effects_dispatched: u64,
    pub durable_seq: u64,
    pub final_state: Vec<u64>,
    pub telemetry_dir: Option<PathBuf>,
    scrubber: SecretScrubber,
}

impl ServeSummary {
    /// Serializes this summary to JSON, automatically redacting any Core #3 secret words
    /// recorded by `ServeRuntime` while remaining identical for specs without secret fields.
    pub fn to_json(&self, responses: Option<&[JsonValue]>) -> JsonValue {
        if self.scrubber.is_empty() {
            let mut fields = vec![
                ("spec", JsonValue::from(self.spec_name.as_str())),
                ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
                ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
                ("kernel_id", JsonValue::Str(self.kernel_id.to_hex())),
                ("verified", JsonValue::Bool(true)),
                ("total_events", JsonValue::Uint(self.total_events)),
                ("accepted_events", JsonValue::Uint(self.accepted_events)),
                ("rejected_events", JsonValue::Uint(self.rejected_events)),
                ("capability_denials", JsonValue::Uint(self.capability_denials)),
                ("effects_dispatched", JsonValue::Uint(self.effects_dispatched)),
                ("durable_seq", JsonValue::Uint(self.durable_seq)),
                (
                    "final_state",
                    JsonValue::Array(self.final_state.iter().copied().map(JsonValue::Uint).collect()),
                ),
                (
                    "telemetry_dir",
                    match &self.telemetry_dir {
                        Some(p) => JsonValue::Str(p.display().to_string()),
                        None => JsonValue::Null,
                    },
                ),
            ];
            if let Some(resps) = responses {
                fields.push(("responses", JsonValue::Array(resps.to_vec())));
            }
            return JsonValue::object(fields);
        }
        self.to_json_with_responses_scrubbed(responses, &self.scrubber)
    }

    /// Serializes this summary to JSON with all secret words in `final_state` redacted to
    /// `"[REDACTED_SECRET]"` according to `scrubber` (merged with any runtime scrubber).
    pub fn to_json_scrubbed(&self, scrubber: &SecretScrubber) -> JsonValue {
        self.to_json_with_responses_scrubbed(None, scrubber)
    }

    /// Serializes this summary (with optional `responses`) to JSON after scrubbing `final_state`
    /// and any secret JSON keys through `scrubber` (merged with any runtime scrubber).
    pub fn to_json_with_responses_scrubbed(
        &self,
        responses: Option<&[JsonValue]>,
        scrubber: &SecretScrubber,
    ) -> JsonValue {
        let effective = self.scrubber.merge(scrubber);
        let mut fields = vec![
            ("spec", JsonValue::from(self.spec_name.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("kernel_id", JsonValue::Str(self.kernel_id.to_hex())),
            ("verified", JsonValue::Bool(true)),
            ("total_events", JsonValue::Uint(self.total_events)),
            ("accepted_events", JsonValue::Uint(self.accepted_events)),
            ("rejected_events", JsonValue::Uint(self.rejected_events)),
            ("capability_denials", JsonValue::Uint(self.capability_denials)),
            ("effects_dispatched", JsonValue::Uint(self.effects_dispatched)),
            ("durable_seq", JsonValue::Uint(self.durable_seq)),
            ("final_state", effective.scrub_state_slice(&self.final_state)),
            (
                "telemetry_dir",
                match &self.telemetry_dir {
                    Some(p) => JsonValue::Str(p.display().to_string()),
                    None => JsonValue::Null,
                },
            ),
        ];
        if let Some(resps) = responses {
            fields.push(("responses", JsonValue::Array(resps.to_vec())));
        }
        JsonValue::object(fields)
    }
}

/// Extended v3+v4 configuration for `ServeRuntime::load_with_options`, preserving 100%
/// backward compatibility with `ServeConfig` and `ServeRuntime::load`.
#[derive(Debug, Clone)]
pub struct ServeOptions {
    pub serve: ServeConfig,
    pub primary_source: Option<String>,
    pub primary_receipt_id: Option<Digest>,
    pub shadows: Vec<ShadowTarget>,
    pub telemetry_policy: TelemetryPolicy,
    pub secret_scrubber: SecretScrubber,
    pub topology: Option<TopologyBinding>,
    pub repo_root: Option<PathBuf>,
}

impl ServeOptions {
    pub fn from_config(serve: ServeConfig) -> Self {
        Self {
            serve,
            primary_source: None,
            primary_receipt_id: None,
            shadows: Vec::new(),
            telemetry_policy: TelemetryPolicy::default(),
            secret_scrubber: SecretScrubber::new(),
            topology: None,
            repo_root: None,
        }
    }

    pub fn with_repo_root(mut self, repo_root: impl Into<PathBuf>) -> Self {
        self.repo_root = Some(repo_root.into());
        self
    }

    pub fn with_primary_source(mut self, source: impl Into<String>) -> Self {
        self.primary_source = Some(source.into());
        self
    }

    pub fn with_primary_receipt_id(mut self, receipt_id: Digest) -> Self {
        self.primary_receipt_id = Some(receipt_id);
        self
    }

    pub fn with_shadow(mut self, shadow: ShadowTarget) -> Self {
        self.shadows.push(shadow);
        self
    }

    pub fn with_shadows(mut self, shadows: Vec<ShadowTarget>) -> Self {
        self.shadows.extend(shadows);
        self
    }

    pub fn with_telemetry_policy(mut self, policy: TelemetryPolicy) -> Self {
        self.telemetry_policy = policy;
        self
    }

    pub fn with_secret_scrubber(mut self, scrubber: SecretScrubber) -> Self {
        self.secret_scrubber = scrubber;
        self
    }

    pub fn with_topology(mut self, topology: TopologyBinding) -> Self {
        self.topology = Some(topology);
        self
    }
}

/// Parsed v3+v4 CLI extension flags (`--shadow` repeatable, `--secret-fields`,
/// `--telemetry-retention-secs`, `--telemetry-max-bytes`, `--telemetry-replays`,
/// `--telemetry-sink`, `--topology`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ServeCliExtFlags {
    pub shadows: Vec<ShadowArg>,
    pub secret_fields: Vec<usize>,
    pub telemetry_policy: TelemetryPolicy,
    pub topology_path: Option<PathBuf>,
}

impl ServeCliExtFlags {
    /// Parses repeatable `--shadow` and telemetry/scrubbing/topology CLI flags from `args`.
    pub fn parse(args: &[String]) -> Result<Self, String> {
        let mut out = Self::default();
        let mut i = 0usize;
        while i < args.len() {
            let arg = &args[i];
            let (flag, inline_val) = match arg.split_once('=') {
                Some((k, v)) if k.starts_with("--") => (k, Some(v)),
                _ => (arg.as_str(), None),
            };
            let take_val = |idx: &mut usize| -> Result<String, String> {
                if let Some(v) = inline_val {
                    *idx += 1;
                    Ok(v.to_string())
                } else {
                    let Some(v) = args.get(*idx + 1) else {
                        return Err(format!("flag '{flag}' requires a value"));
                    };
                    *idx += 2;
                    Ok(v.clone())
                }
            };
            match flag {
                "--shadow" => {
                    let raw = take_val(&mut i)?;
                    out.shadows.push(ShadowArg::parse(&raw)?);
                }
                "--secret-fields" => {
                    let raw = take_val(&mut i)?;
                    let indices = parse_secret_fields_csv(&raw)?;
                    for idx in indices {
                        if !out.secret_fields.contains(&idx) {
                            out.secret_fields.push(idx);
                        }
                    }
                    out.secret_fields.sort_unstable();
                }
                "--telemetry-retention-secs" => {
                    let raw = take_val(&mut i)?;
                    out.telemetry_policy.retention_secs = raw.trim().parse::<u64>().map_err(|e| {
                        format!("invalid --telemetry-retention-secs '{raw}': {e}")
                    })?;
                }
                "--telemetry-max-bytes" => {
                    let raw = take_val(&mut i)?;
                    out.telemetry_policy.max_size_bytes = raw.trim().parse::<u64>().map_err(|e| {
                        format!("invalid --telemetry-max-bytes '{raw}': {e}")
                    })?;
                }
                "--telemetry-replays" => {
                    let raw = take_val(&mut i)?;
                    out.telemetry_policy.replays = ReplayCapturePolicy::parse(&raw)?;
                }
                "--telemetry-sink" => {
                    let raw = take_val(&mut i)?;
                    out.telemetry_policy.sink = TelemetrySink::parse(&raw)?;
                }
                "--topology" => {
                    let raw = take_val(&mut i)?;
                    if raw.trim().is_empty() {
                        return Err("--topology path must not be empty".to_string());
                    }
                    out.topology_path = Some(PathBuf::from(raw));
                }
                other => {
                    return Err(format!("unknown serve extension flag '{other}'"));
                }
            }
        }
        Ok(out)
    }
}

/// Audited host runtime executing ONLY a cryptographically verified RV64IM `Machine`/`Compose`
/// binary from `.cas/` with capability gating, strict `durable_on_ack` persistence + transactional
/// outbox WAL, advisory file lockfiles, non-blocking bounded async `CAPTURE_ONLY` shadows, Core #3
/// secret scrubbing, bounded batched zstd telemetry, audited external adapters, and optional
/// `deploy topology` binding.
pub struct ServeRuntime {
    checked: Arc<CheckedSpec>,
    manifest: CapabilityManifest,
    words: Vec<u32>,
    receipt_id: Digest,
    kernel_id: CoreKernelId,
    repo_root: Option<PathBuf>,
    cas_root: PathBuf,
    headroom: CostHeadroom,
    state_file: Option<PathBuf>,
    out_log: Option<PathBuf>,
    _state_lock: Option<ExclusiveFileLock>,
    _out_log_lock: Option<ExclusiveFileLock>,
    outbox_path: Option<PathBuf>,
    outbox_wal: Option<OutboxWal>,
    recovered_pending_outbox_seqs: BTreeSet<u64>,
    shadow_state_file_path: Option<PathBuf>,
    telemetry_dir: Option<PathBuf>,
    telemetry: Option<TelemetryWriter>,
    telemetry_policy: TelemetryPolicy,
    telemetry_errors: u64,
    last_telemetry_error: Option<String>,
    scrubber: SecretScrubber,
    abi_secret_indices: Vec<usize>,
    regions: ServeRunRegions,
    secret_state_file: Option<PathBuf>,
    shadows: ShadowRuntime,
    shadow_worker: Option<AsyncShadowWorker>,
    shadow_queue_capacity: usize,
    adapters: AdapterRegistry,
    topology: Option<TopologyBinding>,
    last_shadow_diffs: Vec<ShadowDiffRecord>,
    all_shadow_diffs: Vec<ShadowDiffRecord>,
    last_adapter_receipts: Vec<AdapterReceipt>,
    all_adapter_receipts: Vec<AdapterReceipt>,
    state: Vec<u64>,
    seq: u64,
    total_events: u64,
    accepted_events: u64,
    rejected_events: u64,
    capability_denials: u64,
    effects_dispatched: u64,
}

impl ServeRuntime {
    /// Verifies and loads a `Machine` or `Compose` binary strictly from `.cas/`,
    /// restores durable state (resetting ephemeral fields), validates `--state-file`,
    /// `--out-log`, and `--telemetry-dir` against `.cas/` overlap, acquires exclusive advisory
    /// locks, recovers/drains any committed transactional outbox WAL entries, and initializes
    /// the runtime.
    pub fn load(
        checked: CheckedSpec,
        manifest: CapabilityManifest,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        config: ServeConfig,
    ) -> Result<Self, String> {
        Self::load_with_options(checked, manifest, cas, kernel_id, ServeOptions::from_config(config))
    }

    /// Extended loader supporting non-blocking bounded `CAPTURE_ONLY` shadows, Core #3
    /// `SecretScrubber`, bounded `TelemetryPolicy`, and `deploy topology` binding.
    pub fn load_with_options(
        checked: CheckedSpec,
        manifest: CapabilityManifest,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        options: ServeOptions,
    ) -> Result<Self, String> {
        let config = options.serve;
        if matches!(checked.lowered, LoweredSpec::Pure(_)) {
            return Err(format!(
                "`wrela serve` requires a stateful `machine` or `compose` specification; '{}' is a pure `spec`",
                checked.name()
            ));
        }

        if let Some(ref topo) = options.topology {
            topo.validate()?;
            if let Some(ref deploy_topo) = checked.v3_meta.deploy_topology {
                topo.validate_against_deploy_topology(deploy_topo)?;
            }
            if topo.requires_durable_wal(checked.name()) && config.state_file.is_none() {
                return Err(format!(
                    "topology placement requires durable_wal=true for '{}', but --state-file was not configured",
                    checked.name()
                ));
            }
        }

        let cas_root = cas.root();
        options
            .telemetry_policy
            .validate_with_telemetry_dir(Some(cas_root), config.telemetry_dir.as_deref())?;
        options
            .telemetry_policy
            .validate_collector_capability(manifest.allow_tcp_send)?;

        let verified = cas
            .resolve_verified_app_binary(
                wrela_admit::sha256::BehaviorId::new(wrela_admit::sha256::Digest::from_bytes(
                    *checked.behavior_id.digest().as_bytes(),
                )),
                options.primary_receipt_id.map(|d| {
                    wrela_admit::sha256::Digest::from_bytes(*d.as_bytes())
                }),
                kernel_id,
                options.repo_root.as_deref(),
            )
            .map_err(|e| format!("failed to load verified binary for '{}': {e}", checked.name()))?;

        let expected_deploy_id = wrela_admit::sha256::DeployId::new(
            wrela_admit::sha256::Digest::from_bytes(*checked.deploy_id.digest().as_bytes()),
        );
        if !config.allow_budget_mismatch
            && verified.receipt.body.deploy_id != Some(expected_deploy_id)
        {
            return Err(format!(
                "verified receipt {} deploy_id ({:?}) does not match spec deploy_id ({}); re-admit or pass --allow-budget-mismatch",
                verified.receipt.receipt_id,
                verified.receipt.body.deploy_id.map(|d| d.to_hex()),
                checked.deploy_id
            ));
        }

        let validated_state_file = match config.state_file.as_ref() {
            Some(sf) => Some(validate_serve_file_path(sf, "--state-file", cas_root)?),
            None => None,
        };
        let validated_out_log = match config.out_log.as_ref() {
            Some(lp) => Some(validate_serve_file_path(lp, "--out-log", cas_root)?),
            None => None,
        };
        if let Some(ref tdir) = config.telemetry_dir {
            validate_serve_dir_path(tdir, "--telemetry-dir", cas_root)?;
        }
        if let (Some((canon_sf, _)), Some((canon_log, _))) =
            (&validated_state_file, &validated_out_log)
            && canon_sf == canon_log
        {
            return Err(format!(
                "refusing overlapping --state-file and --out-log paths (both resolve to {})",
                canon_sf.display()
            ));
        }

        // Validate outbox WAL and shadow state sidecar paths against symlinks and `.cas/` overlap.
        let outbox_path = match config.state_file.as_ref() {
            Some(sf) => {
                let p = outbox_wal_path(sf);
                let _ = validate_serve_file_path(&p, "outbox WAL", cas_root)?;
                Some(p)
            }
            None => None,
        };
        let shadow_state_file_path = match config.state_file.as_ref() {
            Some(sf) => {
                let p = shadow_state_path(sf);
                let _ = validate_serve_file_path(&p, "shadow state sidecar", cas_root)?;
                Some(p)
            }
            None => None,
        };

        // Pre-validate and pre-create/open `--out-log` BEFORE acquiring locks / writing `--state-file`
        // so unwritable `--out-log` fails cleanly before mutating disk.
        if let Some(ref log_path) = config.out_log {
            let _ = open_effect_log_for_append(log_path)?;
            let (canon_log_post, _) = validate_serve_file_path(log_path, "--out-log", cas_root)?;
            if let Some((ref canon_sf, _)) = validated_state_file
                && &canon_log_post == canon_sf
            {
                return Err(format!(
                    "refusing overlapping --state-file and --out-log paths (both resolve to {})",
                    canon_sf.display()
                ));
            }
        }

        // Acquire exclusive advisory file locks guarding `--state-file` and `--out-log` against
        // concurrent server corruption!
        let state_lock = match config.state_file.as_ref() {
            Some(sf) => Some(ExclusiveFileLock::acquire(sf, "--state-file")?),
            None => None,
        };
        let out_log_lock = match config.out_log.as_ref() {
            Some(lp) => Some(ExclusiveFileLock::acquire(lp, "--out-log")?),
            None => None,
        };

        // Build ABI secrecy guard purely from typed `CheckedSpec` metadata + `--secret-fields`
        // (zero `.wrela` source parsing and zero regex JSON scrubbing at runtime).
        let mut scrubber = options.secret_scrubber;
        scrubber.add_from_checked_spec(&checked, None);

        let fields = checked.state_fields();
        let state_word_count = checked.lowered.state_word_count();
        let abi_secret_indices = checked.secret_word_indices().to_vec();
        let all_secret_indices = scrubber.secret_word_indices();
        let (secret_state_file, secret_state_persistent) = if let Some(ref sf) = config.state_file {
            if !all_secret_indices.is_empty() {
                let sp = secret_state_path(sf);
                let _ = validate_serve_file_path(&sp, "SECRET_STATE_BASE file", cas_root)?;
                (Some(sp), true)
            } else {
                (None, false)
            }
        } else if !all_secret_indices.is_empty() {
            match config.out_log.as_deref().or(config.telemetry_dir.as_deref()) {
                Some(base) => {
                    let sp = secret_state_path(base);
                    let _ = validate_serve_file_path(&sp, "SECRET_STATE_BASE file", cas_root)?;
                    (Some(sp), false)
                }
                None => (None, false),
            }
        } else {
            (None, false)
        };

        let (regions, state, seq, need_initial_persist, restarted_from_state_file) =
            match (config.state_file.as_ref(), &validated_state_file) {
                (Some(sf), Some((_, true))) => {
                    if config.init_state.is_some() {
                        return Err(format!(
                            "cannot pass --init-state when --state-file {} already exists on disk",
                            sf.display()
                        ));
                    }
                    let loaded = DurableStateFile::load_and_verify(sf, checked.behavior_id)?;
                    let mut restored = reconstruct_state_from_durable(&loaded.durable_words, fields)?;
                    if !all_secret_indices.is_empty()
                        && let Some(ref sp) = secret_state_file
                        && sp.exists()
                    {
                        let blob =
                            OpaqueSecretBlob::load_private_0600(sp, all_secret_indices.len())?;
                        blob.copy_into_in_base(&mut restored, &all_secret_indices)?;
                        let defaults = default_init_state(fields);
                        for f in fields {
                            if f.durability == Durability::Ephemeral {
                                restored[f.offset..f.offset + f.word_count]
                                    .copy_from_slice(&defaults[f.offset..f.offset + f.word_count]);
                            }
                        }
                    }
                    validate_state_domain_with_scrubber(&checked.lowered, &restored, &scrubber)?;
                    let regs = ServeRunRegions::split_state(&restored, &all_secret_indices);
                    restored.fill(0);
                    let masked = regs.public_state_masked(state_word_count, &all_secret_indices);
                    (regs, masked, loaded.seq, false, true)
                }
                (Some(_), Some((_, false))) => {
                    let mut init = match config.init_state {
                        Some(v) => {
                            if v.len() != state_word_count {
                                return Err(format!(
                                    "--init-state length ({}) does not match spec state_word_count ({state_word_count})",
                                    v.len()
                                ));
                            }
                            v
                        }
                        None => default_init_state(fields),
                    };
                    validate_state_domain_with_scrubber(&checked.lowered, &init, &scrubber)?;
                    let regs = ServeRunRegions::split_state(&init, &all_secret_indices);
                    init.fill(0);
                    let masked = regs.public_state_masked(state_word_count, &all_secret_indices);
                    (regs, masked, 0, true, false)
                }
                (None, None) => {
                    let mut init = match config.init_state {
                        Some(v) => {
                            if v.len() != state_word_count {
                                return Err(format!(
                                    "--init-state length ({}) does not match spec state_word_count ({state_word_count})",
                                    v.len()
                                ));
                            }
                            v
                        }
                        None => default_init_state(fields),
                    };
                    validate_state_domain_with_scrubber(&checked.lowered, &init, &scrubber)?;
                    let regs = ServeRunRegions::split_state(&init, &all_secret_indices);
                    init.fill(0);
                    let masked = regs.public_state_masked(state_word_count, &all_secret_indices);
                    (regs, masked, 0, false, false)
                }
                _ => unreachable!("validated_state_file mirrors config.state_file"),
            };

        // Load and reconcile transactional OutboxWal on startup (always kept in memory so
        // strict-FIFO outbox ordering works even when `--state-file` is omitted, and persisted
        // atomically whenever `outbox_path` is configured).
        let mut outbox_wal = match outbox_path.as_ref() {
            Some(wp) => {
                let mut wal = OutboxWal::load_or_empty(wp, checked.behavior_id)?;
                // Discard any uncommitted entries (`entry.seq > committed_seq`) left over from a
                // crash before `state_file` commit.
                let discarded = wal.discard_uncommitted(seq);
                if discarded > 0 {
                    wal.save_atomic(wp)?;
                }
                Some(wal)
            }
            None => Some(OutboxWal::empty(checked.behavior_id)),
        };

        // Load persisted shadow states (if restarting from `--state-file`) so shadow states stay
        // synchronized across restarts!
        let saved_shadows = match (restarted_from_state_file, shadow_state_file_path.as_ref()) {
            (true, Some(sp)) => ShadowStateFile::load_or_empty(sp)?,
            _ => ShadowStateFile::default(),
        };

        // Load all verified `CAPTURE_ONLY` shadow instances with strictly disjoint state buffers.
        let mut shadows = ShadowRuntime::new();
        for shadow_target in options.shadows {
            let had_explicit_init = shadow_target.init_state.is_some();
            let idx = shadows.len();
            let mut inst = ShadowInstance::load_with_repo_root(
                idx,
                shadow_target,
                cas,
                kernel_id,
                options.repo_root.as_deref(),
            )?;
            if restarted_from_state_file && !had_explicit_init {
                if let Some(saved) = saved_shadows.shadows.get(inst.id())
                    && saved.behavior_id == inst.behavior_id()
                {
                    let _ = inst.restore_durable_state(&saved.durable_words);
                } else {
                    inst.try_sync_state_from_primary(&state);
                }
            }
            shadows.push_loaded_instance(inst)?;
        }

        let headroom = CostHeadroom::compute(
            admit_to_spec_cost_vec(verified.receipt.body.representative_cost),
            admit_to_spec_cost_bound(verified.receipt.body.cost_bound),
            checked.representative_n(),
            checked.budget_expr(),
        );

        // Initialize structured content-addressed telemetry strictly outside `.cas/` when configured.
        let telemetry = if let Some(ref tdir) = config.telemetry_dir {
            let now_secs = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_secs())
                .unwrap_or(0);
            let run_seq = SERVE_RUN_SEQ.fetch_add(1, Ordering::Relaxed);
            let run_id = format!("run_{now_secs}_{}_{run_seq}", std::process::id());
            let primary_meta = PrimaryTelemetryMeta {
                spec_name: checked.name().to_string(),
                kernel_id,
                behavior_id: checked.behavior_id,
                deploy_id: checked.deploy_id,
                receipt_id: admit_to_spec_digest(verified.receipt.receipt_id),
                bin_digest: admit_to_spec_digest(verified.receipt.body.bin_digest),
                headroom,
            };
            let shadows_meta = shadows.manifests_json();
            Some(TelemetryWriter::initialize(TelemetryInitConfig {
                dir: tdir.clone(),
                cas_root: Some(cas_root),
                allow_collector_tcp: manifest.allow_tcp_send,
                run_id,
                started_unix_secs: now_secs,
                policy: options.telemetry_policy.clone(),
                scrubber: scrubber.clone(),
                primary: primary_meta,
                shadows_meta: &shadows_meta,
                topology: options.topology.as_ref(),
            })?)
        } else {
            None
        };

        if let Some(ref sp) = secret_state_file
            && (need_initial_persist || !secret_state_persistent || !sp.exists())
        {
            regions.secret_state.save_private_0600(sp)?;
        }

        if need_initial_persist
            && let Some(ref sf) = config.state_file
        {
            let snapshot = DurableStateFile {
                schema_version: 1,
                behavior_id: checked.behavior_id,
                seq: 0,
                durable_words: extract_durable_words(&state, fields),
            };
            snapshot.save_atomic(sf)?;
        }

        // Idempotently drain committed `--out-log` outbox entries on startup!
        let mut recovered_effects_dispatched = 0u64;
        if let (Some(wal), Some(wp)) = (outbox_wal.as_mut(), outbox_path.as_ref()) {
            let mut changed = false;
            if let Some(ref log_path) = config.out_log {
                let existing_keys = read_existing_out_log_keys(log_path)?;
                for entry in &mut wal.entries {
                    if !entry.out_log_acked {
                        let missing: Vec<DispatchedEffect> = entry
                            .effects
                            .iter()
                            .filter(|e| !existing_keys.contains(&(e.seq, e.index)))
                            .cloned()
                            .collect();
                        if !missing.is_empty() {
                            append_effect_log_scrubbed(log_path, &missing, &scrubber)?;
                            recovered_effects_dispatched =
                                recovered_effects_dispatched.saturating_add(missing.len() as u64);
                        }
                        entry.out_log_acked = true;
                        changed = true;
                    }
                }
            }
            let before = wal.entries.len();
            wal.entries.retain(|e| {
                let need_log = config.out_log.is_some() && !e.out_log_acked;
                let need_adapters = e.adapters_required && e.adapter_acked_count < e.effects.len();
                need_log || need_adapters
            });
            if changed || wal.entries.len() != before {
                wal.save_atomic(wp)?;
            }
        }

        let recovered_pending_outbox_seqs: BTreeSet<u64> = outbox_wal
            .as_ref()
            .map(|wal| {
                wal.entries
                    .iter()
                    .filter(|e| e.adapters_required)
                    .map(|e| e.seq)
                    .collect()
            })
            .unwrap_or_default();

        let shadow_worker = if !shadows.is_empty() {
            Some(AsyncShadowWorker::spawn(
                shadows.instances().to_vec(),
                SHADOW_QUEUE_CAPACITY,
            ))
        } else {
            None
        };

        let mut adapters = AdapterRegistry::new();
        adapters.set_scrubber(scrubber.clone());

        Ok(Self {
            checked: Arc::new(checked),
            manifest,
            words: verified.words,
            receipt_id: admit_to_spec_digest(verified.receipt.receipt_id),
            kernel_id,
            repo_root: options.repo_root,
            cas_root: cas_root.to_path_buf(),
            headroom,
            state_file: config.state_file,
            out_log: config.out_log,
            _state_lock: state_lock,
            _out_log_lock: out_log_lock,
            outbox_path,
            outbox_wal,
            recovered_pending_outbox_seqs,
            shadow_state_file_path,
            telemetry_dir: config.telemetry_dir,
            telemetry,
            telemetry_policy: options.telemetry_policy,
            telemetry_errors: 0,
            last_telemetry_error: None,
            scrubber,
            abi_secret_indices,
            regions,
            secret_state_file,
            shadows,
            shadow_worker,
            shadow_queue_capacity: SHADOW_QUEUE_CAPACITY,
            adapters,
            topology: options.topology,
            last_shadow_diffs: Vec::new(),
            all_shadow_diffs: Vec::new(),
            last_adapter_receipts: Vec::new(),
            all_adapter_receipts: Vec::new(),
            state,
            seq,
            total_events: 0,
            accepted_events: 0,
            rejected_events: 0,
            capability_denials: 0,
            effects_dispatched: recovered_effects_dispatched,
        })
    }

    pub fn state(&self) -> &[u64] {
        &self.state
    }

    pub fn durable_seq(&self) -> u64 {
        self.seq
    }

    pub fn telemetry_dir(&self) -> Option<&Path> {
        self.telemetry_dir.as_deref()
    }

    pub fn run_id(&self) -> Option<&str> {
        self.telemetry.as_ref().map(TelemetryWriter::run_id)
    }

    pub fn telemetry_policy(&self) -> &TelemetryPolicy {
        &self.telemetry_policy
    }

    pub fn secret_scrubber(&self) -> &SecretScrubber {
        &self.scrubber
    }

    pub fn regions(&self) -> &ServeRunRegions {
        &self.regions
    }

    pub fn secret_state_file(&self) -> Option<&Path> {
        self.secret_state_file.as_deref()
    }

    pub fn shadow_runtime(&self) -> &ShadowRuntime {
        &self.shadows
    }

    pub fn shadow_dropped_events(&self) -> u64 {
        self.shadow_worker
            .as_ref()
            .map_or(0, AsyncShadowWorker::dropped_events)
    }

    pub fn telemetry_errors(&self) -> u64 {
        self.telemetry_errors
    }

    pub fn last_telemetry_error(&self) -> Option<&str> {
        self.last_telemetry_error.as_deref()
    }

    pub fn pending_outbox_entries(&self) -> &[OutboxEntry] {
        self.outbox_wal
            .as_ref()
            .map_or(&[], |w| w.entries.as_slice())
    }

    pub fn outbox_wal_path(&self) -> Option<&Path> {
        self.outbox_path.as_deref()
    }

    pub fn set_telemetry_flush_batch_size(&mut self, batch_size: usize) {
        if let Some(ref mut tel) = self.telemetry {
            tel.set_flush_batch_size(batch_size);
        }
    }

    pub fn telemetry_zstd_flush_count(&self) -> u64 {
        self.telemetry
            .as_ref()
            .map_or(0, TelemetryWriter::zstd_flush_count)
    }

    pub fn telemetry_handler_count(&self) -> usize {
        self.telemetry
            .as_ref()
            .map_or(0, TelemetryWriter::handler_count)
    }

    /// Reconfigures the bounded async shadow queue capacity (flushing pending jobs first).
    pub fn set_shadow_queue_capacity(&mut self, capacity: usize) -> Result<(), String> {
        self.flush_shadows()?;
        self.shadow_queue_capacity = capacity.max(1);
        if !self.shadows.is_empty() {
            self.shadow_worker = Some(AsyncShadowWorker::spawn(
                self.shadows.instances().to_vec(),
                self.shadow_queue_capacity,
            ));
        }
        Ok(())
    }

    pub fn last_shadow_diffs(&self) -> &[ShadowDiffRecord] {
        &self.last_shadow_diffs
    }

    pub fn all_shadow_diffs(&self) -> &[ShadowDiffRecord] {
        &self.all_shadow_diffs
    }

    pub fn last_adapter_receipts(&self) -> &[AdapterReceipt] {
        &self.last_adapter_receipts
    }

    pub fn all_adapter_receipts(&self) -> &[AdapterReceipt] {
        &self.all_adapter_receipts
    }

    pub fn topology(&self) -> Option<&TopologyBinding> {
        self.topology.as_ref()
    }

    pub fn last_replay_digest(&self) -> Option<Digest> {
        self.telemetry
            .as_ref()
            .and_then(TelemetryWriter::last_replay_digest)
    }

    pub fn replay_digests(&self) -> &[Digest] {
        self.telemetry
            .as_ref()
            .map_or(&[], TelemetryWriter::replay_digests)
    }

    fn save_outbox_wal(&self) -> Result<(), String> {
        if let (Some(wal), Some(wp)) = (self.outbox_wal.as_ref(), self.outbox_path.as_ref()) {
            wal.save_atomic(wp)?;
        }
        Ok(())
    }

    /// Idempotently replays and acknowledges any pending committed outbox WAL entries
    /// (`--out-log` and registered external adapters) in strict ascending `seq` FIFO order,
    /// checkpointing WAL progress incrementally after every step so partial failures NEVER
    /// replay already-acked effects and later transactions NEVER overtake pending earlier ones.
    pub fn drain_outbox(&mut self) -> Result<usize, String> {
        let mut entries_snapshot = match self.outbox_wal.as_ref() {
            Some(wal) if !wal.entries.is_empty() => wal.entries.clone(),
            _ => return Ok(0),
        };
        entries_snapshot.sort_by_key(|e| e.seq);

        let mut drained = 0usize;
        let idx = 0usize;
        let mut first_err: Option<String> = None;

        while idx < entries_snapshot.len() {
            if entries_snapshot[idx].seq > self.seq {
                // Uncommitted entry: discard safely.
                let removed = entries_snapshot.remove(idx);
                self.recovered_pending_outbox_seqs.remove(&removed.seq);
                continue;
            }

            let entry_seq = entries_snapshot[idx].seq;
            let mut progress_made = false;

            if !entries_snapshot[idx].out_log_acked
                && let Some(ref log_path) = self.out_log
            {
                let existing = match read_existing_out_log_keys(log_path) {
                    Ok(keys) => keys,
                    Err(err) => {
                        first_err = Some(err);
                        break;
                    }
                };
                let missing: Vec<DispatchedEffect> = entries_snapshot[idx]
                    .effects
                    .iter()
                    .filter(|e| !existing.contains(&(e.seq, e.index)))
                    .cloned()
                    .collect();
                if !missing.is_empty() {
                    if let Err(err) = append_effect_log_scrubbed(log_path, &missing, &self.scrubber)
                    {
                        first_err = Some(err);
                        break;
                    }
                    self.effects_dispatched =
                        self.effects_dispatched.saturating_add(missing.len() as u64);
                }
                entries_snapshot[idx].out_log_acked = true;
                progress_made = true;
            }

            if entries_snapshot[idx].adapters_required {
                let is_recovered = self.recovered_pending_outbox_seqs.contains(&entry_seq);
                let ready_to_dispatch = if self.adapters.is_empty() {
                    false
                } else if is_recovered {
                    entries_snapshot[idx].effects[entries_snapshot[idx].adapter_acked_count..]
                        .iter()
                        .all(|e| self.adapters.has_adapter_for_port(&e.port))
                } else {
                    true
                };

                if !ready_to_dispatch {
                    // Strict FIFO: DO NOT allow later outbox entries to overtake a blocked
                    // earlier entry waiting for its adapter to be registered!
                    if progress_made {
                        if let Some(ref mut wal) = self.outbox_wal {
                            wal.entries = entries_snapshot;
                        }
                        self.save_outbox_wal()?;
                    }
                    return Ok(drained);
                }

                while entries_snapshot[idx].adapter_acked_count
                    < entries_snapshot[idx].effects.len()
                {
                    let eff = entries_snapshot[idx].effects
                        [entries_snapshot[idx].adapter_acked_count]
                        .clone();
                    match self.adapters.dispatch_single(&eff) {
                        Ok(maybe_receipt) => {
                            if let Some(receipt) = maybe_receipt {
                                self.all_adapter_receipts.push(receipt.clone());
                                self.last_adapter_receipts.push(receipt);
                                if self.all_adapter_receipts.len() > MAX_IN_MEMORY_TELEMETRY_RECORDS
                                {
                                    let excess = self.all_adapter_receipts.len()
                                        - MAX_IN_MEMORY_TELEMETRY_RECORDS;
                                    self.all_adapter_receipts.drain(0..excess);
                                }
                            }
                            if self.out_log.is_none() {
                                self.effects_dispatched = self.effects_dispatched.saturating_add(1);
                            }
                            entries_snapshot[idx].adapter_acked_count += 1;
                            progress_made = true;
                            if let Some(ref mut wal) = self.outbox_wal {
                                wal.entries = entries_snapshot.clone();
                            }
                            if let Err(err) = self.save_outbox_wal() {
                                first_err = Some(err);
                                break;
                            }
                        }
                        Err(err) => {
                            // Persist any progress made on earlier effects before returning error!
                            first_err = Some(err);
                            break;
                        }
                    }
                }
                if first_err.is_some() {
                    break;
                }
            }

            let still_needs_log = self.out_log.is_some() && !entries_snapshot[idx].out_log_acked;
            let still_needs_adapters = entries_snapshot[idx].adapters_required
                && entries_snapshot[idx].adapter_acked_count < entries_snapshot[idx].effects.len();

            if still_needs_log || still_needs_adapters {
                // Strict FIFO: stop here so subsequent entries cannot overtake this entry.
                if progress_made {
                    if let Some(ref mut wal) = self.outbox_wal {
                        wal.entries = entries_snapshot;
                    }
                    self.save_outbox_wal()?;
                }
                return Ok(drained);
            } else {
                entries_snapshot.remove(idx);
                self.recovered_pending_outbox_seqs.remove(&entry_seq);
                drained += 1;
                if let Some(ref mut wal) = self.outbox_wal {
                    wal.entries = entries_snapshot.clone();
                }
                if let Err(err) = self.save_outbox_wal() {
                    first_err = Some(err);
                    break;
                }
            }
        }

        if let Some(ref mut wal) = self.outbox_wal {
            wal.entries = entries_snapshot;
        }
        let save_res = self.save_outbox_wal();
        if let Some(err) = first_err {
            return Err(err);
        }
        save_res?;
        Ok(drained)
    }

    /// Attaches a verified `CAPTURE_ONLY` shadow binary to this runtime and refreshes `runs/<run_id>.json`.
    pub fn attach_shadow(&mut self, target: ShadowTarget, cas: &CasStore) -> Result<(), String> {
        self.flush_shadows()?;
        let idx = self.shadows.len();
        let inst = ShadowInstance::load_with_repo_root(
            idx,
            target,
            cas,
            self.kernel_id,
            self.repo_root.as_deref(),
        )?;
        let inst_clone = inst.clone();
        self.shadows.push_loaded_instance(inst)?;
        if let Some(ref worker) = self.shadow_worker {
            worker.attach_instance(inst_clone);
        } else {
            self.shadow_worker = Some(AsyncShadowWorker::spawn(
                self.shadows.instances().to_vec(),
                self.shadow_queue_capacity,
            ));
        }
        self.refresh_run_manifest()?;
        Ok(())
    }

    /// Sets an optional `[CRITIC]` scorer used for Primary vs. Shadow score comparisons.
    pub fn set_critic(&mut self, critic: Box<dyn ShadowCritic>) {
        if let Some(ref worker) = self.shadow_worker {
            worker.set_critic(critic);
        } else {
            self.shadows.set_critic(critic);
        }
    }

    /// Updates `deploy telemetry` bounds (`retention_secs`, `max_size_bytes`, `replays`, `sink`)
    /// after validating sink paths against `.cas/` and `--telemetry-dir` overlap and gating
    /// `wrela_collector` on `CapabilityManifest`, then refreshes `runs/<run_id>.json`.
    pub fn set_telemetry_policy(&mut self, policy: TelemetryPolicy) -> Result<(), String> {
        policy.validate_with_telemetry_dir(
            Some(&self.cas_root),
            self.telemetry_dir.as_deref(),
        )?;
        policy.validate_collector_capability(self.manifest.allow_tcp_send)?;
        // Flush buffered records under the outgoing policy before switching sinks/caps.
        let _ = self.flush_shadows();
        if self.telemetry.as_ref().is_some_and(TelemetryWriter::has_dirty_events) {
            let _ = self.flush_telemetry();
        }
        self.telemetry_policy = policy.clone();
        if let Some(ref mut tel) = self.telemetry {
            tel.set_policy(policy);
        }
        self.refresh_run_manifest()?;
        Ok(())
    }

    /// Updates the Core #3 `SecretScrubber` applied before every telemetry serialization/export.
    pub fn set_secret_scrubber(&mut self, scrubber: SecretScrubber) -> Result<(), String> {
        let total = self.checked.lowered.state_word_count();
        let old_idx = self.scrubber.secret_word_indices();
        let mut full = self.regions.assemble_in_base(total, &old_idx)?;
        let new_idx = scrubber.secret_word_indices();
        self.regions = ServeRunRegions::split_state(&full, &new_idx);
        full.fill(0);
        self.state = self.regions.public_state_masked(total, &new_idx);
        if self.secret_state_file.is_none() && !new_idx.is_empty() {
            let base = self
                .state_file
                .as_deref()
                .or(self.out_log.as_deref())
                .or(self.telemetry_dir.as_deref());
            if let Some(b) = base {
                let sp = secret_state_path(b);
                let _ = validate_serve_file_path(&sp, "SECRET_STATE_BASE file", &self.cas_root)?;
                self.regions.secret_state.save_private_0600(&sp)?;
                self.secret_state_file = Some(sp);
            }
        }
        self.scrubber = scrubber.clone();
        self.adapters.set_scrubber(scrubber.clone());
        if let Some(ref mut tel) = self.telemetry {
            tel.set_scrubber(scrubber);
        }
        self.refresh_run_manifest()?;
        Ok(())
    }

    /// Binds a validated `deploy topology` placement/transport specification to this runtime.
    pub fn set_topology(&mut self, topology: TopologyBinding) -> Result<(), String> {
        topology.validate()?;
        if let Some(ref deploy_topo) = self.checked.v3_meta.deploy_topology {
            topology.validate_against_deploy_topology(deploy_topo)?;
        }
        if topology.requires_durable_wal(self.checked.name()) && self.state_file.is_none() {
            return Err(format!(
                "topology placement requires durable_wal=true for '{}', but --state-file was not configured",
                self.checked.name()
            ));
        }
        self.topology = Some(topology);
        self.refresh_run_manifest()?;
        Ok(())
    }

    /// Registers an audited external service adapter (`PostgresAdapter`, `RabbitMqAdapter`, etc.)
    /// after validating all backing paths against `.cas/` overlap, and drains any matching
    /// pending outbox WAL entries from prior crashes.
    pub fn register_adapter(&mut self, adapter: Box<dyn ExternAdapter>) -> Result<(), String> {
        adapter.validate_manifest(&self.manifest)?;
        self.adapters.register(adapter, &self.cas_root)?;
        let _ = self.drain_outbox()?;
        Ok(())
    }

    /// Drains all in-flight async shadow jobs deterministically, persists shadow restart state,
    /// writes content-addressed replay slices BEFORE recording `shadow_diffs.zst`, and syncs
    /// `self.shadows`, `self.last_shadow_diffs`, and `self.all_shadow_diffs`.
    pub fn flush_shadows(&mut self) -> Result<(), String> {
        let Some(ref worker) = self.shadow_worker else {
            return Ok(());
        };
        let (completed, mirrors) = worker.flush();
        self.shadows.apply_mirrors(mirrors);
        let mut first_err: Option<String> = None;
        for item in completed {
            if let Err(e) = self.apply_completed_shadow_job(item)
                && first_err.is_none()
            {
                first_err = Some(e);
            }
        }
        self.persist_shadow_states_if_configured()?;
        if let Some(err) = first_err {
            return Err(err);
        }
        Ok(())
    }

    fn drain_ready_shadows(&mut self) {
        let ready = match self.shadow_worker.as_ref() {
            Some(worker) => worker.drain_ready(),
            None => return,
        };
        for item in ready {
            if let Err(e) = self.apply_completed_shadow_job(item) {
                self.record_telemetry_error(e);
            }
        }
    }

    fn persist_shadow_states_if_configured(&self) -> Result<(), String> {
        if self.shadows.is_empty() {
            return Ok(());
        }
        let Some(ref sp) = self.shadow_state_file_path else {
            return Ok(());
        };
        let mut sf = ShadowStateFile::default();
        for (sid, pst) in self.shadows.persisted_states(self.seq) {
            sf.shadows.insert(sid, pst);
        }
        sf.save_atomic(sp)
    }

    fn record_telemetry_error(&mut self, err: String) {
        eprintln!("wrela serve telemetry warning (transaction committed): {err}");
        self.telemetry_errors = self.telemetry_errors.saturating_add(1);
        self.last_telemetry_error = Some(err);
    }

    /// Flushes async shadows, `metrics.zst`, `shadow_diffs.zst`, `events.zst`, remote sink
    /// exports, and enforces `TelemetryPolicy` retention and hard disk cap.
    pub fn flush_telemetry(&mut self) -> Result<Option<TelemetryPruneReport>, String> {
        self.flush_shadows()?;
        let Some(ref mut tel) = self.telemetry else {
            return Ok(None);
        };
        Ok(Some(tel.flush()?))
    }

    /// Deterministic variant of `flush_telemetry` evaluated at an explicit `now` timestamp.
    pub fn flush_telemetry_at(
        &mut self,
        now: SystemTime,
    ) -> Result<Option<TelemetryPruneReport>, String> {
        self.flush_shadows()?;
        let Some(ref mut tel) = self.telemetry else {
            return Ok(None);
        };
        Ok(Some(tel.flush_at(now)?))
    }

    /// Enforces `TelemetryPolicy` bounds immediately on the configured telemetry directory.
    pub fn enforce_telemetry_bounds_now(&self) -> Result<Option<TelemetryPruneReport>, String> {
        let Some(ref tel) = self.telemetry else {
            return Ok(None);
        };
        Ok(Some(enforce_telemetry_bounds_at_with_cas(
            tel.dir(),
            &self.telemetry_policy,
            SystemTime::now(),
            Some(tel.run_id()),
            Some(&self.cas_root),
        )?))
    }

    fn refresh_run_manifest(&self) -> Result<(), String> {
        if let Some(ref tel) = self.telemetry {
            let shadows_meta = self.shadows.manifests_json();
            let _ = tel.write_run_manifest(&shadows_meta, self.topology.as_ref())?;
        }
        Ok(())
    }

    pub fn summary(&self) -> ServeSummary {
        ServeSummary {
            spec_name: self.checked.name().to_string(),
            behavior_id: self.checked.behavior_id,
            receipt_id: self.receipt_id,
            kernel_id: self.kernel_id,
            total_events: self.total_events,
            accepted_events: self.accepted_events,
            rejected_events: self.rejected_events,
            capability_denials: self.capability_denials,
            effects_dispatched: self.effects_dispatched,
            durable_seq: self.seq,
            final_state: self.state.clone(),
            telemetry_dir: self.telemetry_dir.clone(),
            scrubber: self.scrubber.clone(),
        }
    }

    /// Parses one JSON event line into a structured `ParsedEvent`.
    fn parse_event_json(&self, val: &JsonValue) -> Result<ParsedEvent, String> {
        let _ = val
            .as_object()
            .ok_or_else(|| "event must be a JSON object".to_string())?;

        let cmd_by_num = match val.get("cmd") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                v.as_u64()
                    .ok_or_else(|| "event field 'cmd' must be a u64".to_string())?,
            ),
        };
        let mut handler_by_name: Option<String> = None;
        let cmd_by_name = match val.get("handler") {
            None | Some(JsonValue::Null) => None,
            Some(v) => {
                let name = v
                    .as_str()
                    .ok_or_else(|| "event field 'handler' must be a string".to_string())?;
                let h = self
                    .checked
                    .handlers()
                    .iter()
                    .find(|h| h.name == name)
                    .ok_or_else(|| {
                        format!(
                            "unknown handler '{name}' for spec '{}'",
                            self.checked.name()
                        )
                    })?;
                handler_by_name = Some(name.to_string());
                Some(h.cmd_id)
            }
        };

        let cmd = match (cmd_by_num, cmd_by_name) {
            (Some(c1), Some(c2)) if c1 != c2 => {
                return Err(format!(
                    "event specifies conflicting 'cmd' ({c1}) and 'handler' ({c2})"
                ));
            }
            (Some(c), _) | (_, Some(c)) => c,
            (None, None) => {
                return Err(
                    "event must specify either 'cmd' (u64) or 'handler' (string)".to_string(),
                );
            }
        };

        let mut args = [0u64; 3];
        if let Some(arr_val) = val.get("args")
            && !matches!(arr_val, JsonValue::Null)
        {
            let arr = arr_val
                .as_array()
                .ok_or_else(|| "event field 'args' must be an array of u64".to_string())?;
            if arr.len() > 3 {
                return Err(format!(
                    "event 'args' accepts at most 3 u64 values, got {}",
                    arr.len()
                ));
            }
            for (idx, item) in arr.iter().enumerate() {
                args[idx] = item
                    .as_u64()
                    .ok_or_else(|| format!("event args[{idx}] must be a u64"))?;
            }
        } else {
            for (idx, key) in ["a0", "a1", "a2"].iter().enumerate() {
                if let Some(v) = val.get(key)
                    && !matches!(v, JsonValue::Null)
                {
                    args[idx] = v
                        .as_u64()
                        .ok_or_else(|| format!("event field '{key}' must be a u64"))?;
                }
            }
        }

        let entropy_seed = match val.get("entropy_seed").or_else(|| val.get("seed")) {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                v.as_u64()
                    .ok_or_else(|| "event field 'entropy_seed' must be a u64".to_string())?,
            ),
        };

        Ok(ParsedEvent {
            cmd,
            args,
            handler_by_name,
            entropy_seed,
        })
    }

    /// Executes one event through the verified binary (and any attached `CAPTURE_ONLY` shadows),
    /// enforces capability gating, commits durable state atomically (`fsync` BEFORE effects),
    /// dispatches outbound effects/adapters in exact order, and writes scrubbed telemetry.
    pub fn process_event(&mut self, event_json: &JsonValue) -> Result<EventOutcome, String> {
        let ev = self.parse_event_json(event_json)?;
        self.process_command_inner(
            ev.cmd,
            ev.args,
            ev.handler_by_name.as_deref(),
            ev.entropy_seed,
        )
    }

    /// Executes one `(cmd, [a0, a1, a2])` event with atomic `durable_on_ack` semantics.
    pub fn process_command(&mut self, cmd: u64, args: [u64; 3]) -> Result<EventOutcome, String> {
        self.process_command_inner(cmd, args, None, None)
    }

    fn process_command_inner(
        &mut self,
        cmd: u64,
        args: [u64; 3],
        handler_by_name: Option<&str>,
        explicit_entropy_seed: Option<u64>,
    ) -> Result<EventOutcome, String> {
        let event_start = Instant::now();
        let pre_state = self.state.clone();
        let out_words = self.checked.lowered.state_word_count();
        let max_effects = self.checked.max_effects() as usize;
        let all_secret_indices = self.scrubber.secret_word_indices();

        let mut in_words = self.regions.assemble_in_base(out_words, &all_secret_indices)?;
        let exec_start = Instant::now();
        let (out_status, out_reply, next_regions, out_effects) =
            if !self.abi_secret_indices.is_empty() {
                let pub_words = out_words.saturating_sub(self.abi_secret_indices.len());
                let res = run_ext_machine_qemu(
                    &self.words,
                    &in_words,
                    cmd,
                    args,
                    pub_words,
                    self.abi_secret_indices.len(),
                    max_effects,
                    None,
                    false,
                );
                in_words.fill(0);
                let ext = res.map_err(|e| format!("verified binary execution failed: {e}"))?;
                let regs = ServeRunRegions::from_abi_split(
                    PublicOutSlice::new(ext.public_out),
                    OpaqueSecretBlob::from_raw_bytes(ext.secret_state_bytes),
                    out_words,
                    &self.abi_secret_indices,
                    &all_secret_indices,
                )?;
                (ext.status, ext.reply, regs, ext.effects)
            } else {
                let res = run_verified_binary(
                    &self.words,
                    &in_words,
                    ElfMode::Machine {
                        cmd,
                        args,
                        out_words,
                        max_effects,
                    },
                );
                in_words.fill(0);
                let VerifiedRunOutput::Machine(mut out) =
                    res.map_err(|e| format!("verified binary execution failed: {e}"))?
                else {
                    unreachable!("Machine mode always yields Machine output");
                };
                let regs = ServeRunRegions::split_state(&out.post_state, &all_secret_indices);
                if !all_secret_indices.is_empty() {
                    out.post_state.fill(0);
                }
                (out.status, out.reply, regs, out.effects)
            };
        let primary_exec_us = exec_start.elapsed().as_micros() as u64;

        self.total_events += 1;
        let event_seq = self.total_events;
        self.last_shadow_diffs.clear();
        self.last_adapter_receipts.clear();

        let (metric_cmd_id, handler_name, handler_arity) = self
            .checked
            .handlers()
            .iter()
            .find(|h| h.cmd_id == cmd)
            .map_or_else(
                || (UNKNOWN_HANDLER_CMD_ID, UNKNOWN_HANDLER_BUCKET.to_string(), 3usize),
                |h| (cmd, h.name.clone(), h.arg_count.min(3)),
            );
        let lookup_name = handler_by_name.or(if metric_cmd_id == UNKNOWN_HANDLER_CMD_ID {
            None
        } else {
            Some(handler_name.as_str())
        });

        // 1. Rejected transition (`status != 0`): assert atomic snapshot & zero effects, fail closed!
        if out_status != 0 {
            if !out_effects.is_empty() {
                return Err(format!(
                    "CONSTITUTIONAL VIOLATION: rejected command (status={}) emitted {} effect(s)",
                    out_status,
                    out_effects.len()
                ));
            }
            if next_regions.public_out != self.regions.public_out
                || !next_regions.secret_state.ct_eq(&self.regions.secret_state)
            {
                return Err(format!(
                    "CONSTITUTIONAL VIOLATION: rejected command (status={}) mutated state",
                    out_status
                ));
            }
            self.rejected_events += 1;
            let total_us = event_start.elapsed().as_micros() as u64;
            let outcome = EventOutcome::Rejected {
                durable_seq: self.seq,
            };
            self.finalize_shadows_and_telemetry_isolated(FinalizeEventCtx {
                event_seq,
                cmd,
                metric_cmd_id,
                args,
                handler_name: &handler_name,
                handler_by_name: lookup_name,
                handler_arity,
                explicit_entropy_seed,
                pre_state: &pre_state,
                primary_decision: "reject",
                primary_status: out_status,
                primary_reply: 0,
                primary_effects: Vec::new(),
                primary_exec_us,
                total_latency_us: total_us,
                fsync_us: 0,
                outbound_effects: 0,
                outcome_kind: HandlerOutcomeKind::Reject,
            });
            return Ok(outcome);
        }

        // 2a. Pass 1: validate EVERY emitted effect tag against declared `effect_decls` BEFORE
        //     checking capability allowlists so an unknown effect tag is never masked by an
        //     earlier capability denial.
        let effect_decls = self.checked.effect_decls();
        let mut resolved_ports: Vec<&EffectMeta> = Vec::with_capacity(out_effects.len());
        for rec in &out_effects {
            let port = effect_decls
                .iter()
                .find(|d| d.tag == rec.tag)
                .ok_or_else(|| {
                    format!(
                        "CONSTITUTIONAL VIOLATION: binary emitted unknown effect tag {} (not declared in '{}')",
                        rec.tag,
                        self.checked.name()
                    )
                })?;
            resolved_ports.push(port);
        }

        // 2b. Pass 2: enforce capability allowlist for every resolved effect port.
        for (rec, port) in out_effects.iter().zip(resolved_ports.iter()) {
            if let Err(reason) = self.manifest.check_effect(port, rec) {
                // Capability denied: DO NOT persist post_state and DO NOT dispatch ANY effects!
                self.capability_denials += 1;
                let total_us = event_start.elapsed().as_micros() as u64;
                let outcome = EventOutcome::CapabilityDenied {
                    denied_effect: port.name.clone(),
                    reason,
                    durable_seq: self.seq,
                };
                self.finalize_shadows_and_telemetry_isolated(FinalizeEventCtx {
                    event_seq,
                    cmd,
                    metric_cmd_id,
                    args,
                    handler_name: &handler_name,
                    handler_by_name: lookup_name,
                    handler_arity,
                    explicit_entropy_seed,
                    pre_state: &pre_state,
                    primary_decision: "capability_denied",
                    primary_status: out_status,
                    primary_reply: 0,
                    primary_effects: Vec::new(),
                    primary_exec_us,
                    total_latency_us: total_us,
                    fsync_us: 0,
                    outbound_effects: 0,
                    outcome_kind: HandlerOutcomeKind::CapabilityDenied,
                });
                return Ok(outcome);
            }
        }

        // 2c. Pass 2b: adapter dry-run preflight across ALL effects BEFORE seq increment,
        //     durable commit, or dispatching ANY external effect.
        let preflight_seq = self.seq.saturating_add(1);
        let mut preflight_effects = Vec::with_capacity(out_effects.len());
        for (idx, (rec, port)) in out_effects.iter().zip(resolved_ports.iter()).enumerate() {
            let raw_args = [rec.arg0, rec.arg1, rec.arg2];
            let arity = port.arity.min(3);
            let secret_arg_mask = self.scrubber.effect_secret_arg_mask(&port.name, arity);
            preflight_effects.push(DispatchedEffect {
                seq: preflight_seq,
                index: idx,
                tag: rec.tag,
                port: port.name.clone(),
                args: raw_args[..arity].to_vec(),
                secret_arg_mask,
            });
        }
        if let Err((denied_effect, reason)) = self
            .adapters
            .preflight_all(&preflight_effects, &self.manifest)
        {
            self.capability_denials += 1;
            let total_us = event_start.elapsed().as_micros() as u64;
            let outcome = EventOutcome::CapabilityDenied {
                denied_effect,
                reason,
                durable_seq: self.seq,
            };
            self.finalize_shadows_and_telemetry_isolated(FinalizeEventCtx {
                event_seq,
                cmd,
                metric_cmd_id,
                args,
                handler_name: &handler_name,
                handler_by_name: lookup_name,
                handler_arity,
                explicit_entropy_seed,
                pre_state: &pre_state,
                primary_decision: "capability_denied",
                primary_status: out_status,
                primary_reply: 0,
                primary_effects: Vec::new(),
                primary_exec_us,
                total_latency_us: total_us,
                fsync_us: 0,
                outbound_effects: 0,
                outcome_kind: HandlerOutcomeKind::CapabilityDenied,
            });
            return Ok(outcome);
        }

        let next_seq = self
            .seq
            .checked_add(1)
            .ok_or_else(|| "durable state sequence overflow".to_string())?;
        let pending_effects: Vec<DispatchedEffect> = preflight_effects
            .into_iter()
            .map(|mut e| {
                e.seq = next_seq;
                e
            })
            .collect();

        // 3a. Stage pending outbound effects into crash-safe transactional OutboxWal BEFORE
        //     committing `state_file`: if we crash before `state_file` fsync, startup discards
        //     `entry.seq > committed_seq`; if we crash AFTER `state_file` fsync, startup replays
        //     and drains the committed entry idempotently in strict FIFO order!
        let has_matching_adapter = pending_effects
            .iter()
            .any(|e| self.adapters.has_adapter_for_port(&e.port));
        let has_prior_pending = !self.pending_outbox_entries().is_empty();
        let needs_outbox_entry = !pending_effects.is_empty()
            && (self.out_log.is_some() || has_matching_adapter || has_prior_pending);
        if needs_outbox_entry {
            if let Some(wal) = self.outbox_wal.as_mut() {
                wal.upsert_entry(OutboxEntry {
                    seq: next_seq,
                    effects: pending_effects.clone(),
                    out_log_acked: self.out_log.is_none(),
                    adapter_acked_count: 0,
                    adapters_required: has_matching_adapter,
                });
            }
            if let Err(err) = self.save_outbox_wal() {
                if let Some(wal) = self.outbox_wal.as_mut() {
                    wal.remove_seq(next_seq);
                }
                return Err(err);
            }
        }

        // 3b. `durable_on_ack`: Atomically persist opaque `SECRET_STATE_BASE` (`0600`) and
        //     masked public durable words (`0600` + fsync + rename + dir_fsync)!
        let next_masked_state = next_regions.public_state_masked(out_words, &all_secret_indices);
        let fsync_start = Instant::now();
        let mut did_fsync = false;
        let secret_unchanged = next_regions.secret_state.ct_eq(&self.regions.secret_state);
        match (self.state_file.as_ref(), self.secret_state_file.as_ref()) {
            (Some(sf), Some(sp)) if !next_regions.secret_state.is_empty() => {
                let snapshot = DurableStateFile {
                    schema_version: 1,
                    behavior_id: self.checked.behavior_id,
                    seq: next_seq,
                    durable_words: extract_durable_words(
                        &next_masked_state,
                        self.checked.state_fields(),
                    ),
                };
                let res = if secret_unchanged && sp.exists() {
                    snapshot.save_atomic(sf)
                } else {
                    let state_bytes = snapshot.to_json().to_pretty_string().into_bytes();
                    atomic_write_private_pair(
                        sp,
                        next_regions.secret_state.raw_bytes(),
                        sf,
                        &state_bytes,
                    )
                    .map_err(|e| format!("atomic state/secret persistence failed: {e}"))
                };
                if let Err(err) = res {
                    if !self.regions.secret_state.is_empty() {
                        let _ = self.regions.secret_state.save_private_0600(sp);
                    }
                    if needs_outbox_entry && let Some(wal) = self.outbox_wal.as_mut() {
                        wal.remove_seq(next_seq);
                    }
                    return Err(err);
                }
                did_fsync = true;
            }
            (Some(sf), _) => {
                let snapshot = DurableStateFile {
                    schema_version: 1,
                    behavior_id: self.checked.behavior_id,
                    seq: next_seq,
                    durable_words: extract_durable_words(
                        &next_masked_state,
                        self.checked.state_fields(),
                    ),
                };
                if let Err(err) = snapshot.save_atomic(sf) {
                    if needs_outbox_entry && let Some(wal) = self.outbox_wal.as_mut() {
                        wal.remove_seq(next_seq);
                    }
                    return Err(err);
                }
                did_fsync = true;
            }
            (None, Some(sp)) if !next_regions.secret_state.is_empty() => {
                if !secret_unchanged || !sp.exists() {
                    let res = if needs_outbox_entry {
                        did_fsync = true;
                        next_regions.secret_state.save_private_0600(sp)
                    } else {
                        atomic_write_private_unsynced(sp, next_regions.secret_state.raw_bytes())
                            .map_err(|e| format!("SECRET_STATE_BASE persist failed: {e}"))
                    };
                    if let Err(err) = res {
                        if needs_outbox_entry && let Some(wal) = self.outbox_wal.as_mut() {
                            wal.remove_seq(next_seq);
                        }
                        return Err(err);
                    }
                }
            }
            (None, _) => {}
        }
        let fsync_us = if did_fsync {
            fsync_start.elapsed().as_micros() as u64
        } else {
            0
        };

        // 4. Commit in-memory regions after durable persistence succeeds.
        //    STRICT INVARIANT: from this line onward the transaction IS COMMITTED; post-commit
        //    outbox/adapter/log failures MUST NEVER convert this into `Err(...)` (pre-commit error)!
        self.regions = next_regions;
        self.state = next_masked_state;
        self.seq = next_seq;
        self.accepted_events += 1;

        // 5. Drain pending OutboxWal entries in STRICT FIFO `seq` order BEFORE dispatching this
        //    event's effects! Any post-commit dispatch failure leaves the entry checkpointed in
        //    `OutboxWal` and returns `EventOutcome::CommittedOutboxPending` (NEVER `Err`)!
        let mut outbox_pending_warning: Option<String> = None;
        let mut dispatched_for_this_tx: Vec<DispatchedEffect> = pending_effects.clone();
        if needs_outbox_entry {
            let drain_res = self.drain_outbox();
            let still_pending_entry = self
                .outbox_wal
                .as_ref()
                .and_then(|wal| wal.entries.iter().find(|e| e.seq == next_seq))
                .cloned();
            if let Some(entry) = still_pending_entry {
                dispatched_for_this_tx = if entry.adapters_required {
                    entry.effects[..entry.adapter_acked_count.min(entry.effects.len())].to_vec()
                } else if entry.out_log_acked {
                    entry.effects.clone()
                } else {
                    Vec::new()
                };
                let reason = match drain_res {
                    Err(e) => e,
                    Ok(_) => "prior outbox WAL entry is still pending; effects queued in strict FIFO order".to_string(),
                };
                outbox_pending_warning = Some(format!(
                    "transaction committed at durable_seq={}, but outbound effect delivery is pending in OutboxWal: {reason}",
                    self.seq
                ));
            }
        } else {
            // Best-effort drain of any prior pending outbox entries even when this event emitted 0 effects.
            if has_prior_pending {
                let _ = self.drain_outbox();
            }
            if !pending_effects.is_empty() {
                self.effects_dispatched += pending_effects.len() as u64;
            }
        }

        let total_us = event_start.elapsed().as_micros() as u64;
        let captured_primary_effects = shadow::resolve_captured_effects(&self.checked, &out_effects);
        let outbound_count = pending_effects.len() as u64;
        let reply_is_secret = self.scrubber.is_secret_reply(cmd, &handler_name);
        let public_reply = if reply_is_secret { 0 } else { out_reply };
        let public_effects: Vec<DispatchedEffect> = pending_effects
            .iter()
            .map(|e| e.redacted_public_copy(e.secret_arg_mask))
            .collect();
        let public_dispatched: Vec<DispatchedEffect> = dispatched_for_this_tx
            .iter()
            .map(|e| e.redacted_public_copy(e.secret_arg_mask))
            .collect();
        let (primary_decision, outcome) = match outbox_pending_warning {
            Some(warning) => (
                "committed_outbox_pending",
                EventOutcome::CommittedOutboxPending {
                    reply: public_reply,
                    reply_redacted: reply_is_secret,
                    durable_seq: self.seq,
                    effects: public_effects,
                    dispatched_effects: public_dispatched,
                    pending_outbox_entries: self.pending_outbox_entries().len(),
                    warning,
                },
            ),
            None => (
                "ok",
                EventOutcome::Accepted {
                    reply: public_reply,
                    reply_redacted: reply_is_secret,
                    durable_seq: self.seq,
                    effects: public_effects,
                },
            ),
        };

        // 6. Enqueue non-blocking async `CAPTURE_ONLY` shadows & record batched scrubbed telemetry
        //    STRICTLY isolated from transaction commit status!
        self.finalize_shadows_and_telemetry_isolated(FinalizeEventCtx {
            event_seq,
            cmd,
            metric_cmd_id,
            args,
            handler_name: &handler_name,
            handler_by_name: lookup_name,
            handler_arity,
            explicit_entropy_seed,
            pre_state: &pre_state,
            primary_decision,
            primary_status: out_status,
            primary_reply: public_reply,
            primary_effects: captured_primary_effects,
            primary_exec_us,
            total_latency_us: total_us,
            fsync_us,
            outbound_effects: outbound_count,
            outcome_kind: HandlerOutcomeKind::Ok,
        });

        Ok(outcome)
    }

    /// Runs post-commit shadow enqueue & telemetry recording while guaranteeing post-commit
    /// telemetry sink/IO errors NEVER convert a committed transaction into `Err`/`status: "error"`.
    fn finalize_shadows_and_telemetry_isolated(&mut self, ctx: FinalizeEventCtx<'_>) {
        if let Err(err) = self.finalize_shadows_and_telemetry(ctx) {
            self.record_telemetry_error(err);
        }
    }

    fn finalize_shadows_and_telemetry(&mut self, ctx: FinalizeEventCtx<'_>) -> Result<(), String> {
        let run_id_owned = self
            .telemetry
            .as_ref()
            .map_or_else(|| "no_telemetry".to_string(), |t| t.run_id().to_string());

        let has_shadows = self.shadow_worker.is_some();
        if has_shadows {
            // Drain any already-finished shadow jobs without blocking primary.
            self.drain_ready_shadows();

            let job = OwnedShadowStepJob {
                run_id: run_id_owned.clone(),
                event_seq: ctx.event_seq,
                handler_name: ctx.handler_name.to_string(),
                handler_by_name: ctx.handler_by_name.map(ToOwned::to_owned),
                handler_arity: ctx.handler_arity,
                cmd: ctx.cmd,
                args: ctx.args,
                explicit_entropy_seed: ctx.explicit_entropy_seed,
                primary_checked: Arc::clone(&self.checked),
                primary_receipt_id: self.receipt_id,
                primary_decision: ctx.primary_decision.to_string(),
                primary_status: ctx.primary_status,
                primary_reply: ctx.primary_reply,
                primary_durable_seq: self.seq,
                primary_pre_state: ctx.pre_state.to_vec(),
                primary_post_state: self.state.clone(),
                primary_effects: ctx.primary_effects.clone(),
                primary_latency_us: ctx.primary_exec_us,
                primary_headroom: self.headroom,
                primary_scrubber: self.scrubber.clone(),
                outcome_kind: ctx.outcome_kind,
            };
            if let Some(ref worker) = self.shadow_worker {
                let _ = worker.try_enqueue(job);
            }
        }

        let Some(ref mut tel) = self.telemetry else {
            return Ok(());
        };

        tel.record_handler_event(
            ctx.metric_cmd_id,
            ctx.handler_name,
            ctx.outcome_kind,
            ctx.total_latency_us,
            ctx.fsync_us,
            ctx.outbound_effects,
        );

        let mut captured_replay_hex: Option<String> = None;
        if !has_shadows {
            let rejected_or_denied = !matches!(ctx.outcome_kind, HandlerOutcomeKind::Ok);
            if tel.policy().replays.should_capture(false, rejected_or_denied) {
                let replay_slice = build_content_addressed_replay_slice(
                    &self.checked,
                    self.receipt_id,
                    self.kernel_id,
                    self.seq,
                    &self.state,
                    ctx.pre_state,
                    ctx.cmd,
                    ctx.handler_name,
                    ctx.handler_arity,
                    ctx.args,
                    ctx.explicit_entropy_seed,
                    ctx.primary_decision,
                    ctx.primary_status,
                    ctx.primary_reply,
                    &ctx.primary_effects,
                    &[],
                    false,
                    &self.scrubber,
                );
                let dig = tel.write_replay_slice(&replay_slice)?;
                captured_replay_hex = Some(dig.to_hex());
            }
        }

        // Emit real per-event `events.zst` record for `wrela obs diff-shadow --primary-run/--shadow-run`!
        let run_event_rec = build_per_event_record(
            &run_id_owned,
            ctx.event_seq,
            &self.checked,
            ctx.cmd,
            ctx.handler_name,
            ctx.primary_decision,
            ctx.primary_status,
            ctx.primary_reply,
            self.seq,
            &ctx.primary_effects,
            &self.state,
            ctx.total_latency_us,
            ctx.fsync_us,
            &self.headroom,
            captured_replay_hex.as_deref(),
            &self.scrubber,
        );
        tel.record_run_event(&run_event_rec);
        let _ = tel.maybe_flush_batch()?;
        Ok(())
    }

    fn apply_completed_shadow_job(&mut self, completed: CompletedShadowJob) -> Result<(), String> {
        let CompletedShadowJob {
            job,
            mut output,
            mirrors,
        } = completed;
        self.shadows.apply_mirrors(mirrors);

        let mut union_scrubber = job.primary_scrubber.clone();
        for inst in self.shadows.instances() {
            union_scrubber = union_scrubber.merge(inst.scrubber());
        }

        // Write content-addressed replay slice FIRST so every `ShadowDiffRecord` in
        // `shadow_diffs.zst` carries a real non-empty `replay_digest` pointer!
        let mut replay_digest_hex: Option<String> = None;
        if let Some(ref mut tel) = self.telemetry {
            let rejected_or_denied = !matches!(job.outcome_kind, HandlerOutcomeKind::Ok);
            if tel
                .policy()
                .replays
                .should_capture(output.any_diverged, rejected_or_denied)
            {
                let replay_slice = build_content_addressed_replay_slice(
                    &job.primary_checked,
                    job.primary_receipt_id,
                    self.kernel_id,
                    job.primary_durable_seq,
                    &job.primary_post_state,
                    &job.primary_pre_state,
                    job.cmd,
                    &job.handler_name,
                    job.handler_arity,
                    job.args,
                    job.explicit_entropy_seed,
                    &job.primary_decision,
                    job.primary_status,
                    job.primary_reply,
                    &job.primary_effects,
                    &output.scrubbed_outcomes,
                    output.any_diverged,
                    &union_scrubber,
                );
                let dig = tel.write_replay_slice(&replay_slice)?;
                replay_digest_hex = Some(dig.to_hex());
            }
        }

        if let Some(ref dig_hex) = replay_digest_hex {
            for diff in &mut output.diffs {
                diff.replay_digest = Some(dig_hex.clone());
            }
        }

        self.last_shadow_diffs = output.diffs.clone();
        self.all_shadow_diffs.extend(output.diffs.iter().cloned());
        if self.all_shadow_diffs.len() > MAX_IN_MEMORY_TELEMETRY_RECORDS {
            let excess = self.all_shadow_diffs.len() - MAX_IN_MEMORY_TELEMETRY_RECORDS;
            self.all_shadow_diffs.drain(0..excess);
        }

        if let Some(ref mut tel) = self.telemetry {
            let diff_jsons: Vec<JsonValue> = output
                .diffs
                .iter()
                .map(|d| d.to_json(&union_scrubber))
                .collect();
            tel.record_shadow_diffs(&diff_jsons);
            let _ = tel.maybe_flush_batch()?;
        }

        Ok(())
    }

    /// Streams an NDJSON file of event lines via `BufReader` (never reading the entire file
    /// into RAM), stopping early if `max_events` is hit, and flushes all async shadows cleanly
    /// on completion so batch runs are 100% deterministic.
    pub fn run_events_file(
        &mut self,
        events_path: &Path,
        max_events: Option<u64>,
    ) -> Result<Vec<JsonValue>, String> {
        let _ = reject_symlink_or_non_regular(events_path, "--events")?;
        let file = File::open(events_path)
            .map_err(|e| format!("failed to open --events {}: {e}", events_path.display()))?;
        let mut reader = BufReader::new(file);
        let mut responses = Vec::new();
        let mut buf: Vec<u8> = Vec::new();
        let mut line_no = 0usize;

        loop {
            if max_events.is_some_and(|limit| self.total_events >= limit) {
                break;
            }
            buf.clear();
            let n = reader
                .by_ref()
                .take((MAX_EVENTS_LINE_BYTES as u64) + 1)
                .read_until(b'\n', &mut buf)
                .map_err(|e| {
                    format!(
                        "failed to read --events {} line {}: {e}",
                        events_path.display(),
                        line_no + 1
                    )
                })?;
            if n == 0 {
                break;
            }
            line_no += 1;
            if buf.len() > MAX_EVENTS_LINE_BYTES {
                return Err(format!(
                    "--events {} line {line_no} exceeds maximum line length ({MAX_EVENTS_LINE_BYTES} bytes)",
                    events_path.display()
                ));
            }
            let raw_line = std::str::from_utf8(&buf).map_err(|e| {
                format!(
                    "invalid UTF-8 at --events {} line {line_no}: {e}",
                    events_path.display()
                )
            })?;
            let line = raw_line.trim();
            if line.is_empty() {
                continue;
            }
            let val = parse_json(line).map_err(|e| {
                format!(
                    "malformed JSON event at {} line {line_no}: {e}",
                    events_path.display()
                )
            })?;
            let outcome = self.process_event(&val)?;
            responses.push(outcome.to_json());
        }

        // Deterministically wait for all in-flight shadows to complete on batch file completion.
        if let Err(err) = self.flush_shadows() {
            self.record_telemetry_error(err);
        }
        Ok(responses)
    }

    /// Serves newline-delimited JSON event lines over a loopback-only `TcpListener` using
    /// bounded concurrent worker threads (max `MAX_CONCURRENT_TCP_CONNECTIONS = 16` active
    /// connections), strict `TCP_LINE_READ_TIMEOUT` (500ms per line) mitigating Slowloris DoS,
    /// and `MAX_TCP_LINE_BYTES` (64 KiB) max line length.
    /// Calls `on_listening(local_addr)` immediately after binding so callers/CLI can emit
    /// `LISTENING <addr>` before accepting the first connection.
    pub fn run_tcp_server<F>(
        &mut self,
        bind_addr: SocketAddr,
        max_events: Option<u64>,
        on_listening: F,
    ) -> Result<(), String>
    where
        F: FnOnce(SocketAddr) -> Result<(), String>,
    {
        let validated_addr = self.manifest.validate_tcp_bind(&bind_addr.to_string())?;
        let listener = TcpListener::bind(validated_addr)
            .map_err(|e| format!("failed to bind loopback TCP listener on {validated_addr}: {e}"))?;
        let local_addr = listener
            .local_addr()
            .map_err(|e| format!("failed to read bound TCP local_addr: {e}"))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("failed to set TCP listener nonblocking: {e}"))?;
        on_listening(local_addr)?;

        let stop_flag = Arc::new(AtomicBool::new(false));
        let active_conns = Arc::new(AtomicUsize::new(0));
        let runtime_mutex = Mutex::new(self);

        thread::scope(|scope| {
            while !stop_flag.load(Ordering::Acquire) {
                if let Ok(rt) = runtime_mutex.lock()
                    && max_events.is_some_and(|limit| rt.total_events >= limit)
                {
                    stop_flag.store(true, Ordering::Release);
                    break;
                }

                match listener.accept() {
                    Ok((stream, _peer)) => {
                        if !try_acquire_conn_slot(&active_conns, MAX_CONCURRENT_TCP_CONNECTIONS) {
                            let mut rejected = stream;
                            let _ = rejected.set_write_timeout(Some(TCP_LINE_READ_TIMEOUT));
                            let err_json = JsonValue::object(vec![
                                ("status", JsonValue::from("error")),
                                (
                                    "error",
                                    JsonValue::Str(format!(
                                        "too many concurrent TCP connections (max {MAX_CONCURRENT_TCP_CONNECTIONS})"
                                    )),
                                ),
                            ]);
                            let _ = write_tcp_json_line(&mut rejected, &err_json);
                            continue;
                        }
                        let stop_c = Arc::clone(&stop_flag);
                        let active_c = Arc::clone(&active_conns);
                        let rt_ref = &runtime_mutex;
                        scope.spawn(move || {
                            struct ConnSlotGuard(Arc<AtomicUsize>);
                            impl Drop for ConnSlotGuard {
                                fn drop(&mut self) {
                                    self.0.fetch_sub(1, Ordering::AcqRel);
                                }
                            }
                            let _guard = ConnSlotGuard(active_c);
                            if let Err(e) = handle_tcp_connection_concurrent(
                                stream,
                                rt_ref,
                                max_events,
                                &stop_c,
                            ) {
                                eprintln!("wrela serve TCP client dropped on {local_addr}: {e}");
                            }
                        });
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(e) => {
                        eprintln!("wrela serve TCP accept error on {local_addr}: {e}");
                        thread::sleep(Duration::from_millis(10));
                    }
                }
            }
        });

        if let Ok(rt) = runtime_mutex.into_inner()
            && let Err(err) = rt.flush_shadows()
        {
            rt.record_telemetry_error(err);
        }
        Ok(())
    }
}

impl Drop for ServeRuntime {
    fn drop(&mut self) {
        let _ = self.flush_shadows();
        if self
            .telemetry
            .as_ref()
            .is_some_and(TelemetryWriter::has_dirty_events)
            && let Some(ref mut tel) = self.telemetry
        {
            let _ = tel.flush();
        }
    }
}

fn try_acquire_conn_slot(counter: &AtomicUsize, max_conns: usize) -> bool {
    let mut cur = counter.load(Ordering::Acquire);
    while cur < max_conns {
        match counter.compare_exchange_weak(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => return true,
            Err(next) => cur = next,
        }
    }
    false
}

fn read_tcp_line_with_deadline(
    reader: &mut BufReader<TcpStream>,
    buf: &mut Vec<u8>,
    max_bytes: usize,
    deadline: Duration,
    stop_flag: &AtomicBool,
) -> Result<usize, String> {
    buf.clear();
    let started = Instant::now();
    loop {
        if stop_flag.load(Ordering::Acquire) {
            return Ok(0);
        }
        let remaining_cap = (max_bytes + 1).saturating_sub(buf.len());
        if remaining_cap == 0 {
            return Ok(buf.len());
        }
        match reader
            .by_ref()
            .take(remaining_cap as u64)
            .read_until(b'\n', buf)
        {
            Ok(0) => return Ok(buf.len()),
            Ok(_) => {
                if buf.ends_with(b"\n") || buf.len() > max_bytes {
                    return Ok(buf.len());
                }
                if started.elapsed() >= deadline {
                    return Err(format!(
                        "TCP line read timed out after {}ms",
                        deadline.as_millis()
                    ));
                }
            }
            Err(e) if e.kind() == ErrorKind::WouldBlock || e.kind() == ErrorKind::TimedOut => {
                if stop_flag.load(Ordering::Acquire) {
                    return Ok(0);
                }
                if started.elapsed() >= deadline {
                    return Err(format!(
                        "TCP line read timed out after {}ms",
                        deadline.as_millis()
                    ));
                }
            }
            Err(e) => return Err(format!("TCP read error: {e}")),
        }
    }
}

fn handle_tcp_connection_concurrent(
    stream: TcpStream,
    runtime_mutex: &Mutex<&mut ServeRuntime>,
    max_events: Option<u64>,
    stop_flag: &AtomicBool,
) -> Result<(), String> {
    stream
        .set_nonblocking(false)
        .map_err(|e| format!("failed to set TCP blocking mode: {e}"))?;
    stream
        .set_read_timeout(Some(TCP_POLL_SLICE))
        .map_err(|e| format!("failed to set TCP read timeout: {e}"))?;
    stream
        .set_write_timeout(Some(TCP_LINE_READ_TIMEOUT))
        .map_err(|e| format!("failed to set TCP write timeout: {e}"))?;
    let mut writer = stream
        .try_clone()
        .map_err(|e| format!("failed to clone TCP stream: {e}"))?;
    let mut reader = BufReader::new(stream);
    let mut buf: Vec<u8> = Vec::new();
    let mut consecutive_blank_lines: usize = 0;
    let mut last_valid_event_at = Instant::now();

    loop {
        if stop_flag.load(Ordering::Acquire) {
            break;
        }
        let elapsed_without_valid = last_valid_event_at.elapsed();
        if elapsed_without_valid >= TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT {
            let seq = runtime_mutex.lock().map(|rt| rt.seq).unwrap_or(0);
            let err_json = JsonValue::object(vec![
                ("status", JsonValue::from("error")),
                (
                    "error",
                    JsonValue::Str(format!(
                        "TCP connection closed: idle without valid event for {}ms",
                        TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT.as_millis()
                    )),
                ),
                ("durable_seq", JsonValue::Uint(seq)),
            ]);
            let _ = write_tcp_json_line(&mut writer, &err_json);
            break;
        }
        let line_deadline = TCP_LINE_READ_TIMEOUT
            .min(TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT.saturating_sub(elapsed_without_valid));
        let n = read_tcp_line_with_deadline(
            &mut reader,
            &mut buf,
            MAX_TCP_LINE_BYTES,
            line_deadline,
            stop_flag,
        )?;
        if n == 0 {
            break;
        }
        if buf.len() > MAX_TCP_LINE_BYTES {
            let seq = runtime_mutex.lock().map(|rt| rt.seq).unwrap_or(0);
            let err_json = JsonValue::object(vec![
                ("status", JsonValue::from("error")),
                (
                    "error",
                    JsonValue::Str(format!(
                        "TCP event line exceeds maximum allowed size ({MAX_TCP_LINE_BYTES} bytes)"
                    )),
                ),
                ("durable_seq", JsonValue::Uint(seq)),
            ]);
            let _ = write_tcp_json_line(&mut writer, &err_json);
            break;
        }
        let line_str = match std::str::from_utf8(&buf) {
            Ok(s) => s,
            Err(e) => {
                let seq = runtime_mutex.lock().map(|rt| rt.seq).unwrap_or(0);
                let err_json = JsonValue::object(vec![
                    ("status", JsonValue::from("error")),
                    (
                        "error",
                        JsonValue::Str(format!("invalid UTF-8 in TCP event line: {e}")),
                    ),
                    ("durable_seq", JsonValue::Uint(seq)),
                ]);
                write_tcp_json_line(&mut writer, &err_json)?;
                if !buf.ends_with(b"\n") {
                    break;
                }
                continue;
            }
        };
        let trimmed = line_str.trim();
        if trimmed.is_empty() {
            consecutive_blank_lines += 1;
            if consecutive_blank_lines > MAX_CONSECUTIVE_BLANK_LINES {
                let seq = runtime_mutex.lock().map(|rt| rt.seq).unwrap_or(0);
                let err_json = JsonValue::object(vec![
                    ("status", JsonValue::from("error")),
                    (
                        "error",
                        JsonValue::Str(format!(
                            "TCP connection closed: exceeded maximum consecutive blank lines ({MAX_CONSECUTIVE_BLANK_LINES})"
                        )),
                    ),
                    ("durable_seq", JsonValue::Uint(seq)),
                ]);
                let _ = write_tcp_json_line(&mut writer, &err_json);
                break;
            }
            if last_valid_event_at.elapsed() >= TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT {
                let seq = runtime_mutex.lock().map(|rt| rt.seq).unwrap_or(0);
                let err_json = JsonValue::object(vec![
                    ("status", JsonValue::from("error")),
                    (
                        "error",
                        JsonValue::Str(format!(
                            "TCP connection closed: idle without valid event for {}ms",
                            TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT.as_millis()
                        )),
                    ),
                    ("durable_seq", JsonValue::Uint(seq)),
                ]);
                let _ = write_tcp_json_line(&mut writer, &err_json);
                break;
            }
            continue;
        }

        let (reply_json, valid_event, reached_limit) = {
            let mut rt = runtime_mutex
                .lock()
                .map_err(|_| "runtime mutex poisoned".to_string())?;
            if max_events.is_some_and(|limit| rt.total_events >= limit) {
                stop_flag.store(true, Ordering::Release);
                break;
            }
            let (reply, valid) = match parse_json(trimmed) {
                Ok(val) => match rt.process_event(&val) {
                    Ok(outcome) => (outcome.to_json(), true),
                    Err(err) => (
                        JsonValue::object(vec![
                            ("status", JsonValue::from("error")),
                            ("error", JsonValue::Str(err)),
                            ("durable_seq", JsonValue::Uint(rt.seq)),
                        ]),
                        false,
                    ),
                },
                Err(err) => (
                    JsonValue::object(vec![
                        ("status", JsonValue::from("error")),
                        ("error", JsonValue::Str(format!("malformed JSON event: {err}"))),
                        ("durable_seq", JsonValue::Uint(rt.seq)),
                    ]),
                    false,
                ),
            };
            let hit = max_events.is_some_and(|limit| rt.total_events >= limit);
            if hit {
                stop_flag.store(true, Ordering::Release);
            }
            (reply, valid, hit)
        };
        if valid_event {
            consecutive_blank_lines = 0;
            last_valid_event_at = Instant::now();
        }

        write_tcp_json_line(&mut writer, &reply_json)?;
        if reached_limit {
            break;
        }
    }
    Ok(())
}

fn write_tcp_json_line(writer: &mut TcpStream, reply_json: &JsonValue) -> Result<(), String> {
    let reply_line = format!("{}\n", reply_json.to_canonical_string());
    writer
        .write_all(reply_line.as_bytes())
        .map_err(|e| format!("TCP write error: {e}"))?;
    writer
        .flush()
        .map_err(|e| format!("TCP flush error: {e}"))?;
    Ok(())
}

pub(crate) fn reject_symlink_or_non_regular(path: &Path, label: &str) -> Result<bool, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink for {label} {}",
                    path.display()
                ));
            }
            if !meta.file_type().is_file() {
                return Err(format!(
                    "refusing non-regular file for {label} {}",
                    path.display()
                ));
            }
            Ok(true)
        }
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!(
            "failed to inspect {label} {}: {e}",
            path.display()
        )),
    }
}

fn validate_serve_file_path(
    path: &Path,
    label: &str,
    cas_root: &Path,
) -> Result<(PathBuf, bool), String> {
    if path.as_os_str().is_empty() || path.file_name().is_none() {
        return Err(format!(
            "invalid {label} path '{}' (must be a regular file path)",
            path.display()
        ));
    }
    let exists = reject_symlink_or_non_regular(path, label)?;
    let canon_path = reject_path_overlapping_cas(path, label, cas_root, false)?;
    Ok((canon_path, exists))
}

fn validate_serve_dir_path(
    path: &Path,
    label: &str,
    cas_root: &Path,
) -> Result<PathBuf, String> {
    if path.as_os_str().is_empty() {
        return Err(format!("invalid empty {label} path"));
    }
    validate_telemetry_tree(path, Some(cas_root))?;
    reject_path_overlapping_cas(path, label, cas_root, true)
}

fn open_effect_log_for_append(path: &Path) -> Result<File, String> {
    let _ = reject_symlink_or_non_regular(path, "--out-log")?;
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create parent dir for --out-log {}: {e}",
                path.display()
            )
        })?;
    }
    let mut opts = OpenOptions::new();
    opts.create(true).append(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let file = opts
        .open(path)
        .map_err(|e| format!("failed to open --out-log {}: {e}", path.display()))?;
    #[cfg(unix)]
    let _ = file.set_permissions(fs::Permissions::from_mode(0o600));
    let meta = file
        .metadata()
        .map_err(|e| format!("failed to stat --out-log {}: {e}", path.display()))?;
    if !meta.file_type().is_file() {
        return Err(format!(
            "refusing non-regular file for --out-log {}",
            path.display()
        ));
    }
    Ok(file)
}

fn read_existing_out_log_keys(path: &Path) -> Result<BTreeSet<(u64, usize)>, String> {
    if !reject_symlink_or_non_regular(path, "--out-log")? {
        return Ok(BTreeSet::new());
    }
    let file = File::open(path)
        .map_err(|e| format!("failed to read --out-log {}: {e}", path.display()))?;
    let reader = BufReader::new(file);
    let mut keys = BTreeSet::new();
    for line_res in reader.lines() {
        let Ok(line) = line_res else {
            break;
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(val) = parse_json(trimmed)
            && let (Some(seq), Some(idx)) = (
                val.get("seq").and_then(JsonValue::as_u64),
                val.get("index").and_then(JsonValue::as_u64),
            )
            && let Ok(idx_u) = usize::try_from(idx)
        {
            keys.insert((seq, idx_u));
        }
    }
    Ok(keys)
}

fn append_effect_log_scrubbed(
    path: &Path,
    effects: &[DispatchedEffect],
    scrubber: &SecretScrubber,
) -> Result<(), String> {
    let mut file = open_effect_log_for_append(path)?;
    for eff in effects {
        let line = format!("{}\n", eff.to_json_scrubbed(scrubber).to_canonical_string());
        file.write_all(line.as_bytes())
            .map_err(|e| format!("failed to write --out-log {}: {e}", path.display()))?;
    }
    file.sync_all()
        .map_err(|e| format!("failed to fsync --out-log {}: {e}", path.display()))?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn build_content_addressed_replay_slice(
    checked: &CheckedSpec,
    receipt_id: Digest,
    kernel_id: CoreKernelId,
    durable_seq: u64,
    post_state: &[u64],
    pre_state: &[u64],
    cmd: u64,
    handler_name: &str,
    handler_arity: usize,
    args: [u64; 3],
    explicit_entropy_seed: Option<u64>,
    primary_decision: &str,
    primary_status: u64,
    primary_reply: u64,
    primary_effects: &[CapturedEffect],
    shadow_outcomes: &[JsonValue],
    any_diverged: bool,
    scrubber: &SecretScrubber,
) -> JsonValue {
    // Deterministic content-addressed payload: NO `timestamp_unix_secs` and NO `event_seq` in
    // fallback seed derivation so identical replay slices deduplicate to the exact same SHA-256!
    // H-2: Zero out every secret handler argument BEFORE hashing into `entropy_seed` so
    // replay slice seeds NEVER leak secret argument values via brute-forceable preimages!
    let mut scrubbed_seed_args = args;
    for (idx, slot) in scrubbed_seed_args.iter_mut().enumerate() {
        if scrubber.is_secret_handler_arg_for(cmd, handler_name, idx) {
            *slot = 0;
        }
    }
    let entropy_seed = explicit_entropy_seed.unwrap_or_else(|| {
        derive_deterministic_seed(checked.behavior_id, cmd, scrubbed_seed_args)
    });
    let redacted_word_indices: Vec<JsonValue> = (0..pre_state.len())
        .filter(|&idx| scrubber.is_secret_word(idx))
        .map(JsonValue::from)
        .collect();
    let redacted_arg_indices: Vec<JsonValue> = scrubber
        .redacted_arg_indices_for_handler(cmd, handler_name, handler_arity)
        .into_iter()
        .map(JsonValue::from)
        .collect();
    let scrubbed_args =
        scrubber.scrub_event_args_for_handler(cmd, handler_name, &args, handler_arity);
    let primary_outcome = JsonValue::object(vec![
        ("decision", JsonValue::from(primary_decision)),
        ("status", JsonValue::Uint(primary_status)),
        ("reply", scrubber.scrub_reply(cmd, handler_name, primary_reply)),
        ("durable_seq", JsonValue::Uint(durable_seq)),
        (
            "effects",
            JsonValue::Array(
                primary_effects
                    .iter()
                    .map(|e| e.to_json_scrubbed(scrubber))
                    .collect(),
            ),
        ),
        ("post_state", scrubber.scrub_state_slice(post_state)),
    ]);
    JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("spec_name", JsonValue::from(checked.name())),
        ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
        ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
        ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
        ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
        ("entropy_seed", JsonValue::Uint(entropy_seed)),
        ("steps", JsonValue::Uint(1)),
        ("pre_state", scrubber.scrub_state_slice(pre_state)),
        (
            "events",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd", JsonValue::Uint(cmd)),
                ("handler", JsonValue::from(handler_name)),
                ("args", scrubbed_args),
                ("recorded", primary_outcome.clone()),
            ])]),
        ),
        ("primary_outcome", primary_outcome),
        ("shadow_outcomes", JsonValue::Array(shadow_outcomes.to_vec())),
        ("diverged", JsonValue::Bool(any_diverged)),
        ("redacted_word_indices", JsonValue::Array(redacted_word_indices)),
        ("redacted_arg_indices", JsonValue::Array(redacted_arg_indices)),
    ])
}

#[allow(clippy::too_many_arguments)]
fn build_per_event_record(
    run_id: &str,
    event_seq: u64,
    checked: &CheckedSpec,
    cmd: u64,
    handler_name: &str,
    decision: &str,
    status: u64,
    reply: u64,
    durable_seq: u64,
    effects: &[CapturedEffect],
    post_state: &[u64],
    latency_us: u64,
    fsync_us: u64,
    headroom: &CostHeadroom,
    replay_digest: Option<&str>,
    scrubber: &SecretScrubber,
) -> JsonValue {
    JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("run_id", JsonValue::from(run_id)),
        ("event_seq", JsonValue::Uint(event_seq)),
        ("timestamp_unix_secs", JsonValue::Uint(telemetry::unix_now_secs())),
        ("spec", JsonValue::from(checked.name())),
        ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
        ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
        ("cmd", JsonValue::Uint(cmd)),
        ("handler", JsonValue::from(handler_name)),
        ("decision", JsonValue::from(decision)),
        ("status", JsonValue::Uint(status)),
        ("reply", scrubber.scrub_reply(cmd, handler_name, reply)),
        ("durable_seq", JsonValue::Uint(durable_seq)),
        (
            "effects",
            JsonValue::Array(effects.iter().map(|e| e.to_json_scrubbed(scrubber)).collect()),
        ),
        ("post_state", scrubber.scrub_state_slice(post_state)),
        ("latency_us", JsonValue::Uint(latency_us)),
        ("fsync_us", JsonValue::Uint(fsync_us)),
        ("cost_headroom", headroom.to_json()),
        (
            "replay_digest",
            match replay_digest {
                Some(d) => JsonValue::from(d),
                None => JsonValue::Null,
            },
        ),
    ])
}

struct ParsedEvent {
    cmd: u64,
    args: [u64; 3],
    handler_by_name: Option<String>,
    entropy_seed: Option<u64>,
}

struct FinalizeEventCtx<'a> {
    event_seq: u64,
    cmd: u64,
    metric_cmd_id: u64,
    args: [u64; 3],
    handler_name: &'a str,
    handler_by_name: Option<&'a str>,
    handler_arity: usize,
    explicit_entropy_seed: Option<u64>,
    pre_state: &'a [u64],
    primary_decision: &'a str,
    primary_status: u64,
    primary_reply: u64,
    primary_effects: Vec<CapturedEffect>,
    primary_exec_us: u64,
    total_latency_us: u64,
    fsync_us: u64,
    outbound_effects: u64,
    outcome_kind: HandlerOutcomeKind,
}

/// Derives a deterministic fallback replay seed from `(behavior_id, cmd, scrubbed_args)`.
/// Callers MUST zero every secret handler argument before calling this function.
fn derive_deterministic_seed(
    behavior_id: BehaviorId,
    cmd: u64,
    scrubbed_args: [u64; 3],
) -> u64 {
    let mut h = Hasher::new();
    h.update_domain("wrela.serve.replay_seed.v1");
    h.update_len_prefixed(behavior_id.as_bytes());
    h.update_len_prefixed(&cmd.to_le_bytes());
    for a in scrubbed_args {
        h.update_len_prefixed(&a.to_le_bytes());
    }
    let dig = h.finalize();
    let b = dig.as_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}
