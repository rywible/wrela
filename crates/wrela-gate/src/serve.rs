//! Phase 2B audited host runtime (`wrela serve`) enforcing:
//! - verified-only binary loading from `.cas/verified/heads/app/<behavior_id>`,
//! - strict JSON capability allowlists (`CapabilityManifest`),
//! - atomic `durable_on_ack` persistence (`write + fsync + rename + dir_fsync` strictly BEFORE
//!   outbound effect dispatch),
//! - durable vs ephemeral state field separation across restarts,
//! - fail-closed atomic rollback on rejected transitions and capability denials, and
//! - NDJSON batch streams (`--events`) and loopback-only TCP serving (`--tcp 127.0.0.1:0`).
//!
//! INCLUDED in `kernel_id` because it enforces the host-side `durable_on_ack` and capability TCB.

use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::time::Duration;

use wrela_spec::{
    ArithOp, BehaviorId, CheckedSpec, CmpOp, Durability, EffectMeta, LoweredMachineSpec,
    LoweredSpec, MAX_ARRAY_LEN, MAX_EFFECTS, MAX_HOPS_LIMIT, StateFieldMeta, Type, WExpr, WPred,
    check_bytes,
};

use crate::cas::{CasStore, atomic_write};
use crate::elf::{EffectRecord, ElfMode, VerifiedRunOutput, run_verified_binary};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{KernelId, kernel_identity_digest};

/// Maximum permitted byte length for a single newline-delimited TCP JSON event line.
const MAX_TCP_LINE_BYTES: usize = 64 * 1024;

/// Finite read/write timeout applied to every accepted TCP client stream.
const TCP_IO_TIMEOUT: Duration = Duration::from_secs(5);

/// Maximum expression/predicate recursion depth for `validate_state_domain`.
const MAX_DOMAIN_EVAL_DEPTH: usize = 128;

/// Maximum evaluation steps / loop iterations for `validate_state_domain`.
const MAX_DOMAIN_EVAL_STEPS: usize = 1_000_000;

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
        if port.name == "tcp_send" && !self.allow_tcp_send {
            return Err("effect port 'tcp_send' requires allow_tcp_send=true".to_string());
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

/// Extracts only the `Durability::Durable` words in canonical field order.
pub fn extract_durable_words(state: &[u64], fields: &[StateFieldMeta]) -> Vec<u64> {
    let mut out = Vec::new();
    for f in fields {
        if f.durability == Durability::Durable {
            out.extend_from_slice(&state[f.offset..f.offset + f.word_count]);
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
) -> Result<(), String> {
    for field in fields {
        match field.ty {
            Type::Bitset { width } if width < 64 => {
                let w = state[field.offset];
                if (w >> width) != 0 {
                    return Err(format!(
                        "input 0x{w:x} for field '{}' violates {domain_label}: bit >= width ({width}) is set",
                        field.name
                    ));
                }
            }
            Type::Bool => {
                let w = state[field.offset];
                if w > 1 {
                    return Err(format!(
                        "input {w} for Bool field '{}' violates {domain_label}: expected 0 or 1",
                        field.name
                    ));
                }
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
    validate_field_type_bounds(&m.fields, state, domain_label)?;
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
pub(crate) fn validate_state_domain(lowered: &LoweredSpec, state: &[u64]) -> Result<(), String> {
    match lowered {
        LoweredSpec::Pure(p) => Err(format!(
            "state domain validation requires a `machine` or `compose` specification; '{}' is a pure `spec`",
            p.name
        )),
        LoweredSpec::Machine(m) => validate_machine_domain(m, state, "machineDomain", &m.name),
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
            validate_field_type_bounds(&c.flattened_fields, state, "composeDomain")?;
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
                validate_machine_domain(child, &state[offset..end], "composeDomain", &scope)?;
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
        atomic_write(path, &bytes).map_err(|e| format!("atomic state persistence failed: {e}"))
    }
}

/// Configuration for initializing an audited `ServeRuntime`.
#[derive(Debug, Clone)]
pub struct ServeConfig {
    pub state_file: Option<PathBuf>,
    pub init_state: Option<Vec<u64>>,
    pub out_log: Option<PathBuf>,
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
}

impl DispatchedEffect {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("seq", JsonValue::Uint(self.seq)),
            ("index", JsonValue::from(self.index)),
            ("tag", JsonValue::Uint(self.tag)),
            ("port", JsonValue::from(self.port.as_str())),
            (
                "args",
                JsonValue::Array(self.args.iter().copied().map(JsonValue::Uint).collect()),
            ),
        ])
    }
}

/// Outcome of processing a single event through `ServeRuntime`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EventOutcome {
    Accepted {
        reply: u64,
        durable_seq: u64,
        effects: Vec<DispatchedEffect>,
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
                durable_seq,
                effects,
            } => {
                let effs: Vec<JsonValue> = effects.iter().map(DispatchedEffect::to_json).collect();
                JsonValue::object(vec![
                    ("status", JsonValue::from("ok")),
                    ("reply", JsonValue::Uint(*reply)),
                    ("durable_seq", JsonValue::Uint(*durable_seq)),
                    ("effects", JsonValue::Array(effs.clone())),
                    ("dispatched_effects", JsonValue::Array(effs)),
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
    pub receipt_id: wrela_spec::Digest,
    pub kernel_id: KernelId,
    pub total_events: u64,
    pub accepted_events: u64,
    pub rejected_events: u64,
    pub capability_denials: u64,
    pub effects_dispatched: u64,
    pub durable_seq: u64,
    pub final_state: Vec<u64>,
}

impl ServeSummary {
    pub fn to_json(&self, responses: Option<&[JsonValue]>) -> JsonValue {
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
        ];
        if let Some(resps) = responses {
            fields.push(("responses", JsonValue::Array(resps.to_vec())));
        }
        JsonValue::object(fields)
    }
}

/// Audited host runtime executing ONLY a cryptographically verified RV64IM `Machine`/`Compose`
/// binary from `.cas/verified/` with capability gating and strict `durable_on_ack` persistence.
pub struct ServeRuntime {
    checked: CheckedSpec,
    manifest: CapabilityManifest,
    words: Vec<u32>,
    receipt_id: wrela_spec::Digest,
    kernel_id: KernelId,
    state_file: Option<PathBuf>,
    out_log: Option<PathBuf>,
    state: Vec<u64>,
    seq: u64,
    total_events: u64,
    accepted_events: u64,
    rejected_events: u64,
    capability_denials: u64,
    effects_dispatched: u64,
}

impl ServeRuntime {
    /// Verifies and loads a `Machine` or `Compose` binary strictly from `.cas/verified/`,
    /// restores durable state (resetting ephemeral fields), and initializes the runtime.
    pub fn load(
        checked: CheckedSpec,
        manifest: CapabilityManifest,
        cas: &CasStore,
        kernel_id: KernelId,
        config: ServeConfig,
    ) -> Result<Self, String> {
        if matches!(checked.lowered, LoweredSpec::Pure(_)) {
            return Err(format!(
                "`wrela serve` requires a stateful `machine` or `compose` specification; '{}' is a pure `spec`",
                checked.name()
            ));
        }

        let verified = cas
            .resolve_verified_app_binary(checked.behavior_id, None, kernel_id)
            .map_err(|e| format!("failed to load verified binary for '{}': {e}", checked.name()))?;

        if !config.allow_budget_mismatch
            && verified.receipt.body.deploy_id != Some(checked.deploy_id)
        {
            return Err(format!(
                "verified receipt {} deploy_id ({:?}) does not match spec deploy_id ({}); re-admit or pass --allow-budget-mismatch",
                verified.receipt.receipt_id,
                verified.receipt.body.deploy_id.map(|d| d.to_hex()),
                checked.deploy_id
            ));
        }

        let verified_dir = cas.verified_dir();
        let validated_state_file = match config.state_file.as_ref() {
            Some(sf) => Some(validate_serve_file_path(sf, "--state-file", &verified_dir)?),
            None => None,
        };
        let validated_out_log = match config.out_log.as_ref() {
            Some(lp) => Some(validate_serve_file_path(lp, "--out-log", &verified_dir)?),
            None => None,
        };
        if let (Some((canon_sf, _)), Some((canon_log, _))) =
            (&validated_state_file, &validated_out_log)
            && canon_sf == canon_log
        {
            return Err(format!(
                "refusing overlapping --state-file and --out-log paths (both resolve to {})",
                canon_sf.display()
            ));
        }

        let fields = checked.state_fields();
        let state_word_count = checked.lowered.state_word_count();

        let (state, seq, need_initial_persist) = match (config.state_file.as_ref(), &validated_state_file) {
            (Some(sf), Some((_, true))) => {
                if config.init_state.is_some() {
                    return Err(format!(
                        "cannot pass --init-state when --state-file {} already exists on disk",
                        sf.display()
                    ));
                }
                let loaded = DurableStateFile::load_and_verify(sf, checked.behavior_id)?;
                let restored = reconstruct_state_from_durable(&loaded.durable_words, fields)?;
                validate_state_domain(&checked.lowered, &restored)?;
                (restored, loaded.seq, false)
            }
            (Some(_), Some((_, false))) => {
                let init = match config.init_state {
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
                validate_state_domain(&checked.lowered, &init)?;
                (init, 0, true)
            }
            (None, None) => {
                let init = match config.init_state {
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
                validate_state_domain(&checked.lowered, &init)?;
                (init, 0, false)
            }
            _ => unreachable!("validated_state_file mirrors config.state_file"),
        };

        // Pre-validate and pre-create/open `--out-log` for writing at startup so log errors
        // cannot happen mid-commit after `save_atomic`.
        if let Some(ref log_path) = config.out_log {
            let _ = open_effect_log_for_append(log_path)?;
            let (canon_log_post, _) =
                validate_serve_file_path(log_path, "--out-log", &verified_dir)?;
            if let Some((ref canon_sf, _)) = validated_state_file
                && &canon_log_post == canon_sf
            {
                return Err(format!(
                    "refusing overlapping --state-file and --out-log paths (both resolve to {})",
                    canon_sf.display()
                ));
            }
        }

        if need_initial_persist && let Some(ref sf) = config.state_file {
            let snapshot = DurableStateFile {
                schema_version: 1,
                behavior_id: checked.behavior_id,
                seq: 0,
                durable_words: extract_durable_words(&state, fields),
            };
            snapshot.save_atomic(sf)?;
        }

        Ok(Self {
            checked,
            manifest,
            words: verified.words,
            receipt_id: verified.receipt.receipt_id,
            kernel_id,
            state_file: config.state_file,
            out_log: config.out_log,
            state,
            seq,
            total_events: 0,
            accepted_events: 0,
            rejected_events: 0,
            capability_denials: 0,
            effects_dispatched: 0,
        })
    }

    #[cfg(test)]
    pub fn state(&self) -> &[u64] {
        &self.state
    }

    #[cfg(test)]
    pub fn durable_seq(&self) -> u64 {
        self.seq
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
        }
    }

    /// Parses one JSON event line into `(cmd, [a0, a1, a2])`.
    fn parse_event_json(&self, val: &JsonValue) -> Result<(u64, [u64; 3]), String> {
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
                return Err("event must specify either 'cmd' (u64) or 'handler' (string)".to_string());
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

        Ok((cmd, args))
    }

    /// Executes one event through the verified binary, enforces capability gating,
    /// commits durable state atomically (`fsync` BEFORE effects), and dispatches outbound effects.
    pub fn process_event(&mut self, event_json: &JsonValue) -> Result<EventOutcome, String> {
        let (cmd, args) = self.parse_event_json(event_json)?;
        self.process_command(cmd, args)
    }

    /// Executes one `(cmd, [a0, a1, a2])` event with atomic `durable_on_ack` semantics.
    pub fn process_command(&mut self, cmd: u64, args: [u64; 3]) -> Result<EventOutcome, String> {
        let pre_state = self.state.clone();
        let out_words = self.checked.lowered.state_word_count();
        let max_effects = self.checked.max_effects() as usize;

        let run_out = run_verified_binary(
            &self.words,
            &pre_state,
            ElfMode::Machine {
                cmd,
                args,
                out_words,
                max_effects,
            },
        )
        .map_err(|e| format!("verified binary execution failed: {e}"))?;

        let VerifiedRunOutput::Machine(out) = run_out else {
            unreachable!("Machine mode always yields Machine output");
        };

        self.total_events += 1;

        // 1. Rejected transition (`status != 0`): assert atomic snapshot & zero effects, fail closed!
        if out.status != 0 {
            if !out.effects.is_empty() {
                return Err(format!(
                    "CONSTITUTIONAL VIOLATION: rejected command (status={}) emitted {} effect(s)",
                    out.status,
                    out.effects.len()
                ));
            }
            if out.post_state != pre_state {
                return Err(format!(
                    "CONSTITUTIONAL VIOLATION: rejected command (status={}) mutated state",
                    out.status
                ));
            }
            self.rejected_events += 1;
            return Ok(EventOutcome::Rejected {
                durable_seq: self.seq,
            });
        }

        // 2a. Pass 1: validate EVERY emitted effect tag against declared `effect_decls` BEFORE
        //     checking capability allowlists so an unknown effect tag is never masked by an
        //     earlier capability denial.
        let effect_decls = self.checked.effect_decls();
        let mut resolved_ports: Vec<&EffectMeta> = Vec::with_capacity(out.effects.len());
        for rec in &out.effects {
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
        for (rec, port) in out.effects.iter().zip(resolved_ports.iter()) {
            if let Err(reason) = self.manifest.check_effect(port, rec) {
                // Capability denied: DO NOT persist post_state and DO NOT dispatch ANY effects!
                self.capability_denials += 1;
                return Ok(EventOutcome::CapabilityDenied {
                    denied_effect: port.name.clone(),
                    reason,
                    durable_seq: self.seq,
                });
            }
        }

        let next_seq = self
            .seq
            .checked_add(1)
            .ok_or_else(|| "durable state sequence overflow".to_string())?;
        let mut pending_effects = Vec::with_capacity(out.effects.len());
        for (idx, (rec, port)) in out.effects.iter().zip(resolved_ports.iter()).enumerate() {
            let raw_args = [rec.arg0, rec.arg1, rec.arg2];
            let arity = port.arity.min(3);
            pending_effects.push(DispatchedEffect {
                seq: next_seq,
                index: idx,
                tag: rec.tag,
                port: port.name.clone(),
                args: raw_args[..arity].to_vec(),
            });
        }

        // 3. `durable_on_ack`: Atomically persist durable words FIRST (write + sync_all + rename + dir_fsync)!
        if let Some(ref sf) = self.state_file {
            let snapshot = DurableStateFile {
                schema_version: 1,
                behavior_id: self.checked.behavior_id,
                seq: next_seq,
                durable_words: extract_durable_words(&out.post_state, self.checked.state_fields()),
            };
            snapshot.save_atomic(sf)?;
        }

        // 4. Commit in-memory state after durable persistence succeeds.
        self.state = out.post_state;
        self.seq = next_seq;
        self.accepted_events += 1;

        // 5. Dispatch outbound effects in exact emitted order strictly AFTER durable fsync!
        if !pending_effects.is_empty() {
            if let Some(ref log_path) = self.out_log {
                append_effect_log(log_path, &pending_effects)?;
            }
            self.effects_dispatched += pending_effects.len() as u64;
        }

        Ok(EventOutcome::Accepted {
            reply: out.reply,
            durable_seq: self.seq,
            effects: pending_effects,
        })
    }

    /// Processes an NDJSON file of event lines sequentially, stopping early if `max_events` is hit.
    pub fn run_events_file(
        &mut self,
        events_path: &Path,
        max_events: Option<u64>,
    ) -> Result<Vec<JsonValue>, String> {
        let content = fs::read_to_string(events_path)
            .map_err(|e| format!("failed to read --events {}: {e}", events_path.display()))?;
        let mut responses = Vec::new();
        for (line_no, raw_line) in content.lines().enumerate() {
            let line = raw_line.trim();
            if line.is_empty() {
                continue;
            }
            if max_events.is_some_and(|limit| self.total_events >= limit) {
                break;
            }
            let val = parse_json(line).map_err(|e| {
                format!(
                    "malformed JSON event at {} line {}: {e}",
                    events_path.display(),
                    line_no + 1
                )
            })?;
            let outcome = self.process_event(&val)?;
            responses.push(outcome.to_json());
        }
        Ok(responses)
    }

    /// Serves newline-delimited JSON event lines over a loopback-only `TcpListener`.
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
        on_listening(local_addr)?;

        for incoming in listener.incoming() {
            if max_events.is_some_and(|limit| self.total_events >= limit) {
                break;
            }
            let stream = match incoming {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("wrela serve TCP accept error on {local_addr}: {e}");
                    continue;
                }
            };
            if let Err(e) = self.handle_tcp_connection(stream, max_events) {
                eprintln!("wrela serve TCP client dropped on {local_addr}: {e}");
            }
            if max_events.is_some_and(|limit| self.total_events >= limit) {
                break;
            }
        }
        Ok(())
    }

    fn handle_tcp_connection(
        &mut self,
        stream: TcpStream,
        max_events: Option<u64>,
    ) -> Result<(), String> {
        stream
            .set_read_timeout(Some(TCP_IO_TIMEOUT))
            .map_err(|e| format!("failed to set TCP read timeout: {e}"))?;
        stream
            .set_write_timeout(Some(TCP_IO_TIMEOUT))
            .map_err(|e| format!("failed to set TCP write timeout: {e}"))?;
        let mut writer = stream
            .try_clone()
            .map_err(|e| format!("failed to clone TCP stream: {e}"))?;
        let mut reader = BufReader::new(stream);
        let mut buf: Vec<u8> = Vec::new();

        loop {
            if max_events.is_some_and(|limit| self.total_events >= limit) {
                break;
            }
            buf.clear();
            let n = reader
                .by_ref()
                .take((MAX_TCP_LINE_BYTES as u64) + 1)
                .read_until(b'\n', &mut buf)
                .map_err(|e| format!("TCP read error: {e}"))?;
            if n == 0 {
                break;
            }
            if buf.len() > MAX_TCP_LINE_BYTES {
                let err_json = JsonValue::object(vec![
                    ("status", JsonValue::from("error")),
                    (
                        "error",
                        JsonValue::Str(format!(
                            "TCP event line exceeds maximum allowed size ({MAX_TCP_LINE_BYTES} bytes)"
                        )),
                    ),
                    ("durable_seq", JsonValue::Uint(self.seq)),
                ]);
                let _ = write_tcp_json_line(&mut writer, &err_json);
                break;
            }
            let line_str = match std::str::from_utf8(&buf) {
                Ok(s) => s,
                Err(e) => {
                    let err_json = JsonValue::object(vec![
                        ("status", JsonValue::from("error")),
                        (
                            "error",
                            JsonValue::Str(format!("invalid UTF-8 in TCP event line: {e}")),
                        ),
                        ("durable_seq", JsonValue::Uint(self.seq)),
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
                continue;
            }
            let reply_json = match parse_json(trimmed) {
                Ok(val) => match self.process_event(&val) {
                    Ok(outcome) => outcome.to_json(),
                    Err(err) => JsonValue::object(vec![
                        ("status", JsonValue::from("error")),
                        ("error", JsonValue::Str(err)),
                        ("durable_seq", JsonValue::Uint(self.seq)),
                    ]),
                },
                Err(err) => JsonValue::object(vec![
                    ("status", JsonValue::from("error")),
                    ("error", JsonValue::Str(format!("malformed JSON event: {err}"))),
                    ("durable_seq", JsonValue::Uint(self.seq)),
                ]),
            };
            write_tcp_json_line(&mut writer, &reply_json)?;
        }
        Ok(())
    }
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

fn canonicalize_with_existing_ancestor(path: &Path) -> Result<PathBuf, String> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        let cwd = std::env::current_dir()
            .map_err(|e| format!("failed to determine current directory: {e}"))?;
        cwd.join(path)
    };
    let mut existing = abs.as_path();
    let mut tail: Vec<std::path::Component<'_>> = Vec::new();
    while !existing.exists() {
        if let Ok(meta) = fs::symlink_metadata(existing)
            && meta.file_type().is_symlink()
        {
            return Err(format!(
                "refusing dangling symlink at {}",
                existing.display()
            ));
        }
        let Some(parent) = existing.parent() else {
            break;
        };
        if let Some(comp) = existing.components().next_back() {
            tail.push(comp);
        }
        existing = parent;
    }
    let mut resolved = if existing.exists() {
        fs::canonicalize(existing)
            .map_err(|e| format!("failed to canonicalize {}: {e}", existing.display()))?
    } else {
        existing.to_path_buf()
    };
    for comp in tail.into_iter().rev() {
        match comp {
            std::path::Component::Normal(s) => resolved.push(s),
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                resolved.pop();
            }
            std::path::Component::RootDir | std::path::Component::Prefix(_) => {}
        }
    }
    Ok(resolved)
}

fn reject_symlink_or_non_regular(path: &Path, label: &str) -> Result<bool, String> {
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
    verified_dir: &Path,
) -> Result<(PathBuf, bool), String> {
    if path.as_os_str().is_empty() || path.file_name().is_none() {
        return Err(format!(
            "invalid {label} path '{}' (must be a regular file path)",
            path.display()
        ));
    }
    let exists = reject_symlink_or_non_regular(path, label)?;
    let canon_path = canonicalize_with_existing_ancestor(path)?;
    let canon_verified = canonicalize_with_existing_ancestor(verified_dir)?;
    if canon_path == canon_verified || canon_path.starts_with(&canon_verified) {
        return Err(format!(
            "refusing {label} {} inside verified CAS directory {}",
            path.display(),
            verified_dir.display()
        ));
    }
    Ok((canon_path, exists))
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
    let file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("failed to open --out-log {}: {e}", path.display()))?;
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

fn append_effect_log(path: &Path, effects: &[DispatchedEffect]) -> Result<(), String> {
    let mut file = open_effect_log_for_append(path)?;
    for eff in effects {
        let line = format!("{}\n", eff.to_json().to_canonical_string());
        file.write_all(line.as_bytes())
            .map_err(|e| format!("failed to write --out-log {}: {e}", path.display()))?;
    }
    file.sync_all()
        .map_err(|e| format!("failed to fsync --out-log {}: {e}", path.display()))?;
    Ok(())
}

/// CLI entrypoint for `wrela serve`.
pub fn cmd_serve(args: &[String]) -> Result<(), String> {
    let f = crate::ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--caps",
            "--state-file",
            "--init-state",
            "--out-log",
            "--events",
            "--tcp",
            "--max-events",
            "--cas",
            "--root",
        ],
        &["--allow-budget-mismatch", "--json"],
    )?;

    let events_opt = f.flag_str("--events");
    let tcp_opt = f.flag_str("--tcp");
    match (events_opt, tcp_opt) {
        (Some(_), Some(_)) => {
            return Err("specify exactly one of --events <ndjson> or --tcp <loopback:port>, not both".to_string());
        }
        (None, None) => {
            return Err("must specify either --events <ndjson> or --tcp <loopback:port>".to_string());
        }
        _ => {}
    }

    let root = crate::resolve_repo_root(f.flag_str("--root"));
    let cas = crate::resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;

    let defaults_path = root.join("wrela").join("defaults.wrela");
    let defaults_bytes = fs::read(&defaults_path).map_err(|e| {
        format!(
            "failed to read ambient defaults at {}: {e}",
            defaults_path.display()
        )
    })?;
    let spec_path = Path::new(f.req_str("--spec")?);
    let spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    let checked = check_bytes(&spec_bytes, &defaults_bytes)
        .map_err(|e| format!("spec check failed for {}: {e}", spec_path.display()))?;

    let manifest = CapabilityManifest::from_file(Path::new(f.req_str("--caps")?))?;
    let init_state = match f.flag_str("--init-state") {
        Some(raw) => Some(crate::parse_u64_csv(raw)?),
        None => None,
    };
    let max_events = match f.flag_str("--max-events") {
        Some(raw) => {
            let n = crate::parse_u64_token(raw)?;
            if n == 0 {
                return Err("--max-events must be >= 1".to_string());
            }
            Some(n)
        }
        None => None,
    };

    let mut runtime = ServeRuntime::load(
        checked,
        manifest.clone(),
        &cas,
        kernel_id,
        ServeConfig {
            state_file: f.flag_str("--state-file").map(PathBuf::from),
            init_state,
            out_log: f.flag_str("--out-log").map(PathBuf::from),
            allow_budget_mismatch: f.flag_bool("--allow-budget-mismatch"),
        },
    )?;

    if let Some(events_path) = events_opt {
        let responses = runtime.run_events_file(Path::new(events_path), max_events)?;
        let summary = runtime.summary();
        if f.flag_bool("--json") {
            println!("{}", summary.to_json(Some(&responses)).to_pretty_string());
        } else {
            println!(
                "serve '{}' complete: total={} accepted={} rejected={} capability_denials={} effects_dispatched={} durable_seq={}",
                summary.spec_name,
                summary.total_events,
                summary.accepted_events,
                summary.rejected_events,
                summary.capability_denials,
                summary.effects_dispatched,
                summary.durable_seq
            );
        }
        return Ok(());
    }

    if let Some(tcp_addr_raw) = tcp_opt {
        let bind_addr = manifest.validate_tcp_bind(tcp_addr_raw)?;
        runtime.run_tcp_server(bind_addr, max_events, |local_addr| {
            println!("LISTENING {local_addr}");
            std::io::stdout()
                .flush()
                .map_err(|e| format!("failed to flush stdout: {e}"))
        })?;
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cas::{AdmissionReceipt, ReceiptBody, ReceiptKind, ReceiptTelemetry};
    use crate::elf::encode_program_bytes;
    use crate::policy::{CompositionStyle, classify_rv64_niche};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::mpsc;
    use std::thread;
    use wrela_spec::{CostBound, CostVec, sha256};

    static SERVE_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
    const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

    fn temp_dir(tag: &str) -> PathBuf {
        let seq = SERVE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!(
            "wrela_serve_{tag}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
        (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
    }
    const fn enc_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
        (((imm12 as u32) & 0x0fff) << 20)
            | ((rs1 & 0x1f) << 15)
            | (0x3 << 12)
            | ((rd & 0x1f) << 7)
            | 0x03
    }
    const fn enc_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
        let u = (imm12 as u32) & 0x0fff;
        ((u >> 5) << 25)
            | ((rs2 & 0x1f) << 20)
            | ((rs1 & 0x1f) << 15)
            | (0x3 << 12)
            | ((u & 0x1f) << 7)
            | 0x23
    }
    const fn enc_bne(rs1: u32, rs2: u32, imm13: i32) -> u32 {
        let u = (imm13 as u32) & 0x1fff;
        let b12 = (u >> 12) & 1;
        let b10_5 = (u >> 5) & 0x3f;
        let b4_1 = (u >> 1) & 0x0f;
        let b11 = (u >> 11) & 1;
        (b12 << 31)
            | (b10_5 << 25)
            | ((rs2 & 0x1f) << 20)
            | ((rs1 & 0x1f) << 15)
            | (0x1 << 12)
            | (b4_1 << 8)
            | (b11 << 7)
            | 0x63
    }
    const RET: u32 = 0x0000_8067;

    fn admit_test_machine(
        cas: &CasStore,
        checked: &CheckedSpec,
        spec_bytes: &[u8],
        words: &[u32],
        kid: KernelId,
    ) {
        let bin_bytes = encode_program_bytes(words);
        let receipt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(checked.behavior_id),
                deploy_id: Some(checked.deploy_id),
                kernel_id: kid,
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: Some(sha256(spec_bytes)),
                bin_digest: sha256(&bin_bytes),
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(0, 32, 0, 16, 0, 4, 0, 0),
                min_n: checked.size_range().0,
                representative_n: checked.representative_n(),
                representative_cost: CostVec {
                    alu: 32,
                    mem: 16,
                    branch: 4,
                    mul_div: 0,
                },
                code_bytes: bin_bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: vec![
                    "Lean default".into(),
                    "Lean paranoid".into(),
                    "lean4lean".into(),
                    "nanoda".into(),
                    "con-leche".into(),
                    "con-ron".into(),
                ],
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_app(
            &receipt,
            &[bin_bytes.as_slice(), spec_bytes],
            false,
            false,
        )
        .unwrap();
    }

    /// Spec with 1 durable state field (`count = 10`), 1 ephemeral state field (`session = 77`),
    /// and 3 effects: `audit(v)`, `tcp_send(dst, v)`, `set_timer(delay)`.
    const SERVE_TEST_SPEC: &str = r#"
        machine durable_service {
          state durable count : U64 = 10
          state ephemeral session : U64 = 77
          effect audit(v : U64)
          effect tcp_send(dst : U64, v : U64)
          effect set_timer(delay : U64)
          invariant count >= 0

          on bump(delta : U64, mode : U64) -> Result<U64, Reject> {
            require delta > 0
            next count = count + delta
            next session = session + 1
            emit audit(count)
            reply ok(count)
          }

          on send_net(dst : U64, val : U64) -> Result<U64, Reject> {
            require val > 0
            next count = count + val
            next session = session + 1
            emit tcp_send(dst, val)
            reply ok(count)
          }

          on schedule(delay : U64) -> Result<U64, Reject> {
            require delay > 0
            next count = count + 1
            next session = session + 1
            emit set_timer(delay)
            reply ok(delay)
          }

          budget steps <= 256
          budget effects <= 4
        }
    "#;

    /// Real RV64IM bytecode implementing `durable_service`:
    /// - Reads `t0 = IN_BASE[0]` (count), `t1 = IN_BASE[1]` (session)
    /// - Rejects if `a3 (arg0) == 0` OR `cmd > 2`: copies `[t0, t1]` to `OUT_BASE`, `a0=1, a1=0, a2=0, ret`
    /// - cmd 0 (`bump(delta=a3)`): `count' = t0 + a3`, `session' = t1 + 1`, emits `tag=0, arg0=count'`, `a0=0, a1=count', a2=1`
    /// - cmd 1 (`send_net(dst=a3, val=a4)`): `count' = t0 + a4`, `session' = t1 + 1`, emits `tag=1, arg0=a3, arg1=a4`, `a0=0, a1=count', a2=1`
    /// - cmd 2 (`schedule(delay=a3)`): `count' = t0 + 1`, `session' = t1 + 1`, emits `tag=2, arg0=a3`, `a0=0, a1=a3, a2=1`
    fn durable_service_words() -> Vec<u32> {
        // Index layout carefully verified:
        // 0: ld t0, 0(a0)
        // 1: ld t1, 8(a0)
        // 2: sd t0, 0(a6)         (default copy pre-state for reject path)
        // 3: sd t1, 8(a6)
        // 4: bne a2, x0, +36      (-> 13: check cmd 1)
        // -- cmd 0 (bump):
        // 5: bne a3, x0, +8       (-> 7)
        // 6: jal x0, +104         (-> 32: reject)
        // 7: add t0, t0, a3       (0x00d282b3)
        let enc_beq = |rs1: u32, rs2: u32, imm13: i32| -> u32 {
            let u = (imm13 as u32) & 0x1fff;
            let b12 = (u >> 12) & 1;
            let b10_5 = (u >> 5) & 0x3f;
            let b4_1 = (u >> 1) & 0x0f;
            let b11 = (u >> 11) & 1;
            (b12 << 31)
                | (b10_5 << 25)
                | ((rs2 & 0x1f) << 20)
                | ((rs1 & 0x1f) << 15)
                | (b4_1 << 8)
                | (b11 << 7)
                | 0x63
        };

        vec![
            // 0..3: load & default copy
            enc_ld(5, 10, 0), // 0: t0 = count
            enc_ld(6, 10, 8), // 1: t1 = session
            enc_sd(16, 5, 0), // 2: OUT[0] = t0
            enc_sd(16, 6, 8), // 3: OUT[1] = t1
            // 4: if cmd != 0 -> idx 16
            enc_bne(12, 0, (16 - 4) * 4), // 4
            // cmd 0 (5..15):
            enc_beq(13, 0, (44 - 5) * 4), // 5 -> reject(44)
            0x00d2_82b3,                  // 6: add t0, t0, a3
            enc_addi(6, 6, 1),            // 7: addi t1, t1, 1
            enc_sd(16, 5, 0),             // 8
            enc_sd(16, 6, 8),             // 9
            enc_sd(17, 0, 0),             // 10: tag=0
            enc_sd(17, 5, 8),             // 11: arg0=count'
            enc_addi(10, 0, 0),           // 12: status = 0
            enc_addi(11, 5, 0),           // 13: reply = count'
            enc_addi(12, 0, 1),           // 14: effect_count = 1
            RET,                          // 15
            // check_cmd1 (16..30):
            enc_addi(7, 0, 1),             // 16: t2 = 1
            enc_bne(12, 7, (31 - 17) * 4), // 17 -> check_cmd2(31)
            enc_beq(14, 0, (44 - 18) * 4), // 18 -> reject(44)
            0x00e2_82b3,                   // 19: add t0, t0, a4
            enc_addi(6, 6, 1),             // 20
            enc_sd(16, 5, 0),              // 21
            enc_sd(16, 6, 8),              // 22
            enc_sd(17, 7, 0),              // 23: tag=1
            enc_sd(17, 13, 8),             // 24: arg0=a3
            enc_sd(17, 14, 16),            // 25: arg1=a4
            enc_addi(10, 0, 0),            // 26
            enc_addi(11, 5, 0),            // 27
            enc_addi(12, 0, 1),            // 28
            RET,                           // 29
            enc_addi(0, 0, 0),             // 30: nop
            // check_cmd2 (31..43):
            enc_addi(7, 0, 2),             // 31: t2 = 2
            enc_bne(12, 7, (44 - 32) * 4), // 32 -> reject(44)
            enc_beq(13, 0, (44 - 33) * 4), // 33 -> reject(44)
            enc_addi(5, 5, 1),             // 34: count' = count + 1
            enc_addi(6, 6, 1),             // 35: session' = session + 1
            enc_sd(16, 5, 0),              // 36
            enc_sd(16, 6, 8),              // 37
            enc_sd(17, 7, 0),              // 38: tag=2
            enc_sd(17, 13, 8),             // 39: arg0=delay(a3)
            enc_addi(10, 0, 0),            // 40
            enc_addi(11, 13, 0),           // 41: reply = delay
            enc_addi(12, 0, 1),            // 42
            RET,                           // 43
            // reject (44..47):
            enc_addi(10, 0, 1), // 44: status = 1
            enc_addi(11, 0, 0), // 45: reply = 0
            enc_addi(12, 0, 0), // 46: effect_count = 0
            RET,                // 47
        ]
    }

    #[test]
    fn capability_manifest_validation_and_loopback_enforcement() {
        // Unknown key rejected!
        let bad_key = parse_json(r#"{"allowed_effects":["audit"],"sneaky":true}"#).unwrap();
        assert!(CapabilityManifest::from_json(&bad_key).is_err());

        // `allow_tcp_send` defaults to false!
        let minimal = parse_json(r#"{"allowed_effects":["audit","tcp_send","set_timer"],"max_timer_delay_ms":500}"#).unwrap();
        let cap = CapabilityManifest::from_json(&minimal).unwrap();
        assert!(!cap.allow_tcp_send);
        assert_eq!(cap.max_timer_delay_ms, Some(500));

        // Non-loopback TCP address rejected!
        assert!(cap.validate_tcp_bind("0.0.0.0:8080").is_err());
        assert!(cap.validate_tcp_bind("192.168.1.5:8080").is_err());
        assert!(cap.validate_tcp_bind("127.0.0.1:0").is_ok());
        assert!(cap.validate_tcp_bind("[::1]:0").is_ok());
    }

    #[test]
    fn serve_durable_on_ack_restart_capability_denial_and_reject_rollback() {
        let dir = temp_dir("durable_caps");
        let cas = CasStore::new(dir.join(".cas"));
        let kid = KernelId::new(sha256(b"serve_test_kid"));
        let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
        let words = durable_service_words();
        admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

        let state_file = dir.join("state.json");
        let out_log = dir.join("effects.ndjson");

        // Grant `audit`, `tcp_send` (in allowed_effects BUT allow_tcp_send=false!), and `set_timer` <= 100ms.
        let manifest = CapabilityManifest::from_json(
            &parse_json(
                r#"{"allowed_effects":["audit","tcp_send","set_timer"],"allow_tcp_send":false,"max_timer_delay_ms":100}"#,
            )
            .unwrap(),
        )
        .unwrap();

        let mut rt = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(state_file.clone()),
                init_state: None,
                out_log: Some(out_log.clone()),
                allow_budget_mismatch: false,
            },
        )
        .unwrap();

        // Initial state: durable count=10, ephemeral session=77
        assert_eq!(rt.state(), &[10, 77]);
        assert_eq!(rt.durable_seq(), 0);

        // 1. Accepted event (`bump(5)`): count=15, session=78, emits audit(15), persists durable_words=[15], seq=1!
        let ev1 = parse_json(r#"{"handler":"bump","args":[5,0]}"#).unwrap();
        let out1 = rt.process_event(&ev1).unwrap();
        match out1 {
            EventOutcome::Accepted {
                reply,
                durable_seq,
                effects,
            } => {
                assert_eq!(reply, 15);
                assert_eq!(durable_seq, 1);
                assert_eq!(effects.len(), 1);
                assert_eq!(effects[0].port, "audit");
                assert_eq!(effects[0].args, vec![15]);
            }
            other => panic!("expected Accepted, got {other:?}"),
        }
        assert_eq!(rt.state(), &[15, 78]);

        // 2. Rejected command (`bump(0)`): status=reject, 0 effects, state unchanged, seq still 1!
        let ev_rej = parse_json(r#"{"handler":"bump","args":[0,0]}"#).unwrap();
        let out_rej = rt.process_event(&ev_rej).unwrap();
        assert_eq!(out_rej, EventOutcome::Rejected { durable_seq: 1 });
        assert_eq!(rt.state(), &[15, 78]);

        // 3. Capability denial (`send_net` blocked because `allow_tcp_send == false`):
        //    MUST NOT mutate state file, MUST NOT mutate in-memory state, MUST dispatch 0 effects!
        let ev_tcp = parse_json(r#"{"handler":"send_net","args":[1,50]}"#).unwrap();
        let out_tcp = rt.process_event(&ev_tcp).unwrap();
        assert!(matches!(
            out_tcp,
            EventOutcome::CapabilityDenied {
                ref denied_effect,
                durable_seq: 1,
                ..
            } if denied_effect == "tcp_send"
        ));
        assert_eq!(rt.state(), &[15, 78]);

        // 4. Capability denial (`set_timer(500)` exceeds max_timer_delay_ms=100): rolled back cleanly!
        let ev_timer_bad = parse_json(r#"{"handler":"schedule","args":[500]}"#).unwrap();
        let out_timer_bad = rt.process_event(&ev_timer_bad).unwrap();
        assert!(matches!(
            out_timer_bad,
            EventOutcome::CapabilityDenied {
                ref denied_effect,
                durable_seq: 1,
                ..
            } if denied_effect == "set_timer"
        ));
        assert_eq!(rt.state(), &[15, 78]);
        assert_eq!(rt.summary().capability_denials, 2);

        // Verify out_log still has ONLY the 1 effect from ev1!
        let log_lines: Vec<String> = fs::read_to_string(&out_log)
            .unwrap()
            .lines()
            .map(str::to_string)
            .collect();
        assert_eq!(log_lines.len(), 1);

        // 5. Restart fresh ServeRuntime from `state_file`:
        //    Durable `count` MUST stay 15 (seq=1), while ephemeral `session` MUST reset to 77!
        drop(rt);
        let rt2 = ServeRuntime::load(
            checked,
            manifest,
            &cas,
            kid,
            ServeConfig {
                state_file: Some(state_file),
                init_state: None,
                out_log: Some(out_log),
                allow_budget_mismatch: false,
            },
        )
        .unwrap();
        assert_eq!(rt2.durable_seq(), 1);
        assert_eq!(
            rt2.state(),
            &[15, 77],
            "restart must preserve durable count=15 while resetting ephemeral session=77"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn serve_real_loopback_tcp_roundtrip_and_max_events_shutdown() {
        let dir = temp_dir("tcp_roundtrip");
        let cas = CasStore::new(dir.join(".cas"));
        let kid = KernelId::new(sha256(b"serve_tcp_kid"));
        let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
        let words = durable_service_words();
        admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

        let state_file = dir.join("tcp_state.json");
        let manifest = CapabilityManifest::from_json(
            &parse_json(r#"{"allowed_effects":["audit","set_timer"],"max_timer_delay_ms":200,"tcp_bind":"127.0.0.1:0"}"#)
                .unwrap(),
        )
        .unwrap();
        let bind_addr = manifest.validate_tcp_bind("127.0.0.1:0").unwrap();

        let mut rt = ServeRuntime::load(
            checked.clone(),
            manifest,
            &cas,
            kid,
            ServeConfig {
                state_file: Some(state_file.clone()),
                init_state: None,
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .unwrap();

        let (tx, rx) = mpsc::channel::<SocketAddr>();
        let server_handle = thread::spawn(move || {
            rt.run_tcp_server(bind_addr, Some(2), |addr| {
                tx.send(addr).map_err(|e| e.to_string())
            })?;
            Ok::<ServeSummary, String>(rt.summary())
        });

        let bound_addr = rx.recv().expect("server must send bound loopback address");
        assert!(bound_addr.ip().is_loopback());

        let mut client = TcpStream::connect(bound_addr).expect("TCP client connect must succeed");
        let mut reader = BufReader::new(client.try_clone().unwrap());

        // Event 1: bump(3) -> count=13, durable_seq=1, dispatched_effects=[audit(13)]
        client
            .write_all(b"{\"handler\":\"bump\",\"args\":[3,0]}\n")
            .unwrap();
        client.flush().unwrap();
        let mut resp1 = String::new();
        reader.read_line(&mut resp1).unwrap();
        let j1 = parse_json(resp1.trim()).unwrap();
        assert_eq!(j1.req_str("status").unwrap(), "ok");
        assert_eq!(j1.req_u64("reply").unwrap(), 13);
        assert_eq!(j1.req_u64("durable_seq").unwrap(), 1);
        let effs1 = j1.req_array("dispatched_effects").unwrap();
        assert_eq!(effs1.len(), 1);
        assert_eq!(effs1[0].req_str("port").unwrap(), "audit");
        assert_eq!(effs1[0].req_array("args").unwrap()[0].as_u64(), Some(13));

        // Event 2: schedule(50) -> count=14, reply=50, durable_seq=2, dispatched_effects=[set_timer(50)]
        client
            .write_all(b"{\"cmd\":2,\"args\":[50]}\n")
            .unwrap();
        client.flush().unwrap();
        let mut resp2 = String::new();
        reader.read_line(&mut resp2).unwrap();
        let j2 = parse_json(resp2.trim()).unwrap();
        assert_eq!(j2.req_str("status").unwrap(), "ok");
        assert_eq!(j2.req_u64("reply").unwrap(), 50);
        assert_eq!(j2.req_u64("durable_seq").unwrap(), 2);
        let effs2 = j2.req_array("dispatched_effects").unwrap();
        assert_eq!(effs2.len(), 1);
        assert_eq!(effs2[0].req_str("port").unwrap(), "set_timer");

        drop(reader);
        drop(client);

        let summary = server_handle
            .join()
            .expect("server thread must join")
            .expect("server must shut down cleanly after max_events=2");
        assert_eq!(summary.total_events, 2);
        assert_eq!(summary.accepted_events, 2);
        assert_eq!(summary.durable_seq, 2);
        assert_eq!(summary.effects_dispatched, 2);
        assert_eq!(summary.final_state, vec![14, 79]);

        let persisted = DurableStateFile::load_and_verify(&state_file, checked.behavior_id).unwrap();
        assert_eq!(persisted.seq, 2);
        assert_eq!(persisted.durable_words, vec![14]);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn audit_h1_tcp_bind_oversized_line_bad_utf8_and_reset_resilience() {
        let dir = temp_dir("audit_h1_tcp");
        let cas = CasStore::new(dir.join(".cas"));
        let kid = KernelId::new(sha256(b"audit_h1_kid"));
        let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
        let words = durable_service_words();
        admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

        // 1. Direct call to `run_tcp_server` enforces `manifest.tcp_bind` allowlist!
        let strict_manifest = CapabilityManifest::from_json(
            &parse_json(r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:45555"}"#).unwrap(),
        )
        .unwrap();
        let mut rt_strict = ServeRuntime::load(
            checked.clone(),
            strict_manifest,
            &cas,
            kid,
            ServeConfig {
                state_file: None,
                init_state: None,
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .unwrap();
        let bind_err = rt_strict
            .run_tcp_server("127.0.0.1:0".parse().unwrap(), Some(1), |_| Ok(()))
            .expect_err("run_tcp_server must enforce manifest.tcp_bind allowlist");
        assert!(bind_err.contains("tcp_bind"), "got: {bind_err}");

        // 2. Oversized line (> 64 KiB), bad UTF-8, and abrupt client reset do NOT crash daemon;
        //    subsequent legitimate client succeeds!
        let manifest = CapabilityManifest::from_json(
            &parse_json(r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:0"}"#).unwrap(),
        )
        .unwrap();
        let mut rt = ServeRuntime::load(
            checked,
            manifest,
            &cas,
            kid,
            ServeConfig {
                state_file: Some(dir.join("tcp_hardened_state.json")),
                init_state: None,
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .unwrap();

        let (tx, rx) = mpsc::channel::<SocketAddr>();
        let server_handle = thread::spawn(move || {
            rt.run_tcp_server("127.0.0.1:0".parse().unwrap(), Some(1), |addr| {
                tx.send(addr).map_err(|e| e.to_string())
            })?;
            Ok::<ServeSummary, String>(rt.summary())
        });
        let bound_addr = rx.recv().unwrap();

        // Client 1: sends 70 KiB line without newline -> server sends error JSON and drops client!
        {
            let mut c1 = TcpStream::connect(bound_addr).unwrap();
            let oversized = vec![b'A'; MAX_TCP_LINE_BYTES + 4096];
            let _ = c1.write_all(&oversized);
            let _ = c1.flush();
            let mut r1 = BufReader::new(c1);
            let mut resp = String::new();
            r1.read_line(&mut resp).unwrap();
            let j = parse_json(resp.trim()).unwrap();
            assert_eq!(j.req_str("status").unwrap(), "error");
            assert!(
                j.req_str("error").unwrap().contains("maximum allowed size"),
                "got: {j:?}"
            );
        }

        // Client 2: sends invalid UTF-8 -> server returns clean JSON error and stays alive!
        {
            let mut c2 = TcpStream::connect(bound_addr).unwrap();
            c2.write_all(b"\xff\xfe\xfd\n").unwrap();
            c2.flush().unwrap();
            let mut r2 = BufReader::new(c2);
            let mut resp = String::new();
            r2.read_line(&mut resp).unwrap();
            let j = parse_json(resp.trim()).unwrap();
            assert_eq!(j.req_str("status").unwrap(), "error");
            assert!(
                j.req_str("error").unwrap().contains("UTF-8"),
                "got: {j:?}"
            );
        }

        // Client 3: connects and immediately drops without sending anything (EOF / reset).
        {
            let c3 = TcpStream::connect(bound_addr).unwrap();
            drop(c3);
        }

        // Client 4: legitimate client sends valid event -> daemon processes and commits cleanly!
        {
            let mut c4 = TcpStream::connect(bound_addr).unwrap();
            c4.write_all(b"{\"handler\":\"bump\",\"args\":[4,0]}\n")
                .unwrap();
            c4.flush().unwrap();
            let mut r4 = BufReader::new(c4);
            let mut resp = String::new();
            r4.read_line(&mut resp).unwrap();
            let j = parse_json(resp.trim()).unwrap();
            assert_eq!(j.req_str("status").unwrap(), "ok");
            assert_eq!(j.req_u64("reply").unwrap(), 14);
            assert_eq!(j.req_u64("durable_seq").unwrap(), 1);
        }

        let summary = server_handle
            .join()
            .expect("server thread must not panic")
            .expect("server must survive hostile clients and exit cleanly after max_events=1");
        assert_eq!(summary.accepted_events, 1);
        assert_eq!(summary.final_state, vec![14, 78]);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn audit_h2_state_domain_evaluator_state_file_hardening_and_seq_overflow() {
        // 1. Machine invariant (`tokens <= cap`) + Bool bounds + Bitset bounds.
        let rl_src = r#"
            machine rl_check {
              param cap : U64 = 10
              state durable tokens : U64 = 10
              state durable active : Bool = true
              state durable mask : Bitset<4> = 0
              invariant tokens <= cap
              invariant (tokens / 0 == 0) && (tokens % 0 == tokens) && ((1 << 64) == 1)
              on tick() -> Result<U64, Reject> {
                reply ok(tokens)
              }
              budget steps <= 64
            }
        "#;
        let rl_checked = check_bytes(rl_src.as_bytes(), DEFAULTS).unwrap();
        assert!(validate_state_domain(&rl_checked.lowered, &[10, 1, 0x0f]).is_ok());
        // Violates `tokens <= 10`:
        let err_inv = validate_state_domain(&rl_checked.lowered, &[11, 1, 0])
            .expect_err("tokens=11 must violate tokens <= 10");
        assert!(err_inv.contains("invariant"), "got: {err_inv}");
        // Violates `Bool` bound (active = 2):
        let err_bool = validate_state_domain(&rl_checked.lowered, &[5, 2, 0])
            .expect_err("Bool=2 must be rejected");
        assert!(err_bool.contains("Bool"), "got: {err_bool}");
        // Violates `Bitset<4>` upper bits (mask = 0x10):
        let err_bs = validate_state_domain(&rl_checked.lowered, &[5, 1, 0x10])
            .expect_err("Bitset<4>=0x10 must be rejected");
        assert!(err_bs.contains("width (4)"), "got: {err_bs}");

        // 2. Compose child + product invariants (with nested sum/count/forall/exists/let/ite).
        let comp_src = r#"
            machine c_seats {
              param cap : U64 = 4
              state durable taken : Bitset<4> = 0
              effect booked(s : U64)
              invariant popcount(taken) <= cap
              on res() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                emit booked(s)
                reply ok(s)
              }
            }
            machine c_ledger {
              state durable bal : Array<U64>[2]
              invariant sum(bal) <= 1000
              on pay(s : U64) -> Result<Unit, Reject> {
                require bal[0] >= 10
                next bal[0] = bal[0] - 10
                next bal[1] = bal[1] + 10
                reply ok(())
              }
            }
            compose c_gw {
              use seats : c_seats
              use ledger : c_ledger
              route seats.booked(s) -> ledger.pay(s)
              expose on book() -> seats.res()
              invariant ledger.bal[1] == popcount(seats.taken) * 10
              invariant exists k in 0..2: ledger.bal[k] == ledger.bal[k]
              invariant count(j in 0..4: bit(seats.taken, j)) == popcount(seats.taken)
              invariant let c = popcount(seats.taken) in (if c == 0 then ledger.bal[1] == 0 else ledger.bal[1] >= 10)
              budget steps <= 256
            }
        "#;
        let comp_checked = check_bytes(comp_src.as_bytes(), DEFAULTS).unwrap();
        // Valid: taken=0b11 (popcount=2), bal=[100, 20] (sum=120 <= 1000, bal[1]=20 == 2*10)
        assert!(validate_state_domain(&comp_checked.lowered, &[0b11, 100, 20]).is_ok());
        // Violates child invariant `sum(bal) <= 1000`:
        let err_child = validate_state_domain(&comp_checked.lowered, &[0, 1001, 0])
            .expect_err("child invariant sum(bal) <= 1000 violation must fail");
        assert!(err_child.contains("composeDomain"), "got: {err_child}");
        // Violates product invariant `bal[1] == popcount(taken) * 10`:
        let err_prod = validate_state_domain(&comp_checked.lowered, &[0b01, 100, 0])
            .expect_err("product invariant bal[1] != popcount(taken)*10 must fail");
        assert!(err_prod.contains("composeDomain"), "got: {err_prod}");

        // 3. DurableStateFile::from_json rejects schema_version != 1 and unknown keys!
        let bid = rl_checked.behavior_id;
        let bad_ver = parse_json(&format!(
            r#"{{"schema_version":2,"behavior_id":"{bid}","seq":0,"durable_words":[10,1,0]}}"#
        ))
        .unwrap();
        assert!(
            DurableStateFile::from_json(&bad_ver)
                .unwrap_err()
                .contains("schema_version")
        );
        let bad_key = parse_json(&format!(
            r#"{{"schema_version":1,"behavior_id":"{bid}","seq":0,"durable_words":[10,1,0],"extra":1}}"#
        ))
        .unwrap();
        assert!(
            DurableStateFile::from_json(&bad_key)
                .unwrap_err()
                .contains("unknown key")
        );

        // 4. ServeRuntime::load rejects out-of-domain --init-state BEFORE creating --state-file,
        //    rejects out-of-domain --state-file, rejects --init-state when --state-file exists,
        //    and process_command rejects seq == u64::MAX overflow!
        let dir = temp_dir("audit_h2_serve");
        let cas = CasStore::new(dir.join(".cas"));
        let kid = KernelId::new(sha256(b"audit_h2_kid"));
        let bounded_spec = r#"
            machine bounded_cnt {
              state durable count : U64 = 10
              state ephemeral session : U64 = 77
              effect audit(v : U64)
              effect tcp_send(dst : U64, v : U64)
              effect set_timer(delay : U64)
              invariant count <= 20
              on bump(delta : U64, mode : U64) -> Result<U64, Reject> {
                require delta > 0
                require count + delta <= 20
                next count = count + delta
                next session = session + 1
                emit audit(count)
                reply ok(count)
              }
              budget steps <= 256
              budget effects <= 4
            }
        "#;
        let checked = check_bytes(bounded_spec.as_bytes(), DEFAULTS).unwrap();
        let words = durable_service_words();
        admit_test_machine(&cas, &checked, bounded_spec.as_bytes(), &words, kid);
        let manifest = CapabilityManifest::from_json(
            &parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap(),
        )
        .unwrap();

        // Out-of-domain --init-state (count=25 > 20) MUST fail BEFORE creating state_file!
        let sf_new = dir.join("never_created.json");
        let err_init = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(sf_new.clone()),
                init_state: Some(vec![25, 0]),
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("out-of-domain --init-state must be rejected");
        assert!(err_init.contains("invariant"), "got: {err_init}");
        assert!(
            !sf_new.exists(),
            "out-of-domain --init-state must fail before save_atomic creates state_file"
        );

        // Out-of-domain persisted --state-file (count=99 > 20) MUST be rejected!
        let sf_bad = dir.join("bad_domain_state.json");
        DurableStateFile {
            schema_version: 1,
            behavior_id: checked.behavior_id,
            seq: 3,
            durable_words: vec![99],
        }
        .save_atomic(&sf_bad)
        .unwrap();
        let err_loaded = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(sf_bad),
                init_state: None,
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("out-of-domain --state-file must be rejected");
        assert!(err_loaded.contains("invariant"), "got: {err_loaded}");

        // Passing --init-state when --state-file already exists on disk MUST be rejected!
        let sf_existing = dir.join("existing_state.json");
        DurableStateFile {
            schema_version: 1,
            behavior_id: checked.behavior_id,
            seq: u64::MAX,
            durable_words: vec![10],
        }
        .save_atomic(&sf_existing)
        .unwrap();
        let err_conflict = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(sf_existing.clone()),
                init_state: Some(vec![12, 77]),
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("--init-state with existing --state-file must be rejected");
        assert!(err_conflict.contains("--init-state"), "got: {err_conflict}");

        // Sequence overflow (`seq == u64::MAX`) fails cleanly without mutating state!
        let mut rt_max = ServeRuntime::load(
            checked,
            manifest,
            &cas,
            kid,
            ServeConfig {
                state_file: Some(sf_existing),
                init_state: None,
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .unwrap();
        let err_ovf = rt_max
            .process_command(0, [1, 0, 0])
            .expect_err("seq == u64::MAX must trigger overflow error");
        assert!(err_ovf.contains("overflow"), "got: {err_ovf}");
        assert_eq!(rt_max.state(), &[10, 77]);
        assert_eq!(rt_max.durable_seq(), u64::MAX);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn audit_h3_serve_bare_relative_subprocess_entry() {
        if std::env::var_os("WRELA_SERVE_BARE_REL_TEST").is_none() {
            return;
        }
        let cas_path = PathBuf::from(std::env::var("WRELA_SERVE_BARE_REL_CAS").unwrap());
        let cas = CasStore::new(&cas_path);
        let kid = KernelId::new(sha256(b"audit_h3_bare_rel_kid"));
        let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
        let manifest = CapabilityManifest::from_json(
            &parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap(),
        )
        .unwrap();
        let mut rt = ServeRuntime::load(
            checked,
            manifest,
            &cas,
            kid,
            ServeConfig {
                state_file: Some(PathBuf::from("state.json")),
                init_state: None,
                out_log: Some(PathBuf::from("effects.ndjson")),
                allow_budget_mismatch: false,
            },
        )
        .expect("bare relative --state-file and --out-log must load cleanly");
        let out = rt.process_command(0, [2, 0, 0]).unwrap();
        assert!(matches!(out, EventOutcome::Accepted { reply: 12, durable_seq: 1, .. }));
    }

    #[test]
    fn audit_h3_symlinks_verified_dir_overlap_preopen_and_bare_relative_state() {
        use std::os::unix::fs::symlink;
        use std::process::Command;

        let dir = temp_dir("audit_h3_paths");
        let cas = CasStore::new(dir.join(".cas"));
        let kid = KernelId::new(sha256(b"audit_h3_bare_rel_kid"));
        let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
        let words = durable_service_words();
        admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);
        let manifest = CapabilityManifest::from_json(
            &parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap(),
        )
        .unwrap();

        // 1. Symlink --state-file (live & dangling) and --out-log rejected!
        let real_target = dir.join("real_target.json");
        fs::write(&real_target, b"{}").unwrap();
        let sym_state = dir.join("sym_state.json");
        symlink(&real_target, &sym_state).unwrap();
        let err_sym_sf = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(sym_state),
                init_state: None,
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("symlink --state-file must be rejected");
        assert!(err_sym_sf.contains("symlink"), "got: {err_sym_sf}");

        let dangling_log = dir.join("dangling_log.ndjson");
        symlink(dir.join("nonexistent_target"), &dangling_log).unwrap();
        let err_sym_log = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: None,
                init_state: None,
                out_log: Some(dangling_log),
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("dangling symlink --out-log must be rejected");
        assert!(err_sym_log.contains("symlink"), "got: {err_sym_log}");

        // 2. Non-regular file (directory) for --state-file and --out-log rejected!
        let sub_dir = dir.join("a_dir");
        fs::create_dir_all(&sub_dir).unwrap();
        assert!(
            ServeRuntime::load(
                checked.clone(),
                manifest.clone(),
                &cas,
                kid,
                ServeConfig {
                    state_file: Some(sub_dir.clone()),
                    init_state: None,
                    out_log: None,
                    allow_budget_mismatch: false,
                },
            )
            .is_err()
        );
        assert!(
            ServeRuntime::load(
                checked.clone(),
                manifest.clone(),
                &cas,
                kid,
                ServeConfig {
                    state_file: None,
                    init_state: None,
                    out_log: Some(sub_dir),
                    allow_budget_mismatch: false,
                },
            )
            .is_err()
        );

        // 3. Paths inside `cas.verified_dir()` (direct AND via symlinked ancestor dir!) rejected!
        let direct_verified = cas.verified_dir().join("evil_state.json");
        let err_ver = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(direct_verified),
                init_state: None,
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("--state-file inside verified CAS dir must be rejected");
        assert!(err_ver.contains("verified CAS"), "got: {err_ver}");

        let sym_dir = dir.join("sneaky_link_to_verified");
        symlink(cas.verified_dir(), &sym_dir).unwrap();
        let err_ver_sym = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: None,
                init_state: None,
                out_log: Some(sym_dir.join("evil_log.ndjson")),
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("--out-log under symlinked verified CAS dir must be rejected");
        assert!(err_ver_sym.contains("verified CAS"), "got: {err_ver_sym}");

        // 4. Overlapping --state-file and --out-log rejected!
        let overlap_a = dir.join("same.json");
        let overlap_b = dir.join(".").join("same.json");
        let err_overlap = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(overlap_a),
                init_state: None,
                out_log: Some(overlap_b),
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("overlapping --state-file and --out-log must be rejected");
        assert!(err_overlap.contains("overlapping"), "got: {err_overlap}");

        // 5. Unwritable --out-log fails at ServeRuntime::load BEFORE save_atomic writes --state-file!
        let sf_never = dir.join("state_after_bad_log.json");
        let bad_log = real_target.join("cannot_be_child_of_regular_file.ndjson");
        let err_log = ServeRuntime::load(
            checked,
            manifest,
            &cas,
            kid,
            ServeConfig {
                state_file: Some(sf_never.clone()),
                init_state: None,
                out_log: Some(bad_log),
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("unwritable --out-log must fail at startup");
        assert!(err_log.contains("--out-log"), "got: {err_log}");
        assert!(
            !sf_never.exists(),
            "startup failure on --out-log must happen before save_atomic writes --state-file"
        );

        // 6. Bare relative `--state-file state.json --out-log effects.ndjson` works cleanly!
        let rel_cwd = dir.join("rel_cwd");
        fs::create_dir_all(&rel_cwd).unwrap();
        let status = Command::new(std::env::current_exe().unwrap())
            .current_dir(&rel_cwd)
            .env("WRELA_SERVE_BARE_REL_TEST", "1")
            .env("WRELA_SERVE_BARE_REL_CAS", cas.root().as_os_str())
            .args([
                "--exact",
                "serve::tests::audit_h3_serve_bare_relative_subprocess_entry",
                "--nocapture",
            ])
            .status()
            .expect("spawn bare relative serve subprocess");
        assert!(status.success(), "bare relative serve subprocess failed");
        assert!(rel_cwd.join("state.json").is_file());
        assert!(rel_cwd.join("effects.ndjson").is_file());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn audit_l10_unknown_effect_tag_not_masked_by_earlier_capability_denial() {
        let dir = temp_dir("audit_l10_eff_order");
        let cas = CasStore::new(dir.join(".cas"));
        let kid = KernelId::new(sha256(b"audit_l10_kid"));
        let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();

        // Binary emits 2 effects:
        //   effect 0: tag=1 (`tcp_send`, which is capability-denied because allow_tcp_send=false)
        //   effect 1: tag=99 (UNDECLARED constitutional violation!)
        let words = vec![
            enc_ld(5, 10, 0),    // t0 = count
            enc_ld(6, 10, 8),    // t1 = session
            enc_sd(16, 5, 0),    // OUT[0] = t0
            enc_sd(16, 6, 8),    // OUT[1] = t1
            // effect 0: tag=1 at EFFECT_BASE + 0
            enc_addi(7, 0, 1),
            enc_sd(17, 7, 0),
            // effect 1: tag=99 at EFFECT_BASE + 32
            enc_addi(7, 0, 99),
            enc_sd(17, 7, 32),
            // status=0, reply=0, effect_count=2
            enc_addi(10, 0, 0),
            enc_addi(11, 0, 0),
            enc_addi(12, 0, 2),
            RET,
        ];
        admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

        let manifest = CapabilityManifest::from_json(
            &parse_json(r#"{"allowed_effects":["audit","tcp_send"],"allow_tcp_send":false}"#)
                .unwrap(),
        )
        .unwrap();
        let mut rt = ServeRuntime::load(
            checked,
            manifest,
            &cas,
            kid,
            ServeConfig {
                state_file: None,
                init_state: None,
                out_log: None,
                allow_budget_mismatch: false,
            },
        )
        .unwrap();

        let err = rt
            .process_command(0, [1, 0, 0])
            .expect_err("unknown effect tag 99 MUST NOT be masked by earlier capability denial on tag 1");
        assert!(
            err.contains("CONSTITUTIONAL VIOLATION") && err.contains("99"),
            "unexpected error: {err}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
