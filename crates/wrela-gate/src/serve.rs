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
#[path = "tests/serve_tests.rs"]
mod tests;
