//! Tier 2A Normalized Canonical Frontend (`canonical.rs`).
//!
//! Strictly parses normalized `canonical` specifications (matching `wrela/GRAMMAR.md`),
//! emits canonical `WRLBEH\0\0` and `WRLDEP\0\0` binary TLVs, computes
//! `BehaviorId` (`wrela.behavior`) and `DeployId` (`wrela.deploy`) byte-for-byte
//! identical to Tier 0A `tcb/wrela-admit/src/canon_roundtrip.rs`, and emits deterministic
//! `Challenge.lean` targeting `WrelaCore.Core.Canonical`.
//!
//! Single canonical specification path with zero legacy fallback.

use std::fmt;

use crate::lean_emit::{
    BULK_64M_MAX_PROGRAM_WORDS, CostBound, MAX_PROGRAM_WORDS, STANDARD_16M_MAX_PROGRAM_WORDS,
};
use crate::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

pub const CANON_MAGIC_BEH: &[u8; 8] = b"WRLBEH\0\0";
pub const CANON_MAGIC_DEP: &[u8; 8] = b"WRLDEP\0\0";
pub const CANON_TLV_VERSION: u64 = 1;
pub const CANON_CHECKER_VERSION: u64 = 1;
pub const CANON_MAX_BYTES: usize = 262_144;
pub const CANON_MAX_DEPTH: usize = 64;
pub const CANON_MAX_IDENT_LEN: usize = 128;
pub const CANON_MAX_STR_LEN: usize = 4_096;
pub const CANON_MAX_LIST_LEN: usize = 1_024;
pub const CANON_MAX_EFFECTS_PER_STEP: usize = 64;
pub const BEHAVIOR_DOMAIN: &str = "wrela.behavior";
pub const DEPLOY_DOMAIN: &str = "wrela.deploy";
pub const CANONICAL_ONLY_AUTHORITY: &str = "canonical_only";
pub const SPEC_VERSION_CANONICAL: &str = "canonical";

const FORBIDDEN_FLOAT_WORDS: &[&[u8]] = &[
    b"NaN",
    b"nan",
    b"NAN",
    b"inf",
    b"Inf",
    b"INF",
    b"Infinity",
    b"f32",
    b"f64",
    b"F32",
    b"F64",
    b"float",
    b"double",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonSpecError {
    Oversize(usize),
    Lex(String),
    Parse(String),
    InvalidProgram(String),
    InvalidCostBound(String),
    MissingDeploy(String),
}

impl fmt::Display for CanonSpecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Oversize(n) => {
                write!(
                    f,
                    "canonical source exceeds max {CANON_MAX_BYTES} bytes ({n})"
                )
            }
            Self::Lex(m) => write!(f, "canonical lex error: {m}"),
            Self::Parse(m) => write!(f, "canonical parse error: {m}"),
            Self::InvalidProgram(m) => write!(f, "canonical invalid program: {m}"),
            Self::InvalidCostBound(m) => write!(f, "canonical invalid cost bound: {m}"),
            Self::MissingDeploy(m) => write!(f, "canonical missing deploy block: {m}"),
        }
    }
}

impl std::error::Error for CanonSpecError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CanonBinOp {
    Iff = 0,
    Imp = 1,
    Or = 2,
    And = 3,
    Eq = 4,
    Ne = 5,
    Lt = 6,
    Le = 7,
    Gt = 8,
    Ge = 9,
    BitOr = 10,
    BitXor = 11,
    BitAnd = 12,
    Shl = 13,
    Shr = 14,
    Add = 15,
    Sub = 16,
    Mul = 17,
    Div = 18,
    Mod = 19,
}

impl CanonBinOp {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::Iff => "iff",
            Self::Imp => "imp",
            Self::Or => "or",
            Self::And => "and",
            Self::Eq => "eq",
            Self::Ne => "ne",
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Gt => "gt",
            Self::Ge => "ge",
            Self::BitOr => "bitOr",
            Self::BitXor => "bitXor",
            Self::BitAnd => "bitAnd",
            Self::Shl => "shl",
            Self::Shr => "shr",
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Div => "div",
            Self::Mod => "mod",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CanonUnOp {
    Not = 0,
    Neg = 1,
    BitNot = 2,
}

impl CanonUnOp {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::Not => "not",
            Self::Neg => "neg",
            Self::BitNot => "bitNot",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CanonQuantKind {
    Forall = 0,
    Exists = 1,
    Sum = 2,
    Count = 3,
}

impl CanonQuantKind {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::Forall => "forallQ",
            Self::Exists => "existsQ",
            Self::Sum => "sumQ",
            Self::Count => "countQ",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CanonTiePolicy {
    Any = 0,
    Smallest = 1,
    Largest = 2,
    Lexicographic = 3,
    Unique = 4,
}

impl CanonTiePolicy {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::Any => "any",
            Self::Smallest => "smallest",
            Self::Largest => "largest",
            Self::Lexicographic => "lexicographic",
            Self::Unique => "unique",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CanonDurability {
    Durable = 0,
    Ephemeral = 1,
    Secret = 2,
}

impl CanonDurability {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::Durable => "durable",
            Self::Ephemeral => "ephemeral",
            Self::Secret => "secret",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CanonMemoryMode {
    Private = 0,
    SharedRegions = 1,
}

impl CanonMemoryMode {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::Private => "privateMem",
            Self::SharedRegions => "sharedRegions",
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Private => "private",
            Self::SharedRegions => "shared_regions",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonType {
    Unit,
    Bool,
    U8,
    U64,
    I64,
    Int,
    Rat,
    BitVec(u64),
    Seq {
        elem: Box<CanonType>,
        min_len: u64,
        max_len: u64,
    },
    Map {
        key: Box<CanonType>,
        val: Box<CanonType>,
        max_cap: u64,
    },
    Result {
        ok: Box<CanonType>,
        err: Box<CanonType>,
    },
    Option(Box<CanonType>),
    Named(String),
    Linear(Box<CanonType>),
    Secret(Box<CanonType>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonExpr {
    UnitLit,
    BoolLit(bool),
    U64Lit(u64),
    I64Lit(i64),
    RatLit {
        num: i64,
        den: u64,
    },
    StrLit(String),
    Var(String),
    Old(String),
    Next(String),
    Field {
        base: Box<CanonExpr>,
        field: String,
    },
    Index {
        base: Box<CanonExpr>,
        idx: Box<CanonExpr>,
    },
    Call {
        func: String,
        args: Vec<CanonExpr>,
    },
    UnOp {
        op: CanonUnOp,
        arg: Box<CanonExpr>,
    },
    BinOp {
        op: CanonBinOp,
        lhs: Box<CanonExpr>,
        rhs: Box<CanonExpr>,
    },
    Let {
        name: String,
        val: Box<CanonExpr>,
        body: Box<CanonExpr>,
    },
    If {
        cond: Box<CanonExpr>,
        then_e: Box<CanonExpr>,
        else_e: Box<CanonExpr>,
    },
    Match {
        scrut: Box<CanonExpr>,
        arms: Vec<(String, Vec<String>, CanonExpr)>,
    },
    Quant {
        kind: CanonQuantKind,
        var: String,
        lo: Box<CanonExpr>,
        hi: Box<CanonExpr>,
        body: Box<CanonExpr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonParam {
    pub name: String,
    pub ty: CanonType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonStateField {
    pub durability: CanonDurability,
    pub name: String,
    pub ty: CanonType,
    pub init: CanonExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonEffectCall {
    pub name: String,
    pub args: Vec<CanonExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonHandler {
    pub name: String,
    pub params: Vec<CanonParam>,
    pub ok_ty: CanonType,
    pub err_ty: CanonType,
    pub dom: CanonExpr,
    pub accept: CanonExpr,
    pub changes: Vec<String>,
    pub emits: Vec<CanonEffectCall>,
    pub ensure: CanonExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonRelease {
    pub name: String,
    pub handler: String,
    pub when_e: CanonExpr,
    pub reveal_e: CanonExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonPure {
    pub name: String,
    pub params: Vec<CanonParam>,
    pub ret_ty: CanonType,
    pub dom: CanonExpr,
    pub accept: CanonExpr,
    pub ensure: CanonExpr,
    pub tie: CanonTiePolicy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonTransition {
    pub name: String,
    pub states: Vec<CanonStateField>,
    pub handlers: Vec<CanonHandler>,
    pub invariants: Vec<CanonExpr>,
    pub conserves: Vec<CanonExpr>,
    pub releases: Vec<CanonRelease>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonBiRel {
    pub name: String,
    pub a_name: String,
    pub a_ty: CanonType,
    pub b_name: String,
    pub b_ty: CanonType,
    pub dom_fwd: CanonExpr,
    pub dom_inv: CanonExpr,
    pub canon_a: CanonExpr,
    pub canon_b: CanonExpr,
    pub rel: CanonExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonChild {
    pub alias: String,
    pub behavior_id_hex: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonRoute {
    pub src_alias: String,
    pub src_eff: String,
    pub dst_alias: String,
    pub dst_cmd: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonCompose {
    pub name: String,
    pub children: Vec<CanonChild>,
    pub routes: Vec<CanonRoute>,
    pub invariants: Vec<CanonExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonBehavior {
    Pure(CanonPure),
    Transition(CanonTransition),
    BiRel(CanonBiRel),
    Compose(CanonCompose),
}

impl CanonBehavior {
    pub fn name(&self) -> &str {
        match self {
            Self::Pure(p) => &p.name,
            Self::Transition(t) => &t.name,
            Self::BiRel(b) => &b.name,
            Self::Compose(c) => &c.name,
        }
    }

    pub fn kind_str(&self) -> &'static str {
        match self {
            Self::Pure(_) => "pure",
            Self::Transition(_) => "transition",
            Self::BiRel(_) => "birel",
            Self::Compose(_) => "compose",
        }
    }

    /// Canonical `(min_n, max_n)` size bounds used for `WithinBudgetRv64` and receipts.
    /// Matches `WrelaCore.Semantics.pureInputSize` / `pureSizeRange` and Tier 0A `required_size_range`.
    pub fn size_range(&self) -> (u64, u64) {
        match self {
            Self::Pure(p) => {
                let mut has_seq = false;
                let (mut lo, mut hi) = (0u64, 0u64);
                for pm in &p.params {
                    if let CanonType::Seq {
                        min_len, max_len, ..
                    } = pm.ty
                    {
                        if has_seq {
                            lo = lo.max(min_len);
                            hi = hi.max(max_len);
                        } else {
                            has_seq = true;
                            lo = min_len;
                            hi = max_len;
                        }
                    }
                }
                if has_seq { (lo, hi) } else { (1, 1) }
            }
            Self::Transition(t) => {
                let n = t.states.len() as u64;
                (n, n)
            }
            Self::BiRel(_) => (1, 1),
            Self::Compose(_) => (1, 1),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CanonStepBudget {
    pub lin_num: u64,
    pub lin_den: u64,
    pub log_mul: u64,
    pub quad_mul: u64,
    pub const_val: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonDeploy {
    pub checker_version: u64,
    pub target: String,
    pub step_budget: CanonStepBudget,
    pub max_effects: u64,
    pub max_mem_bytes: u64,
    pub memory_mode: CanonMemoryMode,
    pub extra_constraints: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonBundle {
    pub behavior: CanonBehavior,
    pub deploy: Option<CanonDeploy>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedCanonical {
    pub bundle: CanonBundle,
    pub spec_sha256: Digest,
    pub behavior_tlv: Vec<u8>,
    pub deploy_tlv: Vec<u8>,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub source_authority: &'static str,
    pub spec_version: &'static str,
    pub checker_version: u64,
    pub tlv_version: u64,
    pub min_n: u64,
    pub max_n: u64,
}

impl CheckedCanonical {
    pub fn name(&self) -> &str {
        self.bundle.behavior.name()
    }

    pub fn kind_str(&self) -> &'static str {
        self.bundle.behavior.kind_str()
    }

    pub fn max_effects(&self) -> u64 {
        self.bundle.deploy.as_ref().map_or(0, |d| d.max_effects)
    }

    pub fn emit_challenge_lean(
        &self,
        words: &[u32],
        cost: &CostBound,
        min_n: u64,
        max_n: u64,
    ) -> Result<String, CanonSpecError> {
        emit_canonical_challenge_lean(&self.bundle, words, cost, min_n, max_n)
    }

    pub fn emit_wasm_challenge_lean(
        &self,
        raw_bytes: &[u8],
        sha256_bytes: &[u8; 32],
        cost: &CostBound,
        min_n: u64,
        max_n: u64,
        fuel_limit: u64,
    ) -> Result<String, CanonSpecError> {
        emit_canonical_wasm_challenge_lean(
            &self.bundle,
            raw_bytes,
            sha256_bytes,
            cost,
            min_n,
            max_n,
            fuel_limit,
        )
    }
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    is_ident_start(b) || b.is_ascii_digit()
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn has_dup_names<'a>(names: impl IntoIterator<Item = &'a str>) -> bool {
    let mut seen: Vec<&'a str> = Vec::new();
    for n in names {
        if seen.contains(&n) {
            return true;
        }
        seen.push(n);
    }
    false
}

/// Explicit header detector for Canonical source files: skips ASCII whitespace and
/// `#`/`//` line comments and checks whether the first token is strictly `canonical`.
pub fn is_canonical_source(src: &[u8]) -> bool {
    let mut i = 0usize;
    while i < src.len() {
        let c = src[i];
        if matches!(c, b' ' | b'\t' | b'\n' | b'\r') {
            i += 1;
        } else if c == b'#' || (c == b'/' && src.get(i + 1) == Some(&b'/')) {
            i += if c == b'#' { 1 } else { 2 };
            while i < src.len() && src[i] != b'\n' {
                i += 1;
            }
            if i < src.len() {
                i += 1;
            }
        } else {
            break;
        }
    }
    const HDR: &[u8] = b"canonical";
    src.get(i..i + HDR.len()) == Some(HDR)
        && !src.get(i + HDR.len()).is_some_and(|&b| is_ident_cont(b))
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Word(String),
    Num(u64),
    Str(String),
    Op(CanonBinOp),
    DotDot,
    ColonColon,
    PlusMinus,
    Pun(u8),
}

fn lex_canon(src: &[u8]) -> Result<Vec<Tok>, CanonSpecError> {
    if src.len() > CANON_MAX_BYTES {
        return Err(CanonSpecError::Oversize(src.len()));
    }
    let (mut out, mut i) = (Vec::new(), 0usize);
    while i < src.len() {
        let c = src[i];
        if matches!(c, b' ' | b'\t' | b'\n' | b'\r') {
            i += 1;
        } else if c == b'#' || (c == b'/' && src.get(i + 1) == Some(&b'/')) {
            i += if c == b'#' { 1 } else { 2 };
            while i < src.len() && src[i] != b'\n' {
                i += 1;
            }
            if i < src.len() {
                i += 1;
            }
        } else if !(0x20..=0x7E).contains(&c) {
            return Err(CanonSpecError::Lex(format!(
                "non-printable/non-ASCII byte 0x{c:02x} at offset {i}"
            )));
        } else if is_ident_start(c) {
            let start = i;
            i += 1;
            while i < src.len() && is_ident_cont(src[i]) {
                i += 1;
            }
            if src.get(i).is_some_and(|&nx| nx >= 0x80) {
                return Err(CanonSpecError::Lex(format!(
                    "non-ASCII identifier byte at offset {i}"
                )));
            }
            let slice = &src[start..i];
            if slice.len() > CANON_MAX_IDENT_LEN {
                return Err(CanonSpecError::Lex(
                    "identifier exceeds CANON_MAX_IDENT_LEN".into(),
                ));
            }
            if FORBIDDEN_FLOAT_WORDS.contains(&slice) {
                return Err(CanonSpecError::Lex(
                    "forbidden floating-point keyword".into(),
                ));
            }
            out.push(Tok::Word(String::from_utf8(slice.to_vec()).unwrap()));
        } else if c.is_ascii_digit() {
            let (is_hex, base) = if c == b'0' && matches!(src.get(i + 1), Some(b'x' | b'X')) {
                i += 2;
                (true, 16u64)
            } else {
                (false, 10u64)
            };
            let (mut val, mut digits) = (0u64, 0usize);
            while i < src.len() {
                let dv = match src[i] {
                    b @ b'0'..=b'9' => Some((b - b'0') as u64),
                    b @ b'a'..=b'f' if is_hex => Some((b - b'a' + 10) as u64),
                    b @ b'A'..=b'F' if is_hex => Some((b - b'A' + 10) as u64),
                    _ => None,
                };
                let Some(d) = dv else { break };
                val = val
                    .checked_mul(base)
                    .and_then(|v| v.checked_add(d))
                    .ok_or_else(|| CanonSpecError::Lex("u64 integer overflow".into()))?;
                digits += 1;
                i += 1;
            }
            if digits == 0 {
                return Err(CanonSpecError::Lex("empty integer literal".into()));
            }
            if let Some(&nx) = src.get(i) {
                let sci_float = !is_hex
                    && matches!(nx, b'e' | b'E')
                    && (src.get(i + 1).is_some_and(|b| b.is_ascii_digit())
                        || (matches!(src.get(i + 1), Some(b'+' | b'-'))
                            && src.get(i + 2).is_some_and(|b| b.is_ascii_digit())));
                if (nx == b'.' && src.get(i + 1) != Some(&b'.'))
                    || nx >= 0x80
                    || (is_hex && matches!(nx, b'p' | b'P'))
                    || sci_float
                    || is_ident_cont(nx)
                {
                    return Err(CanonSpecError::Lex(
                        "invalid numeric literal or float rejected".into(),
                    ));
                }
            }
            out.push(Tok::Num(val));
        } else if c == b'.' && src.get(i + 1).is_some_and(|b| b.is_ascii_digit()) {
            return Err(CanonSpecError::Lex("leading-dot float rejected".into()));
        } else if c == b'"' {
            i += 1;
            let (mut sbytes, mut closed) = (Vec::new(), false);
            while i < src.len() {
                let b = src[i];
                if !(0x20..=0x7E).contains(&b) {
                    return Err(CanonSpecError::Lex("invalid byte in string".into()));
                }
                i += 1;
                if b == b'"' {
                    closed = true;
                    break;
                }
                if b == b'\\' {
                    let esc = *src
                        .get(i)
                        .ok_or_else(|| CanonSpecError::Lex("unterminated escape".into()))?;
                    i += 1;
                    sbytes.push(match esc {
                        b'"' => b'"',
                        b'\\' => b'\\',
                        b'n' => b'\n',
                        b't' => b'\t',
                        _ => return Err(CanonSpecError::Lex("invalid string escape".into())),
                    });
                } else {
                    sbytes.push(b);
                }
            }
            if !closed {
                return Err(CanonSpecError::Lex("unterminated string literal".into()));
            }
            if sbytes.len() > CANON_MAX_STR_LEN {
                return Err(CanonSpecError::Lex(
                    "string exceeds CANON_MAX_STR_LEN".into(),
                ));
            }
            out.push(Tok::Str(String::from_utf8(sbytes).unwrap()));
        } else if c == b'\'' {
            out.push(Tok::Pun(b'\''));
            i += 1;
        } else if src.get(i..i + 3) == Some(b"<->") {
            out.push(Tok::Op(CanonBinOp::Iff));
            i += 3;
        } else if let Some(tok) = match src.get(i..i + 2) {
            Some(b"->") => Some(Tok::Op(CanonBinOp::Imp)),
            Some(b"||") => Some(Tok::Op(CanonBinOp::Or)),
            Some(b"&&") => Some(Tok::Op(CanonBinOp::And)),
            Some(b"==") => Some(Tok::Op(CanonBinOp::Eq)),
            Some(b"!=") => Some(Tok::Op(CanonBinOp::Ne)),
            Some(b"<=") => Some(Tok::Op(CanonBinOp::Le)),
            Some(b">=") => Some(Tok::Op(CanonBinOp::Ge)),
            Some(b"<<") => Some(Tok::Op(CanonBinOp::Shl)),
            Some(b">>") => Some(Tok::Op(CanonBinOp::Shr)),
            Some(b"..") => Some(Tok::DotDot),
            Some(b"::") => Some(Tok::ColonColon),
            Some(b"+-") => Some(Tok::PlusMinus),
            _ => None,
        } {
            out.push(tok);
            i += 2;
        } else {
            let tok = match c {
                b'<' => Tok::Op(CanonBinOp::Lt),
                b'>' => Tok::Op(CanonBinOp::Gt),
                b'|' => Tok::Op(CanonBinOp::BitOr),
                b'^' => Tok::Op(CanonBinOp::BitXor),
                b'&' => Tok::Op(CanonBinOp::BitAnd),
                b'+' => Tok::Op(CanonBinOp::Add),
                b'-' => Tok::Op(CanonBinOp::Sub),
                b'*' => Tok::Op(CanonBinOp::Mul),
                b'/' => Tok::Op(CanonBinOp::Div),
                b'%' => Tok::Op(CanonBinOp::Mod),
                b'!' | b'~' | b'=' | b':' | b',' | b'.' | b';' | b'{' | b'}' | b'(' | b')'
                | b'[' | b']' => Tok::Pun(c),
                _ => {
                    return Err(CanonSpecError::Lex(format!(
                        "unexpected byte 0x{c:02x} at offset {i}"
                    )));
                }
            };
            out.push(tok);
            i += 1;
        }
    }
    Ok(out)
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

impl Parser {
    fn new(toks: Vec<Tok>) -> Self {
        Self { toks, pos: 0 }
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn peek2(&self) -> Option<&Tok> {
        self.toks.get(self.pos + 1)
    }

    fn next(&mut self) -> Result<Tok, CanonSpecError> {
        if self.pos < self.toks.len() {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            Ok(t)
        } else {
            Err(CanonSpecError::Parse("unexpected end of input".into()))
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Word(w)) if w == kw) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<(), CanonSpecError> {
        match self.next()? {
            Tok::Word(w) if w == kw => Ok(()),
            other => Err(CanonSpecError::Parse(format!(
                "expected keyword '{kw}', found {other:?}"
            ))),
        }
    }

    fn expect_ident(&mut self) -> Result<String, CanonSpecError> {
        match self.next()? {
            Tok::Word(w) => Ok(w),
            other => Err(CanonSpecError::Parse(format!(
                "expected identifier, found {other:?}"
            ))),
        }
    }

    fn expect_num(&mut self) -> Result<u64, CanonSpecError> {
        match self.next()? {
            Tok::Num(v) => Ok(v),
            other => Err(CanonSpecError::Parse(format!(
                "expected u64 literal, found {other:?}"
            ))),
        }
    }

    fn expect_str(&mut self) -> Result<String, CanonSpecError> {
        match self.next()? {
            Tok::Str(s) => Ok(s),
            other => Err(CanonSpecError::Parse(format!(
                "expected string literal, found {other:?}"
            ))),
        }
    }

    fn expect_pun(&mut self, ch: u8) -> Result<(), CanonSpecError> {
        match self.next()? {
            Tok::Pun(c) if c == ch => Ok(()),
            other => Err(CanonSpecError::Parse(format!(
                "expected '{}', found {other:?}",
                ch as char
            ))),
        }
    }

    fn expect_op(&mut self, op: CanonBinOp) -> Result<(), CanonSpecError> {
        match self.next()? {
            Tok::Op(o) if o == op => Ok(()),
            other => Err(CanonSpecError::Parse(format!(
                "expected operator {op:?}, found {other:?}"
            ))),
        }
    }

    fn expect_dotdot(&mut self) -> Result<(), CanonSpecError> {
        match self.next()? {
            Tok::DotDot => Ok(()),
            other => Err(CanonSpecError::Parse(format!(
                "expected '..', found {other:?}"
            ))),
        }
    }

    fn eat_pun(&mut self, ch: u8) -> bool {
        if matches!(self.peek(), Some(Tok::Pun(c)) if *c == ch) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse_signed_i64(&mut self) -> Result<i64, CanonSpecError> {
        let neg = if matches!(self.peek(), Some(Tok::Op(CanonBinOp::Sub))) {
            self.pos += 1;
            true
        } else {
            false
        };
        let mag = self.expect_num()?;
        if neg {
            if mag == (i64::MAX as u64) + 1 {
                Ok(i64::MIN)
            } else if mag <= i64::MAX as u64 {
                Ok(-(mag as i64))
            } else {
                Err(CanonSpecError::Parse(
                    "i64 negative literal overflow".into(),
                ))
            }
        } else if mag <= i64::MAX as u64 {
            Ok(mag as i64)
        } else {
            Err(CanonSpecError::Parse(
                "i64 positive literal overflow".into(),
            ))
        }
    }

    fn parse_type(&mut self, depth: usize) -> Result<CanonType, CanonSpecError> {
        let d = depth
            .checked_sub(1)
            .ok_or_else(|| CanonSpecError::Parse("type nesting depth exceeds 64".into()))?;
        let w = self.expect_ident()?;
        Ok(match w.as_str() {
            "Unit" => CanonType::Unit,
            "Bool" => CanonType::Bool,
            "U8" => CanonType::U8,
            "U64" => CanonType::U64,
            "I64" => CanonType::I64,
            "Int" => CanonType::Int,
            "Rat" => CanonType::Rat,
            "BitVec" => {
                self.expect_op(CanonBinOp::Lt)?;
                let width = self.expect_num()?;
                if !(1..=256).contains(&width) {
                    return Err(CanonSpecError::Parse(
                        "BitVec width must be in 1..=256".into(),
                    ));
                }
                self.expect_op(CanonBinOp::Gt)?;
                CanonType::BitVec(width)
            }
            "Seq" => {
                self.expect_op(CanonBinOp::Lt)?;
                let elem = Box::new(self.parse_type(d)?);
                self.expect_op(CanonBinOp::Gt)?;
                self.expect_pun(b'[')?;
                let min_len = self.expect_num()?;
                self.expect_dotdot()?;
                let max_len = self.expect_num()?;
                if min_len > max_len {
                    return Err(CanonSpecError::Parse("Seq min_len > max_len".into()));
                }
                self.expect_pun(b']')?;
                CanonType::Seq {
                    elem,
                    min_len,
                    max_len,
                }
            }
            "Map" => {
                self.expect_op(CanonBinOp::Lt)?;
                let key = Box::new(self.parse_type(d)?);
                self.expect_pun(b',')?;
                let val = Box::new(self.parse_type(d)?);
                self.expect_op(CanonBinOp::Gt)?;
                self.expect_pun(b'[')?;
                let max_cap = self.expect_num()?;
                if max_cap == 0 {
                    return Err(CanonSpecError::Parse("Map max_cap must be >= 1".into()));
                }
                self.expect_pun(b']')?;
                CanonType::Map { key, val, max_cap }
            }
            "Result" => {
                self.expect_op(CanonBinOp::Lt)?;
                let ok = Box::new(self.parse_type(d)?);
                self.expect_pun(b',')?;
                let err = Box::new(self.parse_type(d)?);
                self.expect_op(CanonBinOp::Gt)?;
                CanonType::Result { ok, err }
            }
            "Option" => {
                self.expect_op(CanonBinOp::Lt)?;
                let inner = Box::new(self.parse_type(d)?);
                self.expect_op(CanonBinOp::Gt)?;
                CanonType::Option(inner)
            }
            "linear" => CanonType::Linear(Box::new(self.parse_type(d)?)),
            "secret" => CanonType::Secret(Box::new(self.parse_type(d)?)),
            _ => CanonType::Named(w),
        })
    }

    fn parse_expr(&mut self, depth: usize) -> Result<CanonExpr, CanonSpecError> {
        let d = depth
            .checked_sub(1)
            .ok_or_else(|| CanonSpecError::Parse("expr nesting depth exceeds 64".into()))?;
        let mut base = match self.peek().cloned() {
            Some(Tok::Pun(b'(')) => {
                self.pos += 1;
                if self.eat_pun(b')') {
                    CanonExpr::UnitLit
                } else if matches!(
                    self.peek(),
                    Some(Tok::Pun(b'!')) | Some(Tok::Op(CanonBinOp::Sub)) | Some(Tok::Pun(b'~'))
                ) {
                    let op = match self.next()? {
                        Tok::Pun(b'!') => CanonUnOp::Not,
                        Tok::Op(CanonBinOp::Sub) => CanonUnOp::Neg,
                        Tok::Pun(b'~') => CanonUnOp::BitNot,
                        _ => unreachable!(),
                    };
                    let arg = Box::new(self.parse_expr(d)?);
                    self.expect_pun(b')')?;
                    CanonExpr::UnOp { op, arg }
                } else {
                    let lhs = Box::new(self.parse_expr(d)?);
                    let op = match self.next()? {
                        Tok::Op(o) => o,
                        other => {
                            return Err(CanonSpecError::Parse(format!(
                                "expected binary operator inside parenthesized expr, found {other:?}"
                            )));
                        }
                    };
                    let rhs = Box::new(self.parse_expr(d)?);
                    self.expect_pun(b')')?;
                    CanonExpr::BinOp { op, lhs, rhs }
                }
            }
            Some(Tok::Num(v)) => {
                self.pos += 1;
                CanonExpr::U64Lit(v)
            }
            Some(Tok::Str(s)) => {
                self.pos += 1;
                CanonExpr::StrLit(s)
            }
            Some(Tok::Word(w)) => {
                self.pos += 1;
                match w.as_str() {
                    "true" => CanonExpr::BoolLit(true),
                    "false" => CanonExpr::BoolLit(false),
                    "i64" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let v = self.parse_signed_i64()?;
                        self.expect_pun(b')')?;
                        CanonExpr::I64Lit(v)
                    }
                    "rat" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let num = self.parse_signed_i64()?;
                        self.expect_op(CanonBinOp::Div)?;
                        let den = self.expect_num()?;
                        self.expect_pun(b')')?;
                        if den == 0
                            || (num == 0 && den != 1)
                            || gcd_u64(num.unsigned_abs(), den) != 1
                        {
                            return Err(CanonSpecError::Parse(format!(
                                "non-canonical rational rat({num} / {den})"
                            )));
                        }
                        CanonExpr::RatLit { num, den }
                    }
                    "old" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let nm = self.expect_ident()?;
                        self.expect_pun(b')')?;
                        CanonExpr::Old(nm)
                    }
                    "next" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let nm = self.expect_ident()?;
                        self.expect_pun(b')')?;
                        CanonExpr::Next(nm)
                    }
                    "let" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let name = self.expect_ident()?;
                        self.expect_pun(b'=')?;
                        let val = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b')')?;
                        self.expect_kw("in")?;
                        self.expect_pun(b'(')?;
                        let body = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b')')?;
                        CanonExpr::Let { name, val, body }
                    }
                    "if" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let cond = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b')')?;
                        self.expect_kw("then")?;
                        self.expect_pun(b'(')?;
                        let then_e = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b')')?;
                        self.expect_kw("else")?;
                        self.expect_pun(b'(')?;
                        let else_e = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b')')?;
                        CanonExpr::If {
                            cond,
                            then_e,
                            else_e,
                        }
                    }
                    "match" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let scrut = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b')')?;
                        self.expect_pun(b'{')?;
                        let mut arms = Vec::new();
                        while !self.eat_pun(b'}') {
                            let ctor = self.expect_ident()?;
                            self.expect_pun(b'(')?;
                            let binds = self.parse_ident_list_until(b')')?;
                            self.expect_op(CanonBinOp::Imp)?;
                            let body = self.parse_expr(d)?;
                            self.expect_pun(b';')?;
                            arms.push((ctor, binds, body));
                            if arms.len() > CANON_MAX_LIST_LEN {
                                return Err(CanonSpecError::Parse(
                                    "match arm count exceeds cap".into(),
                                ));
                            }
                        }
                        if arms.is_empty() {
                            return Err(CanonSpecError::Parse(
                                "match requires at least one arm".into(),
                            ));
                        }
                        CanonExpr::Match { scrut, arms }
                    }
                    q @ ("forall" | "exists" | "sum" | "count")
                        if matches!(self.peek(), Some(Tok::Pun(b'('))) =>
                    {
                        let kind = match q {
                            "forall" => CanonQuantKind::Forall,
                            "exists" => CanonQuantKind::Exists,
                            "sum" => CanonQuantKind::Sum,
                            _ => CanonQuantKind::Count,
                        };
                        self.pos += 1;
                        let var = self.expect_ident()?;
                        self.expect_kw("in")?;
                        let lo = Box::new(self.parse_expr(d)?);
                        self.expect_dotdot()?;
                        let hi = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b':')?;
                        let body = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b')')?;
                        CanonExpr::Quant {
                            kind,
                            var,
                            lo,
                            hi,
                            body,
                        }
                    }
                    _ if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let args = self.parse_expr_list_until(b')', d)?;
                        CanonExpr::Call { func: w, args }
                    }
                    _ => CanonExpr::Var(w),
                }
            }
            other => {
                return Err(CanonSpecError::Parse(format!(
                    "expected expression, found {other:?}"
                )));
            }
        };

        let mut postfix_depth = d;
        loop {
            if self.eat_pun(b'.') {
                postfix_depth = postfix_depth
                    .checked_sub(1)
                    .ok_or_else(|| CanonSpecError::Parse("expr nesting depth exceeds 64".into()))?;
                let field = self.expect_ident()?;
                base = CanonExpr::Field {
                    base: Box::new(base),
                    field,
                };
            } else if self.eat_pun(b'[') {
                postfix_depth = postfix_depth
                    .checked_sub(1)
                    .ok_or_else(|| CanonSpecError::Parse("expr nesting depth exceeds 64".into()))?;
                let idx = Box::new(self.parse_expr(postfix_depth)?);
                self.expect_pun(b']')?;
                base = CanonExpr::Index {
                    base: Box::new(base),
                    idx,
                };
            } else {
                break;
            }
        }
        Ok(base)
    }

    fn parse_ident_list_until(&mut self, close: u8) -> Result<Vec<String>, CanonSpecError> {
        let mut out = Vec::new();
        if self.eat_pun(close) {
            return Ok(out);
        }
        loop {
            out.push(self.expect_ident()?);
            if out.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("ident list exceeds cap".into()));
            }
            if self.eat_pun(b',') {
                continue;
            }
            self.expect_pun(close)?;
            break;
        }
        Ok(out)
    }

    fn parse_expr_list_until(
        &mut self,
        close: u8,
        depth: usize,
    ) -> Result<Vec<CanonExpr>, CanonSpecError> {
        let mut out = Vec::new();
        if self.eat_pun(close) {
            return Ok(out);
        }
        loop {
            out.push(self.parse_expr(depth)?);
            if out.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("expr list exceeds cap".into()));
            }
            if self.eat_pun(b',') {
                continue;
            }
            self.expect_pun(close)?;
            break;
        }
        Ok(out)
    }

    fn parse_params(&mut self) -> Result<Vec<CanonParam>, CanonSpecError> {
        self.expect_pun(b'(')?;
        let mut out = Vec::new();
        if self.eat_pun(b')') {
            return Ok(out);
        }
        loop {
            let name = self.expect_ident()?;
            self.expect_pun(b':')?;
            let ty = self.parse_type(CANON_MAX_DEPTH)?;
            out.push(CanonParam { name, ty });
            if out.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("param list exceeds cap".into()));
            }
            if self.eat_pun(b',') {
                continue;
            }
            self.expect_pun(b')')?;
            break;
        }
        if has_dup_names(out.iter().map(|p| p.name.as_str())) {
            return Err(CanonSpecError::Parse("duplicate parameter name".into()));
        }
        Ok(out)
    }

    fn parse_pure(&mut self) -> Result<CanonPure, CanonSpecError> {
        let name = self.expect_ident()?;
        let params = self.parse_params()?;
        self.expect_op(CanonBinOp::Imp)?;
        let ret_ty = self.parse_type(CANON_MAX_DEPTH)?;
        self.expect_pun(b'{')?;
        self.expect_kw("dom")?;
        let dom = self.parse_expr(CANON_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("accept")?;
        self.expect_kw("iff")?;
        let accept = self.parse_expr(CANON_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("ensure")?;
        let ensure = self.parse_expr(CANON_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("tie")?;
        let tie = match self.expect_ident()?.as_str() {
            "any" => CanonTiePolicy::Any,
            "smallest" => CanonTiePolicy::Smallest,
            "largest" => CanonTiePolicy::Largest,
            "lexicographic" => CanonTiePolicy::Lexicographic,
            "unique" => CanonTiePolicy::Unique,
            o => return Err(CanonSpecError::Parse(format!("unknown tie policy '{o}'"))),
        };
        self.expect_pun(b';')?;
        self.expect_pun(b'}')?;
        Ok(CanonPure {
            name,
            params,
            ret_ty,
            dom,
            accept,
            ensure,
            tie,
        })
    }

    fn parse_transition(&mut self) -> Result<CanonTransition, CanonSpecError> {
        let name = self.expect_ident()?;
        self.expect_pun(b'{')?;
        let mut states = Vec::new();
        let mut handlers = Vec::new();
        let mut invariants = Vec::new();
        let mut conserves = Vec::new();
        let mut releases = Vec::new();

        while self.eat_kw("state") {
            let durability = match self.expect_ident()?.as_str() {
                "durable" => CanonDurability::Durable,
                "ephemeral" => CanonDurability::Ephemeral,
                "secret" => CanonDurability::Secret,
                o => return Err(CanonSpecError::Parse(format!("unknown durability '{o}'"))),
            };
            let sname = self.expect_ident()?;
            self.expect_pun(b':')?;
            let ty = self.parse_type(CANON_MAX_DEPTH)?;
            self.expect_pun(b'=')?;
            let init = self.parse_expr(CANON_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            states.push(CanonStateField {
                durability,
                name: sname,
                ty,
                init,
            });
            if states.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("state count exceeds cap".into()));
            }
        }
        if has_dup_names(states.iter().map(|s| s.name.as_str())) {
            return Err(CanonSpecError::Parse(
                "duplicate transition state name".into(),
            ));
        }

        while self.eat_kw("on") {
            let hname = self.expect_ident()?;
            let params = self.parse_params()?;
            self.expect_op(CanonBinOp::Imp)?;
            self.expect_kw("Result")?;
            self.expect_op(CanonBinOp::Lt)?;
            let ok_ty = self.parse_type(CANON_MAX_DEPTH)?;
            self.expect_pun(b',')?;
            let err_ty = self.parse_type(CANON_MAX_DEPTH)?;
            self.expect_op(CanonBinOp::Gt)?;
            self.expect_pun(b'{')?;
            self.expect_kw("dom")?;
            let dom = self.parse_expr(CANON_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            self.expect_kw("accept")?;
            self.expect_kw("iff")?;
            let accept = self.parse_expr(CANON_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            self.expect_kw("changes")?;
            self.expect_kw("only")?;
            let changes = self.parse_ident_list_until(b';')?;
            self.expect_kw("emit")?;
            let mut emits = Vec::new();
            if !self.eat_pun(b';') {
                loop {
                    let ename = self.expect_ident()?;
                    self.expect_pun(b'(')?;
                    let args = self.parse_expr_list_until(b')', CANON_MAX_DEPTH)?;
                    emits.push(CanonEffectCall { name: ename, args });
                    if emits.len() > CANON_MAX_EFFECTS_PER_STEP {
                        return Err(CanonSpecError::Parse(
                            "handler exceeds CANON_MAX_EFFECTS_PER_STEP".into(),
                        ));
                    }
                    if self.eat_pun(b',') {
                        continue;
                    }
                    self.expect_pun(b';')?;
                    break;
                }
            }
            self.expect_kw("ensure")?;
            let ensure = self.parse_expr(CANON_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            self.expect_pun(b'}')?;
            handlers.push(CanonHandler {
                name: hname,
                params,
                ok_ty,
                err_ty,
                dom,
                accept,
                changes,
                emits,
                ensure,
            });
            if handlers.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("handler count exceeds cap".into()));
            }
        }
        if has_dup_names(handlers.iter().map(|h| h.name.as_str())) {
            return Err(CanonSpecError::Parse(
                "duplicate transition handler name".into(),
            ));
        }

        while self.eat_kw("invariant") {
            invariants.push(self.parse_expr(CANON_MAX_DEPTH)?);
            self.expect_pun(b';')?;
            if invariants.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("invariant count exceeds cap".into()));
            }
        }
        while self.eat_kw("conserve") {
            conserves.push(self.parse_expr(CANON_MAX_DEPTH)?);
            self.expect_pun(b';')?;
            if conserves.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("conserve count exceeds cap".into()));
            }
        }
        while self.eat_kw("release") {
            let rname = self.expect_ident()?;
            self.expect_kw("on")?;
            let handler = self.expect_ident()?;
            self.expect_kw("when")?;
            let when_e = self.parse_expr(CANON_MAX_DEPTH)?;
            self.expect_kw("reveal")?;
            let reveal_e = self.parse_expr(CANON_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            releases.push(CanonRelease {
                name: rname,
                handler,
                when_e,
                reveal_e,
            });
            if releases.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("release count exceeds cap".into()));
            }
        }
        self.expect_pun(b'}')?;
        Ok(CanonTransition {
            name,
            states,
            handlers,
            invariants,
            conserves,
            releases,
        })
    }

    fn parse_birel(&mut self) -> Result<CanonBiRel, CanonSpecError> {
        let name = self.expect_ident()?;
        self.expect_pun(b'(')?;
        let a_name = self.expect_ident()?;
        self.expect_pun(b':')?;
        let a_ty = self.parse_type(CANON_MAX_DEPTH)?;
        self.expect_op(CanonBinOp::Iff)?;
        let b_name = self.expect_ident()?;
        self.expect_pun(b':')?;
        let b_ty = self.parse_type(CANON_MAX_DEPTH)?;
        self.expect_pun(b')')?;
        if a_name == b_name {
            return Err(CanonSpecError::Parse(
                "duplicate birel endpoint name".into(),
            ));
        }
        self.expect_pun(b'{')?;
        self.expect_kw("dom_fwd")?;
        let dom_fwd = self.parse_expr(CANON_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("dom_inv")?;
        let dom_inv = self.parse_expr(CANON_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("canon_a")?;
        let canon_a = self.parse_expr(CANON_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("canon_b")?;
        let canon_b = self.parse_expr(CANON_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("rel")?;
        let rel = self.parse_expr(CANON_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_pun(b'}')?;
        Ok(CanonBiRel {
            name,
            a_name,
            a_ty,
            b_name,
            b_ty,
            dom_fwd,
            dom_inv,
            canon_a,
            canon_b,
            rel,
        })
    }

    fn parse_compose(&mut self) -> Result<CanonCompose, CanonSpecError> {
        let name = self.expect_ident()?;
        self.expect_pun(b'{')?;
        let mut children = Vec::new();
        let mut routes = Vec::new();
        let mut invariants = Vec::new();

        while self.eat_kw("child") {
            let alias = self.expect_ident()?;
            self.expect_pun(b':')?;
            let hex = self.expect_str()?;
            if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
                return Err(CanonSpecError::Parse(
                    "compose child behavior_id must be 64 lowercase hex chars".into(),
                ));
            }
            self.expect_pun(b';')?;
            children.push(CanonChild {
                alias,
                behavior_id_hex: hex,
            });
            if children.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("child count exceeds cap".into()));
            }
        }
        if has_dup_names(children.iter().map(|c| c.alias.as_str())) {
            return Err(CanonSpecError::Parse(
                "duplicate compose child alias".into(),
            ));
        }

        while self.eat_kw("route") {
            let src_alias = self.expect_ident()?;
            self.expect_pun(b'.')?;
            let src_eff = self.expect_ident()?;
            self.expect_op(CanonBinOp::Imp)?;
            let dst_alias = self.expect_ident()?;
            self.expect_pun(b'.')?;
            let dst_cmd = self.expect_ident()?;
            self.expect_pun(b';')?;
            routes.push(CanonRoute {
                src_alias,
                src_eff,
                dst_alias,
                dst_cmd,
            });
            if routes.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("route count exceeds cap".into()));
            }
        }

        while self.eat_kw("invariant") {
            invariants.push(self.parse_expr(CANON_MAX_DEPTH)?);
            self.expect_pun(b';')?;
            if invariants.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse("invariant count exceeds cap".into()));
            }
        }
        self.expect_pun(b'}')?;
        Ok(CanonCompose {
            name,
            children,
            routes,
            invariants,
        })
    }

    fn parse_deploy(&mut self) -> Result<CanonDeploy, CanonSpecError> {
        self.expect_pun(b'{')?;
        self.expect_kw("checker_version")?;
        let checker_version = self.expect_num()?;
        if checker_version != CANON_CHECKER_VERSION {
            return Err(CanonSpecError::Parse(format!(
                "unsupported checker_version {checker_version} (expected {CANON_CHECKER_VERSION})"
            )));
        }
        self.expect_pun(b';')?;
        self.expect_kw("target")?;
        let target = self.expect_ident()?;
        self.expect_pun(b';')?;
        self.expect_kw("budget")?;
        self.expect_kw("steps")?;
        self.expect_op(CanonBinOp::Le)?;
        let lin_num = self.expect_num()?;
        self.expect_op(CanonBinOp::Div)?;
        let lin_den = self.expect_num()?;
        if lin_den == 0 {
            return Err(CanonSpecError::Parse("step budget lin_den == 0".into()));
        }
        self.expect_op(CanonBinOp::Mul)?;
        self.expect_kw("n")?;
        self.expect_op(CanonBinOp::Add)?;
        let log_mul = self.expect_num()?;
        self.expect_op(CanonBinOp::Mul)?;
        self.expect_kw("log2")?;
        self.expect_pun(b'(')?;
        self.expect_kw("n")?;
        self.expect_pun(b')')?;
        self.expect_op(CanonBinOp::Add)?;
        let quad_mul = self.expect_num()?;
        self.expect_op(CanonBinOp::Mul)?;
        self.expect_kw("n")?;
        self.expect_op(CanonBinOp::BitXor)?;
        if self.expect_num()? != 2 {
            return Err(CanonSpecError::Parse(
                "expected 'n ^ 2' in step budget".into(),
            ));
        }
        self.expect_op(CanonBinOp::Add)?;
        let const_val = self.expect_num()?;
        self.expect_pun(b';')?;
        self.expect_kw("max_effects")?;
        self.expect_op(CanonBinOp::Le)?;
        let max_effects = self.expect_num()?;
        self.expect_pun(b';')?;
        self.expect_kw("max_mem_bytes")?;
        self.expect_op(CanonBinOp::Le)?;
        let max_mem_bytes = self.expect_num()?;
        self.expect_pun(b';')?;
        self.expect_kw("memory_mode")?;
        let memory_mode = match self.expect_ident()?.as_str() {
            "private" => CanonMemoryMode::Private,
            "shared_regions" => CanonMemoryMode::SharedRegions,
            o => {
                return Err(CanonSpecError::Parse(format!("unknown memory_mode '{o}'")));
            }
        };
        self.expect_pun(b';')?;
        let mut extra_constraints = Vec::new();
        while self.eat_kw("constraint") {
            let k = self.expect_ident()?;
            self.expect_pun(b'=')?;
            let v = self.expect_str()?;
            self.expect_pun(b';')?;
            extra_constraints.push((k, v));
            if extra_constraints.len() > CANON_MAX_LIST_LEN {
                return Err(CanonSpecError::Parse(
                    "extra_constraints count exceeds cap".into(),
                ));
            }
        }
        if extra_constraints.windows(2).any(|w| w[0].0 >= w[1].0) {
            return Err(CanonSpecError::Parse(
                "deploy extra_constraints keys must be strictly ascending".into(),
            ));
        }
        self.expect_pun(b'}')?;
        Ok(CanonDeploy {
            checker_version,
            target,
            step_budget: CanonStepBudget {
                lin_num,
                lin_den,
                log_mul,
                quad_mul,
                const_val,
            },
            max_effects,
            max_mem_bytes,
            memory_mode,
            extra_constraints,
        })
    }

    fn parse_file(&mut self) -> Result<CanonBundle, CanonSpecError> {
        self.expect_kw("canonical")?;
        let beh = match self.expect_ident()?.as_str() {
            "pure" => CanonBehavior::Pure(self.parse_pure()?),
            "transition" => CanonBehavior::Transition(self.parse_transition()?),
            "birel" => CanonBehavior::BiRel(self.parse_birel()?),
            "compose" => CanonBehavior::Compose(self.parse_compose()?),
            o => {
                return Err(CanonSpecError::Parse(format!(
                    "expected pure|transition|birel|compose after canonical, found '{o}'"
                )));
            }
        };
        let deploy = if self.eat_kw("deploy") {
            Some(self.parse_deploy()?)
        } else {
            None
        };
        if let Some(extra) = self.peek() {
            return Err(CanonSpecError::Parse(format!(
                "unexpected trailing token {extra:?}"
            )));
        }
        let _ = self.peek2();
        Ok(CanonBundle {
            behavior: beh,
            deploy,
        })
    }
}

/// Strictly parse normalized `canonical` source bytes into a `CanonBundle`.
pub fn parse_canonical(src: &[u8]) -> Result<CanonBundle, CanonSpecError> {
    let toks = lex_canon(src)?;
    let mut parser = Parser::new(toks);
    parser.parse_file()
}

struct Writer(Vec<u8>);

impl Writer {
    fn new() -> Self {
        Self(Vec::new())
    }
    fn u8(&mut self, v: u8) {
        self.0.push(v);
    }
    fn u32(&mut self, v: u32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn i64(&mut self, v: i64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn s(&mut self, s: &str) {
        self.u32(s.len() as u32);
        self.0.extend_from_slice(s.as_bytes());
    }
    fn list<T>(&mut self, xs: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.u32(xs.len() as u32);
        for x in xs {
            f(self, x);
        }
    }
    fn ty(&mut self, ty: &CanonType) {
        match ty {
            CanonType::Unit => self.u8(0),
            CanonType::Bool => self.u8(1),
            CanonType::U8 => self.u8(2),
            CanonType::U64 => self.u8(3),
            CanonType::I64 => self.u8(4),
            CanonType::Int => self.u8(5),
            CanonType::Rat => self.u8(6),
            CanonType::BitVec(w) => {
                self.u8(7);
                self.u64(*w);
            }
            CanonType::Seq {
                elem,
                min_len,
                max_len,
            } => {
                self.u8(8);
                self.ty(elem);
                self.u64(*min_len);
                self.u64(*max_len);
            }
            CanonType::Map { key, val, max_cap } => {
                self.u8(9);
                self.ty(key);
                self.ty(val);
                self.u64(*max_cap);
            }
            CanonType::Result { ok, err } => {
                self.u8(10);
                self.ty(ok);
                self.ty(err);
            }
            CanonType::Option(inner) => {
                self.u8(11);
                self.ty(inner);
            }
            CanonType::Named(nm) => {
                self.u8(12);
                self.s(nm);
            }
            CanonType::Linear(inner) => {
                self.u8(13);
                self.ty(inner);
            }
            CanonType::Secret(inner) => {
                self.u8(14);
                self.ty(inner);
            }
        }
    }
    fn expr(&mut self, e: &CanonExpr) {
        match e {
            CanonExpr::UnitLit => self.u8(0),
            CanonExpr::BoolLit(b) => {
                self.u8(1);
                self.u8(u8::from(*b));
            }
            CanonExpr::U64Lit(v) => {
                self.u8(2);
                self.u64(*v);
            }
            CanonExpr::I64Lit(v) => {
                self.u8(3);
                self.i64(*v);
            }
            CanonExpr::RatLit { num, den } => {
                self.u8(4);
                self.i64(*num);
                self.u64(*den);
            }
            CanonExpr::StrLit(s) => {
                self.u8(5);
                self.s(s);
            }
            CanonExpr::Var(nm) => {
                self.u8(6);
                self.s(nm);
            }
            CanonExpr::Old(nm) => {
                self.u8(7);
                self.s(nm);
            }
            CanonExpr::Next(nm) => {
                self.u8(8);
                self.s(nm);
            }
            CanonExpr::Field { base, field } => {
                self.u8(9);
                self.expr(base);
                self.s(field);
            }
            CanonExpr::Index { base, idx } => {
                self.u8(10);
                self.expr(base);
                self.expr(idx);
            }
            CanonExpr::Call { func, args } => {
                self.u8(11);
                self.s(func);
                self.list(args, Writer::expr);
            }
            CanonExpr::UnOp { op, arg } => {
                self.u8(12);
                self.u8(*op as u8);
                self.expr(arg);
            }
            CanonExpr::BinOp { op, lhs, rhs } => {
                self.u8(13);
                self.u8(*op as u8);
                self.expr(lhs);
                self.expr(rhs);
            }
            CanonExpr::Let { name, val, body } => {
                self.u8(14);
                self.s(name);
                self.expr(val);
                self.expr(body);
            }
            CanonExpr::If {
                cond,
                then_e,
                else_e,
            } => {
                self.u8(15);
                self.expr(cond);
                self.expr(then_e);
                self.expr(else_e);
            }
            CanonExpr::Match { scrut, arms } => {
                self.u8(16);
                self.expr(scrut);
                self.list(arms, |w, (c, bs, b)| {
                    w.s(c);
                    w.list(bs, |w2, x| w2.s(x));
                    w.expr(b);
                });
            }
            CanonExpr::Quant {
                kind,
                var,
                lo,
                hi,
                body,
            } => {
                self.u8(17);
                self.u8(*kind as u8);
                self.s(var);
                self.expr(lo);
                self.expr(hi);
                self.expr(body);
            }
        }
    }
    fn params(&mut self, ps: &[CanonParam]) {
        self.list(ps, |w, p| {
            w.s(&p.name);
            w.ty(&p.ty);
        });
    }
}

/// Encode `CanonBehavior` into canonical `WRLBEH\0\0` TLV bytes (byte-for-byte mirror of Tier 0A).
pub fn encode_beh_tlv(beh: &CanonBehavior) -> Vec<u8> {
    let mut w = Writer::new();
    w.0.extend_from_slice(CANON_MAGIC_BEH);
    w.u64(CANON_TLV_VERSION);
    w.u64(CANON_CHECKER_VERSION);
    match beh {
        CanonBehavior::Pure(p) => {
            w.u8(0);
            w.s(&p.name);
            w.params(&p.params);
            w.ty(&p.ret_ty);
            w.expr(&p.dom);
            w.expr(&p.accept);
            w.expr(&p.ensure);
            w.u8(p.tie as u8);
        }
        CanonBehavior::Transition(t) => {
            w.u8(1);
            w.s(&t.name);
            w.list(&t.states, |w, sf| {
                w.u8(sf.durability as u8);
                w.s(&sf.name);
                w.ty(&sf.ty);
                w.expr(&sf.init);
            });
            w.list(&t.handlers, |w, h| {
                w.s(&h.name);
                w.params(&h.params);
                w.ty(&h.ok_ty);
                w.ty(&h.err_ty);
                w.expr(&h.dom);
                w.expr(&h.accept);
                w.list(&h.changes, |w2, c| w2.s(c));
                w.list(&h.emits, |w2, ec| {
                    w2.s(&ec.name);
                    w2.list(&ec.args, Writer::expr);
                });
                w.expr(&h.ensure);
            });
            w.list(&t.invariants, Writer::expr);
            w.list(&t.conserves, Writer::expr);
            w.list(&t.releases, |w, r| {
                w.s(&r.name);
                w.s(&r.handler);
                w.expr(&r.when_e);
                w.expr(&r.reveal_e);
            });
        }
        CanonBehavior::BiRel(b) => {
            w.u8(2);
            w.s(&b.name);
            w.s(&b.a_name);
            w.ty(&b.a_ty);
            w.s(&b.b_name);
            w.ty(&b.b_ty);
            w.expr(&b.dom_fwd);
            w.expr(&b.dom_inv);
            w.expr(&b.canon_a);
            w.expr(&b.canon_b);
            w.expr(&b.rel);
        }
        CanonBehavior::Compose(c) => {
            w.u8(3);
            w.s(&c.name);
            w.list(&c.children, |w, ch| {
                w.s(&ch.alias);
                w.s(&ch.behavior_id_hex);
            });
            w.list(&c.routes, |w, rt| {
                w.s(&rt.src_alias);
                w.s(&rt.src_eff);
                w.s(&rt.dst_alias);
                w.s(&rt.dst_cmd);
            });
            w.list(&c.invariants, Writer::expr);
        }
    }
    w.0
}

/// Encode `CanonDeploy` into canonical `WRLDEP\0\0` TLV bytes (byte-for-byte mirror of Tier 0A).
pub fn encode_dep_tlv(dep: &CanonDeploy) -> Vec<u8> {
    let mut w = Writer::new();
    w.0.extend_from_slice(CANON_MAGIC_DEP);
    w.u64(CANON_TLV_VERSION);
    w.u64(dep.checker_version);
    w.s(&dep.target);
    let b = dep.step_budget;
    for v in [
        b.lin_num,
        b.lin_den,
        b.log_mul,
        b.quad_mul,
        b.const_val,
        dep.max_effects,
        dep.max_mem_bytes,
    ] {
        w.u64(v);
    }
    w.u8(dep.memory_mode as u8);
    w.list(&dep.extra_constraints, |w, (k, v)| {
        w.s(k);
        w.s(v);
    });
    w.0
}

/// Compute canonical `BehaviorId` (`wrela.behavior`).
pub fn compute_behavior_id(
    defaults: &[u8],
    beh_tlv: &[u8],
    imported_semantic_digests: &[Digest],
) -> BehaviorId {
    let mut sorted = imported_semantic_digests.to_vec();
    sorted.sort();
    sorted.dedup();
    let mut h = Hasher::new();
    h.update_domain(BEHAVIOR_DOMAIN);
    h.update_len_prefixed(defaults);
    h.update_len_prefixed(beh_tlv);
    for d in &sorted {
        h.update_len_prefixed(d.as_bytes());
    }
    BehaviorId::new(h.finalize())
}

/// Compute canonical `DeployId` (`wrela.deploy`).
pub fn compute_deploy_id(behavior_id: BehaviorId, dep_tlv: &[u8]) -> DeployId {
    let mut h = Hasher::new();
    h.update_domain(DEPLOY_DOMAIN);
    h.update_len_prefixed(behavior_id.as_bytes());
    h.update_len_prefixed(dep_tlv);
    DeployId::new(h.finalize())
}

/// Parse, validate, encode TLVs, and compute versioned `BehaviorId`/`DeployId` for a Canonical spec.
pub fn check_canonical_bytes(
    src: &[u8],
    defaults: &[u8],
    imported_semantic_digests: &[Digest],
) -> Result<CheckedCanonical, CanonSpecError> {
    let bundle = parse_canonical(src)?;
    let behavior_tlv = encode_beh_tlv(&bundle.behavior);
    let deploy_tlv = bundle
        .deploy
        .as_ref()
        .map(encode_dep_tlv)
        .unwrap_or_default();
    let behavior_id = compute_behavior_id(defaults, &behavior_tlv, imported_semantic_digests);
    let deploy_id = compute_deploy_id(behavior_id, &deploy_tlv);
    let (min_n, max_n) = bundle.behavior.size_range();
    Ok(CheckedCanonical {
        bundle,
        spec_sha256: sha256(src),
        behavior_tlv,
        deploy_tlv,
        behavior_id,
        deploy_id,
        source_authority: CANONICAL_ONLY_AUTHORITY,
        spec_version: SPEC_VERSION_CANONICAL,
        checker_version: CANON_CHECKER_VERSION,
        tlv_version: CANON_TLV_VERSION,
        min_n,
        max_n,
    })
}

fn lean_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            other => out.push(other as char),
        }
    }
    out.push('"');
    out
}

fn lean_int(v: i64) -> String {
    if v < 0 {
        format!("(Int.negSucc {})", v.unsigned_abs() - 1)
    } else {
        format!("(Int.ofNat {v})")
    }
}

fn lean_list<T>(xs: &[T], f: impl FnMut(&T) -> String) -> String {
    let inner = xs.iter().map(f).collect::<Vec<_>>().join(", ");
    format!("[{inner}]")
}

pub fn emit_canon_type_lean(ty: &CanonType) -> String {
    const PFX: &str = "WrelaCore.Core.Canonical.CanonType";
    match ty {
        CanonType::Unit => format!("{PFX}.unit"),
        CanonType::Bool => format!("{PFX}.bool"),
        CanonType::U8 => format!("{PFX}.u8"),
        CanonType::U64 => format!("{PFX}.u64"),
        CanonType::I64 => format!("{PFX}.i64"),
        CanonType::Int => format!("{PFX}.int"),
        CanonType::Rat => format!("{PFX}.rat"),
        CanonType::BitVec(w) => format!("({PFX}.bitVec {w})"),
        CanonType::Seq {
            elem,
            min_len,
            max_len,
        } => format!(
            "({PFX}.seq {} {min_len} {max_len})",
            emit_canon_type_lean(elem)
        ),
        CanonType::Map { key, val, max_cap } => format!(
            "({PFX}.map {} {} {max_cap})",
            emit_canon_type_lean(key),
            emit_canon_type_lean(val)
        ),
        CanonType::Result { ok, err } => format!(
            "({PFX}.result {} {})",
            emit_canon_type_lean(ok),
            emit_canon_type_lean(err)
        ),
        CanonType::Option(i) => format!("({PFX}.option {})", emit_canon_type_lean(i)),
        CanonType::Named(nm) => format!("({PFX}.named {})", lean_str(nm)),
        CanonType::Linear(i) => format!("({PFX}.linear {})", emit_canon_type_lean(i)),
        CanonType::Secret(i) => format!("({PFX}.secret {})", emit_canon_type_lean(i)),
    }
}

pub fn emit_canon_expr_lean(e: &CanonExpr) -> String {
    const PFX: &str = "WrelaCore.Core.Canonical.CanonExpr";
    match e {
        CanonExpr::UnitLit => format!("{PFX}.unitLit"),
        CanonExpr::BoolLit(b) => {
            format!("({PFX}.boolLit {})", if *b { "true" } else { "false" })
        }
        CanonExpr::U64Lit(v) => format!("({PFX}.u64Lit {v})"),
        CanonExpr::I64Lit(v) => format!("({PFX}.i64Lit {})", lean_int(*v)),
        CanonExpr::RatLit { num, den } => {
            format!("({PFX}.ratLit {} {den})", lean_int(*num))
        }
        CanonExpr::StrLit(s) => format!("({PFX}.strLit {})", lean_str(s)),
        CanonExpr::Var(nm) => format!("({PFX}.var {})", lean_str(nm)),
        CanonExpr::Old(nm) => format!("({PFX}.old {})", lean_str(nm)),
        CanonExpr::Next(nm) => format!("({PFX}.next {})", lean_str(nm)),
        CanonExpr::Field { base, field } => format!(
            "({PFX}.field {} {})",
            emit_canon_expr_lean(base),
            lean_str(field)
        ),
        CanonExpr::Index { base, idx } => format!(
            "({PFX}.index {} {})",
            emit_canon_expr_lean(base),
            emit_canon_expr_lean(idx)
        ),
        CanonExpr::Call { func, args } => format!(
            "({PFX}.call {} {})",
            lean_str(func),
            lean_list(args, emit_canon_expr_lean)
        ),
        CanonExpr::UnOp { op, arg } => format!(
            "({PFX}.unOp WrelaCore.Core.Canonical.CanonUnOp.{} {})",
            op.lean_ctor(),
            emit_canon_expr_lean(arg)
        ),
        CanonExpr::BinOp { op, lhs, rhs } => format!(
            "({PFX}.binOp WrelaCore.Core.Canonical.CanonBinOp.{} {} {})",
            op.lean_ctor(),
            emit_canon_expr_lean(lhs),
            emit_canon_expr_lean(rhs)
        ),
        CanonExpr::Let { name, val, body } => format!(
            "({PFX}.letE {} {} {})",
            lean_str(name),
            emit_canon_expr_lean(val),
            emit_canon_expr_lean(body)
        ),
        CanonExpr::If {
            cond,
            then_e,
            else_e,
        } => format!(
            "({PFX}.ifE {} {} {})",
            emit_canon_expr_lean(cond),
            emit_canon_expr_lean(then_e),
            emit_canon_expr_lean(else_e)
        ),
        CanonExpr::Match { scrut, arms } => {
            let arms_s = lean_list(arms, |(ctor, binds, body)| {
                format!(
                    "({}, {}, {})",
                    lean_str(ctor),
                    lean_list(binds, |b| lean_str(b)),
                    emit_canon_expr_lean(body)
                )
            });
            format!("({PFX}.matchE {} {arms_s})", emit_canon_expr_lean(scrut))
        }
        CanonExpr::Quant {
            kind,
            var,
            lo,
            hi,
            body,
        } => format!(
            "({PFX}.quant WrelaCore.Core.Canonical.CanonQuantKind.{} {} {} {} {})",
            kind.lean_ctor(),
            lean_str(var),
            emit_canon_expr_lean(lo),
            emit_canon_expr_lean(hi),
            emit_canon_expr_lean(body)
        ),
    }
}

fn emit_canon_param_lean(p: &CanonParam) -> String {
    format!(
        "{{ name := {}, ty := {} }}",
        lean_str(&p.name),
        emit_canon_type_lean(&p.ty)
    )
}

pub fn emit_canon_behavior_lean(beh: &CanonBehavior) -> String {
    const PFX: &str = "WrelaCore.Core.Canonical.CanonBehavior";
    match beh {
        CanonBehavior::Pure(p) => format!(
            "{PFX}.pure {{ name := {}, params := {}, retTy := {}, dom := {}, accept := {}, ensure := {}, tie := WrelaCore.Core.Canonical.CanonTiePolicy.{} }}",
            lean_str(&p.name),
            lean_list(&p.params, emit_canon_param_lean),
            emit_canon_type_lean(&p.ret_ty),
            emit_canon_expr_lean(&p.dom),
            emit_canon_expr_lean(&p.accept),
            emit_canon_expr_lean(&p.ensure),
            p.tie.lean_ctor()
        ),
        CanonBehavior::Transition(t) => {
            let states = lean_list(&t.states, |sf| {
                format!(
                    "{{ durability := WrelaCore.Core.Canonical.CanonDurability.{}, name := {}, ty := {}, initExpr := {} }}",
                    sf.durability.lean_ctor(),
                    lean_str(&sf.name),
                    emit_canon_type_lean(&sf.ty),
                    emit_canon_expr_lean(&sf.init)
                )
            });
            let handlers = lean_list(&t.handlers, |h| {
                let emits = lean_list(&h.emits, |ec| {
                    format!(
                        "{{ name := {}, args := {} }}",
                        lean_str(&ec.name),
                        lean_list(&ec.args, emit_canon_expr_lean)
                    )
                });
                format!(
                    "{{ name := {}, params := {}, okTy := {}, errTy := {}, dom := {}, accept := {}, changes := {}, emits := {}, ensure := {} }}",
                    lean_str(&h.name),
                    lean_list(&h.params, emit_canon_param_lean),
                    emit_canon_type_lean(&h.ok_ty),
                    emit_canon_type_lean(&h.err_ty),
                    emit_canon_expr_lean(&h.dom),
                    emit_canon_expr_lean(&h.accept),
                    lean_list(&h.changes, |c| lean_str(c)),
                    emits,
                    emit_canon_expr_lean(&h.ensure)
                )
            });
            let releases = lean_list(&t.releases, |r| {
                format!(
                    "{{ name := {}, handler := {}, whenE := {}, revealE := {} }}",
                    lean_str(&r.name),
                    lean_str(&r.handler),
                    emit_canon_expr_lean(&r.when_e),
                    emit_canon_expr_lean(&r.reveal_e)
                )
            });
            format!(
                "{PFX}.transition {{ name := {}, states := {states}, handlers := {handlers}, invariants := {}, conserves := {}, releases := {releases} }}",
                lean_str(&t.name),
                lean_list(&t.invariants, emit_canon_expr_lean),
                lean_list(&t.conserves, emit_canon_expr_lean)
            )
        }
        CanonBehavior::BiRel(b) => format!(
            "{PFX}.birel {{ name := {}, aName := {}, aTy := {}, bName := {}, bTy := {}, domFwd := {}, domInv := {}, canonA := {}, canonB := {}, rel := {} }}",
            lean_str(&b.name),
            lean_str(&b.a_name),
            emit_canon_type_lean(&b.a_ty),
            lean_str(&b.b_name),
            emit_canon_type_lean(&b.b_ty),
            emit_canon_expr_lean(&b.dom_fwd),
            emit_canon_expr_lean(&b.dom_inv),
            emit_canon_expr_lean(&b.canon_a),
            emit_canon_expr_lean(&b.canon_b),
            emit_canon_expr_lean(&b.rel)
        ),
        CanonBehavior::Compose(c) => {
            let children = lean_list(&c.children, |ch| {
                format!(
                    "{{ aliasName := {}, behaviorIdHex := {} }}",
                    lean_str(&ch.alias),
                    lean_str(&ch.behavior_id_hex)
                )
            });
            let routes = lean_list(&c.routes, |rt| {
                format!(
                    "{{ srcAlias := {}, srcEff := {}, dstAlias := {}, dstCmd := {} }}",
                    lean_str(&rt.src_alias),
                    lean_str(&rt.src_eff),
                    lean_str(&rt.dst_alias),
                    lean_str(&rt.dst_cmd)
                )
            });
            format!(
                "{PFX}.compose {{ name := {}, children := {children}, routes := {routes}, invariants := {} }}",
                lean_str(&c.name),
                lean_list(&c.invariants, emit_canon_expr_lean)
            )
        }
    }
}

pub fn emit_canon_deploy_lean(dep: &CanonDeploy) -> String {
    let b = dep.step_budget;
    let extras = lean_list(&dep.extra_constraints, |(k, v)| {
        format!("({}, {})", lean_str(k), lean_str(v))
    });
    format!(
        "{{ checkerVersion := {}, target := {}, stepBudget := {{ linNum := {}, linDen := {}, logMul := {}, quadMul := {}, constVal := {} }}, maxEffects := {}, maxMemBytes := {}, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.{}, extraConstraints := {extras} }}",
        dep.checker_version,
        lean_str(&dep.target),
        b.lin_num,
        b.lin_den,
        b.log_mul,
        b.quad_mul,
        b.const_val,
        dep.max_effects,
        dep.max_mem_bytes,
        dep.memory_mode.lean_ctor()
    )
}

/// Resolve the Lean frame constant, optional `TargetMachine` import, and maximum
/// code-word ceiling for an accepted RV64 canonical deployment target profile.
pub fn rv64_target_frame_binding(
    target: &str,
) -> Result<(&'static str, Option<&'static str>, usize), CanonSpecError> {
    match target {
        "rv64im" | "rv64im_zbb" | "rv64imv" | "rv64ima_zkr" => Ok((
            "WrelaCore.Constitution.standardFrame",
            None,
            MAX_PROGRAM_WORDS,
        )),
        "rv64im_standard_16m" => Ok((
            "WrelaCore.TargetMachine.rv64Standard16mFrame",
            Some("WrelaCore.TargetMachine"),
            STANDARD_16M_MAX_PROGRAM_WORDS,
        )),
        "rv64im_bulk_64m" => Ok((
            "WrelaCore.TargetMachine.rv64Bulk64mFrame",
            Some("WrelaCore.TargetMachine"),
            BULK_64M_MAX_PROGRAM_WORDS,
        )),
        other => Err(CanonSpecError::InvalidProgram(format!(
            "unsupported canonical RV64 target profile '{other}'; expected rv64im, rv64im_standard_16m, rv64im_bulk_64m, rv64im_zbb, rv64imv, or rv64ima_zkr"
        ))),
    }
}

/// Emit deterministic target-parametric Canonical `Challenge.lean` targeting
/// `WrelaCore.Core.Canonical` (and `WrelaCore.TargetMachine` for `rv64im_standard_16m` /
/// `rv64im_bulk_64m` profiles).
pub fn emit_canonical_challenge_lean(
    bundle: &CanonBundle,
    words: &[u32],
    cost: &CostBound,
    min_n: u64,
    max_n: u64,
) -> Result<String, CanonSpecError> {
    if !cost.is_valid() {
        return Err(CanonSpecError::InvalidCostBound(
            "every axis of CostBound must have linear denominator >= 1".into(),
        ));
    }
    if min_n > max_n {
        return Err(CanonSpecError::InvalidCostBound(format!(
            "invalid size range: min_n ({min_n}) > max_n ({max_n})"
        )));
    }
    let Some(ref dep) = bundle.deploy else {
        return Err(CanonSpecError::MissingDeploy(format!(
            "canonical spec '{}' requires a `deploy {{ ... }}` block to emit RV64 Challenge.lean",
            bundle.behavior.name()
        )));
    };
    let (frame_const, extra_import, max_words) = rv64_target_frame_binding(&dep.target)?;
    if words.is_empty() || words.len() > max_words {
        return Err(CanonSpecError::InvalidProgram(format!(
            "candidate program word count ({}) outside 1..={max_words} for target '{}'",
            words.len(),
            dep.target
        )));
    }
    let beh_lean = emit_canon_behavior_lean(&bundle.behavior);
    let dep_lean = emit_canon_deploy_lean(dep);
    let words_list = words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();
    let target_import = match extra_import {
        Some(imp) => format!("import {imp}\n"),
        None => String::new(),
    };

    Ok(format!(
        "import WrelaCore.Core.Canonical\n{target_import}\n\
def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=\n  {beh_lean}\n\n\
def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=\n  {dep_lean}\n\n\
def candidateWords : List (BitVec 32) := sorry\n\n\
def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem candidate_words_exact :\n  candidateWords = [{words_list}] := sorry\n\n\
theorem candidate_cost_exact :\n  candidateCostBound = {cost_literal} := sorry\n\n\
theorem candidate_total_correct :\n  WrelaCore.Core.Canonical.TotalCorrectRv64 {frame_const} canonicalBehavior candidateWords candidateCostBound := sorry\n\n\
theorem candidate_budget_ok :\n  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound {min_n} {max_n} := sorry\n\n\
theorem spec_non_vacuous :\n  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := sorry\n"
    ))
}

pub fn emit_canonical_wasm_challenge_lean(
    bundle: &CanonBundle,
    raw_bytes: &[u8],
    sha256_bytes: &[u8; 32],
    cost: &CostBound,
    min_n: u64,
    max_n: u64,
    fuel_limit: u64,
) -> Result<String, CanonSpecError> {
    if !cost.is_valid() {
        return Err(CanonSpecError::InvalidCostBound(
            "every axis of CostBound must have linear denominator >= 1".into(),
        ));
    }
    if min_n > max_n {
        return Err(CanonSpecError::InvalidCostBound(format!(
            "invalid size range: min_n ({min_n}) > max_n ({max_n})"
        )));
    }
    let Some(ref dep) = bundle.deploy else {
        return Err(CanonSpecError::MissingDeploy(format!(
            "canonical spec '{}' requires a `deploy {{ ... }}` block to emit Wasm Challenge.lean",
            bundle.behavior.name()
        )));
    };
    if dep.target != "wasm_int" && dep.target != "wasm_simd128" {
        return Err(CanonSpecError::InvalidProgram(format!(
            "emit_canonical_wasm_challenge_lean requires deploy target 'wasm_int' or 'wasm_simd128', got '{}'",
            dep.target
        )));
    }
    if raw_bytes.is_empty() || raw_bytes.len() > 262_144 {
        return Err(CanonSpecError::InvalidProgram(format!(
            "candidate Wasm module byte length ({}) outside 1..=262144",
            raw_bytes.len()
        )));
    }
    let beh_lean = emit_canon_behavior_lean(&bundle.behavior);
    let dep_lean = emit_canon_deploy_lean(dep);
    let bytes_list = raw_bytes
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(", ");
    let digest_list = sha256_bytes
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();
    let eval_cost = cost.eval(max_n);
    if dep.target == "wasm_simd128" {
        let simd_budget = if eval_cost.alu == 0 {
            0
        } else {
            (eval_cost.alu / 4).max(1)
        };
        let alu_budget = eval_cost.alu - simd_budget;
        return Ok(format!(
            "import WrelaCore.Core.Canonical\nimport WrelaTargets.Isa.WasmSimdTarget\n\n\
def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=\n  {beh_lean}\n\n\
def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=\n  {dep_lean}\n\n\
def candidateContract : WrelaTargets.Isa.WasmSimdTarget.WasmSimdAppContract :=\n\
  {{ profile := .wasm_simd128_private, layout := WrelaTargets.Isa.WasmTarget.standardPrivateLayout, entryName := \"handle_frame\", entrySig := .i32PairToI32, expectedDigest := some [{digest_list}], fuelLimit := {fuel_limit}, costBound := {{ alu := {}, mem := {}, branch := {}, mulDiv := {}, call := 0, simd := {} }} }}\n\n\
def candidateBytes : List UInt8 := sorry\n\n\
def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem candidate_bytes_exact :\n  candidateBytes = [{bytes_list}] := sorry\n\n\
theorem candidate_cost_exact :\n  candidateCostBound = {cost_literal} := sorry\n\n\
theorem candidate_total_correct :\n  WrelaTargets.Isa.WasmSimdTarget.TotalCorrectWasmSimdCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound {min_n} {max_n} (some [{digest_list}]) := sorry\n\n\
theorem candidate_budget_ok :\n  WrelaTargets.Isa.WasmSimdTarget.WithinBudgetWasmSimdCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound {min_n} {max_n} := sorry\n\n\
theorem spec_non_vacuous :\n  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := sorry\n",
            alu_budget, eval_cost.mem, eval_cost.branch, eval_cost.mul_div, simd_budget
        ));
    }
    Ok(format!(
        "import WrelaCore.Core.Canonical\nimport WrelaTargets.Isa.WasmTarget\n\n\
def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=\n  {beh_lean}\n\n\
def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=\n  {dep_lean}\n\n\
def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=\n\
  {{ profile := .wasm_int_private, layout := WrelaTargets.Isa.WasmTarget.standardPrivateLayout, entryName := \"handle_frame\", entrySig := .i32PairToI32, expectedDigest := some [{digest_list}], fuelLimit := {fuel_limit}, costBound := {{ alu := {}, mem := {}, branch := {}, mulDiv := {}, call := 0 }} }}\n\n\
def candidateBytes : List UInt8 := sorry\n\n\
def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem candidate_bytes_exact :\n  candidateBytes = [{bytes_list}] := sorry\n\n\
theorem candidate_cost_exact :\n  candidateCostBound = {cost_literal} := sorry\n\n\
theorem candidate_total_correct :\n  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound {min_n} {max_n} (some [{digest_list}]) := sorry\n\n\
theorem candidate_budget_ok :\n  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound {min_n} {max_n} := sorry\n\n\
theorem spec_non_vacuous :\n  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := sorry\n",
        eval_cost.alu, eval_cost.mem, eval_cost.branch, eval_cost.mul_div
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

    #[test]
    fn parse_and_emit_pure_transition_birel_compose() {
        let pure_src = concat!(
            "# leading comment\n",
            "canonical\n",
            "pure min_u64(a : U64, b : U64) -> U64 {\n",
            "  dom true;\n",
            "  accept iff true;\n",
            "  ensure ((result <= a) && ((result <= b) && ((result == a) || (result == b))));\n",
            "  tie smallest;\n",
            "}\n",
            "deploy {\n",
            "  checker_version 1;\n",
            "  target rv64im;\n",
            "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n",
            "  max_effects <= 0;\n",
            "  max_mem_bytes <= 4096;\n",
            "  memory_mode private;\n",
            "}\n",
        );
        assert!(is_canonical_source(pure_src.as_bytes()));
        assert!(!is_canonical_source(b"pure foo(x: U64) -> U64 {}"));

        let checked = check_canonical_bytes(pure_src.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(checked.name(), "min_u64");
        assert_eq!(checked.kind_str(), "pure");
        assert_eq!(checked.source_authority, CANONICAL_ONLY_AUTHORITY);
        assert_eq!(checked.checker_version, 1);
        assert_eq!(checked.tlv_version, 1);
        assert_eq!(checked.min_n, 1);
        assert_eq!(checked.max_n, 1);
        assert!(checked.behavior_tlv.starts_with(CANON_MAGIC_BEH));
        assert!(checked.deploy_tlv.starts_with(CANON_MAGIC_DEP));

        let cost = CostBound::parse("0,3,0,0,0,2,0,0").unwrap();
        let ch = checked
            .emit_challenge_lean(&[0x0000_8067], &cost, checked.min_n, checked.max_n)
            .unwrap();
        assert!(ch.contains("import WrelaCore.Core.Canonical"));
        assert!(ch.contains("def canonicalBehavior"));
        assert!(ch.contains("def canonicalDeploy"));
        assert!(ch.contains("TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound"));
        assert!(ch.contains("WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 1"));
        assert!(ch.contains("NonVacuous canonicalBehavior"));

        // Comment + whitespace invariance
        let commented = format!("// header\n{pure_src}  # footer\n");
        let checked2 = check_canonical_bytes(commented.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(checked.behavior_id, checked2.behavior_id);
        assert_eq!(checked.deploy_id, checked2.deploy_id);
        assert_eq!(checked.behavior_tlv, checked2.behavior_tlv);
        assert_eq!(checked.deploy_tlv, checked2.deploy_tlv);

        // Deploy-only change preserves BehaviorId, changes DeployId
        let dep_changed = pure_src.replace("max_mem_bytes <= 4096;", "max_mem_bytes <= 8192;");
        let checked3 = check_canonical_bytes(dep_changed.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(checked.behavior_id, checked3.behavior_id);
        assert_ne!(checked.deploy_id, checked3.deploy_id);

        // Logical change alters BOTH
        let beh_changed = pure_src.replace("result <= a", "result < a");
        let checked4 = check_canonical_bytes(beh_changed.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_ne!(checked.behavior_id, checked4.behavior_id);
        assert_ne!(checked.deploy_id, checked4.deploy_id);
    }

    #[test]
    fn rejects_bad_checker_version_and_unsorted_constraints() {
        let bad_ver = concat!(
            "canonical\n",
            "pure f(x : U64) -> U64 {\n",
            "  dom true;\n",
            "  accept iff true;\n",
            "  ensure (result == x);\n",
            "  tie any;\n",
            "}\n",
            "deploy {\n",
            "  checker_version 2;\n",
            "  target rv64im;\n",
            "  budget steps <= 0/1*n + 0*log2(n) + 0*n^2 + 16;\n",
            "  max_effects <= 0;\n",
            "  max_mem_bytes <= 4096;\n",
            "  memory_mode private;\n",
            "}\n",
        );
        assert!(parse_canonical(bad_ver.as_bytes()).is_err());

        let bad_constraints = concat!(
            "canonical\n",
            "pure f(x : U64) -> U64 {\n",
            "  dom true;\n",
            "  accept iff true;\n",
            "  ensure (result == x);\n",
            "  tie any;\n",
            "}\n",
            "deploy {\n",
            "  checker_version 1;\n",
            "  target rv64im;\n",
            "  budget steps <= 0/1*n + 0*log2(n) + 0*n^2 + 16;\n",
            "  max_effects <= 0;\n",
            "  max_mem_bytes <= 4096;\n",
            "  memory_mode private;\n",
            "  constraint z = \"1\";\n",
            "  constraint a = \"2\";\n",
            "}\n",
        );
        assert!(parse_canonical(bad_constraints.as_bytes()).is_err());
    }

    #[test]
    fn pure_seq_size_range_uses_max_not_sum() {
        let two_seq_src = concat!(
            "canonical\n",
            "pure f(a : Seq<U64>[10..20], b : Seq<U64>[10..20]) -> U64 {\n",
            "  dom true;\n",
            "  accept iff true;\n",
            "  ensure (result == 0);\n",
            "  tie any;\n",
            "}\n",
            "deploy {\n",
            "  checker_version 1;\n",
            "  target rv64im;\n",
            "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n",
            "  max_effects <= 0;\n",
            "  max_mem_bytes <= 4096;\n",
            "  memory_mode private;\n",
            "}\n",
        );
        let checked = check_canonical_bytes(two_seq_src.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(checked.bundle.behavior.size_range(), (10, 20));
        assert_eq!((checked.min_n, checked.max_n), (10, 20));

        let asym_seq_src = two_seq_src.replace(
            "Seq<U64>[10..20], b : Seq<U64>[10..20]",
            "Seq<U64>[2..12], b : Seq<U64>[5..30]",
        );
        let asym = check_canonical_bytes(asym_seq_src.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(asym.bundle.behavior.size_range(), (5, 30));
        assert_eq!((asym.min_n, asym.max_n), (5, 30));

        let scalar_src = concat!(
            "canonical\n",
            "pure g(x : U64) -> U64 {\n",
            "  dom true;\n",
            "  accept iff true;\n",
            "  ensure (result == x);\n",
            "  tie any;\n",
            "}\n",
        );
        let scalar = check_canonical_bytes(scalar_src.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(scalar.bundle.behavior.size_range(), (1, 1));
        assert_eq!((scalar.min_n, scalar.max_n), (1, 1));
    }

    #[test]
    fn target_parametric_challenge_emission_supports_standard_16m_and_bulk_64m() {
        let mk_spec = |target: &str| {
            format!(
                concat!(
                    "canonical\n",
                    "pure id_u64(x : U64) -> U64 {{\n",
                    "  dom true;\n",
                    "  accept iff true;\n",
                    "  ensure (result == x);\n",
                    "  tie any;\n",
                    "}}\n",
                    "deploy {{\n",
                    "  checker_version 1;\n",
                    "  target {target};\n",
                    "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n",
                    "  max_effects <= 0;\n",
                    "  max_mem_bytes <= 4096;\n",
                    "  memory_mode private;\n",
                    "}}\n",
                ),
                target = target
            )
        };
        let cost = CostBound::parse("0,3,0,0,0,2,0,0").unwrap();

        let std_checked =
            check_canonical_bytes(mk_spec("rv64im_standard_16m").as_bytes(), DEFAULTS, &[])
                .unwrap();
        let std_words = vec![0x0000_0013u32; MAX_PROGRAM_WORDS + 1];
        let std_ch = std_checked
            .emit_challenge_lean(&std_words, &cost, 1, 1)
            .expect("rv64im_standard_16m must accept 1021 words (<= 65536)");
        assert!(std_ch.contains("import WrelaCore.TargetMachine"));
        assert!(std_ch.contains(
            "TotalCorrectRv64 WrelaCore.TargetMachine.rv64Standard16mFrame canonicalBehavior"
        ));

        let std_over = vec![0x0000_0013u32; STANDARD_16M_MAX_PROGRAM_WORDS + 1];
        assert!(
            std_checked
                .emit_challenge_lean(&std_over, &cost, 1, 1)
                .is_err(),
            "rv64im_standard_16m must reject 65537 words"
        );

        let bulk_checked =
            check_canonical_bytes(mk_spec("rv64im_bulk_64m").as_bytes(), DEFAULTS, &[]).unwrap();
        let bulk_ch = bulk_checked
            .emit_challenge_lean(&std_over, &cost, 1, 1)
            .expect("rv64im_bulk_64m must accept 65537 words (<= 262144)");
        assert!(bulk_ch.contains("import WrelaCore.TargetMachine"));
        assert!(bulk_ch.contains(
            "TotalCorrectRv64 WrelaCore.TargetMachine.rv64Bulk64mFrame canonicalBehavior"
        ));

        let bad_checked =
            check_canonical_bytes(mk_spec("quantum_bogus").as_bytes(), DEFAULTS, &[]).unwrap();
        assert!(
            bad_checked
                .emit_challenge_lean(&[0x0000_8067], &cost, 1, 1)
                .is_err(),
            "unknown target profile must fail closed"
        );
    }

    #[test]
    fn wasm_simd128_challenge_emits_nonzero_simd_budget_within_alu() {
        let mk_wasm_spec = |target: &str| {
            format!(
                concat!(
                    "canonical\n",
                    "pure id_u64(x : U64) -> U64 {{\n",
                    "  dom true;\n",
                    "  accept iff true;\n",
                    "  ensure (result == x);\n",
                    "  tie any;\n",
                    "}}\n",
                    "deploy {{\n",
                    "  checker_version 1;\n",
                    "  target {target};\n",
                    "  budget steps <= 20/1*n + 0*log2(n) + 0*n^2 + 64;\n",
                    "  max_effects <= 0;\n",
                    "  max_mem_bytes <= 2359296;\n",
                    "  memory_mode private;\n",
                    "}}\n",
                ),
                target = target
            )
        };
        let cost = CostBound::parse("0,40,0,4,0,4,0,0").unwrap();
        let raw_wasm = b"\x00asm\x01\x00\x00\x00";
        let digest = [0xABu8; 32];

        let simd_checked =
            check_canonical_bytes(mk_wasm_spec("wasm_simd128").as_bytes(), DEFAULTS, &[]).unwrap();
        let simd_ch = emit_canonical_wasm_challenge_lean(
            &simd_checked.bundle,
            raw_wasm,
            &digest,
            &cost,
            1,
            1,
            2000,
        )
        .unwrap();
        // eval_cost.alu = 40 -> simd = 10, alu = 30 (alu + simd == 40)
        assert!(
            simd_ch.contains("costBound := { alu := 30, mem := 4, branch := 4, mulDiv := 0, call := 0, simd := 10 }"),
            "expected split non-zero simd budget in wasm_simd128 challenge, got:\n{simd_ch}"
        );

        let scalar_checked =
            check_canonical_bytes(mk_wasm_spec("wasm_int").as_bytes(), DEFAULTS, &[]).unwrap();
        let scalar_ch = emit_canonical_wasm_challenge_lean(
            &scalar_checked.bundle,
            raw_wasm,
            &digest,
            &cost,
            1,
            1,
            2000,
        )
        .unwrap();
        assert!(
            scalar_ch.contains(
                "costBound := { alu := 40, mem := 4, branch := 4, mulDiv := 0, call := 0 }"
            ),
            "expected scalar costBound in wasm_int challenge, got:\n{scalar_ch}"
        );
        assert!(!scalar_ch.contains("simd :="));
    }
}
