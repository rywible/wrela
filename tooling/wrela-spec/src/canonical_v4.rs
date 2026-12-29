//! Tier 2A Normalized Canonical v4 Frontend (`canonical_v4.rs`).
//!
//! Strictly parses normalized `canonical_v4` specifications (matching `wrela/GRAMMAR_V4.md`),
//! emits canonical `WRL4BEH\0` and `WRL4DEP\0` binary TLVs, computes versioned
//! `BehaviorId` (`wrela.behavior.v4`) and `DeployId` (`wrela.deploy.v4`) byte-for-byte
//! identical to Tier 0A `tcb/wrela-admit/src/canon_v4_roundtrip.rs`, and emits deterministic
//! `Challenge.lean` targeting `WrelaCore.Core.CanonicalV4`.
//!
//! Zero silent fallback to legacy v2/v3 syntax.

use std::fmt;

use crate::lean_emit::{CostBound, MAX_PROGRAM_WORDS};
use crate::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

pub const CANON_V4_MAGIC_BEH: &[u8; 8] = b"WRL4BEH\0";
pub const CANON_V4_MAGIC_DEP: &[u8; 8] = b"WRL4DEP\0";
pub const CANON_V4_TLV_VERSION: u64 = 4;
pub const CANON_V4_CHECKER_VERSION: u64 = 1;
pub const CANON_V4_MAX_BYTES: usize = 262_144;
pub const CANON_V4_MAX_DEPTH: usize = 64;
pub const CANON_V4_MAX_IDENT_LEN: usize = 128;
pub const CANON_V4_MAX_STR_LEN: usize = 4_096;
pub const CANON_V4_MAX_LIST_LEN: usize = 1_024;
pub const CANON_V4_MAX_EFFECTS_PER_STEP: usize = 64;
pub const BEHAVIOR_V4_DOMAIN: &str = "wrela.behavior.v4";
pub const DEPLOY_V4_DOMAIN: &str = "wrela.deploy.v4";
pub const CANONICAL_ONLY_AUTHORITY: &str = "canonical_only";
pub const SPEC_VERSION_CANONICAL_V4: &str = "canonical_v4";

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
pub enum CanonV4SpecError {
    Oversize(usize),
    Lex(String),
    Parse(String),
    InvalidProgram(String),
    InvalidCostBound(String),
    MissingDeploy(String),
}

impl fmt::Display for CanonV4SpecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Oversize(n) => {
                write!(
                    f,
                    "canonical v4 source exceeds max {CANON_V4_MAX_BYTES} bytes ({n})"
                )
            }
            Self::Lex(m) => write!(f, "canonical v4 lex error: {m}"),
            Self::Parse(m) => write!(f, "canonical v4 parse error: {m}"),
            Self::InvalidProgram(m) => write!(f, "canonical v4 invalid program: {m}"),
            Self::InvalidCostBound(m) => write!(f, "canonical v4 invalid cost bound: {m}"),
            Self::MissingDeploy(m) => write!(f, "canonical v4 missing deploy block: {m}"),
        }
    }
}

impl std::error::Error for CanonV4SpecError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CanonV4BinOp {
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

impl CanonV4BinOp {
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
pub enum CanonV4UnOp {
    Not = 0,
    Neg = 1,
    BitNot = 2,
}

impl CanonV4UnOp {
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
pub enum CanonV4QuantKind {
    Forall = 0,
    Exists = 1,
    Sum = 2,
    Count = 3,
}

impl CanonV4QuantKind {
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
pub enum CanonV4TiePolicy {
    Any = 0,
    Smallest = 1,
    Largest = 2,
    Lexicographic = 3,
    Unique = 4,
}

impl CanonV4TiePolicy {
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
pub enum CanonV4Durability {
    Durable = 0,
    Ephemeral = 1,
    Secret = 2,
}

impl CanonV4Durability {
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
pub enum CanonV4MemoryMode {
    PrivateV1 = 0,
    SharedRegionsV1 = 1,
}

impl CanonV4MemoryMode {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::PrivateV1 => "privateV1",
            Self::SharedRegionsV1 => "sharedRegionsV1",
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::PrivateV1 => "private_v1",
            Self::SharedRegionsV1 => "shared_regions_v1",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonV4Type {
    Unit,
    Bool,
    U8,
    U64,
    I64,
    Int,
    Rat,
    BitVec(u64),
    Seq {
        elem: Box<CanonV4Type>,
        min_len: u64,
        max_len: u64,
    },
    Map {
        key: Box<CanonV4Type>,
        val: Box<CanonV4Type>,
        max_cap: u64,
    },
    Result {
        ok: Box<CanonV4Type>,
        err: Box<CanonV4Type>,
    },
    Option(Box<CanonV4Type>),
    Named(String),
    Linear(Box<CanonV4Type>),
    Secret(Box<CanonV4Type>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonV4Expr {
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
        base: Box<CanonV4Expr>,
        field: String,
    },
    Index {
        base: Box<CanonV4Expr>,
        idx: Box<CanonV4Expr>,
    },
    Call {
        func: String,
        args: Vec<CanonV4Expr>,
    },
    UnOp {
        op: CanonV4UnOp,
        arg: Box<CanonV4Expr>,
    },
    BinOp {
        op: CanonV4BinOp,
        lhs: Box<CanonV4Expr>,
        rhs: Box<CanonV4Expr>,
    },
    Let {
        name: String,
        val: Box<CanonV4Expr>,
        body: Box<CanonV4Expr>,
    },
    If {
        cond: Box<CanonV4Expr>,
        then_e: Box<CanonV4Expr>,
        else_e: Box<CanonV4Expr>,
    },
    Match {
        scrut: Box<CanonV4Expr>,
        arms: Vec<(String, Vec<String>, CanonV4Expr)>,
    },
    Quant {
        kind: CanonV4QuantKind,
        var: String,
        lo: Box<CanonV4Expr>,
        hi: Box<CanonV4Expr>,
        body: Box<CanonV4Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Param {
    pub name: String,
    pub ty: CanonV4Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4StateField {
    pub durability: CanonV4Durability,
    pub name: String,
    pub ty: CanonV4Type,
    pub init: CanonV4Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4EffectCall {
    pub name: String,
    pub args: Vec<CanonV4Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Handler {
    pub name: String,
    pub params: Vec<CanonV4Param>,
    pub ok_ty: CanonV4Type,
    pub err_ty: CanonV4Type,
    pub dom: CanonV4Expr,
    pub accept: CanonV4Expr,
    pub changes: Vec<String>,
    pub emits: Vec<CanonV4EffectCall>,
    pub ensure: CanonV4Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Release {
    pub name: String,
    pub handler: String,
    pub when_e: CanonV4Expr,
    pub reveal_e: CanonV4Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Pure {
    pub name: String,
    pub params: Vec<CanonV4Param>,
    pub ret_ty: CanonV4Type,
    pub dom: CanonV4Expr,
    pub accept: CanonV4Expr,
    pub ensure: CanonV4Expr,
    pub tie: CanonV4TiePolicy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Transition {
    pub name: String,
    pub states: Vec<CanonV4StateField>,
    pub handlers: Vec<CanonV4Handler>,
    pub invariants: Vec<CanonV4Expr>,
    pub conserves: Vec<CanonV4Expr>,
    pub releases: Vec<CanonV4Release>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4BiRel {
    pub name: String,
    pub a_name: String,
    pub a_ty: CanonV4Type,
    pub b_name: String,
    pub b_ty: CanonV4Type,
    pub dom_fwd: CanonV4Expr,
    pub dom_inv: CanonV4Expr,
    pub canon_a: CanonV4Expr,
    pub canon_b: CanonV4Expr,
    pub rel: CanonV4Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Child {
    pub alias: String,
    pub behavior_id_hex: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Route {
    pub src_alias: String,
    pub src_eff: String,
    pub dst_alias: String,
    pub dst_cmd: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Compose {
    pub name: String,
    pub children: Vec<CanonV4Child>,
    pub routes: Vec<CanonV4Route>,
    pub invariants: Vec<CanonV4Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonV4Behavior {
    Pure(CanonV4Pure),
    Transition(CanonV4Transition),
    BiRel(CanonV4BiRel),
    Compose(CanonV4Compose),
}

impl CanonV4Behavior {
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

    /// Canonical `(min_n, max_n)` size bounds used for `WithinBudgetV4Rv64` and receipts.
    /// Matches `WrelaCore.Semantics.pureInputSize` / `pureSizeRange` and Tier 0A `required_size_range`.
    pub fn size_range(&self) -> (u64, u64) {
        match self {
            Self::Pure(p) => {
                let mut has_seq = false;
                let (mut lo, mut hi) = (0u64, 0u64);
                for pm in &p.params {
                    if let CanonV4Type::Seq {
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
pub struct CanonV4StepBudget {
    pub lin_num: u64,
    pub lin_den: u64,
    pub log_mul: u64,
    pub quad_mul: u64,
    pub const_val: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Deploy {
    pub checker_version: u64,
    pub target: String,
    pub step_budget: CanonV4StepBudget,
    pub max_effects: u64,
    pub max_mem_bytes: u64,
    pub memory_mode: CanonV4MemoryMode,
    pub extra_constraints: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonV4Bundle {
    pub behavior: CanonV4Behavior,
    pub deploy: Option<CanonV4Deploy>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedCanonicalV4 {
    pub bundle: CanonV4Bundle,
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

impl CheckedCanonicalV4 {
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
    ) -> Result<String, CanonV4SpecError> {
        emit_canonical_v4_challenge_lean(&self.bundle, words, cost, min_n, max_n)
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

/// Explicit header detector for Canonical v4 source files: skips ASCII whitespace and
/// `#`/`//` line comments and checks whether the first token is strictly `canonical_v4`.
pub fn is_canonical_v4_source(src: &[u8]) -> bool {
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
    const HDR: &[u8] = b"canonical_v4";
    src.get(i..i + HDR.len()) == Some(HDR)
        && !src.get(i + HDR.len()).is_some_and(|&b| is_ident_cont(b))
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Word(String),
    Num(u64),
    Str(String),
    Op(CanonV4BinOp),
    DotDot,
    ColonColon,
    PlusMinus,
    Pun(u8),
}

fn lex_v4(src: &[u8]) -> Result<Vec<Tok>, CanonV4SpecError> {
    if src.len() > CANON_V4_MAX_BYTES {
        return Err(CanonV4SpecError::Oversize(src.len()));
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
            return Err(CanonV4SpecError::Lex(format!(
                "non-printable/non-ASCII byte 0x{c:02x} at offset {i}"
            )));
        } else if is_ident_start(c) {
            let start = i;
            i += 1;
            while i < src.len() && is_ident_cont(src[i]) {
                i += 1;
            }
            if src.get(i).is_some_and(|&nx| nx >= 0x80) {
                return Err(CanonV4SpecError::Lex(format!(
                    "non-ASCII identifier byte at offset {i}"
                )));
            }
            let slice = &src[start..i];
            if slice.len() > CANON_V4_MAX_IDENT_LEN {
                return Err(CanonV4SpecError::Lex(
                    "identifier exceeds CANON_V4_MAX_IDENT_LEN".into(),
                ));
            }
            if FORBIDDEN_FLOAT_WORDS.contains(&slice) {
                return Err(CanonV4SpecError::Lex(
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
                    .ok_or_else(|| CanonV4SpecError::Lex("u64 integer overflow".into()))?;
                digits += 1;
                i += 1;
            }
            if digits == 0 {
                return Err(CanonV4SpecError::Lex("empty integer literal".into()));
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
                    return Err(CanonV4SpecError::Lex(
                        "invalid numeric literal or float rejected".into(),
                    ));
                }
            }
            out.push(Tok::Num(val));
        } else if c == b'.' && src.get(i + 1).is_some_and(|b| b.is_ascii_digit()) {
            return Err(CanonV4SpecError::Lex("leading-dot float rejected".into()));
        } else if c == b'"' {
            i += 1;
            let (mut sbytes, mut closed) = (Vec::new(), false);
            while i < src.len() {
                let b = src[i];
                if !(0x20..=0x7E).contains(&b) {
                    return Err(CanonV4SpecError::Lex("invalid byte in string".into()));
                }
                i += 1;
                if b == b'"' {
                    closed = true;
                    break;
                }
                if b == b'\\' {
                    let esc = *src
                        .get(i)
                        .ok_or_else(|| CanonV4SpecError::Lex("unterminated escape".into()))?;
                    i += 1;
                    sbytes.push(match esc {
                        b'"' => b'"',
                        b'\\' => b'\\',
                        b'n' => b'\n',
                        b't' => b'\t',
                        _ => return Err(CanonV4SpecError::Lex("invalid string escape".into())),
                    });
                } else {
                    sbytes.push(b);
                }
            }
            if !closed {
                return Err(CanonV4SpecError::Lex("unterminated string literal".into()));
            }
            if sbytes.len() > CANON_V4_MAX_STR_LEN {
                return Err(CanonV4SpecError::Lex(
                    "string exceeds CANON_V4_MAX_STR_LEN".into(),
                ));
            }
            out.push(Tok::Str(String::from_utf8(sbytes).unwrap()));
        } else if c == b'\'' {
            out.push(Tok::Pun(b'\''));
            i += 1;
        } else if src.get(i..i + 3) == Some(b"<->") {
            out.push(Tok::Op(CanonV4BinOp::Iff));
            i += 3;
        } else if let Some(tok) = match src.get(i..i + 2) {
            Some(b"->") => Some(Tok::Op(CanonV4BinOp::Imp)),
            Some(b"||") => Some(Tok::Op(CanonV4BinOp::Or)),
            Some(b"&&") => Some(Tok::Op(CanonV4BinOp::And)),
            Some(b"==") => Some(Tok::Op(CanonV4BinOp::Eq)),
            Some(b"!=") => Some(Tok::Op(CanonV4BinOp::Ne)),
            Some(b"<=") => Some(Tok::Op(CanonV4BinOp::Le)),
            Some(b">=") => Some(Tok::Op(CanonV4BinOp::Ge)),
            Some(b"<<") => Some(Tok::Op(CanonV4BinOp::Shl)),
            Some(b">>") => Some(Tok::Op(CanonV4BinOp::Shr)),
            Some(b"..") => Some(Tok::DotDot),
            Some(b"::") => Some(Tok::ColonColon),
            Some(b"+-") => Some(Tok::PlusMinus),
            _ => None,
        } {
            out.push(tok);
            i += 2;
        } else {
            let tok = match c {
                b'<' => Tok::Op(CanonV4BinOp::Lt),
                b'>' => Tok::Op(CanonV4BinOp::Gt),
                b'|' => Tok::Op(CanonV4BinOp::BitOr),
                b'^' => Tok::Op(CanonV4BinOp::BitXor),
                b'&' => Tok::Op(CanonV4BinOp::BitAnd),
                b'+' => Tok::Op(CanonV4BinOp::Add),
                b'-' => Tok::Op(CanonV4BinOp::Sub),
                b'*' => Tok::Op(CanonV4BinOp::Mul),
                b'/' => Tok::Op(CanonV4BinOp::Div),
                b'%' => Tok::Op(CanonV4BinOp::Mod),
                b'!' | b'~' | b'=' | b':' | b',' | b'.' | b';' | b'{' | b'}' | b'(' | b')'
                | b'[' | b']' => Tok::Pun(c),
                _ => {
                    return Err(CanonV4SpecError::Lex(format!(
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

    fn next(&mut self) -> Result<Tok, CanonV4SpecError> {
        if self.pos < self.toks.len() {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            Ok(t)
        } else {
            Err(CanonV4SpecError::Parse("unexpected end of input".into()))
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

    fn expect_kw(&mut self, kw: &str) -> Result<(), CanonV4SpecError> {
        match self.next()? {
            Tok::Word(w) if w == kw => Ok(()),
            other => Err(CanonV4SpecError::Parse(format!(
                "expected keyword '{kw}', found {other:?}"
            ))),
        }
    }

    fn expect_ident(&mut self) -> Result<String, CanonV4SpecError> {
        match self.next()? {
            Tok::Word(w) => Ok(w),
            other => Err(CanonV4SpecError::Parse(format!(
                "expected identifier, found {other:?}"
            ))),
        }
    }

    fn expect_num(&mut self) -> Result<u64, CanonV4SpecError> {
        match self.next()? {
            Tok::Num(v) => Ok(v),
            other => Err(CanonV4SpecError::Parse(format!(
                "expected u64 literal, found {other:?}"
            ))),
        }
    }

    fn expect_str(&mut self) -> Result<String, CanonV4SpecError> {
        match self.next()? {
            Tok::Str(s) => Ok(s),
            other => Err(CanonV4SpecError::Parse(format!(
                "expected string literal, found {other:?}"
            ))),
        }
    }

    fn expect_pun(&mut self, ch: u8) -> Result<(), CanonV4SpecError> {
        match self.next()? {
            Tok::Pun(c) if c == ch => Ok(()),
            other => Err(CanonV4SpecError::Parse(format!(
                "expected '{}', found {other:?}",
                ch as char
            ))),
        }
    }

    fn expect_op(&mut self, op: CanonV4BinOp) -> Result<(), CanonV4SpecError> {
        match self.next()? {
            Tok::Op(o) if o == op => Ok(()),
            other => Err(CanonV4SpecError::Parse(format!(
                "expected operator {op:?}, found {other:?}"
            ))),
        }
    }

    fn expect_dotdot(&mut self) -> Result<(), CanonV4SpecError> {
        match self.next()? {
            Tok::DotDot => Ok(()),
            other => Err(CanonV4SpecError::Parse(format!(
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

    fn parse_signed_i64(&mut self) -> Result<i64, CanonV4SpecError> {
        let neg = if matches!(self.peek(), Some(Tok::Op(CanonV4BinOp::Sub))) {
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
                Err(CanonV4SpecError::Parse(
                    "i64 negative literal overflow".into(),
                ))
            }
        } else if mag <= i64::MAX as u64 {
            Ok(mag as i64)
        } else {
            Err(CanonV4SpecError::Parse(
                "i64 positive literal overflow".into(),
            ))
        }
    }

    fn parse_type(&mut self, depth: usize) -> Result<CanonV4Type, CanonV4SpecError> {
        let d = depth
            .checked_sub(1)
            .ok_or_else(|| CanonV4SpecError::Parse("type nesting depth exceeds 64".into()))?;
        let w = self.expect_ident()?;
        Ok(match w.as_str() {
            "Unit" => CanonV4Type::Unit,
            "Bool" => CanonV4Type::Bool,
            "U8" => CanonV4Type::U8,
            "U64" => CanonV4Type::U64,
            "I64" => CanonV4Type::I64,
            "Int" => CanonV4Type::Int,
            "Rat" => CanonV4Type::Rat,
            "BitVec" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let width = self.expect_num()?;
                if !(1..=256).contains(&width) {
                    return Err(CanonV4SpecError::Parse(
                        "BitVec width must be in 1..=256".into(),
                    ));
                }
                self.expect_op(CanonV4BinOp::Gt)?;
                CanonV4Type::BitVec(width)
            }
            "Seq" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let elem = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                self.expect_pun(b'[')?;
                let min_len = self.expect_num()?;
                self.expect_dotdot()?;
                let max_len = self.expect_num()?;
                if min_len > max_len {
                    return Err(CanonV4SpecError::Parse("Seq min_len > max_len".into()));
                }
                self.expect_pun(b']')?;
                CanonV4Type::Seq {
                    elem,
                    min_len,
                    max_len,
                }
            }
            "Map" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let key = Box::new(self.parse_type(d)?);
                self.expect_pun(b',')?;
                let val = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                self.expect_pun(b'[')?;
                let max_cap = self.expect_num()?;
                if max_cap == 0 {
                    return Err(CanonV4SpecError::Parse("Map max_cap must be >= 1".into()));
                }
                self.expect_pun(b']')?;
                CanonV4Type::Map { key, val, max_cap }
            }
            "Result" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let ok = Box::new(self.parse_type(d)?);
                self.expect_pun(b',')?;
                let err = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                CanonV4Type::Result { ok, err }
            }
            "Option" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let inner = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                CanonV4Type::Option(inner)
            }
            "linear" => CanonV4Type::Linear(Box::new(self.parse_type(d)?)),
            "secret" => CanonV4Type::Secret(Box::new(self.parse_type(d)?)),
            _ => CanonV4Type::Named(w),
        })
    }

    fn parse_expr(&mut self, depth: usize) -> Result<CanonV4Expr, CanonV4SpecError> {
        let d = depth
            .checked_sub(1)
            .ok_or_else(|| CanonV4SpecError::Parse("expr nesting depth exceeds 64".into()))?;
        let mut base = match self.peek().cloned() {
            Some(Tok::Pun(b'(')) => {
                self.pos += 1;
                if self.eat_pun(b')') {
                    CanonV4Expr::UnitLit
                } else if matches!(
                    self.peek(),
                    Some(Tok::Pun(b'!')) | Some(Tok::Op(CanonV4BinOp::Sub)) | Some(Tok::Pun(b'~'))
                ) {
                    let op = match self.next()? {
                        Tok::Pun(b'!') => CanonV4UnOp::Not,
                        Tok::Op(CanonV4BinOp::Sub) => CanonV4UnOp::Neg,
                        Tok::Pun(b'~') => CanonV4UnOp::BitNot,
                        _ => unreachable!(),
                    };
                    let arg = Box::new(self.parse_expr(d)?);
                    self.expect_pun(b')')?;
                    CanonV4Expr::UnOp { op, arg }
                } else {
                    let lhs = Box::new(self.parse_expr(d)?);
                    let op = match self.next()? {
                        Tok::Op(o) => o,
                        other => {
                            return Err(CanonV4SpecError::Parse(format!(
                                "expected binary operator inside parenthesized expr, found {other:?}"
                            )));
                        }
                    };
                    let rhs = Box::new(self.parse_expr(d)?);
                    self.expect_pun(b')')?;
                    CanonV4Expr::BinOp { op, lhs, rhs }
                }
            }
            Some(Tok::Num(v)) => {
                self.pos += 1;
                CanonV4Expr::U64Lit(v)
            }
            Some(Tok::Str(s)) => {
                self.pos += 1;
                CanonV4Expr::StrLit(s)
            }
            Some(Tok::Word(w)) => {
                self.pos += 1;
                match w.as_str() {
                    "true" => CanonV4Expr::BoolLit(true),
                    "false" => CanonV4Expr::BoolLit(false),
                    "i64" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let v = self.parse_signed_i64()?;
                        self.expect_pun(b')')?;
                        CanonV4Expr::I64Lit(v)
                    }
                    "rat" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let num = self.parse_signed_i64()?;
                        self.expect_op(CanonV4BinOp::Div)?;
                        let den = self.expect_num()?;
                        self.expect_pun(b')')?;
                        if den == 0
                            || (num == 0 && den != 1)
                            || gcd_u64(num.unsigned_abs(), den) != 1
                        {
                            return Err(CanonV4SpecError::Parse(format!(
                                "non-canonical rational rat({num} / {den})"
                            )));
                        }
                        CanonV4Expr::RatLit { num, den }
                    }
                    "old" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let nm = self.expect_ident()?;
                        self.expect_pun(b')')?;
                        CanonV4Expr::Old(nm)
                    }
                    "next" if matches!(self.peek(), Some(Tok::Pun(b'('))) => {
                        self.pos += 1;
                        let nm = self.expect_ident()?;
                        self.expect_pun(b')')?;
                        CanonV4Expr::Next(nm)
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
                        CanonV4Expr::Let { name, val, body }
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
                        CanonV4Expr::If {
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
                            self.expect_op(CanonV4BinOp::Imp)?;
                            let body = self.parse_expr(d)?;
                            self.expect_pun(b';')?;
                            arms.push((ctor, binds, body));
                            if arms.len() > CANON_V4_MAX_LIST_LEN {
                                return Err(CanonV4SpecError::Parse(
                                    "match arm count exceeds cap".into(),
                                ));
                            }
                        }
                        if arms.is_empty() {
                            return Err(CanonV4SpecError::Parse(
                                "match requires at least one arm".into(),
                            ));
                        }
                        CanonV4Expr::Match { scrut, arms }
                    }
                    q @ ("forall" | "exists" | "sum" | "count")
                        if matches!(self.peek(), Some(Tok::Pun(b'('))) =>
                    {
                        let kind = match q {
                            "forall" => CanonV4QuantKind::Forall,
                            "exists" => CanonV4QuantKind::Exists,
                            "sum" => CanonV4QuantKind::Sum,
                            _ => CanonV4QuantKind::Count,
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
                        CanonV4Expr::Quant {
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
                        CanonV4Expr::Call { func: w, args }
                    }
                    _ => CanonV4Expr::Var(w),
                }
            }
            other => {
                return Err(CanonV4SpecError::Parse(format!(
                    "expected expression, found {other:?}"
                )));
            }
        };

        let mut postfix_depth = d;
        loop {
            if self.eat_pun(b'.') {
                postfix_depth = postfix_depth.checked_sub(1).ok_or_else(|| {
                    CanonV4SpecError::Parse("expr nesting depth exceeds 64".into())
                })?;
                let field = self.expect_ident()?;
                base = CanonV4Expr::Field {
                    base: Box::new(base),
                    field,
                };
            } else if self.eat_pun(b'[') {
                postfix_depth = postfix_depth.checked_sub(1).ok_or_else(|| {
                    CanonV4SpecError::Parse("expr nesting depth exceeds 64".into())
                })?;
                let idx = Box::new(self.parse_expr(postfix_depth)?);
                self.expect_pun(b']')?;
                base = CanonV4Expr::Index {
                    base: Box::new(base),
                    idx,
                };
            } else {
                break;
            }
        }
        Ok(base)
    }

    fn parse_ident_list_until(&mut self, close: u8) -> Result<Vec<String>, CanonV4SpecError> {
        let mut out = Vec::new();
        if self.eat_pun(close) {
            return Ok(out);
        }
        loop {
            out.push(self.expect_ident()?);
            if out.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("ident list exceeds cap".into()));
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
    ) -> Result<Vec<CanonV4Expr>, CanonV4SpecError> {
        let mut out = Vec::new();
        if self.eat_pun(close) {
            return Ok(out);
        }
        loop {
            out.push(self.parse_expr(depth)?);
            if out.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("expr list exceeds cap".into()));
            }
            if self.eat_pun(b',') {
                continue;
            }
            self.expect_pun(close)?;
            break;
        }
        Ok(out)
    }

    fn parse_params(&mut self) -> Result<Vec<CanonV4Param>, CanonV4SpecError> {
        self.expect_pun(b'(')?;
        let mut out = Vec::new();
        if self.eat_pun(b')') {
            return Ok(out);
        }
        loop {
            let name = self.expect_ident()?;
            self.expect_pun(b':')?;
            let ty = self.parse_type(CANON_V4_MAX_DEPTH)?;
            out.push(CanonV4Param { name, ty });
            if out.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("param list exceeds cap".into()));
            }
            if self.eat_pun(b',') {
                continue;
            }
            self.expect_pun(b')')?;
            break;
        }
        if has_dup_names(out.iter().map(|p| p.name.as_str())) {
            return Err(CanonV4SpecError::Parse("duplicate parameter name".into()));
        }
        Ok(out)
    }

    fn parse_pure(&mut self) -> Result<CanonV4Pure, CanonV4SpecError> {
        let name = self.expect_ident()?;
        let params = self.parse_params()?;
        self.expect_op(CanonV4BinOp::Imp)?;
        let ret_ty = self.parse_type(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b'{')?;
        self.expect_kw("dom")?;
        let dom = self.parse_expr(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("accept")?;
        self.expect_kw("iff")?;
        let accept = self.parse_expr(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("ensure")?;
        let ensure = self.parse_expr(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("tie")?;
        let tie = match self.expect_ident()?.as_str() {
            "any" => CanonV4TiePolicy::Any,
            "smallest" => CanonV4TiePolicy::Smallest,
            "largest" => CanonV4TiePolicy::Largest,
            "lexicographic" => CanonV4TiePolicy::Lexicographic,
            "unique" => CanonV4TiePolicy::Unique,
            o => return Err(CanonV4SpecError::Parse(format!("unknown tie policy '{o}'"))),
        };
        self.expect_pun(b';')?;
        self.expect_pun(b'}')?;
        Ok(CanonV4Pure {
            name,
            params,
            ret_ty,
            dom,
            accept,
            ensure,
            tie,
        })
    }

    fn parse_transition(&mut self) -> Result<CanonV4Transition, CanonV4SpecError> {
        let name = self.expect_ident()?;
        self.expect_pun(b'{')?;
        let mut states = Vec::new();
        let mut handlers = Vec::new();
        let mut invariants = Vec::new();
        let mut conserves = Vec::new();
        let mut releases = Vec::new();

        while self.eat_kw("state") {
            let durability = match self.expect_ident()?.as_str() {
                "durable" => CanonV4Durability::Durable,
                "ephemeral" => CanonV4Durability::Ephemeral,
                "secret" => CanonV4Durability::Secret,
                o => return Err(CanonV4SpecError::Parse(format!("unknown durability '{o}'"))),
            };
            let sname = self.expect_ident()?;
            self.expect_pun(b':')?;
            let ty = self.parse_type(CANON_V4_MAX_DEPTH)?;
            self.expect_pun(b'=')?;
            let init = self.parse_expr(CANON_V4_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            states.push(CanonV4StateField {
                durability,
                name: sname,
                ty,
                init,
            });
            if states.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("state count exceeds cap".into()));
            }
        }
        if has_dup_names(states.iter().map(|s| s.name.as_str())) {
            return Err(CanonV4SpecError::Parse(
                "duplicate transition state name".into(),
            ));
        }

        while self.eat_kw("on") {
            let hname = self.expect_ident()?;
            let params = self.parse_params()?;
            self.expect_op(CanonV4BinOp::Imp)?;
            self.expect_kw("Result")?;
            self.expect_op(CanonV4BinOp::Lt)?;
            let ok_ty = self.parse_type(CANON_V4_MAX_DEPTH)?;
            self.expect_pun(b',')?;
            let err_ty = self.parse_type(CANON_V4_MAX_DEPTH)?;
            self.expect_op(CanonV4BinOp::Gt)?;
            self.expect_pun(b'{')?;
            self.expect_kw("dom")?;
            let dom = self.parse_expr(CANON_V4_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            self.expect_kw("accept")?;
            self.expect_kw("iff")?;
            let accept = self.parse_expr(CANON_V4_MAX_DEPTH)?;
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
                    let args = self.parse_expr_list_until(b')', CANON_V4_MAX_DEPTH)?;
                    emits.push(CanonV4EffectCall { name: ename, args });
                    if emits.len() > CANON_V4_MAX_EFFECTS_PER_STEP {
                        return Err(CanonV4SpecError::Parse(
                            "handler exceeds CANON_V4_MAX_EFFECTS_PER_STEP".into(),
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
            let ensure = self.parse_expr(CANON_V4_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            self.expect_pun(b'}')?;
            handlers.push(CanonV4Handler {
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
            if handlers.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("handler count exceeds cap".into()));
            }
        }
        if has_dup_names(handlers.iter().map(|h| h.name.as_str())) {
            return Err(CanonV4SpecError::Parse(
                "duplicate transition handler name".into(),
            ));
        }

        while self.eat_kw("invariant") {
            invariants.push(self.parse_expr(CANON_V4_MAX_DEPTH)?);
            self.expect_pun(b';')?;
            if invariants.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse(
                    "invariant count exceeds cap".into(),
                ));
            }
        }
        while self.eat_kw("conserve") {
            conserves.push(self.parse_expr(CANON_V4_MAX_DEPTH)?);
            self.expect_pun(b';')?;
            if conserves.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("conserve count exceeds cap".into()));
            }
        }
        while self.eat_kw("release") {
            let rname = self.expect_ident()?;
            self.expect_kw("on")?;
            let handler = self.expect_ident()?;
            self.expect_kw("when")?;
            let when_e = self.parse_expr(CANON_V4_MAX_DEPTH)?;
            self.expect_kw("reveal")?;
            let reveal_e = self.parse_expr(CANON_V4_MAX_DEPTH)?;
            self.expect_pun(b';')?;
            releases.push(CanonV4Release {
                name: rname,
                handler,
                when_e,
                reveal_e,
            });
            if releases.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("release count exceeds cap".into()));
            }
        }
        self.expect_pun(b'}')?;
        Ok(CanonV4Transition {
            name,
            states,
            handlers,
            invariants,
            conserves,
            releases,
        })
    }

    fn parse_birel(&mut self) -> Result<CanonV4BiRel, CanonV4SpecError> {
        let name = self.expect_ident()?;
        self.expect_pun(b'(')?;
        let a_name = self.expect_ident()?;
        self.expect_pun(b':')?;
        let a_ty = self.parse_type(CANON_V4_MAX_DEPTH)?;
        self.expect_op(CanonV4BinOp::Iff)?;
        let b_name = self.expect_ident()?;
        self.expect_pun(b':')?;
        let b_ty = self.parse_type(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b')')?;
        if a_name == b_name {
            return Err(CanonV4SpecError::Parse(
                "duplicate birel endpoint name".into(),
            ));
        }
        self.expect_pun(b'{')?;
        self.expect_kw("dom_fwd")?;
        let dom_fwd = self.parse_expr(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("dom_inv")?;
        let dom_inv = self.parse_expr(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("canon_a")?;
        let canon_a = self.parse_expr(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("canon_b")?;
        let canon_b = self.parse_expr(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_kw("rel")?;
        let rel = self.parse_expr(CANON_V4_MAX_DEPTH)?;
        self.expect_pun(b';')?;
        self.expect_pun(b'}')?;
        Ok(CanonV4BiRel {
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

    fn parse_compose(&mut self) -> Result<CanonV4Compose, CanonV4SpecError> {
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
                return Err(CanonV4SpecError::Parse(
                    "compose child behavior_id must be 64 lowercase hex chars".into(),
                ));
            }
            self.expect_pun(b';')?;
            children.push(CanonV4Child {
                alias,
                behavior_id_hex: hex,
            });
            if children.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("child count exceeds cap".into()));
            }
        }
        if has_dup_names(children.iter().map(|c| c.alias.as_str())) {
            return Err(CanonV4SpecError::Parse(
                "duplicate compose child alias".into(),
            ));
        }

        while self.eat_kw("route") {
            let src_alias = self.expect_ident()?;
            self.expect_pun(b'.')?;
            let src_eff = self.expect_ident()?;
            self.expect_op(CanonV4BinOp::Imp)?;
            let dst_alias = self.expect_ident()?;
            self.expect_pun(b'.')?;
            let dst_cmd = self.expect_ident()?;
            self.expect_pun(b';')?;
            routes.push(CanonV4Route {
                src_alias,
                src_eff,
                dst_alias,
                dst_cmd,
            });
            if routes.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse("route count exceeds cap".into()));
            }
        }

        while self.eat_kw("invariant") {
            invariants.push(self.parse_expr(CANON_V4_MAX_DEPTH)?);
            self.expect_pun(b';')?;
            if invariants.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse(
                    "invariant count exceeds cap".into(),
                ));
            }
        }
        self.expect_pun(b'}')?;
        Ok(CanonV4Compose {
            name,
            children,
            routes,
            invariants,
        })
    }

    fn parse_deploy(&mut self) -> Result<CanonV4Deploy, CanonV4SpecError> {
        self.expect_pun(b'{')?;
        self.expect_kw("checker_version")?;
        let checker_version = self.expect_num()?;
        if checker_version != CANON_V4_CHECKER_VERSION {
            return Err(CanonV4SpecError::Parse(format!(
                "unsupported checker_version {checker_version} (expected {CANON_V4_CHECKER_VERSION})"
            )));
        }
        self.expect_pun(b';')?;
        self.expect_kw("target")?;
        let target = self.expect_ident()?;
        self.expect_pun(b';')?;
        self.expect_kw("budget")?;
        self.expect_kw("steps")?;
        self.expect_op(CanonV4BinOp::Le)?;
        let lin_num = self.expect_num()?;
        self.expect_op(CanonV4BinOp::Div)?;
        let lin_den = self.expect_num()?;
        if lin_den == 0 {
            return Err(CanonV4SpecError::Parse("step budget lin_den == 0".into()));
        }
        self.expect_op(CanonV4BinOp::Mul)?;
        self.expect_kw("n")?;
        self.expect_op(CanonV4BinOp::Add)?;
        let log_mul = self.expect_num()?;
        self.expect_op(CanonV4BinOp::Mul)?;
        self.expect_kw("log2")?;
        self.expect_pun(b'(')?;
        self.expect_kw("n")?;
        self.expect_pun(b')')?;
        self.expect_op(CanonV4BinOp::Add)?;
        let quad_mul = self.expect_num()?;
        self.expect_op(CanonV4BinOp::Mul)?;
        self.expect_kw("n")?;
        self.expect_op(CanonV4BinOp::BitXor)?;
        if self.expect_num()? != 2 {
            return Err(CanonV4SpecError::Parse(
                "expected 'n ^ 2' in step budget".into(),
            ));
        }
        self.expect_op(CanonV4BinOp::Add)?;
        let const_val = self.expect_num()?;
        self.expect_pun(b';')?;
        self.expect_kw("max_effects")?;
        self.expect_op(CanonV4BinOp::Le)?;
        let max_effects = self.expect_num()?;
        self.expect_pun(b';')?;
        self.expect_kw("max_mem_bytes")?;
        self.expect_op(CanonV4BinOp::Le)?;
        let max_mem_bytes = self.expect_num()?;
        self.expect_pun(b';')?;
        self.expect_kw("memory_mode")?;
        let memory_mode = match self.expect_ident()?.as_str() {
            "private_v1" => CanonV4MemoryMode::PrivateV1,
            "shared_regions_v1" => CanonV4MemoryMode::SharedRegionsV1,
            o => {
                return Err(CanonV4SpecError::Parse(format!(
                    "unknown memory_mode '{o}'"
                )));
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
            if extra_constraints.len() > CANON_V4_MAX_LIST_LEN {
                return Err(CanonV4SpecError::Parse(
                    "extra_constraints count exceeds cap".into(),
                ));
            }
        }
        if extra_constraints.windows(2).any(|w| w[0].0 >= w[1].0) {
            return Err(CanonV4SpecError::Parse(
                "deploy extra_constraints keys must be strictly ascending".into(),
            ));
        }
        self.expect_pun(b'}')?;
        Ok(CanonV4Deploy {
            checker_version,
            target,
            step_budget: CanonV4StepBudget {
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

    fn parse_file(&mut self) -> Result<CanonV4Bundle, CanonV4SpecError> {
        self.expect_kw("canonical_v4")?;
        let beh = match self.expect_ident()?.as_str() {
            "pure" => CanonV4Behavior::Pure(self.parse_pure()?),
            "transition" => CanonV4Behavior::Transition(self.parse_transition()?),
            "birel" => CanonV4Behavior::BiRel(self.parse_birel()?),
            "compose" => CanonV4Behavior::Compose(self.parse_compose()?),
            o => {
                return Err(CanonV4SpecError::Parse(format!(
                    "expected pure|transition|birel|compose after canonical_v4, found '{o}'"
                )));
            }
        };
        let deploy = if self.eat_kw("deploy") {
            Some(self.parse_deploy()?)
        } else {
            None
        };
        if let Some(extra) = self.peek() {
            return Err(CanonV4SpecError::Parse(format!(
                "unexpected trailing token {extra:?}"
            )));
        }
        let _ = self.peek2();
        Ok(CanonV4Bundle {
            behavior: beh,
            deploy,
        })
    }
}

/// Strictly parse normalized `canonical_v4` source bytes into a `CanonV4Bundle`.
pub fn parse_canonical_v4(src: &[u8]) -> Result<CanonV4Bundle, CanonV4SpecError> {
    let toks = lex_v4(src)?;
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
    fn ty(&mut self, ty: &CanonV4Type) {
        match ty {
            CanonV4Type::Unit => self.u8(0),
            CanonV4Type::Bool => self.u8(1),
            CanonV4Type::U8 => self.u8(2),
            CanonV4Type::U64 => self.u8(3),
            CanonV4Type::I64 => self.u8(4),
            CanonV4Type::Int => self.u8(5),
            CanonV4Type::Rat => self.u8(6),
            CanonV4Type::BitVec(w) => {
                self.u8(7);
                self.u64(*w);
            }
            CanonV4Type::Seq {
                elem,
                min_len,
                max_len,
            } => {
                self.u8(8);
                self.ty(elem);
                self.u64(*min_len);
                self.u64(*max_len);
            }
            CanonV4Type::Map { key, val, max_cap } => {
                self.u8(9);
                self.ty(key);
                self.ty(val);
                self.u64(*max_cap);
            }
            CanonV4Type::Result { ok, err } => {
                self.u8(10);
                self.ty(ok);
                self.ty(err);
            }
            CanonV4Type::Option(inner) => {
                self.u8(11);
                self.ty(inner);
            }
            CanonV4Type::Named(nm) => {
                self.u8(12);
                self.s(nm);
            }
            CanonV4Type::Linear(inner) => {
                self.u8(13);
                self.ty(inner);
            }
            CanonV4Type::Secret(inner) => {
                self.u8(14);
                self.ty(inner);
            }
        }
    }
    fn expr(&mut self, e: &CanonV4Expr) {
        match e {
            CanonV4Expr::UnitLit => self.u8(0),
            CanonV4Expr::BoolLit(b) => {
                self.u8(1);
                self.u8(u8::from(*b));
            }
            CanonV4Expr::U64Lit(v) => {
                self.u8(2);
                self.u64(*v);
            }
            CanonV4Expr::I64Lit(v) => {
                self.u8(3);
                self.i64(*v);
            }
            CanonV4Expr::RatLit { num, den } => {
                self.u8(4);
                self.i64(*num);
                self.u64(*den);
            }
            CanonV4Expr::StrLit(s) => {
                self.u8(5);
                self.s(s);
            }
            CanonV4Expr::Var(nm) => {
                self.u8(6);
                self.s(nm);
            }
            CanonV4Expr::Old(nm) => {
                self.u8(7);
                self.s(nm);
            }
            CanonV4Expr::Next(nm) => {
                self.u8(8);
                self.s(nm);
            }
            CanonV4Expr::Field { base, field } => {
                self.u8(9);
                self.expr(base);
                self.s(field);
            }
            CanonV4Expr::Index { base, idx } => {
                self.u8(10);
                self.expr(base);
                self.expr(idx);
            }
            CanonV4Expr::Call { func, args } => {
                self.u8(11);
                self.s(func);
                self.list(args, Writer::expr);
            }
            CanonV4Expr::UnOp { op, arg } => {
                self.u8(12);
                self.u8(*op as u8);
                self.expr(arg);
            }
            CanonV4Expr::BinOp { op, lhs, rhs } => {
                self.u8(13);
                self.u8(*op as u8);
                self.expr(lhs);
                self.expr(rhs);
            }
            CanonV4Expr::Let { name, val, body } => {
                self.u8(14);
                self.s(name);
                self.expr(val);
                self.expr(body);
            }
            CanonV4Expr::If {
                cond,
                then_e,
                else_e,
            } => {
                self.u8(15);
                self.expr(cond);
                self.expr(then_e);
                self.expr(else_e);
            }
            CanonV4Expr::Match { scrut, arms } => {
                self.u8(16);
                self.expr(scrut);
                self.list(arms, |w, (c, bs, b)| {
                    w.s(c);
                    w.list(bs, |w2, x| w2.s(x));
                    w.expr(b);
                });
            }
            CanonV4Expr::Quant {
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
    fn params(&mut self, ps: &[CanonV4Param]) {
        self.list(ps, |w, p| {
            w.s(&p.name);
            w.ty(&p.ty);
        });
    }
}

/// Encode `CanonV4Behavior` into canonical `WRL4BEH\0` TLV bytes (byte-for-byte mirror of Tier 0A).
pub fn encode_beh_v4_tlv(beh: &CanonV4Behavior) -> Vec<u8> {
    let mut w = Writer::new();
    w.0.extend_from_slice(CANON_V4_MAGIC_BEH);
    w.u64(CANON_V4_TLV_VERSION);
    w.u64(CANON_V4_CHECKER_VERSION);
    match beh {
        CanonV4Behavior::Pure(p) => {
            w.u8(0);
            w.s(&p.name);
            w.params(&p.params);
            w.ty(&p.ret_ty);
            w.expr(&p.dom);
            w.expr(&p.accept);
            w.expr(&p.ensure);
            w.u8(p.tie as u8);
        }
        CanonV4Behavior::Transition(t) => {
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
        CanonV4Behavior::BiRel(b) => {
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
        CanonV4Behavior::Compose(c) => {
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

/// Encode `CanonV4Deploy` into canonical `WRL4DEP\0` TLV bytes (byte-for-byte mirror of Tier 0A).
pub fn encode_dep_v4_tlv(dep: &CanonV4Deploy) -> Vec<u8> {
    let mut w = Writer::new();
    w.0.extend_from_slice(CANON_V4_MAGIC_DEP);
    w.u64(CANON_V4_TLV_VERSION);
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

/// Compute versioned `BehaviorId` (`wrela.behavior.v4`).
pub fn compute_behavior_id_v4(
    defaults: &[u8],
    beh_tlv: &[u8],
    imported_semantic_digests: &[Digest],
) -> BehaviorId {
    let mut sorted = imported_semantic_digests.to_vec();
    sorted.sort();
    sorted.dedup();
    let mut h = Hasher::new();
    h.update_domain(BEHAVIOR_V4_DOMAIN);
    h.update_len_prefixed(defaults);
    h.update_len_prefixed(beh_tlv);
    for d in &sorted {
        h.update_len_prefixed(d.as_bytes());
    }
    BehaviorId::new(h.finalize())
}

/// Compute versioned `DeployId` (`wrela.deploy.v4`).
pub fn compute_deploy_id_v4(behavior_id: BehaviorId, dep_tlv: &[u8]) -> DeployId {
    let mut h = Hasher::new();
    h.update_domain(DEPLOY_V4_DOMAIN);
    h.update_len_prefixed(behavior_id.as_bytes());
    h.update_len_prefixed(dep_tlv);
    DeployId::new(h.finalize())
}

/// Parse, validate, encode TLVs, and compute versioned `BehaviorId`/`DeployId` for a Canonical v4 spec.
pub fn check_canonical_v4_bytes(
    src: &[u8],
    defaults: &[u8],
    imported_semantic_digests: &[Digest],
) -> Result<CheckedCanonicalV4, CanonV4SpecError> {
    let bundle = parse_canonical_v4(src)?;
    let behavior_tlv = encode_beh_v4_tlv(&bundle.behavior);
    let deploy_tlv = bundle
        .deploy
        .as_ref()
        .map(encode_dep_v4_tlv)
        .unwrap_or_default();
    let behavior_id = compute_behavior_id_v4(defaults, &behavior_tlv, imported_semantic_digests);
    let deploy_id = compute_deploy_id_v4(behavior_id, &deploy_tlv);
    let (min_n, max_n) = bundle.behavior.size_range();
    Ok(CheckedCanonicalV4 {
        bundle,
        spec_sha256: sha256(src),
        behavior_tlv,
        deploy_tlv,
        behavior_id,
        deploy_id,
        source_authority: CANONICAL_ONLY_AUTHORITY,
        spec_version: SPEC_VERSION_CANONICAL_V4,
        checker_version: CANON_V4_CHECKER_VERSION,
        tlv_version: CANON_V4_TLV_VERSION,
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

pub fn emit_v4_type_lean(ty: &CanonV4Type) -> String {
    const PFX: &str = "WrelaCore.Core.CanonicalV4.CanonV4Type";
    match ty {
        CanonV4Type::Unit => format!("{PFX}.unit"),
        CanonV4Type::Bool => format!("{PFX}.bool"),
        CanonV4Type::U8 => format!("{PFX}.u8"),
        CanonV4Type::U64 => format!("{PFX}.u64"),
        CanonV4Type::I64 => format!("{PFX}.i64"),
        CanonV4Type::Int => format!("{PFX}.int"),
        CanonV4Type::Rat => format!("{PFX}.rat"),
        CanonV4Type::BitVec(w) => format!("({PFX}.bitVec {w})"),
        CanonV4Type::Seq {
            elem,
            min_len,
            max_len,
        } => format!(
            "({PFX}.seq {} {min_len} {max_len})",
            emit_v4_type_lean(elem)
        ),
        CanonV4Type::Map { key, val, max_cap } => format!(
            "({PFX}.map {} {} {max_cap})",
            emit_v4_type_lean(key),
            emit_v4_type_lean(val)
        ),
        CanonV4Type::Result { ok, err } => format!(
            "({PFX}.result {} {})",
            emit_v4_type_lean(ok),
            emit_v4_type_lean(err)
        ),
        CanonV4Type::Option(i) => format!("({PFX}.option {})", emit_v4_type_lean(i)),
        CanonV4Type::Named(nm) => format!("({PFX}.named {})", lean_str(nm)),
        CanonV4Type::Linear(i) => format!("({PFX}.linear {})", emit_v4_type_lean(i)),
        CanonV4Type::Secret(i) => format!("({PFX}.secret {})", emit_v4_type_lean(i)),
    }
}

pub fn emit_v4_expr_lean(e: &CanonV4Expr) -> String {
    const PFX: &str = "WrelaCore.Core.CanonicalV4.CanonV4Expr";
    match e {
        CanonV4Expr::UnitLit => format!("{PFX}.unitLit"),
        CanonV4Expr::BoolLit(b) => {
            format!("({PFX}.boolLit {})", if *b { "true" } else { "false" })
        }
        CanonV4Expr::U64Lit(v) => format!("({PFX}.u64Lit {v})"),
        CanonV4Expr::I64Lit(v) => format!("({PFX}.i64Lit {})", lean_int(*v)),
        CanonV4Expr::RatLit { num, den } => {
            format!("({PFX}.ratLit {} {den})", lean_int(*num))
        }
        CanonV4Expr::StrLit(s) => format!("({PFX}.strLit {})", lean_str(s)),
        CanonV4Expr::Var(nm) => format!("({PFX}.var {})", lean_str(nm)),
        CanonV4Expr::Old(nm) => format!("({PFX}.old {})", lean_str(nm)),
        CanonV4Expr::Next(nm) => format!("({PFX}.next {})", lean_str(nm)),
        CanonV4Expr::Field { base, field } => format!(
            "({PFX}.field {} {})",
            emit_v4_expr_lean(base),
            lean_str(field)
        ),
        CanonV4Expr::Index { base, idx } => format!(
            "({PFX}.index {} {})",
            emit_v4_expr_lean(base),
            emit_v4_expr_lean(idx)
        ),
        CanonV4Expr::Call { func, args } => format!(
            "({PFX}.call {} {})",
            lean_str(func),
            lean_list(args, emit_v4_expr_lean)
        ),
        CanonV4Expr::UnOp { op, arg } => format!(
            "({PFX}.unOp WrelaCore.Core.CanonicalV4.CanonV4UnOp.{} {})",
            op.lean_ctor(),
            emit_v4_expr_lean(arg)
        ),
        CanonV4Expr::BinOp { op, lhs, rhs } => format!(
            "({PFX}.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.{} {} {})",
            op.lean_ctor(),
            emit_v4_expr_lean(lhs),
            emit_v4_expr_lean(rhs)
        ),
        CanonV4Expr::Let { name, val, body } => format!(
            "({PFX}.letE {} {} {})",
            lean_str(name),
            emit_v4_expr_lean(val),
            emit_v4_expr_lean(body)
        ),
        CanonV4Expr::If {
            cond,
            then_e,
            else_e,
        } => format!(
            "({PFX}.ifE {} {} {})",
            emit_v4_expr_lean(cond),
            emit_v4_expr_lean(then_e),
            emit_v4_expr_lean(else_e)
        ),
        CanonV4Expr::Match { scrut, arms } => {
            let arms_s = lean_list(arms, |(ctor, binds, body)| {
                format!(
                    "({}, {}, {})",
                    lean_str(ctor),
                    lean_list(binds, |b| lean_str(b)),
                    emit_v4_expr_lean(body)
                )
            });
            format!("({PFX}.matchE {} {arms_s})", emit_v4_expr_lean(scrut))
        }
        CanonV4Expr::Quant {
            kind,
            var,
            lo,
            hi,
            body,
        } => format!(
            "({PFX}.quant WrelaCore.Core.CanonicalV4.CanonV4QuantKind.{} {} {} {} {})",
            kind.lean_ctor(),
            lean_str(var),
            emit_v4_expr_lean(lo),
            emit_v4_expr_lean(hi),
            emit_v4_expr_lean(body)
        ),
    }
}

fn emit_v4_param_lean(p: &CanonV4Param) -> String {
    format!(
        "{{ name := {}, ty := {} }}",
        lean_str(&p.name),
        emit_v4_type_lean(&p.ty)
    )
}

pub fn emit_v4_behavior_lean(beh: &CanonV4Behavior) -> String {
    const PFX: &str = "WrelaCore.Core.CanonicalV4.CanonV4Behavior";
    match beh {
        CanonV4Behavior::Pure(p) => format!(
            "{PFX}.pure {{ name := {}, params := {}, retTy := {}, dom := {}, accept := {}, ensure := {}, tie := WrelaCore.Core.CanonicalV4.CanonV4TiePolicy.{} }}",
            lean_str(&p.name),
            lean_list(&p.params, emit_v4_param_lean),
            emit_v4_type_lean(&p.ret_ty),
            emit_v4_expr_lean(&p.dom),
            emit_v4_expr_lean(&p.accept),
            emit_v4_expr_lean(&p.ensure),
            p.tie.lean_ctor()
        ),
        CanonV4Behavior::Transition(t) => {
            let states = lean_list(&t.states, |sf| {
                format!(
                    "{{ durability := WrelaCore.Core.CanonicalV4.CanonV4Durability.{}, name := {}, ty := {}, initExpr := {} }}",
                    sf.durability.lean_ctor(),
                    lean_str(&sf.name),
                    emit_v4_type_lean(&sf.ty),
                    emit_v4_expr_lean(&sf.init)
                )
            });
            let handlers = lean_list(&t.handlers, |h| {
                let emits = lean_list(&h.emits, |ec| {
                    format!(
                        "{{ name := {}, args := {} }}",
                        lean_str(&ec.name),
                        lean_list(&ec.args, emit_v4_expr_lean)
                    )
                });
                format!(
                    "{{ name := {}, params := {}, okTy := {}, errTy := {}, dom := {}, accept := {}, changes := {}, emits := {}, ensure := {} }}",
                    lean_str(&h.name),
                    lean_list(&h.params, emit_v4_param_lean),
                    emit_v4_type_lean(&h.ok_ty),
                    emit_v4_type_lean(&h.err_ty),
                    emit_v4_expr_lean(&h.dom),
                    emit_v4_expr_lean(&h.accept),
                    lean_list(&h.changes, |c| lean_str(c)),
                    emits,
                    emit_v4_expr_lean(&h.ensure)
                )
            });
            let releases = lean_list(&t.releases, |r| {
                format!(
                    "{{ name := {}, handler := {}, whenE := {}, revealE := {} }}",
                    lean_str(&r.name),
                    lean_str(&r.handler),
                    emit_v4_expr_lean(&r.when_e),
                    emit_v4_expr_lean(&r.reveal_e)
                )
            });
            format!(
                "{PFX}.transition {{ name := {}, states := {states}, handlers := {handlers}, invariants := {}, conserves := {}, releases := {releases} }}",
                lean_str(&t.name),
                lean_list(&t.invariants, emit_v4_expr_lean),
                lean_list(&t.conserves, emit_v4_expr_lean)
            )
        }
        CanonV4Behavior::BiRel(b) => format!(
            "{PFX}.birel {{ name := {}, aName := {}, aTy := {}, bName := {}, bTy := {}, domFwd := {}, domInv := {}, canonA := {}, canonB := {}, rel := {} }}",
            lean_str(&b.name),
            lean_str(&b.a_name),
            emit_v4_type_lean(&b.a_ty),
            lean_str(&b.b_name),
            emit_v4_type_lean(&b.b_ty),
            emit_v4_expr_lean(&b.dom_fwd),
            emit_v4_expr_lean(&b.dom_inv),
            emit_v4_expr_lean(&b.canon_a),
            emit_v4_expr_lean(&b.canon_b),
            emit_v4_expr_lean(&b.rel)
        ),
        CanonV4Behavior::Compose(c) => {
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
                lean_list(&c.invariants, emit_v4_expr_lean)
            )
        }
    }
}

pub fn emit_v4_deploy_lean(dep: &CanonV4Deploy) -> String {
    let b = dep.step_budget;
    let extras = lean_list(&dep.extra_constraints, |(k, v)| {
        format!("({}, {})", lean_str(k), lean_str(v))
    });
    format!(
        "{{ checkerVersion := {}, target := {}, stepBudget := {{ linNum := {}, linDen := {}, logMul := {}, quadMul := {}, constVal := {} }}, maxEffects := {}, maxMemBytes := {}, memoryMode := WrelaCore.Core.CanonicalV4.CanonV4MemoryMode.{}, extraConstraints := {extras} }}",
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

/// Emit deterministic Canonical v4 `Challenge.lean` targeting `WrelaCore.Core.CanonicalV4`.
pub fn emit_canonical_v4_challenge_lean(
    bundle: &CanonV4Bundle,
    words: &[u32],
    cost: &CostBound,
    min_n: u64,
    max_n: u64,
) -> Result<String, CanonV4SpecError> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(CanonV4SpecError::InvalidProgram(format!(
            "candidate program word count ({}) outside 1..={MAX_PROGRAM_WORDS}",
            words.len()
        )));
    }
    if !cost.is_valid() {
        return Err(CanonV4SpecError::InvalidCostBound(
            "every axis of CostBound must have linear denominator >= 1".into(),
        ));
    }
    if min_n > max_n {
        return Err(CanonV4SpecError::InvalidCostBound(format!(
            "invalid size range: min_n ({min_n}) > max_n ({max_n})"
        )));
    }
    let Some(ref dep) = bundle.deploy else {
        return Err(CanonV4SpecError::MissingDeploy(format!(
            "canonical_v4 spec '{}' requires a `deploy {{ ... }}` block to emit RV64 Challenge.lean",
            bundle.behavior.name()
        )));
    };
    let beh_lean = emit_v4_behavior_lean(&bundle.behavior);
    let dep_lean = emit_v4_deploy_lean(dep);
    let words_list = words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();

    Ok(format!(
        "import WrelaCore.Core.CanonicalV4\n\n\
def canonicalBehavior : WrelaCore.Core.CanonicalV4.CanonV4Behavior :=\n  {beh_lean}\n\n\
def canonicalDeploy : WrelaCore.Core.CanonicalV4.CanonV4Deploy :=\n  {dep_lean}\n\n\
def candidateWords : List (BitVec 32) := sorry\n\n\
def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem candidate_words_exact :\n  candidateWords = [{words_list}] := sorry\n\n\
theorem candidate_cost_exact :\n  candidateCostBound = {cost_literal} := sorry\n\n\
theorem candidate_total_correct :\n  WrelaCore.Core.CanonicalV4.TotalCorrectV4Rv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := sorry\n\n\
theorem candidate_budget_ok :\n  WrelaCore.Core.CanonicalV4.WithinBudgetV4Rv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound {min_n} {max_n} := sorry\n\n\
theorem spec_non_vacuous :\n  WrelaCore.Core.CanonicalV4.NonVacuousV4 canonicalBehavior := sorry\n"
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
            "canonical_v4\n",
            "pure v4_min_u64(a : U64, b : U64) -> U64 {\n",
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
            "  memory_mode private_v1;\n",
            "}\n",
        );
        assert!(is_canonical_v4_source(pure_src.as_bytes()));
        assert!(!is_canonical_v4_source(b"pure foo(x: U64) -> U64 {}"));

        let checked = check_canonical_v4_bytes(pure_src.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(checked.name(), "v4_min_u64");
        assert_eq!(checked.kind_str(), "pure");
        assert_eq!(checked.source_authority, CANONICAL_ONLY_AUTHORITY);
        assert_eq!(checked.checker_version, 1);
        assert_eq!(checked.tlv_version, 4);
        assert_eq!(checked.min_n, 1);
        assert_eq!(checked.max_n, 1);
        assert!(checked.behavior_tlv.starts_with(CANON_V4_MAGIC_BEH));
        assert!(checked.deploy_tlv.starts_with(CANON_V4_MAGIC_DEP));

        let cost = CostBound::parse("0,3,0,0,0,2,0,0").unwrap();
        let ch = checked
            .emit_challenge_lean(&[0x0000_8067], &cost, checked.min_n, checked.max_n)
            .unwrap();
        assert!(ch.contains("import WrelaCore.Core.CanonicalV4"));
        assert!(ch.contains("def canonicalBehavior"));
        assert!(ch.contains("def canonicalDeploy"));
        assert!(ch.contains("TotalCorrectV4Rv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound"));
        assert!(ch.contains("WithinBudgetV4Rv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 1"));
        assert!(ch.contains("NonVacuousV4 canonicalBehavior"));

        // Comment + whitespace invariance
        let commented = format!("// header\n{pure_src}  # footer\n");
        let checked2 = check_canonical_v4_bytes(commented.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(checked.behavior_id, checked2.behavior_id);
        assert_eq!(checked.deploy_id, checked2.deploy_id);
        assert_eq!(checked.behavior_tlv, checked2.behavior_tlv);
        assert_eq!(checked.deploy_tlv, checked2.deploy_tlv);

        // Deploy-only change preserves BehaviorId, changes DeployId
        let dep_changed = pure_src.replace("max_mem_bytes <= 4096;", "max_mem_bytes <= 8192;");
        let checked3 = check_canonical_v4_bytes(dep_changed.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(checked.behavior_id, checked3.behavior_id);
        assert_ne!(checked.deploy_id, checked3.deploy_id);

        // Logical change alters BOTH
        let beh_changed = pure_src.replace("result <= a", "result < a");
        let checked4 = check_canonical_v4_bytes(beh_changed.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_ne!(checked.behavior_id, checked4.behavior_id);
        assert_ne!(checked.deploy_id, checked4.deploy_id);
    }

    #[test]
    fn rejects_bad_checker_version_and_unsorted_constraints() {
        let bad_ver = concat!(
            "canonical_v4\n",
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
            "  memory_mode private_v1;\n",
            "}\n",
        );
        assert!(parse_canonical_v4(bad_ver.as_bytes()).is_err());

        let bad_constraints = concat!(
            "canonical_v4\n",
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
            "  memory_mode private_v1;\n",
            "  constraint z = \"1\";\n",
            "  constraint a = \"2\";\n",
            "}\n",
        );
        assert!(parse_canonical_v4(bad_constraints.as_bytes()).is_err());
    }

    #[test]
    fn pure_seq_size_range_uses_max_not_sum() {
        let two_seq_src = concat!(
            "canonical_v4\n",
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
            "  memory_mode private_v1;\n",
            "}\n",
        );
        let checked = check_canonical_v4_bytes(two_seq_src.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(checked.bundle.behavior.size_range(), (10, 20));
        assert_eq!((checked.min_n, checked.max_n), (10, 20));

        let asym_seq_src = two_seq_src.replace(
            "Seq<U64>[10..20], b : Seq<U64>[10..20]",
            "Seq<U64>[2..12], b : Seq<U64>[5..30]",
        );
        let asym = check_canonical_v4_bytes(asym_seq_src.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(asym.bundle.behavior.size_range(), (5, 30));
        assert_eq!((asym.min_n, asym.max_n), (5, 30));

        let scalar_src = concat!(
            "canonical_v4\n",
            "pure g(x : U64) -> U64 {\n",
            "  dom true;\n",
            "  accept iff true;\n",
            "  ensure (result == x);\n",
            "  tie any;\n",
            "}\n",
        );
        let scalar = check_canonical_v4_bytes(scalar_src.as_bytes(), DEFAULTS, &[]).unwrap();
        assert_eq!(scalar.bundle.behavior.size_range(), (1, 1));
        assert_eq!((scalar.min_n, scalar.max_n), (1, 1));
    }
}
