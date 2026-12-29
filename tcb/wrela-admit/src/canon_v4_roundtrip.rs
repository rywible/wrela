//! Tier 0A Normalized Canonical v4 Round-Trip Checker (`canon_v4_roundtrip.rs`).
//!
//! Zero-dependency `#![forbid(unsafe_code)]` byte-for-byte mirror of
//! `lean/core/WrelaCore/Core/CanonicalV4.lean` and `wrela/GRAMMAR_V4.md`.
//! Accepts strictly already-normalized Canonical v4 source and binary TLVs
//! (`WRL4BEH\0`, `WRL4DEP\0`) with zero multi-pass sugar normalization.

use std::fmt;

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
pub const AUTHORED_CERTIFIED_AUTHORITY: &str = "authored_certified";

const PUN_DOTDOT: u8 = 1;
const PUN_COLONCOLON: u8 = 2;
const PUN_PLUSMINUS: u8 = 3;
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
pub enum CanonV4Error {
    Oversize {
        label: &'static str,
        len: usize,
    },
    Lex(String),
    Tlv(String),
    Mismatch {
        src_len: usize,
        unprint_len: usize,
        first_diff: Option<usize>,
    },
}

impl fmt::Display for CanonV4Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Oversize { label, len } => {
                write!(
                    f,
                    "canonical v4 {label} exceeds max {CANON_V4_MAX_BYTES} bytes ({len})"
                )
            }
            Self::Lex(m) => write!(f, "canonical v4 lex error: {m}"),
            Self::Tlv(m) => write!(f, "canonical v4 TLV error: {m}"),
            Self::Mismatch {
                src_len,
                unprint_len,
                first_diff,
            } => write!(
                f,
                "canonical v4 round-trip token mismatch (src={src_len}, unprinted={unprint_len}, first_diff={first_diff:?})"
            ),
        }
    }
}
impl std::error::Error for CanonV4Error {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum V4Tok {
    Word(Digest),
    Num(u64),
    Str(Digest),
    Op(u8),
    Pun(u8),
}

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
    const ALL: [Self; 20] = [
        Self::Iff,
        Self::Imp,
        Self::Or,
        Self::And,
        Self::Eq,
        Self::Ne,
        Self::Lt,
        Self::Le,
        Self::Gt,
        Self::Ge,
        Self::BitOr,
        Self::BitXor,
        Self::BitAnd,
        Self::Shl,
        Self::Shr,
        Self::Add,
        Self::Sub,
        Self::Mul,
        Self::Div,
        Self::Mod,
    ];
    pub fn from_code(c: u8) -> Option<Self> {
        Self::ALL.get(c as usize).copied()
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
    pub fn from_code(c: u8) -> Option<Self> {
        [Self::Not, Self::Neg, Self::BitNot]
            .get(c as usize)
            .copied()
    }
    fn to_tok(self) -> V4Tok {
        match self {
            Self::Not => V4Tok::Pun(b'!'),
            Self::Neg => V4Tok::Op(16),
            Self::BitNot => V4Tok::Pun(b'~'),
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
    pub fn from_code(c: u8) -> Option<Self> {
        [Self::Forall, Self::Exists, Self::Sum, Self::Count]
            .get(c as usize)
            .copied()
    }
    fn keyword(self) -> &'static str {
        ["forall", "exists", "sum", "count"][self as usize]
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
    pub fn from_code(c: u8) -> Option<Self> {
        [
            Self::Any,
            Self::Smallest,
            Self::Largest,
            Self::Lexicographic,
            Self::Unique,
        ]
        .get(c as usize)
        .copied()
    }
    fn keyword(self) -> &'static str {
        ["any", "smallest", "largest", "lexicographic", "unique"][self as usize]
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
    pub fn from_code(c: u8) -> Option<Self> {
        [Self::Durable, Self::Ephemeral, Self::Secret]
            .get(c as usize)
            .copied()
    }
    fn keyword(self) -> &'static str {
        ["durable", "ephemeral", "secret"][self as usize]
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CanonV4MemoryMode {
    PrivateV1 = 0,
    SharedRegionsV1 = 1,
}
impl CanonV4MemoryMode {
    pub fn from_code(c: u8) -> Option<Self> {
        [Self::PrivateV1, Self::SharedRegionsV1]
            .get(c as usize)
            .copied()
    }
    fn keyword(self) -> &'static str {
        ["private_v1", "shared_regions_v1"][self as usize]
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
    /// Authoritative `(min_n, max_n)` size envelope matching
    /// `WrelaCore.Core.CanonicalV4.TotalCorrectV4Rv64` and `WrelaCore.Semantics.pureInputSize`.
    pub fn required_size_range(&self) -> (u64, u64) {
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
pub struct VerifiedCanonV4Digest {
    pub spec_sha256: Digest,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub behavior_tlv_sha256: Digest,
    pub deploy_tlv_sha256: Digest,
    pub source_authority: &'static str,
    pub behavior: CanonV4Behavior,
    pub deploy: Option<CanonV4Deploy>,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}
fn is_ident_cont(b: u8) -> bool {
    is_ident_start(b) || b.is_ascii_digit()
}
fn is_valid_str_byte(b: u8) -> bool {
    b == b'\t' || b == b'\n' || (0x20..=0x7E).contains(&b)
}
fn is_valid_ident_bytes(bs: &[u8]) -> bool {
    !bs.is_empty()
        && bs.len() <= CANON_V4_MAX_IDENT_LEN
        && is_ident_start(bs[0])
        && bs[1..].iter().all(|&b| is_ident_cont(b))
        && !FORBIDDEN_FLOAT_WORDS.contains(&bs)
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
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Strict printable-ASCII Canonical v4 lexer mirroring `WrelaCore.Core.CanonicalV4.lexCanonV4`.
pub fn lex_canon_v4(src: &[u8]) -> Result<Vec<V4Tok>, CanonV4Error> {
    if src.len() > CANON_V4_MAX_BYTES {
        return Err(CanonV4Error::Oversize {
            label: "source",
            len: src.len(),
        });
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
            return Err(CanonV4Error::Lex(format!(
                "non-printable/non-ASCII byte 0x{c:02x} at {i}"
            )));
        } else if is_ident_start(c) {
            let start = i;
            i += 1;
            while i < src.len() && is_ident_cont(src[i]) {
                i += 1;
            }
            if src.get(i).is_some_and(|&nx| nx >= 0x80) {
                return Err(CanonV4Error::Lex(format!(
                    "non-ASCII identifier byte at {i}"
                )));
            }
            let slice = &src[start..i];
            if slice.len() > CANON_V4_MAX_IDENT_LEN {
                return Err(CanonV4Error::Lex("identifier exceeds max length".into()));
            }
            if FORBIDDEN_FLOAT_WORDS.contains(&slice) {
                return Err(CanonV4Error::Lex("forbidden floating-point keyword".into()));
            }
            out.push(V4Tok::Word(sha256(slice)));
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
                    .ok_or_else(|| CanonV4Error::Lex("u64 integer overflow".into()))?;
                digits += 1;
                i += 1;
            }
            if digits == 0 {
                return Err(CanonV4Error::Lex("empty integer literal".into()));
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
                    return Err(CanonV4Error::Lex(
                        "invalid numeric literal or float rejected".into(),
                    ));
                }
            }
            out.push(V4Tok::Num(val));
        } else if c == b'.' && src.get(i + 1).is_some_and(|b| b.is_ascii_digit()) {
            return Err(CanonV4Error::Lex("leading-dot float rejected".into()));
        } else if c == b'"' {
            i += 1;
            let (mut sbytes, mut closed) = (Vec::new(), false);
            while i < src.len() {
                let b = src[i];
                if !(0x20..=0x7E).contains(&b) {
                    return Err(CanonV4Error::Lex("invalid byte in string".into()));
                }
                i += 1;
                if b == b'"' {
                    closed = true;
                    break;
                }
                if b == b'\\' {
                    let esc = *src
                        .get(i)
                        .ok_or_else(|| CanonV4Error::Lex("unterminated escape".into()))?;
                    i += 1;
                    sbytes.push(match esc {
                        b'"' => b'"',
                        b'\\' => b'\\',
                        b'n' => b'\n',
                        b't' => b'\t',
                        _ => return Err(CanonV4Error::Lex("invalid string escape".into())),
                    });
                } else {
                    sbytes.push(b);
                }
            }
            if !closed {
                return Err(CanonV4Error::Lex("unterminated string literal".into()));
            }
            if sbytes.len() > CANON_V4_MAX_STR_LEN {
                return Err(CanonV4Error::Lex("string exceeds max length".into()));
            }
            out.push(V4Tok::Str(sha256(&sbytes)));
        } else if c == b'\'' {
            out.push(V4Tok::Pun(b'\''));
            i += 1;
        } else if src.get(i..i + 3) == Some(b"<->") {
            out.push(V4Tok::Op(0));
            i += 3;
        } else if let Some(tok) = match src.get(i..i + 2) {
            Some(b"->") => Some(V4Tok::Op(1)),
            Some(b"||") => Some(V4Tok::Op(2)),
            Some(b"&&") => Some(V4Tok::Op(3)),
            Some(b"==") => Some(V4Tok::Op(4)),
            Some(b"!=") => Some(V4Tok::Op(5)),
            Some(b"<=") => Some(V4Tok::Op(7)),
            Some(b">=") => Some(V4Tok::Op(9)),
            Some(b"<<") => Some(V4Tok::Op(13)),
            Some(b">>") => Some(V4Tok::Op(14)),
            Some(b"..") => Some(V4Tok::Pun(PUN_DOTDOT)),
            Some(b"::") => Some(V4Tok::Pun(PUN_COLONCOLON)),
            Some(b"+-") => Some(V4Tok::Pun(PUN_PLUSMINUS)),
            _ => None,
        } {
            out.push(tok);
            i += 2;
        } else {
            let tok = match c {
                b'<' => V4Tok::Op(6),
                b'>' => V4Tok::Op(8),
                b'|' => V4Tok::Op(10),
                b'^' => V4Tok::Op(11),
                b'&' => V4Tok::Op(12),
                b'+' => V4Tok::Op(15),
                b'-' => V4Tok::Op(16),
                b'*' => V4Tok::Op(17),
                b'/' => V4Tok::Op(18),
                b'%' => V4Tok::Op(19),
                b'!' | b'~' | b'=' | b':' | b',' | b'.' | b';' | b'{' | b'}' | b'(' | b')'
                | b'[' | b']' => V4Tok::Pun(c),
                _ => {
                    return Err(CanonV4Error::Lex(format!(
                        "unexpected byte 0x{c:02x} at {i}"
                    )));
                }
            };
            out.push(tok);
            i += 1;
        }
    }
    Ok(out)
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}
impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }
    fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], CanonV4Error> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| CanonV4Error::Tlv("length overflow".into()))?;
        if end > self.buf.len() {
            return Err(CanonV4Error::Tlv("unexpected EOF".into()));
        }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, CanonV4Error> {
        Ok(self.take(1)?[0])
    }
    fn bool(&mut self) -> Result<bool, CanonV4Error> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            b => Err(CanonV4Error::Tlv(format!("invalid bool {b}"))),
        }
    }
    fn u32(&mut self) -> Result<u32, CanonV4Error> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> Result<u64, CanonV4Error> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn i64(&mut self) -> Result<i64, CanonV4Error> {
        Ok(i64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn ident(&mut self) -> Result<String, CanonV4Error> {
        let len = self.u32()? as usize;
        if len == 0 || len > CANON_V4_MAX_IDENT_LEN {
            return Err(CanonV4Error::Tlv("invalid ident len".into()));
        }
        let raw = self.take(len)?;
        if !is_valid_ident_bytes(raw) {
            return Err(CanonV4Error::Tlv("invalid ident bytes".into()));
        }
        Ok(String::from_utf8(raw.to_vec()).unwrap())
    }
    fn str_val(&mut self) -> Result<String, CanonV4Error> {
        let len = self.u32()? as usize;
        if len > CANON_V4_MAX_STR_LEN {
            return Err(CanonV4Error::Tlv("string exceeds max length".into()));
        }
        let raw = self.take(len)?;
        if !raw.iter().all(|&b| is_valid_str_byte(b)) {
            return Err(CanonV4Error::Tlv("invalid string byte".into()));
        }
        Ok(String::from_utf8(raw.to_vec()).unwrap())
    }
    fn hex64(&mut self) -> Result<String, CanonV4Error> {
        if self.u32()? != 64 {
            return Err(CanonV4Error::Tlv("behavior_id_hex must be 64 bytes".into()));
        }
        let raw = self.take(64)?;
        if !raw.iter().all(|&b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            return Err(CanonV4Error::Tlv(
                "behavior_id_hex must be lowercase hex".into(),
            ));
        }
        Ok(String::from_utf8(raw.to_vec()).unwrap())
    }
    fn list<T>(
        &mut self,
        mut f: impl FnMut(&mut Self) -> Result<T, CanonV4Error>,
    ) -> Result<Vec<T>, CanonV4Error> {
        let count = self.u32()? as usize;
        if count > CANON_V4_MAX_LIST_LEN {
            return Err(CanonV4Error::Tlv("list count exceeds cap".into()));
        }
        (0..count).map(|_| f(self)).collect()
    }
    fn decode_type(&mut self, depth: usize) -> Result<CanonV4Type, CanonV4Error> {
        let d = depth
            .checked_sub(1)
            .ok_or_else(|| CanonV4Error::Tlv("type depth > 64".into()))?;
        Ok(match self.u8()? {
            0 => CanonV4Type::Unit,
            1 => CanonV4Type::Bool,
            2 => CanonV4Type::U8,
            3 => CanonV4Type::U64,
            4 => CanonV4Type::I64,
            5 => CanonV4Type::Int,
            6 => CanonV4Type::Rat,
            7 => {
                let w = self.u64()?;
                if !(1..=256).contains(&w) {
                    return Err(CanonV4Error::Tlv("BitVec width out of 1..=256".into()));
                }
                CanonV4Type::BitVec(w)
            }
            8 => {
                let (elem, min_len, max_len) =
                    (Box::new(self.decode_type(d)?), self.u64()?, self.u64()?);
                if min_len > max_len {
                    return Err(CanonV4Error::Tlv("Seq min_len > max_len".into()));
                }
                CanonV4Type::Seq {
                    elem,
                    min_len,
                    max_len,
                }
            }
            9 => {
                let (key, val, max_cap) = (
                    Box::new(self.decode_type(d)?),
                    Box::new(self.decode_type(d)?),
                    self.u64()?,
                );
                if max_cap == 0 {
                    return Err(CanonV4Error::Tlv("Map max_cap == 0".into()));
                }
                CanonV4Type::Map { key, val, max_cap }
            }
            10 => CanonV4Type::Result {
                ok: Box::new(self.decode_type(d)?),
                err: Box::new(self.decode_type(d)?),
            },
            11 => CanonV4Type::Option(Box::new(self.decode_type(d)?)),
            12 => CanonV4Type::Named(self.ident()?),
            13 => CanonV4Type::Linear(Box::new(self.decode_type(d)?)),
            14 => CanonV4Type::Secret(Box::new(self.decode_type(d)?)),
            t => return Err(CanonV4Error::Tlv(format!("unknown type tag {t}"))),
        })
    }
    fn decode_expr(&mut self, depth: usize) -> Result<CanonV4Expr, CanonV4Error> {
        let d = depth
            .checked_sub(1)
            .ok_or_else(|| CanonV4Error::Tlv("expr depth > 64".into()))?;
        Ok(match self.u8()? {
            0 => CanonV4Expr::UnitLit,
            1 => CanonV4Expr::BoolLit(self.bool()?),
            2 => CanonV4Expr::U64Lit(self.u64()?),
            3 => CanonV4Expr::I64Lit(self.i64()?),
            4 => {
                let (num, den) = (self.i64()?, self.u64()?);
                if den == 0 || (num == 0 && den != 1) || gcd_u64(num.unsigned_abs(), den) != 1 {
                    return Err(CanonV4Error::Tlv("non-canonical rational".into()));
                }
                CanonV4Expr::RatLit { num, den }
            }
            5 => CanonV4Expr::StrLit(self.str_val()?),
            6 => CanonV4Expr::Var(self.ident()?),
            7 => CanonV4Expr::Old(self.ident()?),
            8 => CanonV4Expr::Next(self.ident()?),
            9 => CanonV4Expr::Field {
                base: Box::new(self.decode_expr(d)?),
                field: self.ident()?,
            },
            10 => CanonV4Expr::Index {
                base: Box::new(self.decode_expr(d)?),
                idx: Box::new(self.decode_expr(d)?),
            },
            11 => CanonV4Expr::Call {
                func: self.ident()?,
                args: self.list(|r| r.decode_expr(d))?,
            },
            12 => CanonV4Expr::UnOp {
                op: CanonV4UnOp::from_code(self.u8()?)
                    .ok_or_else(|| CanonV4Error::Tlv("bad unop".into()))?,
                arg: Box::new(self.decode_expr(d)?),
            },
            13 => CanonV4Expr::BinOp {
                op: CanonV4BinOp::from_code(self.u8()?)
                    .ok_or_else(|| CanonV4Error::Tlv("bad binop".into()))?,
                lhs: Box::new(self.decode_expr(d)?),
                rhs: Box::new(self.decode_expr(d)?),
            },
            14 => CanonV4Expr::Let {
                name: self.ident()?,
                val: Box::new(self.decode_expr(d)?),
                body: Box::new(self.decode_expr(d)?),
            },
            15 => CanonV4Expr::If {
                cond: Box::new(self.decode_expr(d)?),
                then_e: Box::new(self.decode_expr(d)?),
                else_e: Box::new(self.decode_expr(d)?),
            },
            16 => {
                let scrut = Box::new(self.decode_expr(d)?);
                let arms =
                    self.list(|r| Ok((r.ident()?, r.list(Reader::ident)?, r.decode_expr(d)?)))?;
                if arms.is_empty() {
                    return Err(CanonV4Error::Tlv("empty match arms".into()));
                }
                CanonV4Expr::Match { scrut, arms }
            }
            17 => CanonV4Expr::Quant {
                kind: CanonV4QuantKind::from_code(self.u8()?)
                    .ok_or_else(|| CanonV4Error::Tlv("bad quant".into()))?,
                var: self.ident()?,
                lo: Box::new(self.decode_expr(d)?),
                hi: Box::new(self.decode_expr(d)?),
                body: Box::new(self.decode_expr(d)?),
            },
            t => return Err(CanonV4Error::Tlv(format!("unknown expr tag {t}"))),
        })
    }
    fn decode_param(&mut self) -> Result<CanonV4Param, CanonV4Error> {
        Ok(CanonV4Param {
            name: self.ident()?,
            ty: self.decode_type(CANON_V4_MAX_DEPTH)?,
        })
    }
}

/// Decode a Canonical v4 Behavior TLV (`WRL4BEH\0`), rejecting bad magic/version/depth/trailing bytes.
pub fn decode_beh_v4_tlv(bs: &[u8]) -> Result<CanonV4Behavior, CanonV4Error> {
    if bs.len() > CANON_V4_MAX_BYTES {
        return Err(CanonV4Error::Oversize {
            label: "behavior TLV",
            len: bs.len(),
        });
    }
    let mut r = Reader::new(bs);
    if r.take(8)? != CANON_V4_MAGIC_BEH {
        return Err(CanonV4Error::Tlv("invalid behavior TLV magic".into()));
    }
    if r.u64()? != CANON_V4_TLV_VERSION {
        return Err(CanonV4Error::Tlv("unsupported behavior TLV version".into()));
    }
    if r.u64()? != CANON_V4_CHECKER_VERSION {
        return Err(CanonV4Error::Tlv("unsupported checker_version".into()));
    }
    let beh = match r.u8()? {
        0 => {
            let p = CanonV4Pure {
                name: r.ident()?,
                params: r.list(Reader::decode_param)?,
                ret_ty: r.decode_type(CANON_V4_MAX_DEPTH)?,
                dom: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                accept: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                ensure: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                tie: CanonV4TiePolicy::from_code(r.u8()?)
                    .ok_or_else(|| CanonV4Error::Tlv("bad tie".into()))?,
            };
            if has_dup_names(p.params.iter().map(|pm| pm.name.as_str())) {
                return Err(CanonV4Error::Tlv("duplicate pure parameter name".into()));
            }
            CanonV4Behavior::Pure(p)
        }
        1 => {
            let t = CanonV4Transition {
                name: r.ident()?,
                states: r.list(|r| {
                    Ok(CanonV4StateField {
                        durability: CanonV4Durability::from_code(r.u8()?)
                            .ok_or_else(|| CanonV4Error::Tlv("bad durability".into()))?,
                        name: r.ident()?,
                        ty: r.decode_type(CANON_V4_MAX_DEPTH)?,
                        init: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                    })
                })?,
                handlers: r.list(|r| {
                    let h = CanonV4Handler {
                        name: r.ident()?,
                        params: r.list(Reader::decode_param)?,
                        ok_ty: r.decode_type(CANON_V4_MAX_DEPTH)?,
                        err_ty: r.decode_type(CANON_V4_MAX_DEPTH)?,
                        dom: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                        accept: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                        changes: r.list(Reader::ident)?,
                        emits: r.list(|r2| {
                            Ok(CanonV4EffectCall {
                                name: r2.ident()?,
                                args: r2.list(|r3| r3.decode_expr(CANON_V4_MAX_DEPTH))?,
                            })
                        })?,
                        ensure: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                    };
                    if has_dup_names(h.params.iter().map(|pm| pm.name.as_str())) {
                        return Err(CanonV4Error::Tlv("duplicate handler parameter name".into()));
                    }
                    if h.emits.len() > CANON_V4_MAX_EFFECTS_PER_STEP {
                        return Err(CanonV4Error::Tlv(
                            "handler exceeds MAX_EFFECTS_PER_STEP".into(),
                        ));
                    }
                    Ok(h)
                })?,
                invariants: r.list(|r| r.decode_expr(CANON_V4_MAX_DEPTH))?,
                conserves: r.list(|r| r.decode_expr(CANON_V4_MAX_DEPTH))?,
                releases: r.list(|r| {
                    Ok(CanonV4Release {
                        name: r.ident()?,
                        handler: r.ident()?,
                        when_e: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                        reveal_e: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                    })
                })?,
            };
            if has_dup_names(t.states.iter().map(|sf| sf.name.as_str())) {
                return Err(CanonV4Error::Tlv("duplicate transition state name".into()));
            }
            if has_dup_names(t.handlers.iter().map(|h| h.name.as_str())) {
                return Err(CanonV4Error::Tlv(
                    "duplicate transition handler name".into(),
                ));
            }
            CanonV4Behavior::Transition(t)
        }
        2 => {
            let b = CanonV4BiRel {
                name: r.ident()?,
                a_name: r.ident()?,
                a_ty: r.decode_type(CANON_V4_MAX_DEPTH)?,
                b_name: r.ident()?,
                b_ty: r.decode_type(CANON_V4_MAX_DEPTH)?,
                dom_fwd: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                dom_inv: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                canon_a: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                canon_b: r.decode_expr(CANON_V4_MAX_DEPTH)?,
                rel: r.decode_expr(CANON_V4_MAX_DEPTH)?,
            };
            if b.a_name == b.b_name {
                return Err(CanonV4Error::Tlv("duplicate birel endpoint name".into()));
            }
            CanonV4Behavior::BiRel(b)
        }
        3 => {
            let c = CanonV4Compose {
                name: r.ident()?,
                children: r.list(|r| {
                    Ok(CanonV4Child {
                        alias: r.ident()?,
                        behavior_id_hex: r.hex64()?,
                    })
                })?,
                routes: r.list(|r| {
                    Ok(CanonV4Route {
                        src_alias: r.ident()?,
                        src_eff: r.ident()?,
                        dst_alias: r.ident()?,
                        dst_cmd: r.ident()?,
                    })
                })?,
                invariants: r.list(|r| r.decode_expr(CANON_V4_MAX_DEPTH))?,
            };
            if has_dup_names(c.children.iter().map(|ch| ch.alias.as_str())) {
                return Err(CanonV4Error::Tlv("duplicate compose child alias".into()));
            }
            CanonV4Behavior::Compose(c)
        }
        k => return Err(CanonV4Error::Tlv(format!("unknown behavior kind {k}"))),
    };
    if r.remaining() != 0 {
        return Err(CanonV4Error::Tlv("trailing bytes in behavior TLV".into()));
    }
    Ok(beh)
}

/// Decode a Canonical v4 Deploy TLV (`WRL4DEP\0`), rejecting bad magic/version/keys/trailing bytes.
pub fn decode_dep_v4_tlv(bs: &[u8]) -> Result<CanonV4Deploy, CanonV4Error> {
    if bs.len() > CANON_V4_MAX_BYTES {
        return Err(CanonV4Error::Oversize {
            label: "deploy TLV",
            len: bs.len(),
        });
    }
    let mut r = Reader::new(bs);
    if r.take(8)? != CANON_V4_MAGIC_DEP {
        return Err(CanonV4Error::Tlv("invalid deploy TLV magic".into()));
    }
    if r.u64()? != CANON_V4_TLV_VERSION {
        return Err(CanonV4Error::Tlv("unsupported deploy TLV version".into()));
    }
    let checker_version = r.u64()?;
    if checker_version != CANON_V4_CHECKER_VERSION {
        return Err(CanonV4Error::Tlv(
            "unsupported deploy checker_version".into(),
        ));
    }
    let (target, lin_num, lin_den) = (r.ident()?, r.u64()?, r.u64()?);
    if lin_den == 0 {
        return Err(CanonV4Error::Tlv("step budget lin_den == 0".into()));
    }
    let step_budget = CanonV4StepBudget {
        lin_num,
        lin_den,
        log_mul: r.u64()?,
        quad_mul: r.u64()?,
        const_val: r.u64()?,
    };
    let (max_effects, max_mem_bytes) = (r.u64()?, r.u64()?);
    let memory_mode = CanonV4MemoryMode::from_code(r.u8()?)
        .ok_or_else(|| CanonV4Error::Tlv("invalid memory_mode".into()))?;
    let extra_constraints = r.list(|r| Ok((r.ident()?, r.str_val()?)))?;
    if extra_constraints.windows(2).any(|w| w[0].0 >= w[1].0) {
        return Err(CanonV4Error::Tlv(
            "extra_constraints keys must be strictly ascending".into(),
        ));
    }
    if r.remaining() != 0 {
        return Err(CanonV4Error::Tlv("trailing bytes in deploy TLV".into()));
    }
    Ok(CanonV4Deploy {
        checker_version,
        target,
        step_budget,
        max_effects,
        max_mem_bytes,
        memory_mode,
        extra_constraints,
    })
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

/// Encode a `CanonV4Behavior` into canonical `WRL4BEH\0` TLV bytes.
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

/// Encode a `CanonV4Deploy` into canonical `WRL4DEP\0` TLV bytes.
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

struct TokBuf(Vec<V4Tok>);
impl TokBuf {
    fn new() -> Self {
        Self(Vec::new())
    }
    fn kw(&mut self, s: &str) {
        self.0.push(V4Tok::Word(sha256(s.as_bytes())));
    }
    fn str_tok(&mut self, s: &str) {
        self.0.push(V4Tok::Str(sha256(s.as_bytes())));
    }
    fn num(&mut self, v: u64) {
        self.0.push(V4Tok::Num(v));
    }
    fn op(&mut self, c: u8) {
        self.0.push(V4Tok::Op(c));
    }
    fn pun(&mut self, c: u8) {
        self.0.push(V4Tok::Pun(c));
    }
    fn signed(&mut self, v: i64) {
        if v < 0 {
            self.op(16);
        }
        self.num(v.unsigned_abs());
    }
    fn sep<T>(&mut self, xs: &[T], mut f: impl FnMut(&mut Self, &T)) {
        for (i, x) in xs.iter().enumerate() {
            if i > 0 {
                self.pun(b',');
            }
            f(self, x);
        }
    }
    fn ty(&mut self, ty: &CanonV4Type) {
        match ty {
            CanonV4Type::Unit => self.kw("Unit"),
            CanonV4Type::Bool => self.kw("Bool"),
            CanonV4Type::U8 => self.kw("U8"),
            CanonV4Type::U64 => self.kw("U64"),
            CanonV4Type::I64 => self.kw("I64"),
            CanonV4Type::Int => self.kw("Int"),
            CanonV4Type::Rat => self.kw("Rat"),
            CanonV4Type::BitVec(w) => {
                self.kw("BitVec");
                self.op(6);
                self.num(*w);
                self.op(8);
            }
            CanonV4Type::Seq {
                elem,
                min_len,
                max_len,
            } => {
                self.kw("Seq");
                self.op(6);
                self.ty(elem);
                self.op(8);
                self.pun(b'[');
                self.num(*min_len);
                self.pun(PUN_DOTDOT);
                self.num(*max_len);
                self.pun(b']');
            }
            CanonV4Type::Map { key, val, max_cap } => {
                self.kw("Map");
                self.op(6);
                self.ty(key);
                self.pun(b',');
                self.ty(val);
                self.op(8);
                self.pun(b'[');
                self.num(*max_cap);
                self.pun(b']');
            }
            CanonV4Type::Result { ok, err } => {
                self.kw("Result");
                self.op(6);
                self.ty(ok);
                self.pun(b',');
                self.ty(err);
                self.op(8);
            }
            CanonV4Type::Option(i) => {
                self.kw("Option");
                self.op(6);
                self.ty(i);
                self.op(8);
            }
            CanonV4Type::Named(nm) => self.kw(nm),
            CanonV4Type::Linear(i) => {
                self.kw("linear");
                self.ty(i);
            }
            CanonV4Type::Secret(i) => {
                self.kw("secret");
                self.ty(i);
            }
        }
    }
    fn expr(&mut self, e: &CanonV4Expr) {
        match e {
            CanonV4Expr::UnitLit => {
                self.pun(b'(');
                self.pun(b')');
            }
            CanonV4Expr::BoolLit(b) => self.kw(if *b { "true" } else { "false" }),
            CanonV4Expr::U64Lit(v) => self.num(*v),
            CanonV4Expr::I64Lit(v) => {
                self.kw("i64");
                self.pun(b'(');
                self.signed(*v);
                self.pun(b')');
            }
            CanonV4Expr::RatLit { num, den } => {
                self.kw("rat");
                self.pun(b'(');
                self.signed(*num);
                self.op(18);
                self.num(*den);
                self.pun(b')');
            }
            CanonV4Expr::StrLit(s) => self.str_tok(s),
            CanonV4Expr::Var(nm) => self.kw(nm),
            CanonV4Expr::Old(nm) => {
                self.kw("old");
                self.pun(b'(');
                self.kw(nm);
                self.pun(b')');
            }
            CanonV4Expr::Next(nm) => {
                self.kw("next");
                self.pun(b'(');
                self.kw(nm);
                self.pun(b')');
            }
            CanonV4Expr::Field { base, field } => {
                self.expr(base);
                self.pun(b'.');
                self.kw(field);
            }
            CanonV4Expr::Index { base, idx } => {
                self.expr(base);
                self.pun(b'[');
                self.expr(idx);
                self.pun(b']');
            }
            CanonV4Expr::Call { func, args } => {
                self.kw(func);
                self.pun(b'(');
                self.sep(args, TokBuf::expr);
                self.pun(b')');
            }
            CanonV4Expr::UnOp { op, arg } => {
                self.pun(b'(');
                self.0.push(op.to_tok());
                self.expr(arg);
                self.pun(b')');
            }
            CanonV4Expr::BinOp { op, lhs, rhs } => {
                self.pun(b'(');
                self.expr(lhs);
                self.op(*op as u8);
                self.expr(rhs);
                self.pun(b')');
            }
            CanonV4Expr::Let { name, val, body } => {
                self.kw("let");
                self.pun(b'(');
                self.kw(name);
                self.pun(b'=');
                self.expr(val);
                self.pun(b')');
                self.kw("in");
                self.pun(b'(');
                self.expr(body);
                self.pun(b')');
            }
            CanonV4Expr::If {
                cond,
                then_e,
                else_e,
            } => {
                self.kw("if");
                self.pun(b'(');
                self.expr(cond);
                self.pun(b')');
                self.kw("then");
                self.pun(b'(');
                self.expr(then_e);
                self.pun(b')');
                self.kw("else");
                self.pun(b'(');
                self.expr(else_e);
                self.pun(b')');
            }
            CanonV4Expr::Match { scrut, arms } => {
                self.kw("match");
                self.pun(b'(');
                self.expr(scrut);
                self.pun(b')');
                self.pun(b'{');
                for (ctor, binds, body) in arms {
                    self.kw(ctor);
                    self.pun(b'(');
                    self.sep(binds, |t, b| t.kw(b));
                    self.pun(b')');
                    self.op(1);
                    self.expr(body);
                    self.pun(b';');
                }
                self.pun(b'}');
            }
            CanonV4Expr::Quant {
                kind,
                var,
                lo,
                hi,
                body,
            } => {
                self.kw(kind.keyword());
                self.pun(b'(');
                self.kw(var);
                self.kw("in");
                self.expr(lo);
                self.pun(PUN_DOTDOT);
                self.expr(hi);
                self.pun(b':');
                self.expr(body);
                self.pun(b')');
            }
        }
    }
    fn params(&mut self, ps: &[CanonV4Param]) {
        self.sep(ps, |t, p| {
            t.kw(&p.name);
            t.pun(b':');
            t.ty(&p.ty);
        });
    }
}

/// Deterministically unprint `CanonV4Behavior` into its unique canonical token stream.
pub fn unprint_beh_v4(beh: &CanonV4Behavior) -> Vec<V4Tok> {
    let mut t = TokBuf::new();
    t.kw("canonical_v4");
    match beh {
        CanonV4Behavior::Pure(p) => {
            t.kw("pure");
            t.kw(&p.name);
            t.pun(b'(');
            t.params(&p.params);
            t.pun(b')');
            t.op(1);
            t.ty(&p.ret_ty);
            t.pun(b'{');
            t.kw("dom");
            t.expr(&p.dom);
            t.pun(b';');
            t.kw("accept");
            t.kw("iff");
            t.expr(&p.accept);
            t.pun(b';');
            t.kw("ensure");
            t.expr(&p.ensure);
            t.pun(b';');
            t.kw("tie");
            t.kw(p.tie.keyword());
            t.pun(b';');
            t.pun(b'}');
        }
        CanonV4Behavior::Transition(tr) => {
            t.kw("transition");
            t.kw(&tr.name);
            t.pun(b'{');
            for sf in &tr.states {
                t.kw("state");
                t.kw(sf.durability.keyword());
                t.kw(&sf.name);
                t.pun(b':');
                t.ty(&sf.ty);
                t.pun(b'=');
                t.expr(&sf.init);
                t.pun(b';');
            }
            for h in &tr.handlers {
                t.kw("on");
                t.kw(&h.name);
                t.pun(b'(');
                t.params(&h.params);
                t.pun(b')');
                t.op(1);
                t.kw("Result");
                t.op(6);
                t.ty(&h.ok_ty);
                t.pun(b',');
                t.ty(&h.err_ty);
                t.op(8);
                t.pun(b'{');
                t.kw("dom");
                t.expr(&h.dom);
                t.pun(b';');
                t.kw("accept");
                t.kw("iff");
                t.expr(&h.accept);
                t.pun(b';');
                t.kw("changes");
                t.kw("only");
                t.sep(&h.changes, |tb, f| tb.kw(f));
                t.pun(b';');
                t.kw("emit");
                t.sep(&h.emits, |tb, ec| {
                    tb.kw(&ec.name);
                    tb.pun(b'(');
                    tb.sep(&ec.args, TokBuf::expr);
                    tb.pun(b')');
                });
                t.pun(b';');
                t.kw("ensure");
                t.expr(&h.ensure);
                t.pun(b';');
                t.pun(b'}');
            }
            for inv in &tr.invariants {
                t.kw("invariant");
                t.expr(inv);
                t.pun(b';');
            }
            for c in &tr.conserves {
                t.kw("conserve");
                t.expr(c);
                t.pun(b';');
            }
            for r in &tr.releases {
                t.kw("release");
                t.kw(&r.name);
                t.kw("on");
                t.kw(&r.handler);
                t.kw("when");
                t.expr(&r.when_e);
                t.kw("reveal");
                t.expr(&r.reveal_e);
                t.pun(b';');
            }
            t.pun(b'}');
        }
        CanonV4Behavior::BiRel(b) => {
            t.kw("birel");
            t.kw(&b.name);
            t.pun(b'(');
            t.kw(&b.a_name);
            t.pun(b':');
            t.ty(&b.a_ty);
            t.op(0);
            t.kw(&b.b_name);
            t.pun(b':');
            t.ty(&b.b_ty);
            t.pun(b')');
            t.pun(b'{');
            for (k, e) in [
                ("dom_fwd", &b.dom_fwd),
                ("dom_inv", &b.dom_inv),
                ("canon_a", &b.canon_a),
                ("canon_b", &b.canon_b),
                ("rel", &b.rel),
            ] {
                t.kw(k);
                t.expr(e);
                t.pun(b';');
            }
            t.pun(b'}');
        }
        CanonV4Behavior::Compose(c) => {
            t.kw("compose");
            t.kw(&c.name);
            t.pun(b'{');
            for ch in &c.children {
                t.kw("child");
                t.kw(&ch.alias);
                t.pun(b':');
                t.str_tok(&ch.behavior_id_hex);
                t.pun(b';');
            }
            for rt in &c.routes {
                t.kw("route");
                t.kw(&rt.src_alias);
                t.pun(b'.');
                t.kw(&rt.src_eff);
                t.op(1);
                t.kw(&rt.dst_alias);
                t.pun(b'.');
                t.kw(&rt.dst_cmd);
                t.pun(b';');
            }
            for inv in &c.invariants {
                t.kw("invariant");
                t.expr(inv);
                t.pun(b';');
            }
            t.pun(b'}');
        }
    }
    t.0
}

/// Deterministically unprint `CanonV4Deploy` into its unique canonical token stream.
pub fn unprint_dep_v4(dep: &CanonV4Deploy) -> Vec<V4Tok> {
    let b = dep.step_budget;
    let mut t = TokBuf::new();
    t.kw("deploy");
    t.pun(b'{');
    t.kw("checker_version");
    t.num(dep.checker_version);
    t.pun(b';');
    t.kw("target");
    t.kw(&dep.target);
    t.pun(b';');
    t.kw("budget");
    t.kw("steps");
    t.op(7);
    t.num(b.lin_num);
    t.op(18);
    t.num(b.lin_den);
    t.op(17);
    t.kw("n");
    t.op(15);
    t.num(b.log_mul);
    t.op(17);
    t.kw("log2");
    t.pun(b'(');
    t.kw("n");
    t.pun(b')');
    t.op(15);
    t.num(b.quad_mul);
    t.op(17);
    t.kw("n");
    t.op(11);
    t.num(2);
    t.op(15);
    t.num(b.const_val);
    t.pun(b';');
    t.kw("max_effects");
    t.op(7);
    t.num(dep.max_effects);
    t.pun(b';');
    t.kw("max_mem_bytes");
    t.op(7);
    t.num(dep.max_mem_bytes);
    t.pun(b';');
    t.kw("memory_mode");
    t.kw(dep.memory_mode.keyword());
    t.pun(b';');
    for (k, v) in &dep.extra_constraints {
        t.kw("constraint");
        t.kw(k);
        t.pun(b'=');
        t.str_tok(v);
        t.pun(b';');
    }
    t.pun(b'}');
    t.0
}

/// Compute versioned `BehaviorId` (`wrela.behavior.v4`), strictly invariant to deploy, comments, and whitespace.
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

/// Compute versioned `DeployId` (`wrela.deploy.v4`) binding `BehaviorId` and canonical deploy TLV.
pub fn compute_deploy_id_v4(behavior_id: BehaviorId, dep_tlv: &[u8]) -> DeployId {
    let mut h = Hasher::new();
    h.update_domain(DEPLOY_V4_DOMAIN);
    h.update_len_prefixed(behavior_id.as_bytes());
    h.update_len_prefixed(dep_tlv);
    DeployId::new(h.finalize())
}

/// Fail-closed Tier 0A Canonical v4 source-to-TLV round-trip verifier.
pub fn verify_canonical_v4_bundle(
    src: &[u8],
    beh_tlv: &[u8],
    dep_tlv: &[u8],
    defaults: &[u8],
    imported_semantic_digests: &[Digest],
) -> Result<VerifiedCanonV4Digest, CanonV4Error> {
    if src.len() > CANON_V4_MAX_BYTES {
        return Err(CanonV4Error::Oversize {
            label: "source",
            len: src.len(),
        });
    }
    if beh_tlv.len() > CANON_V4_MAX_BYTES {
        return Err(CanonV4Error::Oversize {
            label: "behavior TLV",
            len: beh_tlv.len(),
        });
    }
    if dep_tlv.len() > CANON_V4_MAX_BYTES {
        return Err(CanonV4Error::Oversize {
            label: "deploy TLV",
            len: dep_tlv.len(),
        });
    }
    let src_toks = lex_canon_v4(src)?;
    let behavior = decode_beh_v4_tlv(beh_tlv)?;
    let mut expected = unprint_beh_v4(&behavior);
    let deploy = if dep_tlv.is_empty() {
        None
    } else {
        let d = decode_dep_v4_tlv(dep_tlv)?;
        expected.extend(unprint_dep_v4(&d));
        Some(d)
    };
    if src_toks != expected {
        let first_diff = src_toks
            .iter()
            .zip(expected.iter())
            .position(|(a, b)| a != b)
            .or_else(|| {
                (src_toks.len() != expected.len()).then(|| src_toks.len().min(expected.len()))
            });
        return Err(CanonV4Error::Mismatch {
            src_len: src_toks.len(),
            unprint_len: expected.len(),
            first_diff,
        });
    }
    let behavior_id = compute_behavior_id_v4(defaults, beh_tlv, imported_semantic_digests);
    let deploy_id = compute_deploy_id_v4(behavior_id, dep_tlv);
    Ok(VerifiedCanonV4Digest {
        spec_sha256: sha256(src),
        behavior_id,
        deploy_id,
        behavior_tlv_sha256: sha256(beh_tlv),
        deploy_tlv_sha256: sha256(dep_tlv),
        source_authority: CANONICAL_ONLY_AUTHORITY,
        behavior,
        deploy,
    })
}
