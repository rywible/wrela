//! Tier 0A Spec Lexer & Structural TLV Round-Trip Verifier (`lex_roundtrip.rs`).
//! Private to `wrela-admit` (`main.rs` only, never in `lib.rs`). Unprints untrusted Tier 2A
//! `ExtendedSpec` + `DeploySpec` TLVs into canonical token streams, verifies exact equality
//! against raw `.wrela` source + resolved `vocab` blocks, and yields the verified AST for
//! strict `Challenge.lean` / K1 / Stage-2 wire binding (`spec_bind.rs`) BEFORE Lean runs.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};
use std::{fmt, fs};
use wrela_admit::cas::canonicalize_with_existing_ancestor;
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};
const MAX_DEPTH: usize = 64;
pub(crate) const DEF_PURE_B: Budget5 = Budget5 {
    ln: 64,
    ld: 1,
    lm: 0,
    qm: 0,
    cv: 256,
};
pub(crate) const DEF_MACH_B: Budget5 = Budget5 {
    ln: 0,
    ld: 1,
    lm: 0,
    qm: 0,
    cv: 1024,
};
pub(crate) const DEF_COMP_B: Budget5 = Budget5 {
    ln: 0,
    ld: 1,
    lm: 0,
    qm: 0,
    cv: 4096,
};
const CANON_TARGETS: &[&str] = &[
    "rv64im",
    "rv64im_zbb",
    "rv64imv",
    "rv64ima_zkr",
    "simt",
    "dataflow",
    "ising_pbit",
    "cheri_rv64",
    "rv64_priv",
    "hybrid_ode",
    "spiking",
    "quantum",
];
const BUILTIN_CALLS: &[&str] = &[
    "len",
    "old",
    "sum",
    "bit",
    "set_bit",
    "clear_bit",
    "popcount",
    "min",
    "max",
    "log2",
    "prob",
    "expected",
    "happens_before",
    "always",
    "eventually",
    "until",
    "fair",
    "knows",
    "common_knowledge",
    "owns",
    "region",
    "disjoint",
];
const BUILTIN_VOCAB_SRCS: &[&str] = &[
    "vocab Postgres { enum PgCommitOutcome { Committed, Deadlocked, TimeoutAmbiguous } struct PgRow { key : U64, val : U64 } extern port pg_db { effect pg_begin(tx_id : U64) effect pg_upsert_if_absent(tx_id : U64, dedup_key : U64, payload : U64) effect pg_commit(tx_id : U64) effect pg_rollback(tx_id : U64) event pg_commit_result(tx_id : U64, outcome : PgCommitOutcome) assume \"a\": forall tx in 1..1000000: always(pg_commit(tx) -> eventually(pg_commit_result(tx, PgCommitOutcome::Committed) || pg_commit_result(tx, PgCommitOutcome::Deadlocked) || pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous))) assume \"b\": forall tx in 1..1000000: always(pg_commit_result(tx, PgCommitOutcome::Committed) -> happens_before(pg_commit(tx), pg_commit_result(tx, PgCommitOutcome::Committed))) assume \"c\": forall tx in 1..1000000: always(pg_commit_result(tx, PgCommitOutcome::Deadlocked) -> !pg_commit_result(tx, PgCommitOutcome::Committed)) assume \"d\": forall tx in 1..1000000: always(pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous) -> happens_before(pg_commit(tx), pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous))) } }",
    "vocab RabbitMQ { struct RmqDelivery { delivery_tag : U64, msg_id : U64, payload : U64 } extern port rmq_broker { effect rmq_ack(delivery_tag : U64) effect rmq_nack_requeue(delivery_tag : U64) event rmq_deliver(delivery_tag : U64, msg_id : U64, payload : U64) assume \"a\": forall tag in 0..1000000: forall msg in 0..64: forall payload in 0..1000000: always(rmq_deliver(tag, msg, payload) -> (tag > 0)) assume \"b\": forall tag1 in 1..1000000: forall msg in 0..64: forall payload in 0..1000000: always((rmq_deliver(tag1, msg, payload) && !rmq_ack(tag1)) -> eventually(rmq_ack(tag1) || (exists tag2 in 1..1000000: (tag2 != tag1 && rmq_deliver(tag2, msg, payload))))) assume \"c\": forall tag in 1..1000000: always(rmq_nack_requeue(tag) -> !rmq_ack(tag)) } }",
    "vocab OpticsPBR { param UNIT_ONE : Fixed<65536> = fixed_raw(65536) struct Vec3 { x : Fixed<65536>, y : Fixed<65536>, z : Fixed<65536> } struct SpectrumRGB { r : Fixed<65536>, g : Fixed<65536>, b : Fixed<65536> } struct MaterialPBR { albedo : SpectrumRGB, roughness : Fixed<65536>, metallic : Fixed<65536> } def dot3(a : Vec3, b : Vec3) -> Fixed<65536> = a.x * b.x + a.y * b.y + a.z * b.z def clamp_nonneg(v : Fixed<65536>) -> Fixed<65536> = if v < fixed_raw(0) then fixed_raw(0) else v def unit_channel(c : Fixed<65536>) -> Bool = c >= fixed_raw(0) && c <= UNIT_ONE def energy_conserving_brdf(mat : MaterialPBR) -> Bool = unit_channel(mat.albedo.r) && unit_channel(mat.albedo.g) && unit_channel(mat.albedo.b) && mat.roughness >= fixed_raw(1024) && mat.roughness <= UNIT_ONE && unit_channel(mat.metallic) def lambert_radiance(albedo : SpectrumRGB, incident : SpectrumRGB, ndotl : Fixed<65536>) -> SpectrumRGB = let cos_pos = clamp_nonneg(ndotl) in SpectrumRGB { r: (albedo.r * incident.r) * cos_pos, g: (albedo.g * incident.g) * cos_pos, b: (albedo.b * incident.b) * cos_pos } def kajiya_radiance_bound(out_rad : SpectrumRGB, exact_rad : SpectrumRGB, eps : Rat) -> Bool = abs(to_real(out_rad.r) - to_real(exact_rad.r)) <= eps && abs(to_real(out_rad.g) - to_real(exact_rad.g)) <= eps && abs(to_real(out_rad.b) - to_real(exact_rad.b)) <= eps def luminance(c : SpectrumRGB) -> Fixed<65536> = (c.r * 2126 + c.g * 7152 + c.b * 722) / 10000 }",
    "vocab Acoustics { param SAMPLE_RATE_HZ : U64 = 48000 param ACOUSTIC_SCALE : U64 = 65536 param ACOUSTIC_ONE : Fixed<65536> = fixed_raw(65536) param PCM24_MAX : I64 = 8388607 param PCM24_MIN : I64 = -8388608 struct AcousticMedium { wave_speed : Fixed<65536>, grid_dx : Fixed<65536>, dt : Fixed<65536>, damping : Fixed<65536> } def cfl_stable(m : AcousticMedium) -> Bool = m.wave_speed > fixed_raw(0) && m.grid_dx > fixed_raw(0) && m.dt > fixed_raw(0) && (m.wave_speed * m.dt) <= m.grid_dx && m.damping >= fixed_raw(0) && m.damping < ACOUSTIC_ONE def courant_sq(m : AcousticMedium) -> Fixed<65536> = let r = (m.wave_speed * m.dt) / m.grid_dx in r * r def wave_1d_step(p_prev : I64, p_curr : I64, p_left : I64, p_right : I64, r2 : Fixed<65536>, damp : Fixed<65536>) -> I64 = let laplacian = p_left - 2 * p_curr + p_right in let vel = p_curr - p_prev in let accel = to_i64(r2 * laplacian) in let loss = to_i64(damp * vel) in p_curr + vel + accel - loss def passive_energy_bound(energy_next : U64, energy_prev : U64) -> Bool = energy_next <= energy_prev }",
    "vocab CelStyle { use vocab OpticsPBR struct CelPalette { band_count : U64, thresholds : Array<Fixed<65536>>[4], palette : Array<SpectrumRGB>[4], rim_edge_cutoff : Fixed<65536>, hysteresis : Fixed<65536> } def valid_cel_palette(pal : CelPalette) -> Bool = pal.band_count >= 2 && pal.band_count <= 4 && pal.rim_edge_cutoff > fixed_raw(0) && pal.rim_edge_cutoff < fixed_raw(32768) && pal.hysteresis >= fixed_raw(0) && pal.hysteresis <= fixed_raw(4096) && (forall i in 0..pal.band_count: unit_channel(pal.palette[i].r) && unit_channel(pal.palette[i].g) && unit_channel(pal.palette[i].b)) && (forall i in 0..pal.band_count: (i + 1 < pal.band_count) -> (pal.thresholds[i] < pal.thresholds[i + 1])) def quantize_band(lum : Fixed<65536>, pal : CelPalette) -> U64 = count(i in 0..pal.band_count: lum >= pal.thresholds[i]) def is_silhouette_edge(ndotv : Fixed<65536>, pal : CelPalette) -> Bool = ndotv >= fixed_raw(0) && ndotv <= pal.rim_edge_cutoff def temporally_coherent(prev_band : U64, next_band : U64, lum_delta : Fixed<65536>, pal : CelPalette) -> Bool = (abs(lum_delta) < pal.hysteresis) -> (next_band == prev_band) }",
];
pub(crate) struct VerifiedSpec {
    pub pf: ParsedFile,
    pub evs: Vec<VocabM>,
    pub is_v3: bool,
    pub pbud: Budget5,
    pub peff: u64,
    pub sw5: Option<Budget5>,
    pub cbuds: Vec<(Budget5, u64)>,
}
pub struct VerifiedSpecDigest {
    pub spec_sha256: Digest,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub behavior_tlv_sha256: Digest,
    pub deploy_tlv_sha256: Digest,
    pub resolved_vocabs: Vec<String>,
    pub(crate) spec: VerifiedSpec,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RoundtripError {
    Lex(String),
    Parse(String),
    Tlv(String),
    Vocab(String),
    Mismatch(String),
}
impl fmt::Display for RoundtripError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (k, m) = match self {
            Self::Lex(m) => ("lex", m),
            Self::Parse(m) => ("parse", m),
            Self::Tlv(m) => ("TLV", m),
            Self::Vocab(m) => ("vocab", m),
            Self::Mismatch(m) => ("mismatch", m),
        };
        write!(f, "spec roundtrip {k} error: {m}")
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Budget5 {
    pub ln: u64,
    pub ld: u64,
    pub lm: u64,
    pub qm: u64,
    pub cv: u64,
}
impl Budget5 {
    pub(crate) fn norm(self) -> Self {
        let (ln, ld) = norm_urat(self.ln, self.ld.max(1));
        Self { ln, ld, ..self }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Tok {
    W(Digest),
    N(u64),
    S(Digest),
    Op(u8),
    P(u8),
}
#[derive(Debug, Clone, PartialEq, Eq)]
enum RTok {
    W(String),
    N(u64),
    S(String),
    Op(u8),
    P(u8),
    Semi,
}
pub(crate) trait ToH {
    fn to_h(&self) -> Digest;
}
impl ToH for Digest {
    fn to_h(&self) -> Digest {
        *self
    }
}
impl ToH for String {
    fn to_h(&self) -> Digest {
        h(self)
    }
}
pub(crate) fn h(s: &str) -> Digest {
    sha256(s.as_bytes())
}
fn kw(s: &str) -> Tok {
    Tok::W(h(s))
}
pub(crate) fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
fn cdiv(n: u128, d: u128) -> u128 {
    n.checked_div(d)
        .map_or(0, |q| q + u128::from(!n.is_multiple_of(d)))
}
pub(crate) fn nlog2(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        63 - n.leading_zeros() as u64
    }
}
pub(crate) fn norm_urat(n: u64, d: u64) -> (u64, u64) {
    if d == 0 {
        (n, 0)
    } else if n == 0 {
        (0, 1)
    } else {
        let g = gcd(n as u128, d as u128) as u64;
        (n / g, d / g)
    }
}
pub(crate) fn norm_rat(num: i64, den: u64) -> (u64, u64) {
    if num == 0 {
        return (0, 1);
    }
    let (d, an) = (den.max(1) as u128, num.unsigned_abs() as u128);
    let g = gcd(an, d);
    let na = (an / g) as u64;
    (
        if num < 0 { 0u64.wrapping_sub(na) } else { na },
        (d / g) as u64,
    )
}
fn is_canon_urat(n: u64, d: u64) -> bool {
    d > 0
        && if n == 0 {
            d == 1
        } else {
            gcd(n as u128, d as u128) == 1
        }
}
fn is_canon_rat(n: i64, d: u64) -> bool {
    d > 0
        && if n == 0 {
            d == 1
        } else {
            gcd(n.unsigned_abs() as u128, d as u128) == 1
        }
}
fn opt_n(o: &mut Vec<Tok>, k: &str, v: Option<u64>) {
    if let Some(n) = v {
        o.extend([kw(k), Tok::N(n)]);
    }
}
fn opt_w(o: &mut Vec<Tok>, k: &str, v: Option<Digest>) {
    if let Some(d) = v {
        o.extend([kw(k), Tok::W(d)]);
    }
}
fn opt_s(o: &mut Vec<Tok>, k: &str, v: Option<Digest>) {
    if let Some(d) = v {
        o.extend([kw(k), Tok::S(d)]);
    }
}
fn opt_r(o: &mut Vec<Tok>, k: &str, v: Option<(u64, u64)>) {
    if let Some((n, d)) = v {
        o.extend([kw(k), Tok::N(n), Tok::Op(18), Tok::N(d)]);
    }
}
fn opt_blk(o: &mut Vec<Tok>, k: &str, v: Vec<Tok>) {
    if !v.is_empty() {
        o.extend([kw(k), Tok::P(b'{')]);
        o.extend(v);
        o.push(Tok::P(b'}'));
    }
}
fn words_le(b: &[u8], l: &str) -> Result<Vec<u64>, RoundtripError> {
    if !b.len().is_multiple_of(8) {
        return Err(RoundtripError::Tlv(format!("{l} not 8B aligned")));
    }
    Ok(b.as_chunks::<8>()
        .0
        .iter()
        .map(|&c| u64::from_le_bytes(c))
        .collect())
}
fn dom_hash(dom: &str, a: &[u8], b: &[u8]) -> Digest {
    let mut hr = Hasher::new();
    hr.update_domain(dom);
    hr.update_len_prefixed(a);
    hr.update_len_prefixed(b);
    hr.finalize()
}
// 1. Strict Lexer (rejects non-ASCII outside comments, control bytes, and ALL float literals/tokens)
fn lex_source(bytes: &[u8]) -> Result<Vec<RTok>, RoundtripError> {
    let src = std::str::from_utf8(bytes)
        .map_err(|e| RoundtripError::Lex(format!("bad UTF-8 at {}", e.valid_up_to())))?;
    let (b, mut i, mut out, lerr) = (src.as_bytes(), 0usize, Vec::new(), |m: &str| {
        Err(RoundtripError::Lex(m.into()))
    });
    while i < b.len() {
        while i < b.len() && matches!(b[i], b' ' | b'\t' | b'\r' | b'\n') {
            i += 1;
        }
        if i >= b.len() {
            break;
        }
        if b[i] == b'#' || b.get(i..i + 2) == Some(b"//") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let c = b[i];
        if !c.is_ascii() || !(0x20..=0x7e).contains(&c) {
            return lerr("non-ASCII or control byte outside comment");
        }
        if c.is_ascii_alphabetic() || c == b'_' {
            let s = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            if b.get(i).is_some_and(|x| !x.is_ascii()) {
                return lerr("non-ASCII in ident");
            }
            let w = &src[s..i];
            if matches!(
                w,
                "NaN"
                    | "nan"
                    | "NAN"
                    | "inf"
                    | "Inf"
                    | "INF"
                    | "Infinity"
                    | "f32"
                    | "f64"
                    | "F32"
                    | "F64"
                    | "float"
                    | "double"
            ) {
                return lerr("forbidden float token");
            }
            out.push(RTok::W(w.to_string()));
        } else if c.is_ascii_digit() {
            let hex = c == b'0' && matches!(b.get(i + 1), Some(b'x' | b'X'));
            let (mut v, base) = (
                0u64,
                if hex {
                    i += 2;
                    16
                } else {
                    10
                },
            );
            let ds = i;
            while let Some(&x) = b.get(i) {
                let d = match x {
                    b'0'..=b'9' => x - b'0',
                    b'a'..=b'f' if hex => x - b'a' + 10,
                    b'A'..=b'F' if hex => x - b'A' + 10,
                    _ => break,
                };
                v = v
                    .checked_mul(base)
                    .and_then(|n| n.checked_add(d as u64))
                    .ok_or_else(|| RoundtripError::Lex("int overflow".into()))?;
                i += 1;
            }
            if i == ds {
                return lerr("empty hex");
            } else if b.get(i) == Some(&b'.') && b.get(i + 1) != Some(&b'.') {
                return lerr("forbidden float literal");
            }
            if let Some(&nx) = b.get(i) {
                if !nx.is_ascii() {
                    return lerr("non-ASCII after int");
                } else if (hex && matches!(nx, b'p' | b'P'))
                    || (!hex
                        && matches!(nx, b'e' | b'E')
                        && (b.get(i + 1).is_some_and(u8::is_ascii_digit)
                            || (matches!(b.get(i + 1), Some(b'+' | b'-'))
                                && b.get(i + 2).is_some_and(u8::is_ascii_digit))))
                {
                    return lerr("forbidden float exponent");
                } else if nx.is_ascii_alphanumeric() || nx == b'_' {
                    return lerr("bad int suffix");
                }
            }
            out.push(RTok::N(v));
        } else if c == b'.' && b.get(i + 1).is_some_and(u8::is_ascii_digit) {
            return lerr("forbidden leading-dot float");
        } else if c == b'"' {
            i += 1;
            let mut s = String::new();
            loop {
                let &ch = b
                    .get(i)
                    .ok_or_else(|| RoundtripError::Lex("unterminated string".into()))?;
                if !ch.is_ascii() || matches!(ch, b'\n' | b'\r') || !(0x20..=0x7e).contains(&ch) {
                    return lerr("bad byte in string");
                }
                i += 1;
                if ch == b'"' {
                    break;
                }
                s.push(if ch == b'\\' {
                    let &e = b
                        .get(i)
                        .ok_or_else(|| RoundtripError::Lex("bad esc".into()))?;
                    i += 1;
                    match e {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'n' => '\n',
                        b't' => '\t',
                        _ => return lerr("bad esc"),
                    }
                } else {
                    ch as char
                });
            }
            out.push(RTok::S(s));
        } else if b.get(i..i + 3) == Some(b"<->") {
            i += 3;
            out.push(RTok::Op(0));
        } else if let Some(t) = match (c, b.get(i + 1).copied()) {
            (b'-', Some(b'>')) => Some(RTok::Op(1)),
            (b'|', Some(b'|')) => Some(RTok::Op(2)),
            (b'&', Some(b'&')) => Some(RTok::Op(3)),
            (b'=', Some(b'=')) => Some(RTok::Op(4)),
            (b'!', Some(b'=')) => Some(RTok::Op(5)),
            (b'<', Some(b'=')) => Some(RTok::Op(7)),
            (b'>', Some(b'=')) => Some(RTok::Op(9)),
            (b'<', Some(b'<')) => Some(RTok::Op(13)),
            (b'>', Some(b'>')) => Some(RTok::Op(14)),
            (b'.', Some(b'.')) => Some(RTok::P(1)),
            (b':', Some(b':')) => Some(RTok::P(2)),
            (b'+', Some(b'-')) => Some(RTok::P(3)),
            _ => None,
        } {
            i += 2;
            out.push(t);
        } else {
            out.push(match c {
                b'<' => RTok::Op(6),
                b'>' => RTok::Op(8),
                b'|' => RTok::Op(10),
                b'^' => RTok::Op(11),
                b'&' => RTok::Op(12),
                b'+' => RTok::Op(15),
                b'-' => RTok::Op(16),
                b'*' => RTok::Op(17),
                b'/' => RTok::Op(18),
                b'%' => RTok::Op(19),
                b';' => RTok::Semi,
                b'!' | b'~' | b'=' | b':' | b',' | b'.' | b'{' | b'}' | b'(' | b')' | b'['
                | b']' => RTok::P(c),
                _ => return lerr("bad char"),
            });
            i += 1;
        }
    }
    Ok(out)
}
// 2. Canonical AST (Types, Expressions, LValues, Statements) & Budget Lowering
#[derive(Clone)]
pub(crate) enum DimM {
    Lit(u64),
    Param(String),
}
#[derive(Clone)]
pub(crate) enum CType {
    U64,
    Bool,
    Unit,
    U8,
    I64,
    Rat,
    Entropy,
    Cert,
    Real(Option<(u64, u64)>),
    Fixed(u64),
    Bytes(Option<(DimM, DimM)>),
    Array(Box<CType>, DimM, DimM),
    Bitset(DimM),
    Map(Box<CType>, Box<CType>, Option<DimM>),
    Set(Box<CType>, Option<DimM>),
    Option(Box<CType>),
    Dist(Box<CType>),
    Chan(Box<CType>),
    Result(Box<CType>, Option<Box<CType>>),
    Bag(String, Option<DimM>),
    Spec(Option<u64>),
    Named(String),
    Graded {
        lin: bool,
        sec: bool,
        pub_exp: bool,
        inner: Box<CType>,
    },
}
impl CType {
    pub(crate) fn strip(&self) -> &Self {
        match self {
            Self::Graded { inner, .. } => inner.strip(),
            x => x,
        }
    }
    pub(crate) fn is_v2(&self) -> bool {
        match self {
            Self::U64 | Self::Bool | Self::Unit | Self::Bitset(_) => true,
            Self::Array(e, ..) => matches!(**e, Self::U64),
            _ => false,
        }
    }
    fn is_lin(&self) -> bool {
        matches!(self, Self::Graded { lin: true, .. })
    }
    fn is_sec(&self) -> bool {
        matches!(self, Self::Graded { sec: true, .. })
    }
    fn arr_dims(&self) -> Option<(&DimM, &DimM)> {
        match self.strip() {
            Self::Array(_, a, b) | Self::Bytes(Some((a, b))) => Some((a, b)),
            _ => None,
        }
    }
    fn named_root(&self) -> Option<&str> {
        match self.strip() {
            Self::Named(n) => Some(n),
            _ => None,
        }
    }
    fn collect_named<'a>(&'a self, out: &mut Vec<&'a str>) {
        match self {
            Self::Graded { inner, .. }
            | Self::Array(inner, ..)
            | Self::Set(inner, _)
            | Self::Option(inner)
            | Self::Dist(inner)
            | Self::Chan(inner) => inner.collect_named(out),
            Self::Map(k, v, _) => {
                k.collect_named(out);
                v.collect_named(out);
            }
            Self::Result(ok, er) => {
                ok.collect_named(out);
                if let Some(e) = er {
                    e.collect_named(out);
                }
            }
            Self::Named(n) => out.push(n),
            _ => {}
        }
    }
}
fn emit_dim(d: &DimM, o: &mut Vec<Tok>) {
    match d {
        DimM::Lit(v) => o.push(Tok::N(*v)),
        DimM::Param(s) => o.push(Tok::W(h(s))),
    }
}
fn emit_obrk(d: &Option<DimM>, o: &mut Vec<Tok>) {
    if let Some(x) = d {
        o.push(Tok::P(b'['));
        emit_dim(x, o);
        o.push(Tok::P(b']'));
    }
}
pub(crate) fn emit_ctype(t: &CType, o: &mut Vec<Tok>) {
    match t {
        CType::Graded {
            lin, sec, inner, ..
        } => {
            if *lin {
                o.push(kw("linear"));
            }
            emit_ctype(inner, o);
            if *sec {
                o.push(kw("secret"));
            }
        }
        CType::U64 => o.push(kw("U64")),
        CType::Bool => o.push(kw("Bool")),
        CType::Unit => o.push(kw("Unit")),
        CType::U8 => o.push(kw("U8")),
        CType::I64 => o.push(kw("I64")),
        CType::Rat => o.push(kw("Rat")),
        CType::Entropy => o.push(kw("Entropy")),
        CType::Cert => o.push(kw("Cert")),
        CType::Real(ep) => {
            o.push(kw("Real"));
            if let Some((n, d)) = ep {
                o.extend([Tok::P(3), Tok::N(*n), Tok::Op(18), Tok::N(*d)]);
            }
        }
        CType::Fixed(s) => o.extend([kw("Fixed"), Tok::Op(6), Tok::N(*s), Tok::Op(8)]),
        CType::Bytes(b) => {
            o.push(kw("Bytes"));
            if let Some((lo, hi)) = b {
                o.push(Tok::P(b'['));
                emit_dim(lo, o);
                o.push(Tok::P(1));
                emit_dim(hi, o);
                o.push(Tok::P(b']'));
            }
        }
        CType::Array(e, lo, hi) => {
            o.extend([kw("Array"), Tok::Op(6)]);
            emit_ctype(e, o);
            o.extend([Tok::Op(8), Tok::P(b'[')]);
            emit_dim(lo, o);
            o.push(Tok::P(1));
            emit_dim(hi, o);
            o.push(Tok::P(b']'));
        }
        CType::Bitset(w) => {
            o.extend([kw("Bitset"), Tok::Op(6)]);
            emit_dim(w, o);
            o.push(Tok::Op(8));
        }
        CType::Map(k, v, c) => {
            o.extend([kw("Map"), Tok::Op(6)]);
            emit_ctype(k, o);
            o.push(Tok::P(b','));
            emit_ctype(v, o);
            o.push(Tok::Op(8));
            emit_obrk(c, o);
        }
        CType::Set(e, c) => {
            o.extend([kw("Set"), Tok::Op(6)]);
            emit_ctype(e, o);
            o.push(Tok::Op(8));
            emit_obrk(c, o);
        }
        CType::Option(e) | CType::Dist(e) | CType::Chan(e) => {
            o.extend([
                kw(match t {
                    CType::Option(_) => "Option",
                    CType::Dist(_) => "Dist",
                    _ => "Chan",
                }),
                Tok::Op(6),
            ]);
            emit_ctype(e, o);
            o.push(Tok::Op(8));
        }
        CType::Result(ok, er) => {
            o.extend([kw("Result"), Tok::Op(6)]);
            emit_ctype(ok, o);
            o.push(Tok::P(b','));
            if let Some(e) = er {
                emit_ctype(e, o);
            } else {
                o.push(kw("Reject"));
            }
            o.push(Tok::Op(8));
        }
        CType::Bag(sp, c) => {
            o.extend([kw("Bag"), Tok::Op(6), Tok::W(h(sp)), Tok::Op(8)]);
            emit_obrk(c, o);
        }
        CType::Spec(l) => {
            o.push(kw("Spec"));
            if let Some(v) = l {
                o.extend([Tok::Op(6), Tok::N(*v), Tok::Op(8)]);
            }
        }
        CType::Named(n) => o.push(Tok::W(h(n))),
    }
}
#[derive(Clone)]
pub(crate) enum CExpr<Id = String> {
    Int(u64),
    Bool(bool),
    Unit,
    Emp,
    Var(Id),
    Field(Box<CExpr<Id>>, Id),
    Index(Box<CExpr<Id>>, Box<CExpr<Id>>),
    Un(u8, Box<CExpr<Id>>),
    Bin(u8, Box<CExpr<Id>>, Box<CExpr<Id>>),
    Call(Id, Vec<CExpr<Id>>),
    Range(Id, Id, Box<CExpr<Id>>, Box<CExpr<Id>>, Box<CExpr<Id>>),
    Quant(bool, Id, Box<CExpr<Id>>, Box<CExpr<Id>>, Box<CExpr<Id>>),
    QTyped(bool, Vec<(Id, Vec<Tok>, Option<CType>)>, Box<CExpr<Id>>),
    Ite(Box<CExpr<Id>>, Box<CExpr<Id>>, Box<CExpr<Id>>),
    Let(Id, Box<CExpr<Id>>, Box<CExpr<Id>>),
    Arr(Vec<CExpr<Id>>),
    Struct(Id, Vec<(Id, CExpr<Id>)>),
    EnumV(Id, Id, Vec<CExpr<Id>>),
    Chan(Vec<Tok>, Option<CType>),
    Dist(Box<CExpr<Id>>, Vec<CExpr<Id>>),
    Do(Option<Id>, Id, Box<CExpr<Id>>),
}
fn bin_prec(op: u8) -> (u8, bool) {
    match op {
        0 => (1, false),
        1 => (2, true),
        2 => (3, false),
        3 => (4, false),
        4..=9 => (5, false),
        10 => (6, false),
        11 => (7, false),
        12 => (8, false),
        13..=14 => (9, false),
        15..=16 => (10, false),
        17..=19 => (11, false),
        _ => (0, false),
    }
}
fn cexpr_prec<Id>(e: &CExpr<Id>) -> u8 {
    match e {
        CExpr::Quant(..) | CExpr::QTyped(..) | CExpr::Ite(..) | CExpr::Let(..) => 0,
        CExpr::Bin(o, ..) => bin_prec(*o).0,
        CExpr::Un(..) => 12,
        CExpr::Field(..) | CExpr::Index(..) => 13,
        _ => 14,
    }
}
fn emit_csv<Id: ToH>(es: &[CExpr<Id>], o: &mut Vec<Tok>) {
    for (i, a) in es.iter().enumerate() {
        if i > 0 {
            o.push(Tok::P(b','));
        }
        emit_cexpr(a, o);
    }
}
fn emit_cexpr<Id: ToH>(e: &CExpr<Id>, o: &mut Vec<Tok>) {
    let ch = |c: &CExpr<Id>, mp: u8, o: &mut Vec<Tok>| {
        if cexpr_prec(c) < mp {
            o.push(Tok::P(b'('));
            emit_cexpr(c, o);
            o.push(Tok::P(b')'));
        } else {
            emit_cexpr(c, o);
        }
    };
    match e {
        CExpr::Int(v) => o.push(Tok::N(*v)),
        CExpr::Bool(b) => o.push(kw(if *b { "true" } else { "false" })),
        CExpr::Unit => o.extend([Tok::P(b'('), Tok::P(b')')]),
        CExpr::Emp => o.push(kw("emp")),
        CExpr::Var(d) => o.push(Tok::W(d.to_h())),
        CExpr::Field(b, f) => {
            ch(b, 13, o);
            o.extend([Tok::P(b'.'), Tok::W(f.to_h())]);
        }
        CExpr::Index(b, ix) => {
            ch(b, 13, o);
            o.push(Tok::P(b'['));
            emit_cexpr(ix, o);
            o.push(Tok::P(b']'));
        }
        CExpr::Un(op, x) => {
            o.push(if *op == b'-' {
                Tok::Op(16)
            } else {
                Tok::P(*op)
            });
            ch(x, 12, o);
        }
        CExpr::Bin(op, l, r) => {
            let (p, ra) = bin_prec(*op);
            ch(l, if p == 5 || ra { p + 1 } else { p }, o);
            o.push(Tok::Op(*op));
            ch(r, if ra { p } else { p + 1 }, o);
        }
        CExpr::Call(n, a) => {
            o.extend([Tok::W(n.to_h()), Tok::P(b'(')]);
            emit_csv(a, o);
            o.push(Tok::P(b')'));
        }
        CExpr::Range(n, v, l, hi, b) => {
            o.extend([Tok::W(n.to_h()), Tok::P(b'('), Tok::W(v.to_h()), kw("in")]);
            emit_cexpr(l, o);
            o.push(Tok::P(1));
            emit_cexpr(hi, o);
            o.push(Tok::P(b':'));
            emit_cexpr(b, o);
            o.push(Tok::P(b')'));
        }
        CExpr::Quant(fa, v, l, hi, b) => {
            o.extend([
                kw(if *fa { "forall" } else { "exists" }),
                Tok::W(v.to_h()),
                kw("in"),
            ]);
            emit_cexpr(l, o);
            o.push(Tok::P(1));
            emit_cexpr(hi, o);
            o.push(Tok::P(b':'));
            emit_cexpr(b, o);
        }
        CExpr::QTyped(fa, bs, b) => {
            o.push(kw(if *fa { "forall" } else { "exists" }));
            for (i, (v, t, _)) in bs.iter().enumerate() {
                if i > 0 {
                    o.push(Tok::P(b','));
                }
                o.extend([Tok::W(v.to_h()), Tok::P(b':')]);
                o.extend(t.iter().cloned());
            }
            o.push(Tok::P(b':'));
            emit_cexpr(b, o);
        }
        CExpr::Ite(c, t, el) => {
            o.push(kw("if"));
            emit_cexpr(c, o);
            o.push(kw("then"));
            emit_cexpr(t, o);
            o.push(kw("else"));
            emit_cexpr(el, o);
        }
        CExpr::Let(v, val, b) => {
            o.extend([kw("let"), Tok::W(v.to_h()), Tok::P(b'=')]);
            emit_cexpr(val, o);
            o.push(kw("in"));
            emit_cexpr(b, o);
        }
        CExpr::Arr(es) => {
            o.push(Tok::P(b'['));
            emit_csv(es, o);
            o.push(Tok::P(b']'));
        }
        CExpr::Struct(n, fs) => {
            o.extend([Tok::W(n.to_h()), Tok::P(b'{')]);
            for (i, (k, v)) in fs.iter().enumerate() {
                if i > 0 {
                    o.push(Tok::P(b','));
                }
                o.extend([Tok::W(k.to_h()), Tok::P(b':')]);
                emit_cexpr(v, o);
            }
            o.push(Tok::P(b'}'));
        }
        CExpr::EnumV(en, va, a) => {
            o.extend([Tok::W(en.to_h()), Tok::P(2), Tok::W(va.to_h())]);
            if !a.is_empty() {
                o.push(Tok::P(b'('));
                emit_csv(a, o);
                o.push(Tok::P(b')'));
            }
        }
        CExpr::Chan(t, _) => {
            o.extend([kw("new"), kw("Chan"), Tok::Op(6)]);
            o.extend(t.iter().cloned());
            o.push(Tok::Op(8));
        }
        CExpr::Dist(t, os) => {
            o.extend([kw("Dist"), Tok::P(b'(')]);
            emit_cexpr(t, o);
            o.push(kw("over"));
            emit_csv(os, o);
            o.push(Tok::P(b')'));
        }
        CExpr::Do(r, v, val) => {
            o.extend([kw("do"), Tok::P(b'(')]);
            if let Some(rn) = r {
                o.extend([Tok::W(rn.to_h()), Tok::P(b',')]);
            }
            o.extend([Tok::W(v.to_h()), Tok::P(b'=')]);
            emit_cexpr(val, o);
            o.push(Tok::P(b')'));
        }
    }
}
pub(crate) fn eval_u64(e: &CExpr<String>, p: &HashMap<Digest, u64>) -> Option<u64> {
    match e {
        CExpr::Int(v) => Some(*v),
        CExpr::Var(d) => p.get(&h(d)).copied(),
        CExpr::Un(b'~', x) => Some(!eval_u64(x, p)?),
        CExpr::Call(n, a) if n == "min" && a.len() == 2 => {
            Some(eval_u64(&a[0], p)?.min(eval_u64(&a[1], p)?))
        }
        CExpr::Call(n, a) if n == "max" && a.len() == 2 => {
            Some(eval_u64(&a[0], p)?.max(eval_u64(&a[1], p)?))
        }
        CExpr::Call(n, a) if n == "log2" && a.len() == 1 => Some(nlog2(eval_u64(&a[0], p)?)),
        CExpr::Bin(op, l, r) => {
            let (a, b) = (eval_u64(l, p)?, eval_u64(r, p)?);
            Some(match op {
                15 => a.wrapping_add(b),
                16 => a.wrapping_sub(b),
                17 => a.wrapping_mul(b),
                18 => a.checked_div(b).unwrap_or(0),
                19 => a.checked_rem(b).unwrap_or(a),
                12 => a & b,
                10 => a | b,
                11 => a ^ b,
                13 => a.wrapping_shl((b & 63) as u32),
                14 => a.wrapping_shr((b & 63) as u32),
                _ => return None,
            })
        }
        _ => None,
    }
}
fn is_v2_expr(e: &CExpr<String>) -> bool {
    match e {
        CExpr::Int(_) | CExpr::Bool(_) | CExpr::Unit | CExpr::Var(_) => true,
        CExpr::Field(b, _) => matches!(**b, CExpr::Var(_)),
        CExpr::Index(b, i) => {
            (matches!(**b, CExpr::Var(_))
                || matches!(**b, CExpr::Field(ref b2, _) if matches!(**b2, CExpr::Var(_))))
                && is_v2_expr(i)
        }
        CExpr::Un(b'!', x) => is_v2_expr(x),
        CExpr::Bin(_, l, r) => is_v2_expr(l) && is_v2_expr(r),
        CExpr::Call(n, a) => match (n.as_str(), a.as_slice()) {
            ("len" | "old" | "sum", [CExpr::Var(_)]) => true,
            ("old" | "sum", [CExpr::Field(b, _)]) => matches!(**b, CExpr::Var(_)),
            ("old", [CExpr::Index(b, i)]) => {
                (matches!(**b, CExpr::Var(_))
                    || matches!(**b, CExpr::Field(ref b2, _) if matches!(**b2, CExpr::Var(_))))
                    && is_v2_expr(i)
            }
            ("bit" | "set_bit" | "clear_bit" | "min" | "max", [x, y]) => {
                is_v2_expr(x) && is_v2_expr(y)
            }
            ("popcount", [x]) => is_v2_expr(x),
            _ => false,
        },
        CExpr::Range(_, _, l, hi, b) | CExpr::Quant(_, _, l, hi, b) => {
            is_v2_expr(l) && is_v2_expr(hi) && is_v2_expr(b)
        }
        CExpr::Ite(c, t, el) => is_v2_expr(c) && is_v2_expr(t) && is_v2_expr(el),
        CExpr::Let(_, v, b) => is_v2_expr(v) && is_v2_expr(b),
        _ => false,
    }
}
#[derive(Clone)]
pub(crate) enum CLVal {
    Var(String),
    Index(Box<CLVal>, CExpr<String>),
    Field(Box<CLVal>, String),
}
impl CLVal {
    fn is_v2(&self) -> bool {
        matches!(self, Self::Var(_))
            || matches!(self, Self::Index(b, i) if matches!(**b, Self::Var(_)) && is_v2_expr(i))
    }
}
fn emit_clval(lv: &CLVal, o: &mut Vec<Tok>) {
    match lv {
        CLVal::Var(s) => o.push(Tok::W(h(s))),
        CLVal::Field(b, f) => {
            emit_clval(b, o);
            o.extend([Tok::P(b'.'), Tok::W(h(f))]);
        }
        CLVal::Index(b, i) => {
            emit_clval(b, o);
            o.push(Tok::P(b'['));
            emit_cexpr(i, o);
            o.push(Tok::P(b']'));
        }
    }
}
#[derive(Clone)]
pub(crate) enum CStmt {
    Req(CExpr<String>),
    Ens(CExpr<String>),
    Let(String, CExpr<String>),
    Pick(String, CExpr<String>, CExpr<String>, CExpr<String>, String),
    Declass(CExpr<String>, Option<String>, Option<CExpr<String>>),
    Persist,
    Next(CLVal, CExpr<String>),
    Emit(String, Vec<CExpr<String>>),
    If(CExpr<String>, Vec<CStmt>, Option<Vec<CStmt>>),
    ReplyOk(CExpr<String>),
    ReplyReject,
    ChunkReply(CExpr<String>),
}
fn emit_cstmts(ss: &[CStmt], o: &mut Vec<Tok>, br: bool) {
    if br {
        o.push(Tok::P(b'{'));
    }
    for st in ss {
        match st {
            CStmt::Req(e) => {
                o.push(kw("require"));
                emit_cexpr(e, o);
            }
            CStmt::Ens(e) => {
                o.push(kw("ensure"));
                emit_cexpr(e, o);
            }
            CStmt::Let(n, v) => {
                o.extend([kw("let"), Tok::W(h(n)), Tok::P(b'=')]);
                emit_cexpr(v, o);
            }
            CStmt::Pick(v, l, hi, pr, tie) => {
                o.extend([kw("pick"), Tok::W(h(v)), kw("in")]);
                emit_cexpr(l, o);
                o.push(Tok::P(1));
                emit_cexpr(hi, o);
                o.push(kw("where"));
                emit_cexpr(pr, o);
                o.extend([kw("tie"), kw(tie)]);
            }
            CStmt::Declass(e, to, wh) => {
                o.push(kw("declassify"));
                emit_cexpr(e, o);
                opt_w(o, "to", to.as_deref().map(h));
                if let Some(w) = wh {
                    o.push(kw("when"));
                    emit_cexpr(w, o);
                }
            }
            CStmt::Persist => o.push(kw("persist_barrier")),
            CStmt::Next(lv, v) => {
                o.push(kw("next"));
                emit_clval(lv, o);
                o.push(Tok::P(b'='));
                emit_cexpr(v, o);
            }
            CStmt::Emit(pt, a) => {
                o.extend([kw("emit"), Tok::W(h(pt)), Tok::P(b'(')]);
                emit_csv(a, o);
                o.push(Tok::P(b')'));
            }
            CStmt::If(c, th, el) => {
                o.push(kw("if"));
                emit_cexpr(c, o);
                emit_cstmts(th, o, true);
                if let Some(eb) = el {
                    o.push(kw("else"));
                    emit_cstmts(eb, o, true);
                }
            }
            CStmt::ReplyOk(e) => {
                o.extend([kw("reply"), kw("ok"), Tok::P(b'(')]);
                emit_cexpr(e, o);
                o.push(Tok::P(b')'));
            }
            CStmt::ReplyReject => o.extend([kw("reply"), kw("reject")]),
            CStmt::ChunkReply(e) => {
                o.push(kw("reply"));
                emit_cexpr(e, o);
            }
        }
    }
    if br {
        o.push(Tok::P(b'}'));
    }
}
#[derive(Clone, Copy)]
pub(crate) enum BTerm {
    Lin(u64, u64, bool, Digest),
    Quad(u64, bool, Digest, bool, Digest),
    Log2(u64, bool, Digest),
    NLogN(u64, u64, bool, Digest, bool, Digest),
    Const(u64),
}
#[derive(Clone)]
pub(crate) enum BClause {
    Steps(Vec<BTerm>),
    Effects(u64),
    ExpSteps(Vec<BTerm>),
    Queries(u64),
    DeltaLen(Digest, u64),
    ErasedBits(u64),
    DirSteps(String, Vec<BTerm>),
}
impl BClause {
    fn is_v3(&self) -> bool {
        !matches!(self, Self::Steps(_) | Self::Effects(_))
    }
    fn emit(&self, o: &mut Vec<Tok>) {
        o.push(kw("budget"));
        match self {
            Self::Steps(t) => {
                o.extend([kw("steps"), Tok::Op(7)]);
                emit_bterms(t, o);
            }
            Self::Effects(n) => o.extend([kw("effects"), Tok::Op(7), Tok::N(*n)]),
            Self::ExpSteps(t) => {
                o.extend([kw("expected_steps"), Tok::Op(7)]);
                emit_bterms(t, o);
            }
            Self::Queries(n) => o.extend([kw("queries"), Tok::Op(7), Tok::N(*n)]),
            Self::DeltaLen(d, n) => o.extend([
                kw("len"),
                Tok::P(b'('),
                Tok::W(*d),
                Tok::P(b')'),
                Tok::Op(7),
                Tok::N(*n),
            ]),
            Self::ErasedBits(n) => o.extend([kw("erased_bits"), Tok::Op(7), Tok::N(*n)]),
            Self::DirSteps(d, t) => {
                o.extend([Tok::W(h(d)), Tok::P(b'.'), kw("steps"), Tok::Op(7)]);
                emit_bterms(t, o);
            }
        }
    }
}
fn emit_bdim(il: bool, d: Digest, o: &mut Vec<Tok>) {
    if il {
        o.extend([kw("len"), Tok::P(b'('), Tok::W(d), Tok::P(b')')]);
    } else {
        o.push(Tok::W(d));
    }
}
fn emit_bterms(ts: &[BTerm], o: &mut Vec<Tok>) {
    for (i, &t) in ts.iter().enumerate() {
        if i > 0 {
            o.push(Tok::Op(15));
        }
        match t {
            BTerm::Lin(n, d, il, a) => {
                let (rn, rd) = norm_urat(n, d);
                o.extend([Tok::N(rn), Tok::Op(18), Tok::N(rd), Tok::Op(17)]);
                emit_bdim(il, a, o);
            }
            BTerm::Quad(c, i1, d1, i2, d2) => {
                o.extend([Tok::N(c), Tok::Op(17)]);
                emit_bdim(i1, d1, o);
                o.push(Tok::Op(17));
                emit_bdim(i2, d2, o);
            }
            BTerm::Log2(c, il, d) => {
                o.extend([Tok::N(c), Tok::Op(17), kw("log2"), Tok::P(b'(')]);
                emit_bdim(il, d, o);
                o.push(Tok::P(b')'));
            }
            BTerm::NLogN(n, d, i1, d1, i2, d2) => {
                let (rn, rd) = norm_urat(n, d);
                o.extend([Tok::N(rn), Tok::Op(18), Tok::N(rd), Tok::Op(17)]);
                emit_bdim(i1, d1, o);
                o.extend([Tok::Op(17), kw("log2"), Tok::P(b'(')]);
                emit_bdim(i2, d2, o);
                o.push(Tok::P(b')'));
            }
            BTerm::Const(c) => o.push(Tok::N(c)),
        }
    }
}
pub(crate) fn lower_bterms(
    ts: &[BTerm],
    pm: &HashMap<Digest, u64>,
    am: &HashMap<Digest, (u64, u64)>,
) -> Budget5 {
    let ((mut ln, mut ld, mut lm, mut qm, mut cv), dv) =
        ((0u128, 1u128, 0u64, 0u64, 0u64), |il: bool, d: Digest| {
            if il {
                am.get(&d).and_then(|&(a, b)| (a == b).then_some(a))
            } else {
                pm.get(&d).copied()
            }
        });
    for &t in ts {
        match t {
            BTerm::Lin(n, d, true, _) if n != 0 => {
                let (rn, rd) = norm_urat(n, d.max(1));
                let (rn, rd) = (rn as u128, rd as u128);
                let g = gcd(ld, rd).max(1);
                let (nn, nd) = (ln * (rd / g) + rn * (ld / g), ld * (rd / g));
                let g2 = gcd(nn, nd).max(1);
                ln = nn / g2;
                ld = nd / g2;
            }
            BTerm::Lin(n, d, false, dm) => {
                if let Some(&c) = pm.get(&dm) {
                    cv = cv.saturating_add(cdiv(n as u128 * c as u128, d.max(1) as u128) as u64);
                }
            }
            BTerm::Quad(c, i1, d1, i2, d2) => {
                if let (Some(a), Some(b)) = (dv(i1, d1), dv(i2, d2)) {
                    cv = cv.saturating_add(c.saturating_mul(a).saturating_mul(b));
                } else {
                    qm = qm.saturating_add(c);
                }
            }
            BTerm::Log2(c, il, dm) => {
                if il {
                    lm = lm.saturating_add(c);
                } else if let Some(&v) = pm.get(&dm) {
                    cv = cv.saturating_add(c.saturating_mul(nlog2(v)));
                }
            }
            BTerm::NLogN(n, d, i1, d1, i2, d2) => {
                if let (Some(a), Some(b)) = (dv(i1, d1), dv(i2, d2)) {
                    cv = cv.saturating_add(cdiv(
                        n as u128 * a as u128 * nlog2(b) as u128,
                        d.max(1) as u128,
                    ) as u64);
                } else {
                    qm = qm.saturating_add(cdiv(n as u128, d.max(1) as u128).max(1) as u64);
                }
            }
            BTerm::Const(c) => cv = cv.saturating_add(c),
            BTerm::Lin(..) => {}
        }
    }
    Budget5 {
        ln: ln as u64,
        ld: (ld as u64).max(1),
        lm,
        qm,
        cv,
    }
    .norm()
}
// 3. Compact Unified Source Normalizer (retains exact parsed AST for Tier 0A spec binding)
#[derive(Clone)]
pub(crate) struct ParamM {
    pub name: String,
    pub ty: CType,
    pub val: CExpr<String>,
    pub u64_val: Option<u64>,
}
#[derive(Clone)]
pub(crate) struct StructM {
    pub name: String,
    pub linear: bool,
    pub fields: Vec<(String, CType)>,
}
#[derive(Clone)]
pub(crate) struct EnumM {
    pub name: String,
    pub variants: Vec<(String, Vec<CType>)>,
}
#[derive(Clone)]
pub(crate) struct DefM {
    pub name: String,
    pub params: Vec<(String, CType)>,
    pub ret: CType,
    pub body: CExpr<String>,
}
#[derive(Clone)]
pub(crate) struct IndM {
    pub name: String,
    pub params: Vec<(String, CType)>,
    pub rules: Vec<(String, CExpr<String>)>,
}
#[derive(Clone)]
pub(crate) struct EffM {
    pub name: String,
    pub params: Vec<(String, CType)>,
}
#[derive(Clone)]
pub(crate) struct ExtM {
    pub name: String,
    pub effects: Vec<EffM>,
    pub events: Vec<String>,
    pub assumes: Vec<CExpr<String>>,
}
#[derive(Clone)]
pub(crate) struct StateM {
    pub name: String,
    pub durable: bool,
    pub ty: CType,
    pub init: Option<CExpr<String>>,
}
#[derive(Clone)]
pub(crate) enum HyperM {
    Forall(String, String, CExpr<String>),
    ConstTime,
    DiffPriv(u64, u64),
}
#[derive(Clone)]
pub(crate) struct HandM {
    pub name: String,
    pub params: Vec<(String, CType)>,
    pub ok_ty: CType,
    pub whens: Vec<CExpr<String>>,
    pub stmts: Vec<CStmt>,
}
#[derive(Clone)]
pub(crate) struct RouteM {
    pub src_al: String,
    pub src_eff: String,
    pub src_ps: Vec<String>,
    pub dst_al: String,
    pub dst_h: String,
    pub dst_as: Vec<String>,
}
#[derive(Clone)]
pub(crate) struct ExpHandM {
    pub name: String,
    pub params: Vec<(String, CType)>,
    pub dst_al: String,
    pub dst_h: String,
    pub dst_as: Vec<String>,
}
#[derive(Clone)]
pub(crate) struct ExpEffM {
    pub src_al: String,
    pub src_eff: String,
    pub ext_name: String,
}
#[derive(Clone)]
pub(crate) struct RuleM {
    pub reactants: Vec<String>,
    pub products: Vec<String>,
    pub rate: (u64, u64),
}
#[derive(Clone)]
pub(crate) enum CompEnsM {
    IncComp(String),
    Nash,
    Account(String, CExpr<String>),
    Expr(CExpr<String>),
}
#[derive(Clone)]
pub(crate) enum VItem {
    Use(String, Option<String>),
    Param(ParamM),
    Struct(StructM),
    Enum(EnumM),
    Def(DefM),
    Ind(IndM),
    Ext(ExtM),
    Assume(CExpr<String>),
    Inv(CExpr<String>),
}
#[derive(Clone)]
pub(crate) struct VocabM {
    pub name: String,
    pub toks: Vec<Tok>,
    pub items: Vec<VItem>,
}
impl VocabM {
    fn uses(&self) -> impl Iterator<Item = &str> {
        self.items.iter().filter_map(|i| match i {
            VItem::Use(n, _) => Some(n.as_str()),
            _ => None,
        })
    }
    fn params(&self) -> impl Iterator<Item = (Digest, u64)> + '_ {
        self.items.iter().filter_map(|i| match i {
            VItem::Param(p) => p.u64_val.map(|v| (h(&p.name), v)),
            _ => None,
        })
    }
    fn structs(&self) -> impl Iterator<Item = &StructM> {
        self.items.iter().filter_map(|i| match i {
            VItem::Struct(s) => Some(s),
            _ => None,
        })
    }
    fn externs(&self) -> impl Iterator<Item = (&str, u64)> {
        self.items.iter().filter_map(|i| match i {
            VItem::Ext(e) => Some((e.name.as_str(), e.assumes.len() as u64)),
            _ => None,
        })
    }
}
pub(crate) type UtilM = (String, Vec<(String, CType)>, CExpr<String>);
pub(crate) struct BlockM {
    pub tag: u64,
    pub is_async: bool,
    pub name: String,
    pub toks: Vec<Tok>,
    pub vocabs: Vec<(String, Option<String>)>,
    pub params: Vec<ParamM>,
    pub enums: Vec<EnumM>,
    pub roles: Vec<String>,
    pub principals: Vec<(String, Option<DimM>)>,
    pub pops: Vec<(String, String, Option<DimM>)>,
    pub channels: Vec<(bool, String, CType, Vec<String>)>,
    pub new_chans: Vec<(String, CType)>,
    pub states: Vec<StateM>,
    pub inputs: Vec<(String, CType)>,
    pub spawns: Vec<(String, String, Vec<CExpr<String>>)>,
    pub entropies: Vec<(String, Option<DimM>)>,
    pub fault_model: Option<String>,
    pub net_model: Option<String>,
    pub at_most: Vec<(u64, u64)>,
    pub outputs: Vec<(String, CType)>,
    pub effects: Vec<EffM>,
    pub externs: Vec<ExtM>,
    pub routes: Vec<RouteM>,
    pub assumes: Vec<CExpr<String>>,
    pub exp_hands: Vec<ExpHandM>,
    pub exp_effs: Vec<ExpEffM>,
    pub odes: Vec<(String, CExpr<String>)>,
    pub recovers: Vec<(u64, Option<String>)>,
    pub utilities: Vec<UtilM>,
    pub rules: Vec<RuleM>,
    pub refines: Vec<String>,
    pub invariants: Vec<CExpr<String>>,
    pub requires: Vec<CExpr<String>>,
    pub ensures: Vec<CExpr<String>>,
    pub comp_ensures: Vec<CompEnsM>,
    pub roundtrips: Vec<(String, CExpr<String>)>,
    pub within: Option<Vec<BTerm>>,
    pub hypers: Vec<HyperM>,
    pub tie: String,
    pub max_hops: Option<u64>,
    pub budgets: Vec<BClause>,
    pub chunk_stmts: Vec<CStmt>,
    pub handlers: Vec<HandM>,
    pub uses: Vec<(String, String)>,
    pub max_emits: u64,
    pub has_persist: bool,
    pub is_v3: bool,
}
pub(crate) struct DeployM {
    pub name: String,
    pub toks: Vec<Tok>,
    pub budgets: Vec<BClause>,
    pub is_v2_only: bool,
}
pub(crate) enum TopAst {
    Defaults(Vec<Tok>),
    Import(String, Option<String>, Vec<Tok>),
    UseVocab(String, Option<String>, Vec<Tok>),
    Strat(u64, Vec<Tok>),
    Param(ParamM, Vec<Tok>),
    Principal(String, Option<DimM>, Vec<Tok>),
    Vocab(String, Vec<Tok>),
    Ext(ExtM, Vec<Tok>),
    Struct(StructM, Vec<Tok>),
    Enum(EnumM, Vec<Tok>),
    Def(DefM, Vec<Tok>),
    Ind(IndM, Vec<Tok>),
    Hyper(String, HyperM, Vec<Tok>),
    Block(usize),
    Deploy,
}
pub(crate) struct ParsedFile {
    pub items: Vec<TopAst>,
    pub blocks: Vec<BlockM>,
    pub deploys: Vec<DeployM>,
    pub strat: u64,
    pub inline_vocabs: BTreeMap<String, VocabM>,
    pub req_vocabs: Vec<String>,
    pub has_top_hyper: bool,
    pub has_v3_beh: bool,
    pub has_vocab_or_def: bool,
}
struct SrcP<'a> {
    t: &'a [RTok],
    i: usize,
    pgt: bool,
    st_ok: bool,
    d: usize,
}
impl<'a> SrcP<'a> {
    fn new(t: &'a [RTok]) -> Self {
        Self {
            t,
            i: 0,
            pgt: false,
            st_ok: true,
            d: 0,
        }
    }
    fn err<T>(&self, m: &str) -> Result<T, RoundtripError> {
        Err(RoundtripError::Parse(format!("{m} (tok {})", self.i)))
    }
    fn peek(&self) -> Option<&'a RTok> {
        self.t.get(self.i)
    }
    fn semi(&mut self) {
        while matches!(self.peek(), Some(RTok::Semi)) {
            self.i += 1;
        }
    }
    fn is_w(&self, s: &str) -> bool {
        matches!(self.peek(), Some(RTok::W(w)) if w == s)
    }
    fn eat_w(&mut self, s: &str) -> bool {
        self.is_w(s) && {
            self.i += 1;
            true
        }
    }
    fn eat_p(&mut self, p: u8) -> bool {
        matches!(self.peek(), Some(RTok::P(x)) if *x == p) && {
            self.i += 1;
            true
        }
    }
    fn eat_op(&mut self, o: u8) -> bool {
        matches!(self.peek(), Some(RTok::Op(x)) if *x == o) && {
            self.i += 1;
            true
        }
    }
    fn exp_w(&mut self, s: &str) -> Result<(), RoundtripError> {
        if self.eat_w(s) { Ok(()) } else { self.err(s) }
    }
    fn exp_p(&mut self, p: u8) -> Result<(), RoundtripError> {
        if self.eat_p(p) {
            Ok(())
        } else {
            self.err("punct")
        }
    }
    fn exp_op(&mut self, o: u8) -> Result<(), RoundtripError> {
        if self.eat_op(o) {
            Ok(())
        } else {
            self.err("op")
        }
    }
    fn exp_gt(&mut self) -> Result<(), RoundtripError> {
        if self.pgt {
            self.pgt = false;
            Ok(())
        } else {
            match self.peek() {
                Some(RTok::Op(8)) => {
                    self.i += 1;
                    Ok(())
                }
                Some(RTok::Op(14)) => {
                    self.i += 1;
                    self.pgt = true;
                    Ok(())
                }
                _ => self.err(">"),
            }
        }
    }
    fn id(&mut self) -> Result<String, RoundtripError> {
        if let Some(RTok::W(w)) = self.peek() {
            self.i += 1;
            Ok(w.clone())
        } else {
            self.err("ident")
        }
    }
    fn hid(&mut self) -> Result<Digest, RoundtripError> {
        Ok(h(&self.id()?))
    }
    fn int(&mut self) -> Result<u64, RoundtripError> {
        if let Some(&RTok::N(v)) = self.peek() {
            self.i += 1;
            Ok(v)
        } else {
            self.err("int")
        }
    }
    fn str_lit(&mut self) -> Result<String, RoundtripError> {
        if let Some(RTok::S(s)) = self.peek() {
            self.i += 1;
            Ok(s.clone())
        } else {
            self.err("str")
        }
    }
    fn i64_lit(&mut self) -> Result<i64, RoundtripError> {
        if self.eat_op(16) {
            let v = self.int()?;
            Ok(if v == (i64::MAX as u64) + 1 {
                i64::MIN
            } else {
                -i64::try_from(v).map_err(|_| RoundtripError::Parse("i64".into()))?
            })
        } else {
            i64::try_from(self.int()?).map_err(|_| RoundtripError::Parse("i64".into()))
        }
    }
    fn rat(&mut self) -> Result<(u64, u64), RoundtripError> {
        let n = self.i64_lit()?;
        let d = if self.eat_op(18) {
            let d = self.int()?;
            if d == 0 {
                return self.err("0den");
            }
            d
        } else {
            1
        };
        Ok(norm_rat(n, d))
    }
    fn umul(&mut self, v: u64, dur: bool) -> Option<u64> {
        let Some(RTok::W(s)) = self.peek() else {
            return None;
        };
        let m = if dur {
            match s.as_str() {
                "ns" => 1,
                "us" => 1_000,
                "ms" => 1_000_000,
                "s" => 1_000_000_000,
                "min" => 60_000_000_000,
                "hours" => 3_600_000_000_000,
                "days" => 86_400_000_000_000,
                _ => return None,
            }
        } else {
            match s.as_str() {
                "B" => 1,
                "KiB" => 1024,
                "MiB" => 1024 * 1024,
                "GiB" => 1024 * 1024 * 1024,
                "TiB" => 1024u64.pow(4),
                _ => return None,
            }
        };
        self.i += 1;
        Some(v.saturating_mul(m))
    }
    fn braces(
        &mut self,
        mut f: impl FnMut(&mut Self) -> Result<(), RoundtripError>,
    ) -> Result<(), RoundtripError> {
        self.exp_p(b'{')?;
        self.semi();
        while !matches!(self.peek(), Some(RTok::P(b'}')) | None) {
            f(self)?;
            self.semi();
        }
        self.exp_p(b'}')
    }
    fn dim(&mut self) -> Result<DimM, RoundtripError> {
        match self.peek() {
            Some(&RTok::N(v)) => {
                self.i += 1;
                Ok(DimM::Lit(v))
            }
            Some(RTok::W(_)) => Ok(DimM::Param(self.id()?)),
            _ => self.err("dim"),
        }
    }
    fn obrk(&mut self) -> Result<Option<DimM>, RoundtripError> {
        if self.eat_p(b'[') {
            let d = self.dim()?;
            self.exp_p(b']')?;
            Ok(Some(d))
        } else {
            Ok(None)
        }
    }
    fn p_type(&mut self) -> Result<CType, RoundtripError> {
        self.d += 1;
        if self.d > MAX_DEPTH {
            return self.err("depth");
        }
        let (lin, w) = (self.eat_w("linear"), self.id()?);
        let base = match w.as_str() {
            "U64" => CType::U64,
            "Bool" => CType::Bool,
            "Unit" => CType::Unit,
            "U8" => CType::U8,
            "I64" => CType::I64,
            "Rat" => CType::Rat,
            "Entropy" => CType::Entropy,
            "Cert" => CType::Cert,
            "Real" => CType::Real(if self.eat_p(3) {
                Some(self.rat()?)
            } else {
                None
            }),
            "Fixed" => {
                self.exp_op(6)?;
                let s = self.int()?;
                self.exp_gt()?;
                CType::Fixed(s)
            }
            "Bytes" => CType::Bytes(if self.eat_p(b'[') {
                let lo = self.dim()?;
                let hi = if self.eat_p(1) {
                    self.dim()?
                } else {
                    lo.clone()
                };
                self.exp_p(b']')?;
                Some((lo, hi))
            } else {
                None
            }),
            "Array" => {
                self.exp_op(6)?;
                let e = self.p_type()?;
                self.exp_gt()?;
                self.exp_p(b'[')?;
                let lo = self.dim()?;
                let hi = if self.eat_p(1) {
                    self.dim()?
                } else {
                    lo.clone()
                };
                self.exp_p(b']')?;
                CType::Array(Box::new(e), lo, hi)
            }
            "Bitset" => {
                self.exp_op(6)?;
                let d = self.dim()?;
                self.exp_gt()?;
                CType::Bitset(d)
            }
            "Map" => {
                self.exp_op(6)?;
                let k = self.p_type()?;
                self.exp_p(b',')?;
                let v = self.p_type()?;
                self.exp_gt()?;
                CType::Map(Box::new(k), Box::new(v), self.obrk()?)
            }
            "Set" => {
                self.exp_op(6)?;
                let e = self.p_type()?;
                self.exp_gt()?;
                CType::Set(Box::new(e), self.obrk()?)
            }
            "Option" | "Dist" | "Chan" => {
                self.exp_op(6)?;
                let e = self.p_type()?;
                self.exp_gt()?;
                match w.as_str() {
                    "Option" => CType::Option(Box::new(e)),
                    "Dist" => CType::Dist(Box::new(e)),
                    _ => CType::Chan(Box::new(e)),
                }
            }
            "Result" => {
                self.exp_op(6)?;
                let ok = self.p_type()?;
                self.exp_p(b',')?;
                let er = if self.eat_w("Reject") {
                    None
                } else {
                    Some(Box::new(self.p_type()?))
                };
                self.exp_gt()?;
                CType::Result(Box::new(ok), er)
            }
            "Bag" => {
                self.exp_op(6)?;
                let sp = self.id()?;
                self.exp_gt()?;
                CType::Bag(sp, self.obrk()?)
            }
            "Spec" => CType::Spec(if self.eat_op(6) {
                let l = self.int()?;
                self.exp_gt()?;
                Some(l)
            } else {
                None
            }),
            other => CType::Named(other.to_string()),
        };
        let (sec, pub_exp) = if self.eat_w("secret") {
            (true, false)
        } else if self.eat_w("public") {
            (false, true)
        } else {
            (false, false)
        };
        self.d -= 1;
        Ok(if lin || sec || pub_exp {
            CType::Graded {
                lin,
                sec,
                pub_exp,
                inner: Box::new(base),
            }
        } else {
            base
        })
    }
    fn p_vdecl(&mut self, o: &mut Vec<Tok>) -> Result<(String, CType), RoundtripError> {
        let n = self.id()?;
        self.exp_p(b':')?;
        let ty = self.p_type()?;
        o.extend([Tok::W(h(&n)), Tok::P(b':')]);
        emit_ctype(&ty, o);
        Ok((n, ty))
    }
    fn p_plist(&mut self, o: &mut Vec<Tok>) -> Result<Vec<(String, CType)>, RoundtripError> {
        let mut ts = Vec::new();
        while !matches!(self.peek(), Some(RTok::P(b')')) | None) {
            if !ts.is_empty() {
                o.push(Tok::P(b','));
            }
            ts.push(self.p_vdecl(o)?);
            if !self.eat_p(b',') {
                break;
            }
        }
        Ok(ts)
    }
    fn p_ilist(&mut self, o: &mut Vec<Tok>) -> Result<Vec<String>, RoundtripError> {
        let mut out = Vec::new();
        while !matches!(self.peek(), Some(RTok::P(b')')) | None) {
            if !out.is_empty() {
                o.push(Tok::P(b','));
            }
            let id = self.id()?;
            o.push(Tok::W(h(&id)));
            out.push(id);
            if !self.eat_p(b',') {
                break;
            }
        }
        Ok(out)
    }
    fn p_expr(&mut self) -> Result<CExpr<String>, RoundtripError> {
        self.d += 1;
        if self.d > MAX_DEPTH {
            return self.err("depth");
        }
        let r = self.p_bin(1);
        self.d -= 1;
        r
    }
    fn p_expr_st(&mut self, ok: bool) -> Result<CExpr<String>, RoundtripError> {
        let pr = self.st_ok;
        self.st_ok = ok;
        let r = self.p_expr();
        self.st_ok = pr;
        r
    }
    fn p_bin(&mut self, min_p: u8) -> Result<CExpr<String>, RoundtripError> {
        let mut l = self.p_unary()?;
        while let Some(&RTok::Op(op)) = self.peek() {
            let (p, ra) = bin_prec(op);
            if p < min_p {
                break;
            }
            self.i += 1;
            l = CExpr::Bin(
                op,
                Box::new(l),
                Box::new(self.p_bin(if ra { p } else { p + 1 })?),
            );
            if p == 5 && matches!(self.peek(), Some(&RTok::Op(4..=9))) {
                return self.err("chained cmp");
            }
        }
        Ok(l)
    }
    fn p_unary(&mut self) -> Result<CExpr<String>, RoundtripError> {
        if self.eat_p(b'!') {
            return Ok(CExpr::Un(b'!', Box::new(self.p_unary()?)));
        } else if self.eat_op(16) {
            return Ok(CExpr::Un(b'-', Box::new(self.p_unary()?)));
        } else if self.eat_p(b'~') {
            return Ok(CExpr::Un(b'~', Box::new(self.p_unary()?)));
        }
        if self.is_w("forall") || self.is_w("exists") {
            let fa = self.eat_w("forall");
            if !fa {
                self.exp_w("exists")?;
            }
            let v0 = self.id()?;
            if self.eat_p(b':') {
                let mk = |p: &mut Self, v: String| -> Result<(String, Vec<Tok>, Option<CType>), RoundtripError> { let ty = p.p_type()?; let mut t = Vec::new(); emit_ctype(&ty, &mut t); Ok((v, t, Some(ty))) };
                let mut bs = vec![mk(self, v0)?];
                while self.eat_p(b',') {
                    let v = self.id()?;
                    self.exp_p(b':')?;
                    bs.push(mk(self, v)?);
                }
                self.exp_p(b':')?;
                return Ok(CExpr::QTyped(fa, bs, Box::new(self.p_expr()?)));
            }
            self.exp_w("in")?;
            let lo = self.p_expr()?;
            self.exp_p(1)?;
            let hi = self.p_expr()?;
            self.exp_p(b':')?;
            return Ok(CExpr::Quant(
                fa,
                v0,
                Box::new(lo),
                Box::new(hi),
                Box::new(self.p_expr()?),
            ));
        }
        if self.eat_w("if") {
            let c = self.p_expr()?;
            self.exp_w("then")?;
            let t = self.p_expr()?;
            self.exp_w("else")?;
            return Ok(CExpr::Ite(
                Box::new(c),
                Box::new(t),
                Box::new(self.p_expr()?),
            ));
        }
        if self.eat_w("let") {
            let v = self.id()?;
            self.exp_p(b'=')?;
            let val = self.p_expr()?;
            self.exp_w("in")?;
            return Ok(CExpr::Let(v, Box::new(val), Box::new(self.p_expr()?)));
        }
        let mut e = self.p_atom()?;
        loop {
            if self.eat_p(b'.') {
                e = CExpr::Field(Box::new(e), self.id()?);
            } else if self.eat_p(b'[') {
                let ix = self.p_expr_st(true)?;
                self.exp_p(b']')?;
                e = CExpr::Index(Box::new(e), Box::new(ix));
            } else {
                break;
            }
        }
        Ok(e)
    }
    fn p_elist(&mut self, cl: u8) -> Result<Vec<CExpr<String>>, RoundtripError> {
        let mut out = Vec::new();
        while !matches!(self.peek(), Some(RTok::P(x)) if *x == cl) && self.peek().is_some() {
            out.push(self.p_expr_st(true)?);
            if !self.eat_p(b',') {
                break;
            }
        }
        Ok(out)
    }
    fn p_atom(&mut self) -> Result<CExpr<String>, RoundtripError> {
        match self.peek() {
            Some(&RTok::N(v)) => {
                self.i += 1;
                Ok(CExpr::Int(v))
            }
            Some(RTok::P(b'(')) => {
                self.i += 1;
                if self.eat_p(b')') {
                    return Ok(CExpr::Unit);
                }
                let e = self.p_expr_st(true)?;
                self.exp_p(b')')?;
                Ok(e)
            }
            Some(RTok::P(b'[')) => {
                self.i += 1;
                let es = self.p_elist(b']')?;
                self.exp_p(b']')?;
                Ok(CExpr::Arr(es))
            }
            Some(RTok::W(_)) => {
                let w = self.id()?;
                match w.as_str() {
                    "true" => Ok(CExpr::Bool(true)),
                    "false" => Ok(CExpr::Bool(false)),
                    "emp" => Ok(CExpr::Emp),
                    "new" => {
                        self.exp_w("Chan")?;
                        self.exp_op(6)?;
                        let ty = self.p_type()?;
                        self.exp_gt()?;
                        let mut t = Vec::new();
                        emit_ctype(&ty, &mut t);
                        Ok(CExpr::Chan(t, Some(ty)))
                    }
                    "Dist" if matches!(self.peek(), Some(RTok::P(b'('))) => {
                        self.i += 1;
                        let t = self.p_expr()?;
                        self.exp_w("over")?;
                        let os = self.p_elist(b')')?;
                        self.exp_p(b')')?;
                        Ok(CExpr::Dist(Box::new(t), os))
                    }
                    "do" if matches!(self.peek(), Some(RTok::P(b'('))) => {
                        self.i += 1;
                        let a = self.id()?;
                        let (r, v) = if self.eat_p(b',') {
                            (Some(a), self.id()?)
                        } else {
                            (None, a)
                        };
                        self.exp_p(b'=')?;
                        let val = self.p_expr()?;
                        self.exp_p(b')')?;
                        Ok(CExpr::Do(r, v, Box::new(val)))
                    }
                    "sum" | "count"
                        if matches!(self.peek(), Some(RTok::P(b'(')))
                            && matches!(self.t.get(self.i + 2), Some(RTok::W(s)) if s == "in") =>
                    {
                        self.i += 1;
                        let v = self.id()?;
                        self.exp_w("in")?;
                        let lo = self.p_expr()?;
                        self.exp_p(1)?;
                        let hi = self.p_expr()?;
                        self.exp_p(b':')?;
                        let bd = self.p_expr()?;
                        self.exp_p(b')')?;
                        Ok(CExpr::Range(w, v, Box::new(lo), Box::new(hi), Box::new(bd)))
                    }
                    _ => {
                        if self.eat_p(2) {
                            let va = self.id()?;
                            let a = if self.eat_p(b'(') {
                                let a = self.p_elist(b')')?;
                                self.exp_p(b')')?;
                                a
                            } else {
                                Vec::new()
                            };
                            Ok(CExpr::EnumV(w, va, a))
                        } else if self.st_ok && self.eat_p(b'{') {
                            let mut fs = Vec::new();
                            while !matches!(self.peek(), Some(RTok::P(b'}')) | None) {
                                let k = self.id()?;
                                self.exp_p(b':')?;
                                fs.push((k, self.p_expr_st(true)?));
                                if !self.eat_p(b',') {
                                    break;
                                }
                            }
                            self.exp_p(b'}')?;
                            Ok(CExpr::Struct(w, fs))
                        } else if self.eat_p(b'(') {
                            let a = self.p_elist(b')')?;
                            self.exp_p(b')')?;
                            Ok(CExpr::Call(w, a))
                        } else {
                            Ok(CExpr::Var(w))
                        }
                    }
                }
            }
            _ => self.err("expr"),
        }
    }
    fn p_lval(&mut self) -> Result<CLVal, RoundtripError> {
        let mut lv = CLVal::Var(self.id()?);
        loop {
            if self.eat_p(b'.') {
                lv = CLVal::Field(Box::new(lv), self.id()?);
            } else if self.eat_p(b'[') {
                let ix = self.p_expr_st(true)?;
                self.exp_p(b']')?;
                lv = CLVal::Index(Box::new(lv), ix);
            } else {
                break;
            }
        }
        Ok(lv)
    }
    fn p_hstmts(
        &mut self,
        hp: &mut bool,
        em: &mut u64,
        v3: &mut bool,
        ch: bool,
    ) -> Result<Vec<CStmt>, RoundtripError> {
        let mut out = Vec::new();
        self.braces(|p| {
            if let Some(s) = p.p_hstmt(hp, em, v3, ch)? {
                out.push(s);
            }
            Ok(())
        })?;
        Ok(out)
    }
    fn p_hstmt(
        &mut self,
        hp: &mut bool,
        em: &mut u64,
        v3: &mut bool,
        ch: bool,
    ) -> Result<Option<CStmt>, RoundtripError> {
        if self.eat_w("label") {
            self.str_lit()?;
            Ok(None)
        } else if self.eat_w("require") {
            let e = self.p_expr()?;
            *v3 |= !is_v2_expr(&e);
            Ok(Some(CStmt::Req(e)))
        } else if self.eat_w("ensure") {
            *v3 = true;
            Ok(Some(CStmt::Ens(self.p_expr()?)))
        } else if self.eat_w("let") {
            *v3 = true;
            let n = self.id()?;
            self.exp_p(b'=')?;
            Ok(Some(CStmt::Let(n, self.p_expr()?)))
        } else if self.eat_w("next") {
            let lv = self.p_lval()?;
            self.exp_p(b'=')?;
            let v = self.p_expr()?;
            *v3 |= !lv.is_v2() || !is_v2_expr(&v);
            Ok(Some(CStmt::Next(lv, v)))
        } else if self.eat_w("emit") {
            *em += 1;
            let pt = self.id()?;
            self.exp_p(b'(')?;
            let a = self.p_elist(b')')?;
            self.exp_p(b')')?;
            *v3 |= a.iter().any(|x| !is_v2_expr(x));
            Ok(Some(CStmt::Emit(pt, a)))
        } else if ch && self.eat_w("reply") {
            Ok(Some(CStmt::ChunkReply(self.p_expr()?)))
        } else if ch {
            self.err("chunk stmt")
        } else if self.eat_w("pick") {
            let v = self.id()?;
            self.exp_w("in")?;
            let lo = self.p_expr()?;
            self.exp_p(1)?;
            let hi = self.p_expr()?;
            self.exp_w("where")?;
            let pr = self.p_expr()?;
            let tie = if self.eat_w("tie") {
                let t = self.id()?;
                if !matches!(t.as_str(), "any" | "smallest" | "largest") {
                    return self.err("tie");
                }
                t
            } else {
                "any".into()
            };
            *v3 |= !is_v2_expr(&lo) || !is_v2_expr(&hi) || !is_v2_expr(&pr);
            Ok(Some(CStmt::Pick(v, lo, hi, pr, tie)))
        } else if self.eat_w("declassify") {
            *v3 = true;
            let e = self.p_expr()?;
            let to = if self.eat_w("to") {
                Some(self.id()?)
            } else {
                None
            };
            let wh = if self.eat_w("when") {
                Some(self.p_expr()?)
            } else {
                None
            };
            Ok(Some(CStmt::Declass(e, to, wh)))
        } else if self.eat_w("persist_barrier") {
            *v3 = true;
            *hp = true;
            Ok(Some(CStmt::Persist))
        } else if self.eat_w("if") {
            *v3 = true;
            let c = self.p_expr_st(false)?;
            let th = self.p_hstmts(hp, em, v3, false)?;
            let el = if self.eat_w("else") {
                Some(if self.is_w("if") {
                    self.p_hstmt(hp, em, v3, false)?.into_iter().collect()
                } else {
                    self.p_hstmts(hp, em, v3, false)?
                })
            } else {
                None
            };
            Ok(Some(CStmt::If(c, th, el)))
        } else if self.eat_w("reply") {
            if self.eat_w("reject") {
                Ok(Some(CStmt::ReplyReject))
            } else {
                self.exp_w("ok")?;
                self.exp_p(b'(')?;
                let e = if self.eat_p(b')') {
                    CExpr::Unit
                } else {
                    let v = self.p_expr_st(true)?;
                    self.exp_p(b')')?;
                    v
                };
                *v3 |= !is_v2_expr(&e);
                Ok(Some(CStmt::ReplyOk(e)))
            }
        } else {
            self.err("hstmt")
        }
    }
    fn p_uv(
        &mut self,
        o: &mut Vec<Tok>,
        reqs: &mut Vec<String>,
    ) -> Result<(String, Option<String>), RoundtripError> {
        self.exp_w("use")?;
        self.exp_w("vocab")?;
        let n = self.id()?;
        reqs.push(n.clone());
        o.extend([kw("use"), kw("vocab"), Tok::W(h(&n))]);
        let al = if self.eat_w("as") {
            let a = self.id()?;
            o.extend([kw("as"), Tok::W(h(&a))]);
            Some(a)
        } else {
            None
        };
        Ok((n, al))
    }
    fn p_param(
        &mut self,
        o: &mut Vec<Tok>,
        pm: &mut HashMap<Digest, u64>,
    ) -> Result<(ParamM, bool), RoundtripError> {
        self.exp_w("param")?;
        let n = self.id()?;
        self.exp_p(b':')?;
        let ty = self.p_type()?;
        self.exp_p(b'=')?;
        let e = self.p_expr()?;
        o.extend([kw("param"), Tok::W(h(&n)), Tok::P(b':')]);
        emit_ctype(&ty, o);
        o.push(Tok::P(b'='));
        emit_cexpr(&e, o);
        let u = matches!(ty, CType::U64);
        let v = if u { eval_u64(&e, pm) } else { None };
        if let Some(val) = v {
            pm.insert(h(&n), val);
        }
        let v2 = u && matches!(e, CExpr::Int(_));
        Ok((
            ParamM {
                name: n,
                ty,
                val: e,
                u64_val: v,
            },
            v2,
        ))
    }
    fn p_struct(&mut self, o: &mut Vec<Tok>) -> Result<StructM, RoundtripError> {
        let lin = self.eat_w("linear");
        self.exp_w("struct")?;
        let n = self.id()?;
        if lin {
            o.push(kw("linear"));
        }
        o.extend([kw("struct"), Tok::W(h(&n)), Tok::P(b'{')]);
        let mut fs = Vec::new();
        self.braces(|p| {
            if !fs.is_empty() {
                o.push(Tok::P(b','));
            }
            fs.push(p.p_vdecl(o)?);
            let _ = p.eat_p(b',');
            Ok(())
        })?;
        o.push(Tok::P(b'}'));
        Ok(StructM {
            name: n,
            linear: lin,
            fields: fs,
        })
    }
    fn p_enum(&mut self, o: &mut Vec<Tok>) -> Result<EnumM, RoundtripError> {
        self.exp_w("enum")?;
        let n = self.id()?;
        o.extend([kw("enum"), Tok::W(h(&n)), Tok::P(b'{')]);
        let mut vs = Vec::new();
        self.braces(|p| {
            if !vs.is_empty() {
                o.push(Tok::P(b','));
            }
            let vn = p.id()?;
            o.push(Tok::W(h(&vn)));
            let mut ptys = Vec::new();
            if p.eat_p(b'(') {
                let mut pt = Vec::new();
                while !matches!(p.peek(), Some(RTok::P(b')')) | None) {
                    if !ptys.is_empty() {
                        pt.push(Tok::P(b','));
                    }
                    let t = p.p_type()?;
                    emit_ctype(&t, &mut pt);
                    ptys.push(t);
                    if !p.eat_p(b',') {
                        break;
                    }
                }
                p.exp_p(b')')?;
                if !pt.is_empty() {
                    o.push(Tok::P(b'('));
                    o.extend(pt);
                    o.push(Tok::P(b')'));
                }
            }
            vs.push((vn, ptys));
            let _ = p.eat_p(b',');
            Ok(())
        })?;
        o.push(Tok::P(b'}'));
        Ok(EnumM {
            name: n,
            variants: vs,
        })
    }
    fn p_def(&mut self, o: &mut Vec<Tok>) -> Result<DefM, RoundtripError> {
        self.exp_w("def")?;
        let n = self.id()?;
        o.extend([kw("def"), Tok::W(h(&n)), Tok::P(b'(')]);
        self.exp_p(b'(')?;
        let ps = self.p_plist(o)?;
        self.exp_p(b')')?;
        self.exp_op(1)?;
        o.extend([Tok::P(b')'), Tok::Op(1)]);
        let ret = self.p_type()?;
        emit_ctype(&ret, o);
        self.exp_p(b'=')?;
        o.push(Tok::P(b'='));
        let body = self.p_expr()?;
        emit_cexpr(&body, o);
        Ok(DefM {
            name: n,
            params: ps,
            ret,
            body,
        })
    }
    fn p_ind(&mut self, o: &mut Vec<Tok>) -> Result<IndM, RoundtripError> {
        self.exp_w("inductive")?;
        let n = self.id()?;
        o.extend([kw("inductive"), Tok::W(h(&n)), Tok::P(b'(')]);
        self.exp_p(b'(')?;
        let ps = self.p_plist(o)?;
        self.exp_p(b')')?;
        o.extend([Tok::P(b')'), Tok::P(b'{')]);
        let mut rules = Vec::new();
        self.braces(|p| {
            if p.eat_w("label") {
                p.str_lit()?;
            } else {
                p.exp_w("case")?;
                let c = p.id()?;
                p.exp_p(b':')?;
                let e = p.p_expr()?;
                o.extend([kw("case"), Tok::W(h(&c)), Tok::P(b':')]);
                emit_cexpr(&e, o);
                rules.push((c, e));
            }
            Ok(())
        })?;
        o.push(Tok::P(b'}'));
        Ok(IndM {
            name: n,
            params: ps,
            rules,
        })
    }
    fn p_assume(&mut self, o: &mut Vec<Tok>) -> Result<CExpr<String>, RoundtripError> {
        self.exp_w("assume")?;
        if matches!(self.peek(), Some(RTok::S(_))) {
            self.str_lit()?;
            self.exp_p(b':')?;
        }
        let e = self.p_expr()?;
        o.push(kw("assume"));
        emit_cexpr(&e, o);
        Ok(e)
    }
    fn p_eff(&mut self, o: &mut Vec<Tok>) -> Result<EffM, RoundtripError> {
        self.exp_w("effect")?;
        let n = self.id()?;
        o.extend([kw("effect"), Tok::W(h(&n)), Tok::P(b'(')]);
        self.exp_p(b'(')?;
        let ps = self.p_plist(o)?;
        self.exp_p(b')')?;
        o.push(Tok::P(b')'));
        Ok(EffM {
            name: n,
            params: ps,
        })
    }
    fn p_ext(&mut self, o: &mut Vec<Tok>) -> Result<ExtM, RoundtripError> {
        self.exp_w("extern")?;
        self.exp_w("port")?;
        let n = self.id()?;
        let (mut ef, mut ev, mut as_, mut effs, mut evs, mut ass) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        self.braces(|p| {
            if p.eat_w("label") {
                p.str_lit()?;
            } else if p.is_w("effect") {
                effs.push(p.p_eff(&mut ef)?);
            } else if p.eat_w("event") {
                let en = p.id()?;
                ev.extend([kw("event"), Tok::W(h(&en)), Tok::P(b'(')]);
                p.exp_p(b'(')?;
                p.p_plist(&mut ev)?;
                p.exp_p(b')')?;
                ev.push(Tok::P(b')'));
                evs.push(en);
            } else if p.is_w("assume") {
                ass.push(p.p_assume(&mut as_)?);
            } else {
                return p.err("extern port");
            }
            Ok(())
        })?;
        o.extend([kw("extern"), kw("port"), Tok::W(h(&n)), Tok::P(b'{')]);
        o.extend(ef);
        o.extend(ev);
        o.extend(as_);
        o.push(Tok::P(b'}'));
        Ok(ExtM {
            name: n,
            effects: effs,
            events: evs,
            assumes: ass,
        })
    }
    fn p_state(&mut self, o: &mut Vec<Tok>) -> Result<(StateM, bool), RoundtripError> {
        self.exp_w("state")?;
        let dur = if self.eat_w("durable") {
            true
        } else {
            self.exp_w("ephemeral")?;
            false
        };
        let n = self.id()?;
        self.exp_p(b':')?;
        let ty = self.p_type()?;
        o.extend([
            kw("state"),
            kw(if dur { "durable" } else { "ephemeral" }),
            Tok::W(h(&n)),
            Tok::P(b':'),
        ]);
        emit_ctype(&ty, o);
        let (mut v2, mut init) = (ty.is_v2(), None);
        if self.eat_p(b'=') {
            let e = self.p_expr()?;
            o.push(Tok::P(b'='));
            emit_cexpr(&e, o);
            let ao = ty.arr_dims().is_some()
                && matches!(&e, CExpr::Arr(es) if es.iter().all(is_v2_expr));
            if !is_v2_expr(&e) && !ao {
                v2 = false;
            }
            init = Some(e);
        }
        Ok((
            StateM {
                name: n,
                durable: dur,
                ty,
                init,
            },
            v2,
        ))
    }
    fn p_hbody(&mut self, o: &mut Vec<Tok>) -> Result<HyperM, RoundtripError> {
        if self.eat_w("forall") {
            let r1 = self.id()?;
            self.exp_p(b',')?;
            let r2 = self.id()?;
            self.exp_p(b':')?;
            let e = self.p_expr()?;
            o.extend([
                kw("forall"),
                Tok::W(h(&r1)),
                Tok::P(b','),
                Tok::W(h(&r2)),
                Tok::P(b':'),
            ]);
            emit_cexpr(&e, o);
            Ok(HyperM::Forall(r1, r2, e))
        } else if self.eat_w("constant_time") {
            o.push(kw("constant_time"));
            Ok(HyperM::ConstTime)
        } else if self.eat_w("diff_private") {
            self.exp_p(b'(')?;
            let (rn, rd) = self.rat()?;
            self.exp_p(b')')?;
            o.extend([
                kw("diff_private"),
                Tok::P(b'('),
                Tok::N(rn),
                Tok::Op(18),
                Tok::N(rd),
                Tok::P(b')'),
            ]);
            Ok(HyperM::DiffPriv(rn, rd))
        } else {
            self.err("hyper")
        }
    }
    fn p_bdim(&mut self) -> Result<(bool, Digest), RoundtripError> {
        if self.eat_w("len") {
            self.exp_p(b'(')?;
            let a = self.hid()?;
            self.exp_p(b')')?;
            Ok((true, a))
        } else {
            Ok((false, self.hid()?))
        }
    }
    fn p_bexpr(&mut self) -> Result<Vec<BTerm>, RoundtripError> {
        let mut ts = Vec::new();
        loop {
            let n = self.int()?;
            let t = if self.eat_op(18) || self.eat_op(17) {
                let div = matches!(self.t[self.i - 1], RTok::Op(18));
                let d = if div {
                    let d = self.int()?;
                    if d == 0 {
                        return self.err("0den");
                    }
                    self.exp_op(17)?;
                    d
                } else {
                    1
                };
                if !div && self.eat_w("log2") {
                    self.exp_p(b'(')?;
                    let (il, dm) = self.p_bdim()?;
                    self.exp_p(b')')?;
                    BTerm::Log2(n, il, dm)
                } else {
                    let (i1, d1) = self.p_bdim()?;
                    if self.eat_op(17) {
                        if self.eat_w("log2") {
                            self.exp_p(b'(')?;
                            let (i2, d2) = self.p_bdim()?;
                            self.exp_p(b')')?;
                            BTerm::NLogN(n, d, i1, d1, i2, d2)
                        } else {
                            if div {
                                return self.err("quad div");
                            }
                            let (i2, d2) = self.p_bdim()?;
                            BTerm::Quad(n, i1, d1, i2, d2)
                        }
                    } else {
                        BTerm::Lin(n, d, i1, d1)
                    }
                }
            } else {
                BTerm::Const(n)
            };
            ts.push(t);
            if !self.eat_op(15) {
                break;
            }
        }
        Ok(ts)
    }
    fn p_budget(&mut self) -> Result<BClause, RoundtripError> {
        self.exp_w("budget")?;
        if self.eat_w("steps") {
            self.exp_op(7)?;
            Ok(BClause::Steps(self.p_bexpr()?))
        } else if self.eat_w("effects") {
            self.exp_op(7)?;
            Ok(BClause::Effects(self.int()?))
        } else if self.eat_w("expected_steps") {
            self.exp_op(7)?;
            Ok(BClause::ExpSteps(self.p_bexpr()?))
        } else if self.eat_w("queries") {
            self.exp_op(7)?;
            Ok(BClause::Queries(self.int()?))
        } else if self.eat_w("erased_bits") {
            self.exp_op(7)?;
            Ok(BClause::ErasedBits(self.int()?))
        } else if self.eat_w("len") {
            self.exp_p(b'(')?;
            let a = self.hid()?;
            self.exp_p(b')')?;
            self.exp_op(7)?;
            Ok(BClause::DeltaLen(a, self.int()?))
        } else {
            let d = self.id()?;
            self.exp_p(b'.')?;
            self.exp_w("steps")?;
            self.exp_op(7)?;
            Ok(BClause::DirSteps(d, self.p_bexpr()?))
        }
    }
    fn p_topts(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        let mut f = true;
        while !matches!(self.peek(), Some(RTok::P(b')')) | None) {
            if !f {
                o.push(Tok::P(b','));
            }
            f = false;
            let k = self.hid()?;
            self.exp_p(b'=')?;
            o.extend([Tok::W(k), Tok::P(b'=')]);
            match self.peek() {
                Some(RTok::S(_)) => o.push(Tok::S(h(&self.str_lit()?))),
                Some(RTok::W(w)) if w == "true" || w == "false" => o.push(kw(&self.id()?)),
                Some(RTok::Op(16)) => o.extend([kw("i64"), Tok::N(self.i64_lit()? as u64)]),
                Some(&RTok::N(v)) => {
                    self.i += 1;
                    if let Some(ns) = self.umul(v, true) {
                        o.extend([kw("ns"), Tok::N(ns)]);
                    } else if let Some(bs) = self.umul(v, false) {
                        o.extend([kw("B"), Tok::N(bs)]);
                    } else {
                        o.extend([kw("i64"), Tok::N(v)]);
                    }
                }
                Some(RTok::W(_)) => o.extend([kw("id"), Tok::W(self.hid()?)]),
                _ => return self.err("topt"),
            }
            if !self.eat_p(b',') {
                break;
            }
        }
        Ok(())
    }
    fn p_target(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        self.exp_w("target")?;
        self.exp_p(b'(')?;
        o.extend([kw("target"), Tok::P(b'('), Tok::W(self.hid()?)]);
        if self.eat_p(b',') {
            let mut ot = Vec::new();
            self.p_topts(&mut ot)?;
            if !ot.is_empty() {
                o.push(Tok::P(b','));
                o.extend(ot);
            }
        }
        self.exp_p(b')')?;
        o.push(Tok::P(b')'));
        Ok(())
    }
    fn p_vocab(&mut self) -> Result<VocabM, RoundtripError> {
        self.exp_w("vocab")?;
        let name = self.id()?;
        let (mut toks, mut items, mut pm) = (
            vec![kw("vocab"), Tok::W(h(&name)), Tok::P(b'{')],
            Vec::new(),
            HashMap::new(),
        );
        self.braces(|p| {
            if p.eat_w("label") {
                p.str_lit()?;
            } else if p.is_w("use") {
                let mut r = Vec::new();
                let (n, al) = p.p_uv(&mut toks, &mut r)?;
                items.push(VItem::Use(n, al));
            } else if p.is_w("param") {
                items.push(VItem::Param(p.p_param(&mut toks, &mut pm)?.0));
            } else if p.is_w("linear") || p.is_w("struct") {
                items.push(VItem::Struct(p.p_struct(&mut toks)?));
            } else if p.is_w("enum") {
                items.push(VItem::Enum(p.p_enum(&mut toks)?));
            } else if p.is_w("def") {
                items.push(VItem::Def(p.p_def(&mut toks)?));
            } else if p.is_w("inductive") {
                items.push(VItem::Ind(p.p_ind(&mut toks)?));
            } else if p.is_w("extern") {
                items.push(VItem::Ext(p.p_ext(&mut toks)?));
            } else if p.is_w("assume") {
                items.push(VItem::Assume(p.p_assume(&mut toks)?));
            } else if p.eat_w("invariant") {
                let e = p.p_expr()?;
                toks.push(kw("invariant"));
                emit_cexpr(&e, &mut toks);
                items.push(VItem::Inv(e));
            } else {
                return p.err("vocab item");
            }
            Ok(())
        })?;
        toks.push(Tok::P(b'}'));
        Ok(VocabM { name, toks, items })
    }
    fn p_handler(
        &mut self,
        o: &mut Vec<Tok>,
        hp: &mut bool,
        me: &mut u64,
        v3: &mut bool,
    ) -> Result<HandM, RoundtripError> {
        self.exp_w("on")?;
        let name = self.id()?;
        o.extend([kw("on"), Tok::W(h(&name)), Tok::P(b'(')]);
        self.exp_p(b'(')?;
        let params = self.p_plist(o)?;
        self.exp_p(b')')?;
        self.exp_op(1)?;
        self.exp_w("Result")?;
        self.exp_op(6)?;
        let ok_ty = self.p_type()?;
        o.extend([Tok::P(b')'), Tok::Op(1), kw("Result"), Tok::Op(6)]);
        emit_ctype(&ok_ty, o);
        self.exp_p(b',')?;
        self.exp_w("Reject")?;
        self.exp_gt()?;
        o.extend([Tok::P(b','), kw("Reject"), Tok::Op(8)]);
        let mut em = 0;
        let stmts = self.p_hstmts(hp, &mut em, v3, false)?;
        emit_cstmts(&stmts, o, true);
        *me = (*me).max(em);
        *v3 |= params.iter().any(|(_, t)| !t.is_v2()) || !ok_ty.is_v2();
        Ok(HandM {
            name,
            params,
            ok_ty,
            whens: Vec::new(),
            stmts,
        })
    }
    fn p_block(
        &mut self,
        tag: u64,
        is_async: bool,
        base_p: &HashMap<Digest, u64>,
        reqs: &mut Vec<String>,
    ) -> Result<BlockM, RoundtripError> {
        let name = self.id()?;
        let mut head = Vec::new();
        if is_async {
            head.push(kw("async"));
        }
        head.extend([
            kw(match tag {
                3 => "spec",
                4 => "machine",
                5 => "stream",
                6 => "relate",
                7 => "compose",
                8 => "crn",
                _ => "protocol",
            }),
            Tok::W(h(&name)),
        ]);
        let mut inputs = Vec::new();
        if tag == 6 {
            self.exp_p(b'(')?;
            head.push(Tok::P(b'('));
            inputs.push(self.p_vdecl(&mut head)?);
            self.exp_p(b',')?;
            head.push(Tok::P(b','));
            inputs.push(self.p_vdecl(&mut head)?);
            self.exp_p(b')')?;
            head.push(Tok::P(b')'));
        }
        head.push(Tok::P(b'{'));
        let mut s: [Vec<Tok>; 20] = std::array::from_fn(|_| Vec::new());
        let mut bm = BlockM {
            tag,
            is_async,
            name,
            toks: Vec::new(),
            vocabs: Vec::new(),
            params: Vec::new(),
            enums: Vec::new(),
            roles: Vec::new(),
            principals: Vec::new(),
            pops: Vec::new(),
            channels: Vec::new(),
            new_chans: Vec::new(),
            states: Vec::new(),
            inputs,
            spawns: Vec::new(),
            entropies: Vec::new(),
            fault_model: None,
            net_model: None,
            at_most: Vec::new(),
            outputs: Vec::new(),
            effects: Vec::new(),
            externs: Vec::new(),
            routes: Vec::new(),
            assumes: Vec::new(),
            exp_hands: Vec::new(),
            exp_effs: Vec::new(),
            odes: Vec::new(),
            recovers: Vec::new(),
            utilities: Vec::new(),
            rules: Vec::new(),
            refines: Vec::new(),
            invariants: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            comp_ensures: Vec::new(),
            roundtrips: Vec::new(),
            within: None,
            hypers: Vec::new(),
            tie: "any".into(),
            max_hops: None,
            budgets: Vec::new(),
            chunk_stmts: Vec::new(),
            handlers: Vec::new(),
            uses: Vec::new(),
            max_emits: 0,
            has_persist: false,
            is_v3: is_async || !matches!(tag, 3 | 4 | 7),
        };
        let (mut tie_set, mut has_within, mut pm) = (false, false, base_p.clone());
        self.braces(|p| { if p.eat_w("label") { p.str_lit()?; }
            else if p.is_w("use") && (tag != 7 || matches!(p.t.get(p.i + 1), Some(RTok::W(w)) if w == "vocab")) { bm.is_v3 = true; bm.vocabs.push(p.p_uv(&mut s[0], reqs)?); }
            else if tag == 7 && p.eat_w("use") { let al = p.id()?; p.exp_p(b':')?; let m = p.id()?; s[1].extend([kw("use"), Tok::W(h(&al))]); bm.uses.push((al, m)); }
            else if p.is_w("param") { let (pm_i, v2) = p.p_param(&mut s[1], &mut pm)?; bm.is_v3 |= !v2 || tag == 3; bm.params.push(pm_i); }
            else if p.is_w("enum") { bm.enums.push(p.p_enum(&mut s[2])?); } else if p.eat_w("role") { let r = p.id()?; s[2].extend([kw("role"), Tok::W(h(&r))]); bm.roles.push(r); }
            else if p.eat_w("principal") { bm.is_v3 = true; let pn = p.id()?; let c = p.obrk()?; s[2].extend([kw("principal"), Tok::W(h(&pn))]); emit_obrk(&c, &mut s[2]); bm.principals.push((pn, c)); }
            else if p.eat_w("population") { let n = p.id()?; p.exp_p(b':')?; p.exp_w("Bag")?; p.exp_op(6)?; let sp = p.id()?; p.exp_gt()?; let c = p.obrk()?; s[3].extend([kw("population"), Tok::W(h(&n)), Tok::P(b':'), kw("Bag"), Tok::Op(6), Tok::W(h(&sp)), Tok::Op(8)]); emit_obrk(&c, &mut s[3]); bm.pops.push((n, sp, c)); }
            else if p.eat_w("channel") { bm.is_v3 = true; let cn = p.id()?; p.exp_p(b':')?; let ac = p.eat_w("async"); p.exp_w("Chan")?; p.exp_op(6)?; let ty = p.p_type()?; p.exp_gt()?; s[3].extend([kw("channel"), Tok::W(h(&cn)), Tok::P(b':')]); if ac { s[3].push(kw("async")); } s[3].extend([kw("Chan"), Tok::Op(6)]); emit_ctype(&ty, &mut s[3]); s[3].push(Tok::Op(8)); let mut ms = Vec::new(); while matches!(p.peek(), Some(RTok::W(w)) if matches!(w.as_str(), "lossy"|"duplicating"|"reordering"|"reliable")) { let m = p.id()?; s[3].push(kw(&m)); ms.push(m); } bm.channels.push((ac, cn, ty, ms)); }
            else if p.eat_w("new") { bm.is_v3 = true; let cn = p.id()?; p.exp_p(b':')?; p.exp_w("Chan")?; p.exp_op(6)?; let ty = p.p_type()?; p.exp_gt()?; s[4].extend([kw("new"), Tok::W(h(&cn)), Tok::P(b':'), kw("Chan"), Tok::Op(6)]); emit_ctype(&ty, &mut s[4]); s[4].push(Tok::Op(8)); bm.new_chans.push((cn, ty)); }
            else if p.is_w("state") { let (st, v2) = p.p_state(&mut s[4])?; bm.is_v3 |= !v2; bm.states.push(st); }
            else if p.eat_w("input") { s[5].push(kw("input")); let (n, tm) = p.p_vdecl(&mut s[5])?; bm.is_v3 |= !tm.is_v2(); bm.inputs.push((n, tm)); }
            else if p.eat_w("spawn") { bm.is_v3 = true; let al = p.id()?; p.exp_p(b':')?; let m = p.id()?; p.exp_p(b'(')?; let a = p.p_elist(b')')?; p.exp_p(b')')?; s[5].extend([kw("spawn"), Tok::W(h(&al)), Tok::P(b':'), Tok::W(h(&m)), Tok::P(b'(')]); emit_csv(&a, &mut s[5]); s[5].push(Tok::P(b')')); bm.spawns.push((al, m, a)); }
            else if p.eat_w("entropy") { bm.is_v3 = true; let n = p.id()?; p.exp_p(b':')?; p.exp_w("Entropy")?; let c = p.obrk()?; s[6].extend([kw("entropy"), Tok::W(h(&n)), Tok::P(b':'), kw("Entropy")]); emit_obrk(&c, &mut s[6]); bm.entropies.push((n, c)); }
            else if p.eat_w("fault_model") { bm.is_v3 = true; bm.fault_model = Some(p.id()?); } else if p.eat_w("network_model") { bm.is_v3 = true; bm.net_model = Some(p.id()?); }
            else if p.eat_w("output") { s[7].push(kw("output")); let (n, tm) = p.p_vdecl(&mut s[7])?; bm.is_v3 |= !tm.is_v2(); bm.outputs.push((n, tm)); }
            else if p.is_w("effect") { let ef = p.p_eff(&mut s[8])?; bm.is_v3 |= ef.params.iter().any(|(_, t)| !t.is_v2()); bm.effects.push(ef); }
            else if p.eat_w("at_most") { bm.is_v3 = true; let f = p.int()?; p.exp_w("of")?; let t = p.int()?; p.exp_w("faulty")?; s[8].extend([kw("at_most"), Tok::N(f), kw("of"), Tok::N(t)]); if p.eat_w("among") { s[8].extend([kw("among"), Tok::W(p.hid()?)]); } bm.at_most.push((f, t)); }
            else if p.is_w("extern") { bm.is_v3 = true; bm.externs.push(p.p_ext(&mut s[9])?); }
            else if p.eat_w("route") { let sa = p.id()?; p.exp_p(b'.')?; let se = p.id()?; p.exp_p(b'(')?; s[9].extend([kw("route"), Tok::W(h(&sa)), Tok::P(b'.'), Tok::W(h(&se)), Tok::P(b'(')]); let sp = p.p_ilist(&mut s[9])?; p.exp_p(b')')?; p.exp_op(1)?; let da = p.id()?; p.exp_p(b'.')?; let dh = p.id()?; p.exp_p(b'(')?; s[9].extend([Tok::P(b')'), Tok::Op(1), Tok::W(h(&da)), Tok::P(b'.'), Tok::W(h(&dh)), Tok::P(b'(')]); let dp = p.p_ilist(&mut s[9])?; p.exp_p(b')')?; s[9].push(Tok::P(b')')); bm.routes.push(RouteM { src_al: sa, src_eff: se, src_ps: sp, dst_al: da, dst_h: dh, dst_as: dp }); }
            else if p.is_w("assume") { bm.is_v3 = true; bm.assumes.push(p.p_assume(&mut s[10])?); }
            else if p.eat_w("expose") { if p.eat_w("on") { let hn = p.id()?; p.exp_p(b'(')?; s[10].extend([kw("expose"), kw("on"), Tok::W(h(&hn)), Tok::P(b'(')]); let ps = p.p_plist(&mut s[10])?; bm.is_v3 |= ps.iter().any(|(_, t)| !t.is_v2()); p.exp_p(b')')?; p.exp_op(1)?; let da = p.id()?; p.exp_p(b'.')?; let dh = p.id()?; p.exp_p(b'(')?; s[10].extend([Tok::P(b')'), Tok::Op(1), Tok::W(h(&da)), Tok::P(b'.'), Tok::W(h(&dh)), Tok::P(b'(')]); let das = p.p_ilist(&mut s[10])?; p.exp_p(b')')?; s[10].push(Tok::P(b')')); bm.exp_hands.push(ExpHandM { name: hn, params: ps, dst_al: da, dst_h: dh, dst_as: das }); } else { p.exp_w("effect")?; let sa = p.id()?; p.exp_p(b'.')?; let se = p.id()?; let ex = if p.eat_w("as") { p.id()? } else { se.clone() }; s[11].extend([kw("expose"), kw("effect"), Tok::W(h(&sa)), Tok::P(b'.'), Tok::W(h(&se)), kw("as"), Tok::W(h(&ex))]); bm.exp_effs.push(ExpEffM { src_al: sa, src_eff: se, ext_name: ex }); } }
            else if p.eat_w("ode") { bm.is_v3 = true; p.exp_w("d")?; p.exp_p(b'(')?; let v = p.id()?; p.exp_p(b')')?; p.exp_op(18)?; p.exp_w("dt")?; p.exp_op(4)?; let r = p.p_expr()?; s[11].extend([kw("ode"), Tok::W(h(&v)), Tok::Op(4)]); emit_cexpr(&r, &mut s[11]); bm.odes.push((v, r)); }
            else if p.eat_w("recover") { bm.is_v3 = true; p.exp_w("within")?; let st = p.int()?; p.exp_w("steps")?; let via = if p.eat_w("via") { let vn = p.id()?; p.exp_p(b'(')?; p.exp_p(b')')?; Some(vn) } else { None }; s[12].extend([kw("recover"), Tok::N(st)]); opt_w(&mut s[12], "via", via.as_deref().map(h)); bm.recovers.push((st, via)); }
            else if p.eat_w("utility") { bm.is_v3 = true; let pn = p.id()?; s[12].extend([kw("utility"), Tok::W(h(&pn)), Tok::P(b'(')]); let ps = if p.eat_p(b'(') { let ps = p.p_plist(&mut s[12])?; p.exp_p(b')')?; ps } else { Vec::new() }; p.exp_p(b'=')?; s[12].extend([Tok::P(b')'), Tok::P(b'=')]); let e = p.p_expr()?; emit_cexpr(&e, &mut s[12]); bm.utilities.push((pn, ps, e)); }
            else if p.eat_w("rule") { let rn = p.hid()?; p.exp_p(b':')?; let mut rcs = vec![p.id()?]; s[13].extend([kw("rule"), Tok::W(rn), Tok::P(b':'), Tok::W(h(&rcs[0]))]); while p.eat_op(15) { let x = p.id()?; s[13].extend([Tok::Op(15), Tok::W(h(&x))]); rcs.push(x); } p.exp_op(1)?; let mut prs = vec![p.id()?]; s[13].extend([Tok::Op(1), Tok::W(h(&prs[0]))]); while p.eat_op(15) { let x = p.id()?; s[13].extend([Tok::Op(15), Tok::W(h(&x))]); prs.push(x); } p.exp_w("rate")?; let (num, den) = p.rat()?; s[13].extend([kw("rate"), Tok::N(num), Tok::Op(18), Tok::N(den)]); bm.rules.push(RuleM { reactants: rcs, products: prs, rate: (num, den) }); }
            else if p.eat_w("refines") { bm.is_v3 = true; let rf = p.id()?; s[14].extend([kw("refines"), Tok::W(h(&rf))]); bm.refines.push(rf); }
            else if p.eat_w("invariant") { let e = p.p_expr()?; bm.is_v3 |= !is_v2_expr(&e); let sl = if tag == 7 { 15 } else { 14 }; s[sl].push(kw("invariant")); emit_cexpr(&e, &mut s[sl]); bm.invariants.push(e); }
            else if p.eat_w("require") { let e = p.p_expr()?; bm.is_v3 |= !is_v2_expr(&e); s[15].push(kw("require")); emit_cexpr(&e, &mut s[15]); bm.requires.push(e); }
            else if p.eat_w("ensure") { if tag == 7 { bm.is_v3 = true; s[13].push(kw("ensure")); if p.eat_w("incentive_compatible") { p.exp_p(b'(')?; let pr = p.id()?; p.exp_p(b')')?; s[13].extend([kw("incentive_compatible"), Tok::P(b'('), Tok::W(h(&pr)), Tok::P(b')')]); bm.comp_ensures.push(CompEnsM::IncComp(pr)); } else if p.eat_w("nash_equilibrium") { s[13].push(kw("nash_equilibrium")); bm.comp_ensures.push(CompEnsM::Nash); } else if p.eat_w("accountable") { p.exp_p(b'(')?; let pr = p.id()?; p.exp_p(b',')?; let e = p.p_expr()?; p.exp_p(b')')?; s[13].extend([kw("accountable"), Tok::P(b'('), Tok::W(h(&pr)), Tok::P(b',')]); emit_cexpr(&e, &mut s[13]); s[13].push(Tok::P(b')')); bm.comp_ensures.push(CompEnsM::Account(pr, e)); } else { let e = p.p_expr()?; emit_cexpr(&e, &mut s[13]); bm.comp_ensures.push(CompEnsM::Expr(e)); } } else { let e = p.p_expr()?; bm.is_v3 |= !is_v2_expr(&e); s[16].push(kw("ensure")); emit_cexpr(&e, &mut s[16]); bm.ensures.push(e); } }
            else if p.eat_w("roundtrip") { let rn = p.id()?; p.exp_p(b':')?; let e = p.p_expr()?; s[17].extend([kw("roundtrip"), Tok::W(h(&rn)), Tok::P(b':')]); emit_cexpr(&e, &mut s[17]); bm.roundtrips.push((rn, e)); }
            else if p.eat_w("within") { if tag != 5 || has_within { return p.err("within"); } has_within = true; if !p.eat_w("unbounded") { bm.within = Some(p.p_bexpr()?); } p.exp_w("steps")?; }
            else if p.eat_w("hyper") { bm.is_v3 = true; if matches!(p.peek(), Some(RTok::S(_))) { p.str_lit()?; } s[18].push(kw("hyper")); bm.hypers.push(p.p_hbody(&mut s[18])?); }
            else if p.eat_w("tie") { if tag != 3 || tie_set { return p.err("tie"); } let t = p.id()?; if !matches!(t.as_str(), "any"|"smallest_index"|"largest_index") { return p.err("tie"); } tie_set = true; bm.tie = t; }
            else if p.eat_w("max_hops") { if tag != 7 || bm.max_hops.is_some() { return p.err("max_hops"); } bm.max_hops = Some(p.int()?); }
            else if p.is_w("budget") { if !matches!(tag, 3|4|7) { return p.err("inline budget"); } bm.budgets.push(p.p_budget()?); }
            else if tag == 5 && p.eat_w("on") { p.exp_w("chunk")?; s[17].extend([kw("on"), kw("chunk")]); let (mut dm, mut v3) = (0, false); bm.chunk_stmts = p.p_hstmts(&mut bm.has_persist, &mut dm, &mut v3, true)?; emit_cstmts(&bm.chunk_stmts, &mut s[17], true); }
            else if p.is_w("on") { let hm = p.p_handler(&mut s[19], &mut bm.has_persist, &mut bm.max_emits, &mut bm.is_v3)?; bm.handlers.push(hm); } else if tag == 111 && p.eat_w("step") {
                let sn = p.id()?; p.exp_w("from")?; let fr = p.id()?; p.exp_w("to")?; s[19].extend([kw("step"), Tok::W(h(&sn)), kw("from"), Tok::W(h(&fr)), kw("to"), Tok::W(p.hid()?)]);
                while p.eat_p(b',') { s[19].extend([Tok::P(b','), Tok::W(p.hid()?)]); }
                p.exp_p(b'(')?; s[19].push(Tok::P(b'(')); let ps = p.p_plist(&mut s[19])?; p.exp_p(b')')?; p.exp_op(1)?; p.exp_w("Result")?; p.exp_op(6)?;
                let ok_ty = p.p_type()?; s[19].extend([Tok::P(b')'), Tok::Op(1), kw("Result"), Tok::Op(6)]); emit_ctype(&ok_ty, &mut s[19]); p.exp_p(b',')?; p.exp_w("Reject")?; p.exp_gt()?;
                let (mut wh_toks, mut whens, mut stmts, mut dm, mut v3) = (Vec::new(), Vec::new(), Vec::new(), 0, false);
                p.braces(|p| { if p.eat_w("when") { let e = p.p_expr()?; wh_toks.push(kw("when")); emit_cexpr(&e, &mut wh_toks); whens.push(e); Ok(()) } else { if let Some(st) = p.p_hstmt(&mut bm.has_persist, &mut dm, &mut v3, false)? { stmts.push(st); } Ok(()) } })?;
                s[19].extend([Tok::P(b','), kw("Reject"), Tok::Op(8), Tok::P(b'{')]); s[19].extend(wh_toks); emit_cstmts(&stmts, &mut s[19], false); s[19].push(Tok::P(b'}')); bm.handlers.push(HandM { name: sn, params: ps, ok_ty, whens, stmts });
            } else { return p.err("block item"); } Ok(())
        })?;
        bm.is_v3 |= tag == 3 && bm.outputs.len() > 1;
        opt_w(&mut s[6], "fault_model", bm.fault_model.as_deref().map(h));
        opt_w(&mut s[7], "network_model", bm.net_model.as_deref().map(h));
        for (i, v) in s.into_iter().enumerate() {
            if tag == 5 && i == 18 {
                head.extend([kw("productive"), Tok::N(u64::from(bm.within.is_some()))]);
            }
            head.extend(v);
        }
        opt_w(&mut head, "tie", (tag == 3).then(|| h(&bm.tie)));
        opt_n(
            &mut head,
            "max_hops",
            (tag == 7).then(|| bm.max_hops.unwrap_or(8)),
        );
        head.push(Tok::P(b'}'));
        bm.toks = head;
        Ok(bm)
    }
    fn p_deploy(&mut self) -> Result<DeployM, RoundtripError> {
        self.exp_w("deploy")?;
        let name = self.id()?;
        let (mut bs, mut tg, mut op, mut cr, mut rq, mut tl, mut dl, mut tp) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        self.braces(|p| {
            if p.eat_w("label") {
                p.str_lit()?;
            } else if p.is_w("budget") {
                bs.push(p.p_budget()?);
            } else if p.eat_w("within") {
                let v = p.int()?;
                dl.extend([
                    kw("within"),
                    Tok::N(
                        p.umul(v, true)
                            .ok_or_else(|| RoundtripError::Parse("dur".into()))?,
                    ),
                ]);
            } else if p.eat_w("jitter") {
                p.exp_op(7)?;
                let v = p.int()?;
                dl.extend([
                    kw("jitter"),
                    Tok::N(
                        p.umul(v, true)
                            .ok_or_else(|| RoundtripError::Parse("dur".into()))?,
                    ),
                ]);
            } else if p.is_w("target") {
                p.p_target(&mut tg)?;
            } else if p.eat_w("optimize") {
                op.push(kw("optimize"));
                if p.eat_w("pareto") {
                    p.exp_p(b'(')?;
                    op.extend([kw("pareto"), Tok::P(b'(')]);
                    let mut cnt = 0;
                    while !matches!(p.peek(), Some(RTok::P(b')')) | None) {
                        if cnt > 0 {
                            op.push(Tok::P(b','));
                        }
                        let d = p.id()?;
                        if d != "minimize" && d != "maximize" {
                            return p.err("opt dir");
                        }
                        op.extend([kw(&d), Tok::W(p.hid()?)]);
                        cnt += 1;
                        if !p.eat_p(b',') {
                            break;
                        }
                    }
                    if cnt == 0 {
                        return p.err("empty pareto");
                    }
                    p.exp_p(b')')?;
                    op.push(Tok::P(b')'));
                } else {
                    let d = p.id()?;
                    if d != "minimize" && d != "maximize" {
                        return p.err("opt dir");
                    }
                    op.extend([kw(&d), Tok::W(p.hid()?)]);
                }
            } else if p.eat_w("critic") {
                let cn = p.hid()?;
                let (mut ds, mut ms, mut cf, mut mt) = (None, None, None, Vec::new());
                p.braces(|p| {
                    if p.eat_w("label") {
                        p.str_lit()?;
                    } else if p.eat_w("dataset") {
                        p.exp_p(b'=')?;
                        ds = Some(h(&p.str_lit()?));
                    } else if p.eat_w("min_samples") {
                        p.exp_p(b'=')?;
                        ms = Some(p.int()?);
                    } else if p.eat_w("confidence") {
                        p.exp_op(9)?;
                        cf = Some(p.rat()?);
                    } else if p.eat_w("metric") {
                        let mn = p.hid()?;
                        p.exp_p(b'=')?;
                        let e = p.p_expr()?;
                        mt.extend([kw("metric"), Tok::W(mn), Tok::P(b'=')]);
                        emit_cexpr(&e, &mut mt);
                    } else {
                        return p.err("critic");
                    }
                    Ok(())
                })?;
                cr.extend([kw("critic"), Tok::W(cn), Tok::P(b'{')]);
                opt_s(&mut cr, "dataset", ds);
                opt_n(&mut cr, "min_samples", ms);
                opt_r(&mut cr, "confidence", cf);
                cr.extend(mt);
                cr.push(Tok::P(b'}'));
            } else if p.eat_w("require") {
                let m = p.hid()?;
                let Some(&RTok::Op(co @ 4..=9)) = p.peek() else {
                    return p.err("cmp");
                };
                p.i += 1;
                rq.extend([kw("require"), Tok::W(m), Tok::Op(co)]);
                if let Some(&RTok::N(v)) = p.peek() {
                    p.i += 1;
                    if let Some(ns) = p.umul(v, true) {
                        rq.extend([kw("ns"), Tok::N(ns)]);
                    } else if let Some(sz) = p.umul(v, false) {
                        rq.extend([kw("B"), Tok::N(sz)]);
                    } else {
                        let num =
                            i64::try_from(v).map_err(|_| RoundtripError::Parse("i64".into()))?;
                        let d = if p.eat_op(18) {
                            let d = p.int()?;
                            if d == 0 {
                                return p.err("0den");
                            }
                            d
                        } else {
                            1
                        };
                        let (rn, rd) = norm_rat(num, d);
                        rq.extend([kw("rat"), Tok::N(rn), Tok::Op(18), Tok::N(rd)]);
                    }
                } else {
                    let (rn, rd) = p.rat()?;
                    rq.extend([kw("rat"), Tok::N(rn), Tok::Op(18), Tok::N(rd)]);
                }
                let cf = if p.eat_w("with") {
                    p.exp_w("confidence")?;
                    p.exp_op(9)?;
                    Some(p.rat()?)
                } else {
                    None
                };
                opt_r(&mut rq, "confidence", cf);
                let un = if p.eat_w("under") {
                    Some(p.hid()?)
                } else {
                    None
                };
                opt_w(&mut rq, "under", un);
            } else if p.eat_w("telemetry") {
                if !tl.is_empty() {
                    return p.err("dup telemetry");
                }
                let (mut ret, mut msz, mut rep, mut snk, mut ep) = (None, None, None, None, None);
                p.braces(|p| {
                    if p.eat_w("retention") {
                        p.exp_p(b'=')?;
                        let v = p.int()?;
                        ret = Some(
                            p.umul(v, true)
                                .ok_or_else(|| RoundtripError::Parse("dur".into()))?,
                        );
                    } else if p.eat_w("max_size") {
                        p.exp_p(b'=')?;
                        let v = p.int()?;
                        msz = Some(
                            p.umul(v, false)
                                .ok_or_else(|| RoundtripError::Parse("size".into()))?,
                        );
                    } else if p.eat_w("replays") {
                        p.exp_p(b'=')?;
                        rep = Some(p.hid()?);
                    } else if p.eat_w("sink") {
                        p.exp_p(b'=')?;
                        snk = Some(p.hid()?);
                        if p.eat_p(b'(') {
                            ep = Some(h(&p.str_lit()?));
                            p.exp_p(b')')?;
                        }
                    } else {
                        return p.err("tel");
                    }
                    Ok(())
                })?;
                tl.extend([kw("telemetry"), Tok::P(b'{')]);
                opt_n(&mut tl, "retention", ret);
                opt_n(&mut tl, "max_size", msz);
                opt_w(&mut tl, "replays", rep);
                opt_w(&mut tl, "sink", snk);
                opt_s(&mut tl, "endpoint", ep);
                tl.push(Tok::P(b'}'));
            } else if p.eat_w("topology") {
                if !tp.is_empty() {
                    return p.err("dup topology");
                }
                let (mut nd, mut rp, mut fd, mut pl, mut tr, mut co, mut nb, mut mw) = (
                    None,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    None,
                    None,
                    None,
                );
                p.braces(|p| {
                    if p.eat_w("nodes") {
                        p.exp_p(b'=')?;
                        nd = Some(p.int()?);
                    } else if p.eat_w("replicas") {
                        p.exp_p(b'=')?;
                        p.braces(|p| {
                            let r = p.hid()?;
                            p.exp_p(b':')?;
                            rp.extend([Tok::W(r), Tok::P(b':'), Tok::N(p.int()?)]);
                            let _ = p.eat_p(b',');
                            Ok(())
                        })?;
                    } else if p.eat_w("failure_domains") {
                        p.exp_p(b'=')?;
                        fd.extend([kw("failure_domains"), Tok::W(p.hid()?)]);
                        if p.eat_p(b'(') {
                            let mut ot = Vec::new();
                            p.p_topts(&mut ot)?;
                            p.exp_p(b')')?;
                            if !ot.is_empty() {
                                fd.push(Tok::P(b'('));
                                fd.extend(ot);
                                fd.push(Tok::P(b')'));
                            }
                        }
                    } else if p.eat_w("placement") {
                        p.braces(|p| {
                            let r = p.hid()?;
                            p.exp_op(1)?;
                            pl.extend([Tok::W(r), Tok::Op(1)]);
                            p.p_target(&mut pl)
                        })?;
                    } else if p.eat_w("transport") {
                        p.braces(|p| {
                            let sc = p.hid()?;
                            p.exp_op(1)?;
                            let pr = p.hid()?;
                            tr.extend([Tok::W(sc), Tok::Op(1), Tok::W(pr)]);
                            if p.eat_p(b'(') {
                                let mut ot = Vec::new();
                                p.p_topts(&mut ot)?;
                                p.exp_p(b')')?;
                                if !ot.is_empty() {
                                    tr.push(Tok::P(b'('));
                                    tr.extend(ot);
                                    tr.push(Tok::P(b')'));
                                }
                            }
                            Ok(())
                        })?;
                    } else if p.eat_w("coord") {
                        p.exp_p(b'=')?;
                        p.exp_p(b'(')?;
                        let x = p.int()?;
                        p.exp_p(b',')?;
                        let y = p.int()?;
                        p.exp_p(b')')?;
                        co = Some((x, y));
                    } else if p.eat_w("neighborhood") {
                        p.exp_p(b'(')?;
                        nb = Some(p.int()?);
                        p.exp_p(b')')?;
                    } else if p.eat_w("max_wire_length") {
                        p.exp_p(b'=')?;
                        mw = Some(p.int()?);
                    } else {
                        return p.err("topo");
                    }
                    Ok(())
                })?;
                tp.extend([kw("topology"), Tok::P(b'{')]);
                opt_n(&mut tp, "nodes", nd);
                opt_blk(&mut tp, "replicas", rp);
                tp.extend(fd);
                opt_blk(&mut tp, "placement", pl);
                opt_blk(&mut tp, "transport", tr);
                if let Some((x, y)) = co {
                    tp.extend([kw("coord"), Tok::N(x), Tok::N(y)]);
                }
                opt_n(&mut tp, "neighborhood", nb);
                opt_n(&mut tp, "max_wire_length", mw);
                tp.push(Tok::P(b'}'));
            } else {
                return p.err("deploy item");
            }
            Ok(())
        })?;
        let is_v2_only = [
            tg.is_empty(),
            op.is_empty(),
            cr.is_empty(),
            rq.is_empty(),
            tl.is_empty(),
            dl.is_empty(),
            tp.is_empty(),
        ]
        .into_iter()
        .all(|x| x)
            && bs.iter().all(|b| !b.is_v3());
        let mut toks = vec![kw("deploy"), Tok::W(h(&name)), Tok::P(b'{')];
        for b in &bs {
            b.emit(&mut toks);
        }
        for v in [tg, op, cr, rq, tl, dl, tp] {
            toks.extend(v);
        }
        toks.push(Tok::P(b'}'));
        Ok(DeployM {
            name,
            toks,
            budgets: bs,
            is_v2_only,
        })
    }
    fn p_file(&mut self) -> Result<ParsedFile, RoundtripError> {
        let (mut pf, mut pm) = (
            ParsedFile {
                items: Vec::new(),
                blocks: Vec::new(),
                deploys: Vec::new(),
                strat: 0,
                inline_vocabs: BTreeMap::new(),
                req_vocabs: Vec::new(),
                has_top_hyper: false,
                has_v3_beh: false,
                has_vocab_or_def: false,
            },
            HashMap::new(),
        );
        self.semi();
        while self.peek().is_some() {
            let mut o = Vec::new();
            if self.eat_w("defaults") {
                pf.has_v3_beh = true;
                pf.has_vocab_or_def = true;
                o.extend([kw("defaults"), Tok::W(self.hid()?), Tok::P(b'{')]);
                self.braces(|p| {
                    let k = p.id()?;
                    let en = p.hid()?;
                    p.exp_p(b'=')?;
                    let v = p.id()?;
                    o.extend([kw(&k), Tok::W(en), Tok::P(b'='), kw(&v)]);
                    Ok(())
                })?;
                o.push(Tok::P(b'}'));
                pf.items.push(TopAst::Defaults(o));
            } else if self.eat_w("import") {
                pf.has_v3_beh = true;
                let n = self.id()?;
                pf.req_vocabs.push(n.clone());
                o.extend([kw("import"), Tok::W(h(&n))]);
                let al = if self.eat_w("as") {
                    let a = self.id()?;
                    o.extend([kw("as"), Tok::W(h(&a))]);
                    Some(a)
                } else {
                    None
                };
                pf.items.push(TopAst::Import(n, al, o));
            } else if self.is_w("use") {
                pf.has_v3_beh = true;
                let (n, al) = self.p_uv(&mut o, &mut pf.req_vocabs)?;
                pf.items.push(TopAst::UseVocab(n, al, o));
            } else if self.eat_w("stratified") {
                pf.has_v3_beh = true;
                self.exp_w("level")?;
                let l = self.int()?;
                pf.strat = l;
                pf.items.push(TopAst::Strat(
                    l,
                    vec![kw("stratified"), kw("level"), Tok::N(l)],
                ));
            } else if self.is_w("param") {
                pf.has_v3_beh = true;
                pf.items
                    .push(TopAst::Param(self.p_param(&mut o, &mut pm)?.0, o));
            } else if self.eat_w("principal") {
                pf.has_v3_beh = true;
                let pn = self.id()?;
                let c = self.obrk()?;
                o.extend([kw("principal"), Tok::W(h(&pn))]);
                emit_obrk(&c, &mut o);
                pf.items.push(TopAst::Principal(pn, c, o));
            } else if self.is_w("vocab") {
                pf.has_v3_beh = true;
                pf.has_vocab_or_def = true;
                let vm = self.p_vocab()?;
                pf.req_vocabs.extend(vm.uses().map(str::to_string));
                for (d, v) in vm.params() {
                    pm.insert(d, v);
                }
                pf.items
                    .push(TopAst::Vocab(vm.name.clone(), vm.toks.clone()));
                pf.inline_vocabs.insert(vm.name.clone(), vm);
            } else if self.is_w("extern") {
                pf.has_v3_beh = true;
                pf.items.push(TopAst::Ext(self.p_ext(&mut o)?, o));
            } else if self.is_w("linear") || self.is_w("struct") {
                pf.has_v3_beh = true;
                pf.items.push(TopAst::Struct(self.p_struct(&mut o)?, o));
            } else if self.is_w("enum") {
                pf.has_v3_beh = true;
                pf.items.push(TopAst::Enum(self.p_enum(&mut o)?, o));
            } else if self.is_w("def") {
                pf.has_v3_beh = true;
                pf.items.push(TopAst::Def(self.p_def(&mut o)?, o));
            } else if self.is_w("inductive") {
                pf.has_v3_beh = true;
                pf.items.push(TopAst::Ind(self.p_ind(&mut o)?, o));
            } else if self.eat_w("hyperproperty") {
                pf.has_v3_beh = true;
                pf.has_top_hyper = true;
                let n = self.hid()?;
                self.exp_w("on")?;
                let tgt = self.id()?;
                o.extend([
                    kw("hyperproperty"),
                    Tok::W(n),
                    kw("on"),
                    Tok::W(h(&tgt)),
                    Tok::P(b'{'),
                ]);
                let mut hb = None;
                self.braces(|p| {
                    while p.eat_w("label") {
                        p.str_lit()?;
                        p.semi();
                    }
                    if hb.is_some() {
                        return p.err("dup hyper");
                    }
                    hb = Some(p.p_hbody(&mut o)?);
                    Ok(())
                })?;
                o.push(Tok::P(b'}'));
                pf.items.push(TopAst::Hyper(
                    tgt,
                    hb.ok_or_else(|| RoundtripError::Parse("empty hyper".into()))?,
                    o,
                ));
            } else if self.is_w("deploy") {
                pf.deploys.push(self.p_deploy()?);
                pf.items.push(TopAst::Deploy);
            } else {
                let (tag, ac) = if self.eat_w("spec") {
                    (3, false)
                } else if self.eat_w("machine") {
                    (4, false)
                } else if self.eat_w("stream") {
                    (5, false)
                } else if self.eat_w("relate") {
                    (6, false)
                } else if self.eat_w("crn") {
                    (8, false)
                } else if self.eat_w("protocol") {
                    (111, false)
                } else if self.eat_w("async") {
                    self.exp_w("compose")?;
                    (7, true)
                } else if self.eat_w("compose") {
                    (7, false)
                } else {
                    return self.err("top item");
                };
                let bm = self.p_block(tag, ac, &pm, &mut pf.req_vocabs)?;
                pf.has_v3_beh |= bm.is_v3;
                let idx = pf.blocks.len();
                pf.blocks.push(bm);
                pf.items.push(TopAst::Block(idx));
            }
            self.semi();
        }
        if pf.items.is_empty() {
            return self.err("empty spec");
        }
        Ok(pf)
    }
}
// 4. Compact Strict Canonical / Injective TLV Readers & Unprinters
struct TlvR<'a> {
    w: &'a [u64],
    i: usize,
    d: usize,
}
impl<'a> TlvR<'a> {
    fn new(w: &'a [u64]) -> Self {
        Self { w, i: 0, d: 0 }
    }
    fn err<T>(&self, m: &str) -> Result<T, RoundtripError> {
        Err(RoundtripError::Tlv(format!("{m} (w{})", self.i)))
    }
    fn u64(&mut self) -> Result<u64, RoundtripError> {
        let v = *self
            .w
            .get(self.i)
            .ok_or_else(|| RoundtripError::Tlv("EOF".into()))?;
        self.i += 1;
        Ok(v)
    }
    fn cnt(&mut self) -> Result<usize, RoundtripError> {
        usize::try_from(self.u64()?).map_err(|_| RoundtripError::Tlv("cnt".into()))
    }
    fn bool(&mut self) -> Result<bool, RoundtripError> {
        match self.u64()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => self.err("bool"),
        }
    }
    fn dig(&mut self) -> Result<Digest, RoundtripError> {
        let mut b = [0u8; 32];
        for k in 0..4 {
            b[k * 8..(k + 1) * 8].copy_from_slice(&self.u64()?.to_le_bytes());
        }
        Ok(Digest::from_bytes(b))
    }
    fn odig(&mut self) -> Result<Option<Digest>, RoundtripError> {
        if self.bool()? {
            Ok(Some(self.dig()?))
        } else {
            Ok(None)
        }
    }
    fn rat_t(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        let (n, d) = (self.u64()?, self.u64()?);
        if !is_canon_rat(n as i64, d) {
            return self.err("rat");
        }
        o.extend([Tok::N(n), Tok::Op(18), Tok::N(d)]);
        Ok(())
    }
    fn opt_u(&mut self, k: &str, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        if self.bool()? {
            o.extend([kw(k), Tok::N(self.u64()?)]);
        }
        Ok(())
    }
    fn done(&self) -> Result<(), RoundtripError> {
        if self.i == self.w.len() {
            Ok(())
        } else {
            self.err("trailing")
        }
    }
    fn rep(
        &mut self,
        mut f: impl FnMut(&mut Self) -> Result<(), RoundtripError>,
    ) -> Result<(), RoundtripError> {
        for _ in 0..self.cnt()? {
            f(self)?;
        }
        Ok(())
    }
    fn sep(
        &mut self,
        o: &mut Vec<Tok>,
        sp: Tok,
        mut f: impl FnMut(&mut Self, &mut Vec<Tok>) -> Result<(), RoundtripError>,
    ) -> Result<(), RoundtripError> {
        for j in 0..self.cnt()? {
            if j > 0 {
                o.push(sp.clone());
            }
            f(self, o)?;
        }
        Ok(())
    }
    fn wlist(&mut self, o: &mut Vec<Tok>, sp: Tok) -> Result<(), RoundtripError> {
        self.sep(o, sp, |r, o| {
            o.push(Tok::W(r.dig()?));
            Ok(())
        })
    }
    fn dim(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        match self.u64()? {
            0 => o.push(Tok::N(self.u64()?)),
            1 => o.push(Tok::W(self.dig()?)),
            _ => return self.err("dim"),
        }
        Ok(())
    }
    fn obrk(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        if self.bool()? {
            o.push(Tok::P(b'['));
            self.dim(o)?;
            o.push(Tok::P(b']'));
        }
        Ok(())
    }
    fn ty(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        self.d += 1;
        if self.d > MAX_DEPTH {
            return self.err("depth");
        }
        let g = match self.u64()? {
            x if x & !5 == 0 => x,
            _ => return self.err("grade"),
        };
        if g & 4 != 0 {
            o.push(kw("linear"));
        }
        match self.u64()? {
            t @ (0..=5 | 8 | 20) => o.push(kw(match t {
                0 => "U64",
                1 => "Bool",
                2 => "Unit",
                3 => "U8",
                4 => "I64",
                5 => "Rat",
                8 => "Entropy",
                _ => "Cert",
            })),
            6 => {
                o.push(kw("Real"));
                if self.bool()? {
                    o.push(Tok::P(3));
                    self.rat_t(o)?;
                }
            }
            7 => o.extend([kw("Fixed"), Tok::Op(6), Tok::N(self.u64()?), Tok::Op(8)]),
            9 => {
                o.push(kw("Bytes"));
                let (a, mut lo) = (self.bool()?, Vec::new());
                if a {
                    self.dim(&mut lo)?;
                }
                let (b, mut hi) = (self.bool()?, Vec::new());
                if b {
                    self.dim(&mut hi)?;
                };
                if a && b {
                    o.push(Tok::P(b'['));
                    o.extend(lo);
                    o.push(Tok::P(1));
                    o.extend(hi);
                    o.push(Tok::P(b']'));
                } else if a != b {
                    return self.err("bytes");
                }
            }
            10 => {
                o.extend([kw("Array"), Tok::Op(6)]);
                self.ty(o)?;
                o.extend([Tok::Op(8), Tok::P(b'[')]);
                self.dim(o)?;
                o.push(Tok::P(1));
                self.dim(o)?;
                o.push(Tok::P(b']'));
            }
            11 => {
                o.extend([kw("Bitset"), Tok::Op(6)]);
                self.dim(o)?;
                o.push(Tok::Op(8));
            }
            12 => {
                o.extend([kw("Map"), Tok::Op(6)]);
                self.ty(o)?;
                o.push(Tok::P(b','));
                self.ty(o)?;
                o.push(Tok::Op(8));
                self.obrk(o)?;
            }
            t @ (13 | 14 | 16 | 18) => {
                o.extend([
                    kw(match t {
                        13 => "Set",
                        14 => "Option",
                        16 => "Dist",
                        _ => "Chan",
                    }),
                    Tok::Op(6),
                ]);
                self.ty(o)?;
                o.push(Tok::Op(8));
                if t == 13 {
                    self.obrk(o)?;
                }
            }
            15 => {
                o.extend([kw("Result"), Tok::Op(6)]);
                self.ty(o)?;
                o.push(Tok::P(b','));
                if self.bool()? {
                    self.ty(o)?;
                } else {
                    o.push(kw("Reject"));
                }
                o.push(Tok::Op(8));
            }
            17 => {
                o.extend([kw("Bag"), Tok::Op(6), Tok::W(self.dig()?), Tok::Op(8)]);
                self.obrk(o)?;
            }
            19 => {
                o.push(kw("Spec"));
                if self.bool()? {
                    o.extend([Tok::Op(6), Tok::N(self.u64()?), Tok::Op(8)]);
                }
            }
            21 => o.push(Tok::W(self.dig()?)),
            _ => return self.err("ty"),
        }
        if g & 1 != 0 {
            o.push(kw("secret"));
        }
        self.d -= 1;
        Ok(())
    }
    fn vdecl(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([Tok::W(self.dig()?), Tok::P(b':')]);
        self.ty(o)
    }
    fn vlist(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        self.sep(o, Tok::P(b','), Self::vdecl)
    }
    fn elist(&mut self) -> Result<Vec<CExpr<Digest>>, RoundtripError> {
        let mut a = Vec::new();
        self.rep(|r| {
            a.push(r.expr()?);
            Ok(())
        })?;
        Ok(a)
    }
    fn expr(&mut self) -> Result<CExpr<Digest>, RoundtripError> {
        self.d += 1;
        if self.d > MAX_DEPTH {
            return self.err("depth");
        }
        let (t, is_v) = (self.u64()?, |e: &CExpr<Digest>| matches!(e, CExpr::Var(_)));
        let is_fv = |e: &CExpr<Digest>| matches!(e, CExpr::Field(b, _) if is_v(b));
        let is_iv = |e: &CExpr<Digest>| matches!(e, CExpr::Index(b, _) if is_v(b) || is_fv(b));
        let c = match t {
            0 => CExpr::Int(self.u64()?),
            1 => CExpr::Bool(self.bool()?),
            2 => CExpr::Unit,
            3 => CExpr::Var(self.dig()?),
            4 => CExpr::Field(Box::new(CExpr::Var(self.dig()?)), self.dig()?),
            5 => CExpr::Index(Box::new(CExpr::Var(self.dig()?)), Box::new(self.expr()?)),
            6 => CExpr::Index(
                Box::new(CExpr::Field(Box::new(CExpr::Var(self.dig()?)), self.dig()?)),
                Box::new(self.expr()?),
            ),
            7 | 9 | 14 => CExpr::Call(
                h(match t {
                    7 => "len",
                    9 => "old",
                    _ => "sum",
                }),
                vec![CExpr::Var(self.dig()?)],
            ),
            8 => {
                let e = self.expr()?;
                if is_v(&e) {
                    return self.err("non-canon LenExpr");
                }
                CExpr::Call(h("len"), vec![e])
            }
            13 => {
                let e = self.expr()?;
                if is_v(&e) || is_fv(&e) || is_iv(&e) {
                    return self.err("non-canon OldExpr");
                }
                CExpr::Call(h("old"), vec![e])
            }
            16 => {
                let e = self.expr()?;
                if is_v(&e) || is_fv(&e) {
                    return self.err("non-canon SumExpr");
                }
                CExpr::Call(h("sum"), vec![e])
            }
            10 | 15 => CExpr::Call(
                h(if t == 10 { "old" } else { "sum" }),
                vec![CExpr::Field(Box::new(CExpr::Var(self.dig()?)), self.dig()?)],
            ),
            11 => CExpr::Call(
                h("old"),
                vec![CExpr::Index(
                    Box::new(CExpr::Var(self.dig()?)),
                    Box::new(self.expr()?),
                )],
            ),
            12 => CExpr::Call(
                h("old"),
                vec![CExpr::Index(
                    Box::new(CExpr::Field(Box::new(CExpr::Var(self.dig()?)), self.dig()?)),
                    Box::new(self.expr()?),
                )],
            ),
            17 | 25 => CExpr::Range(
                h(if t == 17 { "sum" } else { "count" }),
                self.dig()?,
                Box::new(self.expr()?),
                Box::new(self.expr()?),
                Box::new(self.expr()?),
            ),
            18..=24 | 42 | 43 | 46..=50 | 52..=54 | 56 => {
                let (nm, ar) = match t {
                    18 => ("bit", 2),
                    19 => ("set_bit", 2),
                    20 => ("clear_bit", 2),
                    21 => ("popcount", 1),
                    22 => ("min", 2),
                    23 => ("max", 2),
                    24 => ("log2", 1),
                    42 => ("prob", 1),
                    43 => ("expected", 1),
                    46 => ("happens_before", 2),
                    47 => ("always", 1),
                    48 => ("eventually", 1),
                    49 => ("until", 2),
                    50 => ("fair", 1),
                    52 => ("common_knowledge", 1),
                    53 => ("owns", 1),
                    54 => ("region", 2),
                    _ => ("disjoint", 2),
                };
                let mut a = Vec::with_capacity(ar);
                for _ in 0..ar {
                    a.push(self.expr()?);
                }
                CExpr::Call(h(nm), a)
            }
            26..=28 => CExpr::Un(
                match t {
                    26 => b'!',
                    27 => b'-',
                    _ => b'~',
                },
                Box::new(self.expr()?),
            ),
            29 => CExpr::Arr(self.elist()?),
            30 => {
                let nm = self.dig()?;
                let mut fs = Vec::new();
                self.rep(|r| {
                    fs.push((r.dig()?, r.expr()?));
                    Ok(())
                })?;
                CExpr::Struct(nm, fs)
            }
            31 => CExpr::EnumV(self.dig()?, self.dig()?, self.elist()?),
            32 => {
                let nm = self.dig()?;
                if BUILTIN_CALLS.iter().any(|b| h(b) == nm) {
                    return self.err("builtin as Call");
                }
                CExpr::Call(nm, self.elist()?)
            }
            33 => {
                let b = self.expr()?;
                if is_v(&b) {
                    return self.err("non-canon PostfixField");
                }
                CExpr::Field(Box::new(b), self.dig()?)
            }
            34 => {
                let b = self.expr()?;
                if is_v(&b) || is_fv(&b) {
                    return self.err("non-canon PostfixIndex");
                }
                CExpr::Index(Box::new(b), Box::new(self.expr()?))
            }
            35 => CExpr::Ite(
                Box::new(self.expr()?),
                Box::new(self.expr()?),
                Box::new(self.expr()?),
            ),
            36 => CExpr::Let(self.dig()?, Box::new(self.expr()?), Box::new(self.expr()?)),
            37 | 38 => CExpr::Quant(
                t == 37,
                self.dig()?,
                Box::new(self.expr()?),
                Box::new(self.expr()?),
                Box::new(self.expr()?),
            ),
            39 | 40 => {
                let mut bs = Vec::new();
                self.rep(|r| {
                    let v = r.dig()?;
                    let mut tt = Vec::new();
                    r.ty(&mut tt)?;
                    bs.push((v, tt, None));
                    Ok(())
                })?;
                CExpr::QTyped(t == 39, bs, Box::new(self.expr()?))
            }
            41 => {
                let mut tt = Vec::new();
                self.ty(&mut tt)?;
                CExpr::Chan(tt, None)
            }
            44 => CExpr::Dist(Box::new(self.expr()?), self.elist()?),
            45 => CExpr::Do(self.odig()?, self.dig()?, Box::new(self.expr()?)),
            51 => CExpr::Call(h("knows"), vec![CExpr::Var(self.dig()?), self.expr()?]),
            55 => CExpr::Emp,
            57 => {
                let op = self.u64()?;
                if op > 19 {
                    return self.err("op");
                }
                CExpr::Bin(op as u8, Box::new(self.expr()?), Box::new(self.expr()?))
            }
            _ => return self.err("expr"),
        };
        self.d -= 1;
        Ok(c)
    }
    fn ee(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        let e = self.expr()?;
        emit_cexpr(&e, o);
        Ok(())
    }
    fn kw_es(&mut self, k: &str, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        self.rep(|r| {
            o.push(kw(k));
            r.ee(o)
        })
    }
    fn lval(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        match self.u64()? {
            0 => o.push(Tok::W(self.dig()?)),
            1 => {
                o.extend([Tok::W(self.dig()?), Tok::P(b'[')]);
                self.ee(o)?;
                o.push(Tok::P(b']'));
            }
            2 => {
                o.push(Tok::W(self.dig()?));
                let n = self.cnt()?;
                if n == 0 {
                    return self.err("non-canon lv0");
                }
                for j in 0..n {
                    match self.u64()? {
                        0 => o.extend([Tok::P(b'.'), Tok::W(self.dig()?)]),
                        1 => {
                            if n == 1 && j == 0 {
                                return self.err("non-canon lv1");
                            }
                            o.push(Tok::P(b'['));
                            self.ee(o)?;
                            o.push(Tok::P(b']'));
                        }
                        _ => return self.err("lv"),
                    }
                }
            }
            _ => return self.err("lv"),
        }
        Ok(())
    }
    fn hstmts(&mut self, o: &mut Vec<Tok>, br: bool) -> Result<(), RoundtripError> {
        if br {
            o.push(Tok::P(b'{'));
        }
        self.rep(|r| match r.u64()? {
            0 => {
                o.push(kw("require"));
                r.ee(o)
            }
            1 => {
                o.push(kw("ensure"));
                r.ee(o)
            }
            2 => {
                o.extend([kw("let"), Tok::W(r.dig()?), Tok::P(b'=')]);
                r.ee(o)
            }
            3 => {
                o.extend([kw("pick"), Tok::W(r.dig()?), kw("in")]);
                r.ee(o)?;
                o.push(Tok::P(1));
                r.ee(o)?;
                o.push(kw("where"));
                r.ee(o)?;
                o.extend([
                    kw("tie"),
                    kw(match r.u64()? {
                        0 => "any",
                        1 => "smallest",
                        2 => "largest",
                        _ => return r.err("tie"),
                    }),
                ]);
                Ok(())
            }
            4 => {
                o.push(kw("declassify"));
                r.ee(o)?;
                opt_w(o, "to", r.odig()?);
                if r.bool()? {
                    o.push(kw("when"));
                    r.ee(o)?;
                }
                Ok(())
            }
            5 => {
                o.push(kw("persist_barrier"));
                Ok(())
            }
            6 => {
                o.push(kw("next"));
                r.lval(o)?;
                o.push(Tok::P(b'='));
                r.ee(o)
            }
            7 => {
                o.extend([kw("emit"), Tok::W(r.dig()?), Tok::P(b'(')]);
                r.sep(o, Tok::P(b','), Self::ee)?;
                o.push(Tok::P(b')'));
                Ok(())
            }
            8 => {
                o.push(kw("if"));
                r.ee(o)?;
                r.hstmts(o, true)?;
                if r.bool()? {
                    o.push(kw("else"));
                    r.hstmts(o, true)?;
                }
                Ok(())
            }
            9 => {
                o.extend([kw("reply"), kw("ok"), Tok::P(b'(')]);
                r.ee(o)?;
                o.push(Tok::P(b')'));
                Ok(())
            }
            10 => {
                o.extend([kw("reply"), kw("reject")]);
                Ok(())
            }
            _ => r.err("hstmt"),
        })?;
        if br {
            o.push(Tok::P(b'}'));
        }
        Ok(())
    }
    fn uv(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([kw("use"), kw("vocab"), Tok::W(self.dig()?)]);
        opt_w(o, "as", self.odig()?);
        Ok(())
    }
    fn param(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([kw("param"), Tok::W(self.dig()?), Tok::P(b':')]);
        self.ty(o)?;
        o.push(Tok::P(b'='));
        self.ee(o)
    }
    fn stct(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        if self.bool()? {
            o.push(kw("linear"));
        }
        o.extend([kw("struct"), Tok::W(self.dig()?), Tok::P(b'{')]);
        self.vlist(o)?;
        o.push(Tok::P(b'}'));
        Ok(())
    }
    fn enm(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([kw("enum"), Tok::W(self.dig()?), Tok::P(b'{')]);
        self.sep(o, Tok::P(b','), |r, o| {
            o.push(Tok::W(r.dig()?));
            let m = r.cnt()?;
            if m > 0 {
                o.push(Tok::P(b'('));
                for j in 0..m {
                    if j > 0 {
                        o.push(Tok::P(b','));
                    }
                    r.ty(o)?;
                }
                o.push(Tok::P(b')'));
            }
            Ok(())
        })?;
        o.push(Tok::P(b'}'));
        Ok(())
    }
    fn def(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([kw("def"), Tok::W(self.dig()?), Tok::P(b'(')]);
        self.vlist(o)?;
        o.extend([Tok::P(b')'), Tok::Op(1)]);
        self.ty(o)?;
        o.push(Tok::P(b'='));
        self.ee(o)
    }
    fn ind(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([kw("inductive"), Tok::W(self.dig()?), Tok::P(b'(')]);
        self.vlist(o)?;
        o.extend([Tok::P(b')'), Tok::P(b'{')]);
        self.rep(|r| {
            o.extend([kw("case"), Tok::W(r.dig()?), Tok::P(b':')]);
            r.ee(o)
        })?;
        o.push(Tok::P(b'}'));
        Ok(())
    }
    fn eff(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([kw("effect"), Tok::W(self.dig()?), Tok::P(b'(')]);
        self.vlist(o)?;
        o.push(Tok::P(b')'));
        Ok(())
    }
    fn ext(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([kw("extern"), kw("port"), Tok::W(self.dig()?), Tok::P(b'{')]);
        self.rep(|r| r.eff(o))?;
        self.rep(|r| {
            o.extend([kw("event"), Tok::W(r.dig()?), Tok::P(b'(')]);
            r.vlist(o)?;
            o.push(Tok::P(b')'));
            Ok(())
        })?;
        self.kw_es("assume", o)?;
        o.push(Tok::P(b'}'));
        Ok(())
    }
    fn ent(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([
            kw("entropy"),
            Tok::W(self.dig()?),
            Tok::P(b':'),
            kw("Entropy"),
        ]);
        self.obrk(o)
    }
    fn state(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        let d = match self.u64()? {
            0 => "durable",
            1 => "ephemeral",
            _ => return self.err("dur"),
        };
        o.extend([kw("state"), kw(d), Tok::W(self.dig()?), Tok::P(b':')]);
        self.ty(o)?;
        if self.bool()? {
            o.push(Tok::P(b'='));
            self.ee(o)?;
        }
        Ok(())
    }
    fn hbody(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        match self.u64()? {
            0 => {
                o.extend([
                    kw("forall"),
                    Tok::W(self.dig()?),
                    Tok::P(b','),
                    Tok::W(self.dig()?),
                    Tok::P(b':'),
                ]);
                self.ee(o)
            }
            1 => {
                o.push(kw("constant_time"));
                Ok(())
            }
            2 => {
                o.extend([kw("diff_private"), Tok::P(b'(')]);
                self.rat_t(o)?;
                o.push(Tok::P(b')'));
                Ok(())
            }
            _ => self.err("hyper"),
        }
    }
    fn hypers(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        self.rep(|r| {
            o.push(kw("hyper"));
            r.hbody(o)
        })
    }
    fn handler(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        o.extend([kw("on"), Tok::W(self.dig()?), Tok::P(b'(')]);
        self.vlist(o)?;
        o.extend([Tok::P(b')'), Tok::Op(1), kw("Result"), Tok::Op(6)]);
        self.ty(o)?;
        o.extend([Tok::P(b','), kw("Reject"), Tok::Op(8)]);
        self.hstmts(o, true)
    }
    fn item(
        &mut self,
        cb: &mut Vec<(Digest, BehaviorId)>,
    ) -> Result<(u64, Vec<Tok>), RoundtripError> {
        let (tag, mut o) = (self.u64()?, Vec::new());
        match tag {
            100 => {
                o.extend([kw("import"), Tok::W(self.dig()?)]);
                opt_w(&mut o, "as", self.odig()?);
            }
            101 => self.uv(&mut o)?,
            102 => o.extend([kw("stratified"), kw("level"), Tok::N(self.u64()?)]),
            103 => self.param(&mut o)?,
            104 => {
                o.extend([kw("principal"), Tok::W(self.dig()?)]);
                self.obrk(&mut o)?;
            }
            105 => {
                o.extend([kw("vocab"), Tok::W(self.dig()?), Tok::P(b'{')]);
                self.rep(|r| match r.u64()? {
                    0 => r.uv(&mut o),
                    1 => r.param(&mut o),
                    2 => r.stct(&mut o),
                    3 => r.enm(&mut o),
                    4 => r.def(&mut o),
                    5 => r.ind(&mut o),
                    6 => r.ext(&mut o),
                    7 => {
                        o.push(kw("assume"));
                        r.ee(&mut o)
                    }
                    8 => {
                        o.push(kw("invariant"));
                        r.ee(&mut o)
                    }
                    _ => r.err("vi"),
                })?;
                o.push(Tok::P(b'}'));
            }
            106 => self.ext(&mut o)?,
            107 => self.stct(&mut o)?,
            108 => self.enm(&mut o)?,
            109 => self.def(&mut o)?,
            110 => self.ind(&mut o)?,
            112 => {
                o.extend([
                    kw("hyperproperty"),
                    Tok::W(self.dig()?),
                    kw("on"),
                    Tok::W(self.dig()?),
                    Tok::P(b'{'),
                ]);
                self.hbody(&mut o)?;
                o.push(Tok::P(b'}'));
            }
            113 => {
                o.extend([kw("defaults"), Tok::W(self.dig()?), Tok::P(b'{')]);
                self.rep(|r| {
                    let k = match r.u64()? {
                        0 => "core",
                        1 => "default",
                        _ => return r.err("dk"),
                    };
                    o.extend([
                        kw(k),
                        Tok::W(r.dig()?),
                        Tok::P(b'='),
                        kw(if r.bool()? { "true" } else { "false" }),
                    ]);
                    Ok(())
                })?;
                o.push(Tok::P(b'}'));
            }
            3 => {
                o.extend([kw("spec"), Tok::W(self.dig()?), Tok::P(b'{')]);
                self.rep(|r| r.uv(&mut o))?;
                self.rep(|r| r.param(&mut o))?;
                self.rep(|r| {
                    o.push(kw("input"));
                    r.vdecl(&mut o)
                })?;
                self.rep(|r| r.ent(&mut o))?;
                self.rep(|r| {
                    o.push(kw("output"));
                    r.vdecl(&mut o)
                })?;
                self.kw_es("require", &mut o)?;
                self.kw_es("ensure", &mut o)?;
                self.hypers(&mut o)?;
                o.extend([
                    kw("tie"),
                    kw(match self.u64()? {
                        0 => "any",
                        1 => "smallest_index",
                        2 => "largest_index",
                        _ => return self.err("tie"),
                    }),
                    Tok::P(b'}'),
                ]);
            }
            4 => {
                o.extend([kw("machine"), Tok::W(self.dig()?), Tok::P(b'{')]);
                self.rep(|r| r.uv(&mut o))?;
                self.rep(|r| r.param(&mut o))?;
                self.rep(|r| r.state(&mut o))?;
                self.rep(|r| r.ent(&mut o))?;
                self.rep(|r| r.eff(&mut o))?;
                self.rep(|r| r.ext(&mut o))?;
                self.kw_es("assume", &mut o)?;
                self.rep(|r| {
                    o.extend([kw("ode"), Tok::W(r.dig()?), Tok::Op(4)]);
                    r.ee(&mut o)
                })?;
                self.rep(|r| {
                    o.extend([kw("recover"), Tok::N(r.u64()?)]);
                    opt_w(&mut o, "via", r.odig()?);
                    Ok(())
                })?;
                self.kw_es("invariant", &mut o)?;
                self.hypers(&mut o)?;
                self.rep(|r| r.handler(&mut o))?;
                o.push(Tok::P(b'}'));
            }
            5 => {
                o.extend([kw("stream"), Tok::W(self.dig()?), Tok::P(b'{')]);
                self.rep(|r| r.uv(&mut o))?;
                self.rep(|r| r.param(&mut o))?;
                self.rep(|r| r.state(&mut o))?;
                self.rep(|r| {
                    o.push(kw("input"));
                    r.vdecl(&mut o)
                })?;
                self.rep(|r| r.ent(&mut o))?;
                self.rep(|r| {
                    o.push(kw("output"));
                    r.vdecl(&mut o)
                })?;
                self.kw_es("invariant", &mut o)?;
                self.kw_es("require", &mut o)?;
                self.kw_es("ensure", &mut o)?;
                if self.bool()? {
                    o.extend([kw("on"), kw("chunk"), Tok::P(b'{')]);
                    self.rep(|r| match r.u64()? {
                        0 => {
                            o.push(kw("require"));
                            r.ee(&mut o)
                        }
                        1 => {
                            o.extend([kw("let"), Tok::W(r.dig()?), Tok::P(b'=')]);
                            r.ee(&mut o)
                        }
                        2 => {
                            o.push(kw("next"));
                            r.lval(&mut o)?;
                            o.push(Tok::P(b'='));
                            r.ee(&mut o)
                        }
                        3 => {
                            o.push(kw("ensure"));
                            r.ee(&mut o)
                        }
                        4 => {
                            o.extend([kw("emit"), Tok::W(r.dig()?), Tok::P(b'(')]);
                            r.sep(&mut o, Tok::P(b','), Self::ee)?;
                            o.push(Tok::P(b')'));
                            Ok(())
                        }
                        5 => {
                            o.push(kw("reply"));
                            r.ee(&mut o)
                        }
                        _ => r.err("cs"),
                    })?;
                    o.push(Tok::P(b'}'));
                }
                let p = self.bool()?;
                o.extend([kw("productive"), Tok::N(u64::from(p))]);
                self.hypers(&mut o)?;
                o.push(Tok::P(b'}'));
            }
            6 => {
                o.extend([kw("relate"), Tok::W(self.dig()?), Tok::P(b'(')]);
                self.vdecl(&mut o)?;
                o.push(Tok::P(b','));
                self.vdecl(&mut o)?;
                o.extend([Tok::P(b')'), Tok::P(b'{')]);
                self.rep(|r| r.uv(&mut o))?;
                self.rep(|r| r.param(&mut o))?;
                self.kw_es("require", &mut o)?;
                self.kw_es("ensure", &mut o)?;
                self.rep(|r| {
                    o.extend([kw("roundtrip"), Tok::W(r.dig()?), Tok::P(b':')]);
                    r.ee(&mut o)
                })?;
                self.hypers(&mut o)?;
                o.push(Tok::P(b'}'));
            }
            111 => {
                o.extend([kw("protocol"), Tok::W(self.dig()?), Tok::P(b'{')]);
                self.rep(|r| r.uv(&mut o))?;
                self.rep(|r| r.param(&mut o))?;
                self.rep(|r| {
                    o.extend([kw("role"), Tok::W(r.dig()?)]);
                    Ok(())
                })?;
                self.rep(|r| r.state(&mut o))?;
                self.rep(|r| r.eff(&mut o))?;
                self.kw_es("invariant", &mut o)?;
                self.hypers(&mut o)?;
                self.rep(|r| {
                    o.extend([
                        kw("step"),
                        Tok::W(r.dig()?),
                        kw("from"),
                        Tok::W(r.dig()?),
                        kw("to"),
                    ]);
                    r.wlist(&mut o, Tok::P(b','))?;
                    o.push(Tok::P(b'('));
                    r.vlist(&mut o)?;
                    o.extend([Tok::P(b')'), Tok::Op(1), kw("Result"), Tok::Op(6)]);
                    r.ty(&mut o)?;
                    o.extend([Tok::P(b','), kw("Reject"), Tok::Op(8), Tok::P(b'{')]);
                    r.kw_es("when", &mut o)?;
                    r.hstmts(&mut o, false)?;
                    o.push(Tok::P(b'}'));
                    Ok(())
                })?;
                o.push(Tok::P(b'}'));
            }
            8 => {
                o.extend([kw("crn"), Tok::W(self.dig()?), Tok::P(b'{')]);
                self.rep(|r| r.uv(&mut o))?;
                self.rep(|r| r.param(&mut o))?;
                self.rep(|r| r.enm(&mut o))?;
                self.rep(|r| {
                    o.extend([
                        kw("population"),
                        Tok::W(r.dig()?),
                        Tok::P(b':'),
                        kw("Bag"),
                        Tok::Op(6),
                        Tok::W(r.dig()?),
                        Tok::Op(8),
                    ]);
                    r.obrk(&mut o)
                })?;
                self.rep(|r| r.state(&mut o))?;
                self.rep(|r| {
                    o.extend([kw("rule"), Tok::W(r.dig()?), Tok::P(b':')]);
                    r.wlist(&mut o, Tok::Op(15))?;
                    o.push(Tok::Op(1));
                    r.wlist(&mut o, Tok::Op(15))?;
                    o.push(kw("rate"));
                    r.rat_t(&mut o)
                })?;
                self.kw_es("invariant", &mut o)?;
                self.kw_es("ensure", &mut o)?;
                self.rep(|r| r.handler(&mut o))?;
                o.push(Tok::P(b'}'));
            }
            7 => {
                if self.bool()? {
                    o.push(kw("async"));
                }
                o.extend([kw("compose"), Tok::W(self.dig()?), Tok::P(b'{')]);
                self.rep(|r| r.uv(&mut o))?;
                self.rep(|r| {
                    let al = r.dig()?;
                    cb.push((al, BehaviorId(r.dig()?)));
                    o.extend([kw("use"), Tok::W(al)]);
                    Ok(())
                })?;
                self.rep(|r| {
                    o.extend([kw("principal"), Tok::W(r.dig()?)]);
                    r.obrk(&mut o)
                })?;
                self.rep(|r| {
                    let ac = r.bool()?;
                    o.extend([kw("channel"), Tok::W(r.dig()?), Tok::P(b':')]);
                    if ac {
                        o.push(kw("async"));
                    }
                    o.extend([kw("Chan"), Tok::Op(6)]);
                    r.ty(&mut o)?;
                    o.push(Tok::Op(8));
                    r.rep(|r| {
                        o.push(kw(match r.u64()? {
                            0 => "lossy",
                            1 => "duplicating",
                            2 => "reordering",
                            3 => "reliable",
                            _ => return r.err("cm"),
                        }));
                        Ok(())
                    })
                })?;
                self.rep(|r| {
                    o.extend([
                        kw("new"),
                        Tok::W(r.dig()?),
                        Tok::P(b':'),
                        kw("Chan"),
                        Tok::Op(6),
                    ]);
                    r.ty(&mut o)?;
                    o.push(Tok::Op(8));
                    Ok(())
                })?;
                self.rep(|r| {
                    let (al, m) = (r.dig()?, r.dig()?);
                    if r.bool()? {
                        cb.push((al, BehaviorId(r.dig()?)));
                    }
                    o.extend([
                        kw("spawn"),
                        Tok::W(al),
                        Tok::P(b':'),
                        Tok::W(m),
                        Tok::P(b'('),
                    ]);
                    r.sep(&mut o, Tok::P(b','), Self::ee)?;
                    o.push(Tok::P(b')'));
                    Ok(())
                })?;
                if self.bool()? {
                    o.extend([
                        kw("fault_model"),
                        kw(match self.u64()? {
                            0 => "crash_stop",
                            1 => "crash_recovery",
                            2 => "byzantine",
                            _ => return self.err("fm"),
                        }),
                    ]);
                }
                if self.bool()? {
                    o.extend([
                        kw("network_model"),
                        kw(match self.u64()? {
                            0 => "synchronous",
                            1 => "partial_synchrony",
                            2 => "asynchronous",
                            _ => return self.err("nm"),
                        }),
                    ]);
                }
                self.rep(|r| {
                    o.extend([kw("at_most"), Tok::N(r.u64()?), kw("of"), Tok::N(r.u64()?)]);
                    opt_w(&mut o, "among", r.odig()?);
                    Ok(())
                })?;
                self.rep(|r| {
                    o.extend([
                        kw("route"),
                        Tok::W(r.dig()?),
                        Tok::P(b'.'),
                        Tok::W(r.dig()?),
                        Tok::P(b'('),
                    ]);
                    r.wlist(&mut o, Tok::P(b','))?;
                    o.extend([
                        Tok::P(b')'),
                        Tok::Op(1),
                        Tok::W(r.dig()?),
                        Tok::P(b'.'),
                        Tok::W(r.dig()?),
                        Tok::P(b'('),
                    ]);
                    r.wlist(&mut o, Tok::P(b','))?;
                    o.push(Tok::P(b')'));
                    Ok(())
                })?;
                self.rep(|r| {
                    o.extend([kw("expose"), kw("on"), Tok::W(r.dig()?), Tok::P(b'(')]);
                    r.vlist(&mut o)?;
                    o.extend([
                        Tok::P(b')'),
                        Tok::Op(1),
                        Tok::W(r.dig()?),
                        Tok::P(b'.'),
                        Tok::W(r.dig()?),
                        Tok::P(b'('),
                    ]);
                    r.wlist(&mut o, Tok::P(b','))?;
                    o.push(Tok::P(b')'));
                    Ok(())
                })?;
                self.rep(|r| {
                    o.extend([
                        kw("expose"),
                        kw("effect"),
                        Tok::W(r.dig()?),
                        Tok::P(b'.'),
                        Tok::W(r.dig()?),
                        kw("as"),
                        Tok::W(r.dig()?),
                    ]);
                    Ok(())
                })?;
                self.rep(|r| {
                    o.extend([kw("utility"), Tok::W(r.dig()?), Tok::P(b'(')]);
                    r.vlist(&mut o)?;
                    o.extend([Tok::P(b')'), Tok::P(b'=')]);
                    r.ee(&mut o)
                })?;
                self.rep(|r| {
                    o.push(kw("ensure"));
                    match r.u64()? {
                        0 => {
                            o.extend([
                                kw("incentive_compatible"),
                                Tok::P(b'('),
                                Tok::W(r.dig()?),
                                Tok::P(b')'),
                            ]);
                            Ok(())
                        }
                        1 => {
                            o.push(kw("nash_equilibrium"));
                            Ok(())
                        }
                        2 => {
                            o.extend([
                                kw("accountable"),
                                Tok::P(b'('),
                                Tok::W(r.dig()?),
                                Tok::P(b','),
                            ]);
                            r.ee(&mut o)?;
                            o.push(Tok::P(b')'));
                            Ok(())
                        }
                        3 => r.ee(&mut o),
                        _ => r.err("ce"),
                    }
                })?;
                self.rep(|r| {
                    o.extend([kw("refines"), Tok::W(r.dig()?)]);
                    Ok(())
                })?;
                self.kw_es("invariant", &mut o)?;
                self.hypers(&mut o)?;
                self.opt_u("max_hops", &mut o)?;
                o.push(Tok::P(b'}'));
            }
            _ => return self.err("item"),
        }
        Ok((tag, o))
    }
    fn budget5(&mut self) -> Result<Budget5, RoundtripError> {
        let b = Budget5 {
            ln: self.u64()?,
            ld: self.u64()?,
            lm: self.u64()?,
            qm: self.u64()?,
            cv: self.u64()?,
        };
        if !is_canon_urat(b.ln, b.ld) {
            return self.err("bud5");
        }
        Ok(b)
    }
    fn bdim(&mut self) -> Result<(bool, Digest), RoundtripError> {
        match self.u64()? {
            0 => Ok((true, self.dig()?)),
            1 => Ok((false, self.dig()?)),
            _ => self.err("bd"),
        }
    }
    fn bterms(&mut self) -> Result<Vec<BTerm>, RoundtripError> {
        let mut ts = Vec::new();
        self.rep(|r| {
            ts.push(match r.u64()? {
                0 => {
                    let (n, d, a) = (r.u64()?, r.u64()?, r.dig()?);
                    if !is_canon_urat(n, d) {
                        return r.err("brat");
                    }
                    BTerm::Lin(n, d, true, a)
                }
                1 => BTerm::Quad(r.u64()?, true, r.dig()?, true, r.dig()?),
                2 => BTerm::Log2(r.u64()?, true, r.dig()?),
                3 => BTerm::Const(r.u64()?),
                4 => {
                    let (n, d) = (r.u64()?, r.u64()?);
                    if !is_canon_urat(n, d) {
                        return r.err("brat");
                    }
                    let (il, dm) = r.bdim()?;
                    if il {
                        return r.err("non-canon DimLin");
                    }
                    BTerm::Lin(n, d, il, dm)
                }
                5 => {
                    let c = r.u64()?;
                    let (i1, d1) = r.bdim()?;
                    let (i2, d2) = r.bdim()?;
                    if i1 && i2 {
                        return r.err("non-canon DimQuad");
                    }
                    BTerm::Quad(c, i1, d1, i2, d2)
                }
                6 => {
                    let c = r.u64()?;
                    let (il, dm) = r.bdim()?;
                    if il {
                        return r.err("non-canon DimLog2");
                    }
                    BTerm::Log2(c, il, dm)
                }
                7 => {
                    let (n, d) = (r.u64()?, r.u64()?);
                    if !is_canon_urat(n, d) {
                        return r.err("brat");
                    }
                    let (i1, d1) = r.bdim()?;
                    let (i2, d2) = r.bdim()?;
                    BTerm::NLogN(n, d, i1, d1, i2, d2)
                }
                _ => return r.err("bt"),
            });
            Ok(())
        })?;
        Ok(ts)
    }
    fn tname(&mut self) -> Result<Digest, RoundtripError> {
        match self.u64()? {
            0 => CANON_TARGETS
                .get(self.u64()? as usize)
                .map(|s| h(s))
                .ok_or_else(|| RoundtripError::Tlv("tgt".into())),
            1 => {
                let d = self.dig()?;
                if CANON_TARGETS.iter().any(|s| h(s) == d) {
                    return self.err("non-canon tgt");
                }
                Ok(d)
            }
            _ => self.err("tgt"),
        }
    }
    fn topts(&mut self, o: &mut Vec<Tok>, lead: bool) -> Result<bool, RoundtripError> {
        let n = self.cnt()?;
        for j in 0..n {
            if j > 0 || lead {
                o.push(Tok::P(b','));
            }
            o.extend([Tok::W(self.dig()?), Tok::P(b'=')]);
            match self.u64()? {
                0 => o.push(Tok::S(self.dig()?)),
                1 => o.push(kw(if self.bool()? { "true" } else { "false" })),
                2 => o.extend([kw("id"), Tok::W(self.dig()?)]),
                3 => o.extend([kw("ns"), Tok::N(self.u64()?)]),
                4 => o.extend([kw("B"), Tok::N(self.u64()?)]),
                5 => o.extend([kw("i64"), Tok::N(self.u64()?)]),
                _ => return self.err("topt"),
            }
        }
        Ok(n > 0)
    }
    fn dclause(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        match self.u64()? {
            15 => BClause::Steps(self.bterms()?).emit(o),
            1 => BClause::Effects(self.u64()?).emit(o),
            2 => BClause::ExpSteps(self.bterms()?).emit(o),
            3 => BClause::Queries(self.u64()?).emit(o),
            4 => BClause::DeltaLen(self.dig()?, self.u64()?).emit(o),
            12 => BClause::ErasedBits(self.u64()?).emit(o),
            14 => {
                let d = match self.u64()? {
                    0 => h("forward"),
                    1 => h("inverse"),
                    2 => h("encode"),
                    3 => h("decode"),
                    4 => {
                        let x = self.dig()?;
                        if ["forward", "inverse", "encode", "decode"]
                            .iter()
                            .any(|k| h(k) == x)
                        {
                            return self.err("non-canon dir");
                        }
                        x
                    }
                    _ => return self.err("dir"),
                };
                o.extend([
                    kw("budget"),
                    Tok::W(d),
                    Tok::P(b'.'),
                    kw("steps"),
                    Tok::Op(7),
                ]);
                emit_bterms(&self.bterms()?, o);
            }
            5 => {
                o.extend([kw("target"), Tok::P(b'('), Tok::W(self.tname()?)]);
                self.topts(o, true)?;
                o.push(Tok::P(b')'));
            }
            6 => {
                let (k, n) = (self.u64()?, self.cnt()?);
                if k > 2 || (k != 2 && n != 1) || (k == 2 && n == 0) {
                    return self.err("opt");
                }
                o.push(kw("optimize"));
                if k == 2 {
                    o.extend([kw("pareto"), Tok::P(b'(')]);
                }
                for j in 0..n {
                    if k == 2 && j > 0 {
                        o.push(Tok::P(b','));
                    }
                    let mx = self.bool()?;
                    if k != 2 && mx != (k == 1) {
                        return self.err("opt dir");
                    }
                    o.extend([
                        kw(if mx { "maximize" } else { "minimize" }),
                        Tok::W(self.dig()?),
                    ]);
                }
                if k == 2 {
                    o.push(Tok::P(b')'));
                }
            }
            7 => {
                o.extend([kw("critic"), Tok::W(self.dig()?), Tok::P(b'{')]);
                opt_s(o, "dataset", self.odig()?);
                self.opt_u("min_samples", o)?;
                if self.bool()? {
                    o.push(kw("confidence"));
                    self.rat_t(o)?;
                }
                self.rep(|r| {
                    o.extend([kw("metric"), Tok::W(r.dig()?), Tok::P(b'=')]);
                    r.ee(o)
                })?;
                o.push(Tok::P(b'}'));
            }
            8 => {
                let m = self.dig()?;
                let op = match self.u64()? {
                    0 => 4,
                    1 => 5,
                    2 => 6,
                    3 => 7,
                    4 => 8,
                    5 => 9,
                    _ => return self.err("cmp"),
                };
                o.extend([kw("require"), Tok::W(m), Tok::Op(op)]);
                match self.u64()? {
                    0 => o.extend([kw("ns"), Tok::N(self.u64()?)]),
                    1 => o.extend([kw("B"), Tok::N(self.u64()?)]),
                    2 => {
                        o.push(kw("rat"));
                        self.rat_t(o)?;
                    }
                    _ => return self.err("mv"),
                }
                if self.bool()? {
                    o.push(kw("confidence"));
                    self.rat_t(o)?;
                }
                opt_w(o, "under", self.odig()?);
            }
            9 => {
                o.extend([kw("telemetry"), Tok::P(b'{')]);
                self.opt_u("retention", o)?;
                self.opt_u("max_size", o)?;
                if self.bool()? {
                    let r = match self.u64()? {
                        0 => h("none"),
                        1 => h("on_divergence_or_reject"),
                        2 => h("on_reject"),
                        3 => h("all"),
                        4 => {
                            let x = self.dig()?;
                            if ["none", "on_divergence_or_reject", "on_reject", "all"]
                                .iter()
                                .any(|k| h(k) == x)
                            {
                                return self.err("non-canon rep");
                            }
                            x
                        }
                        _ => return self.err("rep"),
                    };
                    o.extend([kw("replays"), Tok::W(r)]);
                }
                if self.bool()? {
                    let s = match self.u64()? {
                        0 => h("local_ring"),
                        1 => h("otlp"),
                        2 => h("wrela_collector"),
                        3 => {
                            let x = self.dig()?;
                            if ["local_ring", "otlp", "wrela_collector"]
                                .iter()
                                .any(|k| h(k) == x)
                            {
                                return self.err("non-canon snk");
                            }
                            x
                        }
                        _ => return self.err("snk"),
                    };
                    o.extend([kw("sink"), Tok::W(s)]);
                }
                opt_s(o, "endpoint", self.odig()?);
                o.push(Tok::P(b'}'));
            }
            10 => self.rep(|r| {
                o.extend([
                    kw(match r.u64()? {
                        0 => "within",
                        1 => "jitter",
                        _ => return r.err("dl"),
                    }),
                    Tok::N(r.u64()?),
                ]);
                Ok(())
            })?,
            11 => {
                o.extend([kw("topology"), Tok::P(b'{')]);
                self.opt_u("nodes", o)?;
                let rn = self.cnt()?;
                if rn > 0 {
                    o.extend([kw("replicas"), Tok::P(b'{')]);
                    for _ in 0..rn {
                        o.extend([Tok::W(self.dig()?), Tok::P(b':'), Tok::N(self.u64()?)]);
                    }
                    o.push(Tok::P(b'}'));
                }
                if self.bool()? {
                    o.extend([kw("failure_domains"), Tok::W(self.dig()?)]);
                    let mut ot = Vec::new();
                    if self.topts(&mut ot, false)? {
                        o.push(Tok::P(b'('));
                        o.extend(ot);
                        o.push(Tok::P(b')'));
                    }
                }
                let pn = self.cnt()?;
                if pn > 0 {
                    o.extend([kw("placement"), Tok::P(b'{')]);
                    for _ in 0..pn {
                        o.extend([
                            Tok::W(self.dig()?),
                            Tok::Op(1),
                            kw("target"),
                            Tok::P(b'('),
                            Tok::W(self.tname()?),
                        ]);
                        self.topts(o, true)?;
                        o.push(Tok::P(b')'));
                    }
                    o.push(Tok::P(b'}'));
                }
                let tn = self.cnt()?;
                if tn > 0 {
                    o.extend([kw("transport"), Tok::P(b'{')]);
                    for _ in 0..tn {
                        o.extend([Tok::W(self.dig()?), Tok::Op(1), Tok::W(self.dig()?)]);
                        let mut ot = Vec::new();
                        if self.topts(&mut ot, false)? {
                            o.push(Tok::P(b'('));
                            o.extend(ot);
                            o.push(Tok::P(b')'));
                        }
                    }
                    o.push(Tok::P(b'}'));
                }
                if self.bool()? {
                    o.extend([kw("coord"), Tok::N(self.u64()?), Tok::N(self.u64()?)]);
                }
                self.opt_u("neighborhood", o)?;
                self.opt_u("max_wire_length", o)?;
                o.push(Tok::P(b'}'));
            }
            _ => return self.err("dclause"),
        }
        Ok(())
    }
}
// 5. Vocab Resolution (Zero .cas/ Reads, Lazy Sibling Scan, Cycle & Unresolved Rejection) + Main Verifier
pub fn check_no_cas_path(p: &Path, cas: Option<&Path>) -> Result<(), RoundtripError> {
    if p.components()
        .any(|c| matches!(c, Component::Normal(s) if s == ".cas"))
    {
        return Err(RoundtripError::Vocab(format!(
            "forbidden .cas/ vocab path '{}'",
            p.display()
        )));
    }
    if let Some(cr) = cas {
        let (cp, cc) = (
            canonicalize_with_existing_ancestor(p).map_err(RoundtripError::Vocab)?,
            canonicalize_with_existing_ancestor(cr).map_err(RoundtripError::Vocab)?,
        );
        if cp == cc || cp.starts_with(&cc) {
            return Err(RoundtripError::Vocab(format!(
                "vocab path '{}' overlaps .cas/",
                p.display()
            )));
        }
    }
    Ok(())
}
fn parse_vocabs(b: &[u8]) -> Result<Vec<VocabM>, RoundtripError> {
    Ok(SrcP::new(&lex_source(b)?)
        .p_file()?
        .inline_vocabs
        .into_values()
        .collect())
}
fn resolve_vocabs(
    pf: &ParsedFile,
    sp: Option<&Path>,
    vs: &[(&Path, &[u8])],
    cas: Option<&Path>,
) -> Result<Vec<VocabM>, RoundtripError> {
    for (p, _) in vs {
        check_no_cas_path(p, cas)?;
    }
    if pf.req_vocabs.is_empty() {
        return Ok(Vec::new());
    }
    let mut disk: BTreeMap<String, VocabM> = BTreeMap::new();
    for (_, b) in vs {
        for vm in parse_vocabs(b)? {
            disk.insert(vm.name.clone(), vm);
        }
    }
    if let Some(dir) = sp.and_then(Path::parent)
        && check_no_cas_path(dir, cas).is_ok()
        && let Ok(rd) = fs::read_dir(dir)
    {
        let mut ps: Vec<PathBuf> = rd
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.is_file()
                    && p.extension().and_then(|s| s.to_str()) == Some("wrela")
                    && p.file_name()
                        .and_then(|s| s.to_str())
                        .is_some_and(|n| n.starts_with("vocab_"))
            })
            .collect();
        ps.sort();
        for p in ps {
            check_no_cas_path(&p, cas)?;
            if let Ok(b) = fs::read(&p) {
                for vm in parse_vocabs(&b)? {
                    disk.entry(vm.name.clone()).or_insert(vm);
                }
            }
        }
    }
    let mut bi: BTreeMap<String, VocabM> = BTreeMap::new();
    for s in BUILTIN_VOCAB_SRCS {
        for vm in parse_vocabs(s.as_bytes())? {
            bi.insert(vm.name.clone(), vm);
        }
    }
    let (mut order, mut ving, mut ved, mut seen) = (
        Vec::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
    );
    fn dfs(
        n: &str,
        inl: &BTreeMap<String, VocabM>,
        dsk: &BTreeMap<String, VocabM>,
        bi: &BTreeMap<String, VocabM>,
        ving: &mut BTreeSet<String>,
        ved: &mut BTreeSet<String>,
        ord: &mut Vec<String>,
    ) -> Result<(), RoundtripError> {
        if ved.contains(n) {
            return Ok(());
        } else if !ving.insert(n.to_string()) {
            return Err(RoundtripError::Vocab(format!(
                "cyclic 'use vocab' involving '{n}'"
            )));
        }
        let (vm, is_inl) = if let Some(v) = inl.get(n) {
            (v, true)
        } else if let Some(v) = dsk.get(n) {
            (v, false)
        } else if let Some(v) = bi.get(n) {
            (v, false)
        } else {
            return Err(RoundtripError::Vocab(format!("unresolved vocab '{n}'")));
        };
        for dep in vm.uses() {
            dfs(dep, inl, dsk, bi, ving, ved, ord)?;
        }
        ving.remove(n);
        ved.insert(n.to_string());
        if !is_inl {
            ord.push(n.to_string());
        }
        Ok(())
    }
    for n in &pf.req_vocabs {
        if seen.insert(n.clone()) {
            dfs(
                n,
                &pf.inline_vocabs,
                &disk,
                &bi,
                &mut ving,
                &mut ved,
                &mut order,
            )?;
        }
    }
    Ok(order
        .into_iter()
        .filter_map(|n| disk.remove(&n).or_else(|| bi.remove(&n)))
        .collect())
}
fn pu(v: &mut Vec<Digest>, d: Digest) {
    if !v.contains(&d) {
        v.push(d);
    }
}
fn ty_sec(tm: &CType, st: &HashMap<&str, &StructM>, vis: &mut HashSet<String>) -> bool {
    let mut ns = Vec::new();
    tm.collect_named(&mut ns);
    let chk = |n: &str, vis: &mut HashSet<String>| {
        if !vis.insert(n.to_string()) {
            return false;
        }
        let r = st
            .get(n)
            .is_some_and(|s| s.fields.iter().any(|(_, f)| ty_sec(f, st, vis)));
        vis.remove(n);
        r
    };
    tm.is_sec() || ns.into_iter().any(|n| chk(n, vis))
}
pub(crate) fn ty_bnds(tm: &CType, pm: &HashMap<Digest, u64>) -> Option<(u64, u64)> {
    let (a, b) = tm.arr_dims()?;
    let ev = |d: &DimM| match d {
        DimM::Lit(v) => Some(*v),
        DimM::Param(k) => pm.get(&h(k)).copied(),
    };
    let mn = ev(a).unwrap_or(1);
    Some((mn, ev(b).unwrap_or(mn)))
}
fn eval_bud(
    def: Budget5,
    b1: &[BClause],
    dep: Option<&DeployM>,
    pm: &HashMap<Digest, u64>,
    am: &HashMap<Digest, (u64, u64)>,
) -> Result<(Budget5, Option<u64>), RoundtripError> {
    let (mut sb, mut fb, mut eff) = (None, None, None);
    for bs in [Some(b1), dep.map(|d| d.budgets.as_slice())]
        .into_iter()
        .flatten()
    {
        for b in bs {
            match b {
                BClause::Steps(t) => {
                    if sb.is_some() {
                        return Err(RoundtripError::Parse("duplicate budget steps".into()));
                    }
                    sb = Some(lower_bterms(t, pm, am));
                }
                BClause::DirSteps(_, t) | BClause::ExpSteps(t) => {
                    if fb.is_none() {
                        fb = Some(lower_bterms(t, pm, am));
                    }
                }
                BClause::Effects(e) => {
                    if eff.is_some() {
                        return Err(RoundtripError::Parse("duplicate budget effects".into()));
                    }
                    eff = Some(*e);
                }
                _ => {}
            }
        }
    }
    Ok((sb.or(fb).unwrap_or(def).norm(), eff))
}
struct Hdr {
    kind: u64,
    strat: u64,
    prod: bool,
    rec: u64,
    hyp: bool,
    per: bool,
    ode: bool,
    secs: Vec<Digest>,
    lins: Vec<Digest>,
    exts: Vec<(Digest, u64)>,
}
fn check_beh_tlv(
    bw: &[u64],
    eh: &Hdr,
    eitems: &[(u64, Vec<Tok>)],
    evs: &[VocabM],
) -> Result<Vec<(Digest, BehaviorId)>, RoundtripError> {
    let mut r = TlvR::new(bw);
    let (k, st, pr, rc, hy, pe, od) = (
        r.u64()?,
        r.u64()?,
        r.bool()?,
        r.u64()?,
        r.bool()?,
        r.bool()?,
        r.bool()?,
    );
    let (mut sc, mut ln, mut ex) = (Vec::new(), Vec::new(), Vec::new());
    r.rep(|r| {
        sc.push(r.dig()?);
        Ok(())
    })?;
    r.rep(|r| {
        ln.push(r.dig()?);
        Ok(())
    })?;
    r.rep(|r| {
        ex.push((r.dig()?, r.u64()?));
        Ok(())
    })?;
    if (k, st, pr, rc, hy, pe, od) != (eh.kind, eh.strat, eh.prod, eh.rec, eh.hyp, eh.per, eh.ode)
        || sc != eh.secs
        || ln != eh.lins
        || ex != eh.exts
    {
        return Err(RoundtripError::Mismatch(
            "BehaviorWire header mismatch".into(),
        ));
    }
    let tot = r.cnt()?;
    if tot != eitems.len() + evs.len() {
        return Err(RoundtripError::Mismatch(
            "BehaviorWire item count mismatch".into(),
        ));
    }
    let (mut cbs, mut dec) = (Vec::new(), Vec::with_capacity(tot));
    for _ in 0..tot {
        let len = r.cnt()?;
        let end =
            r.i.checked_add(len)
                .ok_or_else(|| RoundtripError::Tlv("len".into()))?;
        if end > r.w.len() {
            return Err(RoundtripError::Tlv("trunc".into()));
        }
        let mut ir = TlvR::new(&r.w[r.i..end]);
        dec.push(ir.item(&mut cbs)?);
        ir.done()?;
        r.i = end;
    }
    r.done()?;
    for (j, ev) in evs.iter().enumerate() {
        if dec[eitems.len() + j] != (105, ev.toks.clone()) {
            return Err(RoundtripError::Vocab(format!(
                "external vocab '{}' TLV mismatch",
                ev.name
            )));
        }
    }
    for (j, (e, d)) in eitems.iter().zip(dec.iter()).enumerate() {
        if e != d {
            return Err(RoundtripError::Mismatch(format!("item {j} token mismatch")));
        }
    }
    Ok(cbs)
}
#[allow(clippy::too_many_arguments)]
pub fn verify_spec_roundtrip(
    spec_bytes: &[u8],
    spec_path: Option<&Path>,
    vocab_sources: &[(&Path, &[u8])],
    behavior_tlv_bytes: &[u8],
    deploy_tlv_bytes: &[u8],
    child_tlvs: &[(&str, &[u8])],
    defaults_bytes: &[u8],
    cas_root: Option<&Path>,
) -> Result<VerifiedSpecDigest, RoundtripError> {
    let pf = SrcP::new(&lex_source(spec_bytes)?).p_file()?;
    let evs = resolve_vocabs(&pf, spec_path, vocab_sources, cas_root)?;
    let (mut st_m, mut ls_m, mut bp, mut lins, mut exts) = (
        HashMap::new(),
        HashSet::new(),
        HashMap::new(),
        Vec::new(),
        Vec::new(),
    );
    for ev in &evs {
        for (d, v) in ev.params() {
            bp.insert(d, v);
        }
        for st in ev.structs() {
            st_m.insert(st.name.as_str(), st);
            if st.linear {
                ls_m.insert(st.name.as_str());
            }
        }
    }
    for it in &pf.items {
        match it {
            TopAst::Param(p, _) => {
                if let Some(v) = p.u64_val {
                    bp.insert(h(&p.name), v);
                }
            }
            TopAst::Struct(st, _) => {
                st_m.insert(st.name.as_str(), st);
                if st.linear {
                    ls_m.insert(st.name.as_str());
                    pu(&mut lins, h(&st.name));
                }
            }
            TopAst::Vocab(vn, _) => {
                if let Some(vb) = pf.inline_vocabs.get(vn) {
                    for (d, v) in vb.params() {
                        bp.insert(d, v);
                    }
                    for st in vb.structs() {
                        st_m.insert(st.name.as_str(), st);
                        if st.linear {
                            ls_m.insert(st.name.as_str());
                            pu(&mut lins, h(&st.name));
                        }
                    }
                    for (en, ac) in vb.externs() {
                        exts.push((h(en), ac));
                    }
                }
            }
            TopAst::Ext(e, _) => exts.push((h(&e.name), e.assumes.len() as u64)),
            _ => {}
        }
    }
    let (mach_m, dep_m): (HashMap<_, _>, HashMap<_, _>) = (
        pf.blocks
            .iter()
            .filter(|b| b.tag == 4)
            .map(|b| (b.name.as_str(), b))
            .collect(),
        pf.deploys.iter().map(|d| (d.name.as_str(), d)).collect(),
    );
    let comp_used: HashSet<&str> = pf
        .blocks
        .iter()
        .filter(|b| b.tag == 7)
        .flat_map(|c| c.uses.iter().map(|(_, m)| m.as_str()))
        .collect();
    let ((mut prod, mut hyp, mut per, mut ode, mut rec), rl) = (
        (false, pf.has_top_hyper, false, false, None::<u64>),
        |tm: &CType, out: &mut Vec<Digest>| {
            if let Some(n) = tm.named_root()
                && (tm.is_lin() || ls_m.contains(n))
            {
                pu(out, h(n));
            }
        },
    );
    for b in &pf.blocks {
        prod |= b.within.is_some();
        hyp |= !b.hypers.is_empty();
        per |= b.has_persist;
        ode |= !b.odes.is_empty();
        for &(r, _) in &b.recovers {
            rec = Some(rec.map_or(r, |c| c.min(r)));
        }
        if matches!(b.tag, 3 | 5) {
            for (_, tm) in b.inputs.iter().chain(b.outputs.iter()) {
                rl(tm, &mut lins);
            }
        }
        if b.tag == 4 {
            for st in &b.states {
                rl(&st.ty, &mut lins);
            }
            for ef in &b.effects {
                for (_, tm) in &ef.params {
                    rl(tm, &mut lins);
                }
            }
            for hm in &b.handlers {
                rl(&hm.ok_ty, &mut lins);
                for (_, tm) in &hm.params {
                    rl(tm, &mut lins);
                }
            }
            for ep in &b.externs {
                exts.push((h(&ep.name), ep.assumes.len() as u64));
            }
            if !b.assumes.is_empty() {
                exts.push((
                    h(&format!("{}_assumptions", b.name)),
                    b.assumes.len() as u64,
                ));
            }
        }
    }
    let prim = [7u64, 4, 5, 111, 8, 6, 3]
        .into_iter()
        .find_map(|tg| pf.blocks.iter().find(|b| b.tag == tg));
    let (mut secs, mut vis, mut cbuds, mut sw5, ea) =
        (Vec::new(), HashSet::new(), Vec::new(), None, HashMap::new());
    let (kind, pname, pbud, peff) = if let Some(pb) = prim {
        let mut lp = bp.clone();
        for p in &pb.params {
            if let Some(v) = p.u64_val {
                lp.insert(h(&p.name), v);
            }
        }
        let arrs: HashMap<_, _> = pb
            .inputs
            .iter()
            .map(|(n, t)| (n.as_str(), t))
            .chain(pb.states.iter().map(|s| (s.name.as_str(), &s.ty)))
            .filter_map(|(n, tm)| ty_bnds(tm, &lp).map(|b| (h(n), b)))
            .collect();
        if pb.tag == 7 {
            let (mut seen, mut mce) = (BTreeSet::new(), 0u64);
            for (al, mn) in pb
                .uses
                .iter()
                .map(|(a, m)| (a.as_str(), m.as_str()))
                .chain(pb.spawns.iter().map(|(a, m, _)| (a.as_str(), m.as_str())))
            {
                if !seen.insert(al) {
                    continue;
                }
                let m = mach_m
                    .get(mn)
                    .ok_or_else(|| RoundtripError::Parse(format!("unknown child '{mn}'")))?;
                let mut mp = bp.clone();
                for p in &m.params {
                    if let Some(v) = p.u64_val {
                        mp.insert(h(&p.name), v);
                    }
                }
                for st in &m.states {
                    if ty_sec(&st.ty, &st_m, &mut vis) {
                        pu(&mut secs, h(&format!("{al}.{}", st.name)));
                    }
                }
                let (cb, ce) = eval_bud(DEF_MACH_B, &m.budgets, dep_m.get(mn).copied(), &mp, &ea)?;
                let me = ce.unwrap_or(if pf.has_v3_beh {
                    m.effects.len() as u64
                } else {
                    m.max_emits
                });
                mce = mce.max(me);
                cbuds.push((cb, me));
            }
            let (cb, ce) = eval_bud(
                DEF_COMP_B,
                &pb.budgets,
                dep_m.get(pb.name.as_str()).copied(),
                &bp,
                &ea,
            )?;
            let de = if pf.has_v3_beh || pb.exp_effs.is_empty() {
                0
            } else {
                mce.max(1)
                    .saturating_mul(pb.max_hops.unwrap_or(8) + 1)
                    .min(64)
            };
            (7, pb.name.as_str(), cb, ce.unwrap_or(de))
        } else {
            if pb.tag == 3 {
                if pf.has_v3_beh {
                    for (n, tm) in &pb.inputs {
                        if ty_sec(tm, &st_m, &mut vis) {
                            pu(&mut secs, h(n));
                        }
                    }
                }
            } else {
                for st in &pb.states {
                    if ty_sec(&st.ty, &st_m, &mut vis) {
                        pu(&mut secs, h(&st.name));
                    }
                }
            }
            if let Some(ref wt) = pb.within {
                sw5 = Some(lower_bterms(wt, &lp, &arrs));
            }
            let (b, e) = eval_bud(
                match pb.tag {
                    3 | 6 => DEF_PURE_B,
                    5 => sw5.unwrap_or(DEF_MACH_B),
                    _ => DEF_MACH_B,
                },
                &pb.budgets,
                dep_m.get(pb.name.as_str()).copied(),
                &lp,
                &arrs,
            )?;
            let de = if pb.tag == 4 {
                if pf.has_v3_beh {
                    pb.effects.len() as u64
                } else {
                    pb.max_emits
                }
            } else {
                0
            };
            (
                if pb.tag == 111 { 4 } else { pb.tag },
                pb.name.as_str(),
                b,
                e.unwrap_or(de),
            )
        }
    } else if pf.has_vocab_or_def {
        (9, "", DEF_PURE_B, 0)
    } else {
        return Err(RoundtripError::Parse("no primary spec".into()));
    };
    let ehdr = Hdr {
        kind,
        strat: pf.strat,
        prod,
        rec: rec.unwrap_or(0),
        hyp,
        per,
        ode,
        secs,
        lins: if pf.has_v3_beh { lins } else { Vec::new() },
        exts: if pf.has_v3_beh { exts } else { Vec::new() },
    };
    let eitems: Vec<_> = pf
        .items
        .iter()
        .filter_map(|it| match it {
            TopAst::Defaults(t) => Some((113, t.clone())),
            TopAst::Import(_, _, t) => Some((100, t.clone())),
            TopAst::UseVocab(_, _, t) => Some((101, t.clone())),
            TopAst::Strat(_, t) => Some((102, t.clone())),
            TopAst::Param(_, t) => Some((103, t.clone())),
            TopAst::Principal(_, _, t) => Some((104, t.clone())),
            TopAst::Vocab(_, t) => Some((105, t.clone())),
            TopAst::Ext(_, t) => Some((106, t.clone())),
            TopAst::Struct(_, t) => Some((107, t.clone())),
            TopAst::Enum(_, t) => Some((108, t.clone())),
            TopAst::Def(_, t) => Some((109, t.clone())),
            TopAst::Ind(_, t) => Some((110, t.clone())),
            TopAst::Hyper(_, _, t) => Some((112, t.clone())),
            TopAst::Block(bi) => {
                let b = &pf.blocks[*bi];
                (!(b.tag == 4 && comp_used.contains(b.name.as_str())))
                    .then(|| (b.tag, b.toks.clone()))
            }
            TopAst::Deploy => None,
        })
        .collect();
    let cbids = check_beh_tlv(
        &words_le(behavior_tlv_bytes, "behavior TLV")?,
        &ehdr,
        &eitems,
        &evs,
    )?;
    if let Some(c) = prim.filter(|b| b.tag == 7) {
        let cmap: HashMap<&str, &[u8]> = child_tlvs.iter().copied().collect();
        let all_c: Vec<_> = c
            .uses
            .iter()
            .map(|(a, m)| (a.as_str(), m.as_str()))
            .chain(c.spawns.iter().map(|(a, m, _)| (a.as_str(), m.as_str())))
            .collect();
        if cbids.len() != all_c.len() {
            return Err(RoundtripError::Mismatch("compose child count".into()));
        }
        for ((al, mn), &(cd, cbid)) in all_c.iter().zip(cbids.iter()) {
            if h(al) != cd {
                return Err(RoundtripError::Mismatch("compose child alias".into()));
            }
            let cb = cmap
                .get(al)
                .ok_or_else(|| RoundtripError::Mismatch(format!("missing --child-tlv '{al}'")))?;
            if BehaviorId(dom_hash("wrela.behavior.v3", defaults_bytes, cb)) != cbid {
                return Err(RoundtripError::Mismatch(format!(
                    "child '{al}' BehaviorId mismatch"
                )));
            }
            let m = mach_m
                .get(mn)
                .ok_or_else(|| RoundtripError::Parse("unknown child".into()))?;
            let (mut ci, mut cl, mut ce, mut cs, mut ch) = (
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                !m.hypers.is_empty(),
            );
            for st in pf
                .items
                .iter()
                .filter_map(|i| match i {
                    TopAst::Struct(s, _) => Some(s),
                    _ => None,
                })
                .chain(
                    pf.inline_vocabs
                        .values()
                        .chain(evs.iter())
                        .flat_map(VocabM::structs),
                )
            {
                if st.linear {
                    pu(&mut cl, h(&st.name));
                }
            }
            for st in &m.states {
                rl(&st.ty, &mut cl);
            }
            for ef in &m.effects {
                for (_, tm) in &ef.params {
                    rl(tm, &mut cl);
                }
            }
            for hm in &m.handlers {
                rl(&hm.ok_ty, &mut cl);
                for (_, tm) in &hm.params {
                    rl(tm, &mut cl);
                }
            }
            for it in &pf.items {
                match it {
                    TopAst::Import(_, _, t) => ci.push((100, t.clone())),
                    TopAst::UseVocab(_, _, t) => ci.push((101, t.clone())),
                    TopAst::Strat(_, t) => ci.push((102, t.clone())),
                    TopAst::Param(_, t) => ci.push((103, t.clone())),
                    TopAst::Principal(_, _, t) => ci.push((104, t.clone())),
                    TopAst::Struct(_, t) => ci.push((107, t.clone())),
                    TopAst::Enum(_, t) => ci.push((108, t.clone())),
                    TopAst::Def(_, t) => ci.push((109, t.clone())),
                    TopAst::Ind(_, t) => ci.push((110, t.clone())),
                    TopAst::Vocab(vn, t) => {
                        if let Some(vb) = pf.inline_vocabs.get(vn) {
                            for (en, ac) in vb.externs() {
                                ce.push((h(en), ac));
                            }
                        }
                        ci.push((105, t.clone()));
                    }
                    TopAst::Ext(e, t) => {
                        ce.push((h(&e.name), e.assumes.len() as u64));
                        ci.push((106, t.clone()));
                    }
                    TopAst::Hyper(tgt, _, t) if tgt == mn => {
                        ch = true;
                        ci.push((112, t.clone()));
                    }
                    TopAst::Block(bi) if pf.blocks[*bi].tag == 4 && pf.blocks[*bi].name == *mn => {
                        ci.push((4, pf.blocks[*bi].toks.clone()))
                    }
                    _ => {}
                }
            }
            for ep in &m.externs {
                ce.push((h(&ep.name), ep.assumes.len() as u64));
            }
            if !m.assumes.is_empty() {
                ce.push((
                    h(&format!("{}_assumptions", m.name)),
                    m.assumes.len() as u64,
                ));
            }
            for ev in &evs {
                for (en, ac) in ev.externs() {
                    let d = h(en);
                    if !ce.iter().any(|x| x.0 == d) {
                        ce.push((d, ac));
                    }
                }
            }
            for st in &m.states {
                if ty_sec(&st.ty, &st_m, &mut vis) {
                    pu(&mut cs, h(&st.name));
                }
            }
            let mr = m.recovers.iter().map(|&(r, _)| r).min().unwrap_or(0);
            check_beh_tlv(
                &words_le(cb, "child TLV")?,
                &Hdr {
                    kind: 4,
                    strat: pf.strat,
                    prod: false,
                    rec: mr,
                    hyp: ch,
                    per: m.has_persist,
                    ode: !m.odes.is_empty(),
                    secs: cs,
                    lins: cl,
                    exts: ce,
                },
                &ci,
                &evs,
            )?;
        }
    }
    let dep_w = words_le(deploy_tlv_bytes, "deploy TLV")?;
    let mut dr = TlvR::new(&dep_w);
    if dr.u64()? != 0 || dr.budget5()? != pbud || dr.u64()? != 1 || dr.u64()? != peff {
        return Err(RoundtripError::Mismatch(
            "DeployWire Tag 0/1 mismatch".into(),
        ));
    }
    let fstreams: Vec<_> = pf
        .blocks
        .iter()
        .filter(|b| b.tag == 5)
        .filter_map(|s| s.within.as_ref().map(|w| (s.name.as_str(), w)))
        .collect();
    if sw5.is_some() || !fstreams.is_empty() {
        if dr.u64()? != 13
            || (if dr.bool()? {
                Some(dr.budget5()?)
            } else {
                None
            }) != sw5
            || dr.cnt()? != fstreams.len()
        {
            return Err(RoundtripError::Mismatch(
                "DeployWire Tag 13 mismatch".into(),
            ));
        }
        for (sn, wt) in &fstreams {
            if dr.dig()? != h(sn) {
                return Err(RoundtripError::Mismatch("stream name mismatch".into()));
            }
            let (mut a, mut b) = (Vec::new(), Vec::new());
            emit_bterms(wt, &mut a);
            emit_bterms(&dr.bterms()?, &mut b);
            if a != b {
                return Err(RoundtripError::Mismatch("stream within mismatch".into()));
            }
        }
    }
    if kind == 7 {
        if dr.cnt()? != cbuds.len() {
            return Err(RoundtripError::Mismatch(
                "compose child budget count".into(),
            ));
        }
        for &(cb, ce) in &cbuds {
            if dr.u64()? != 0 || dr.budget5()? != cb || dr.u64()? != 1 || dr.u64()? != ce {
                return Err(RoundtripError::Mismatch(
                    "compose child budget mismatch".into(),
                ));
            }
        }
    }
    let einl: Vec<_> = pf
        .items
        .iter()
        .filter_map(|it| match it {
            TopAst::Block(bi) => {
                let b = &pf.blocks[*bi];
                (matches!(b.tag, 3 | 4 | 7)
                    && (b.budgets.iter().any(BClause::is_v3)
                        || (b.name != pname && !b.budgets.is_empty())))
                .then(|| {
                    let mut tk = Vec::new();
                    for bc in &b.budgets {
                        bc.emit(&mut tk);
                    }
                    (h(&b.name), tk)
                })
            }
            _ => None,
        })
        .collect();
    if dr.cnt()? != einl.len() {
        return Err(RoundtripError::Mismatch("inline budget block count".into()));
    }
    for (ed, etk) in &einl {
        if dr.dig()? != *ed {
            return Err(RoundtripError::Mismatch("inline budget target".into()));
        }
        let mut dtk = Vec::new();
        dr.rep(|r| r.dclause(&mut dtk))?;
        if dtk != *etk {
            return Err(RoundtripError::Mismatch(
                "inline budget clauses mismatch".into(),
            ));
        }
    }
    if dr.cnt()? != pf.deploys.len() {
        return Err(RoundtripError::Mismatch("deploy block count".into()));
    }
    for d in &pf.deploys {
        let mut dtk = vec![kw("deploy"), Tok::W(dr.dig()?), Tok::P(b'{')];
        dr.rep(|r| {
            let l = r.cnt()?;
            let end =
                r.i.checked_add(l)
                    .ok_or_else(|| RoundtripError::Tlv("dlen".into()))?;
            if end > r.w.len() {
                return Err(RoundtripError::Tlv("dtrunc".into()));
            }
            let mut cr = TlvR::new(&r.w[r.i..end]);
            cr.dclause(&mut dtk)?;
            cr.done()?;
            r.i = end;
            Ok(())
        })?;
        dtk.push(Tok::P(b'}'));
        if dtk != d.toks {
            return Err(RoundtripError::Mismatch(format!(
                "deploy '{}' token mismatch",
                d.name
            )));
        }
    }
    dr.done()?;
    let behavior_id = BehaviorId(dom_hash(
        "wrela.behavior.v3",
        defaults_bytes,
        behavior_tlv_bytes,
    ));
    let pw = if kind == 7 { 9 + 8 * cbuds.len() } else { 8 };
    let v2 = sw5.is_none()
        && fstreams.is_empty()
        && einl.is_empty()
        && (pf.deploys.is_empty()
            || (pf.deploys.len() == 1 && pf.deploys[0].name == pname && pf.deploys[0].is_v2_only));
    let dep_sl = if v2 && pw * 8 <= deploy_tlv_bytes.len() {
        &deploy_tlv_bytes[..pw * 8]
    } else {
        deploy_tlv_bytes
    };
    let deploy_id = DeployId(dom_hash("wrela.deploy.v3", behavior_id.as_bytes(), dep_sl));
    let (resolved_vocabs, is_v3) = (evs.iter().map(|v| v.name.clone()).collect(), pf.has_v3_beh);
    Ok(VerifiedSpecDigest {
        spec_sha256: sha256(spec_bytes),
        behavior_id,
        deploy_id,
        behavior_tlv_sha256: sha256(behavior_tlv_bytes),
        deploy_tlv_sha256: sha256(deploy_tlv_bytes),
        resolved_vocabs,
        spec: VerifiedSpec {
            pf,
            evs,
            is_v3,
            pbud,
            peff,
            sw5,
            cbuds,
        },
    })
}
