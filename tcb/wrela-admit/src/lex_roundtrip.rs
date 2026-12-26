//! Tier 0A Spec Lexer & Structural TLV Round-Trip Verifier (`lex_roundtrip.rs`).
//! Private to `wrela-admit` (`main.rs` only, never in `lib.rs`). Unprints untrusted Tier 2A
//! `ExtendedSpec` + `DeploySpec` TLVs into canonical token streams and verifies exact equality
//! against raw `.wrela` source + resolved `vocab` blocks BEFORE Lean runs.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};
use std::{fmt, fs};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

const MAX_DEPTH: usize = 64;
const DEF_PURE_B: Budget5 = Budget5 { ln: 64, ld: 1, lm: 0, qm: 0, cv: 256 };
const DEF_MACH_B: Budget5 = Budget5 { ln: 0, ld: 1, lm: 0, qm: 0, cv: 1024 };
const DEF_COMP_B: Budget5 = Budget5 { ln: 0, ld: 1, lm: 0, qm: 0, cv: 4096 };
const CANON_TARGETS: &[&str] = &["rv64im", "rv64im_zbb", "rv64imv", "rv64ima_zkr", "simt", "dataflow", "ising_pbit", "cheri_rv64", "rv64_priv", "hybrid_ode", "spiking", "quantum"];
const BUILTIN_CALLS: &[&str] = &["len", "old", "sum", "bit", "set_bit", "clear_bit", "popcount", "min", "max", "log2", "prob", "expected", "happens_before", "always", "eventually", "until", "fair", "knows", "common_knowledge", "owns", "region", "disjoint"];
const BUILTIN_VOCAB_SRCS: &[&str] = &[
    "vocab Postgres { enum PgCommitOutcome { Committed, Deadlocked, TimeoutAmbiguous } struct PgRow { key : U64, val : U64 } extern port pg_db { effect pg_begin(tx_id : U64) effect pg_upsert_if_absent(tx_id : U64, dedup_key : U64, payload : U64) effect pg_commit(tx_id : U64) effect pg_rollback(tx_id : U64) event pg_commit_result(tx_id : U64, outcome : PgCommitOutcome) assume \"a\": forall tx in 1..1000000: always(pg_commit(tx) -> eventually(pg_commit_result(tx, PgCommitOutcome::Committed) || pg_commit_result(tx, PgCommitOutcome::Deadlocked) || pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous))) assume \"b\": forall tx in 1..1000000: always(pg_commit_result(tx, PgCommitOutcome::Committed) -> happens_before(pg_commit(tx), pg_commit_result(tx, PgCommitOutcome::Committed))) assume \"c\": forall tx in 1..1000000: always(pg_commit_result(tx, PgCommitOutcome::Deadlocked) -> !pg_commit_result(tx, PgCommitOutcome::Committed)) assume \"d\": forall tx in 1..1000000: always(pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous) -> happens_before(pg_commit(tx), pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous))) } }",
    "vocab RabbitMQ { struct RmqDelivery { delivery_tag : U64, msg_id : U64, payload : U64 } extern port rmq_broker { effect rmq_ack(delivery_tag : U64) effect rmq_nack_requeue(delivery_tag : U64) event rmq_deliver(delivery_tag : U64, msg_id : U64, payload : U64) assume \"a\": forall tag in 0..1000000: forall msg in 0..64: forall payload in 0..1000000: always(rmq_deliver(tag, msg, payload) -> (tag > 0)) assume \"b\": forall tag1 in 1..1000000: forall msg in 0..64: forall payload in 0..1000000: always((rmq_deliver(tag1, msg, payload) && !rmq_ack(tag1)) -> eventually(rmq_ack(tag1) || (exists tag2 in 1..1000000: (tag2 != tag1 && rmq_deliver(tag2, msg, payload))))) assume \"c\": forall tag in 1..1000000: always(rmq_nack_requeue(tag) -> !rmq_ack(tag)) } }",
    "vocab OpticsPBR { param UNIT_ONE : Fixed<65536> = fixed_raw(65536) struct Vec3 { x : Fixed<65536>, y : Fixed<65536>, z : Fixed<65536> } struct SpectrumRGB { r : Fixed<65536>, g : Fixed<65536>, b : Fixed<65536> } struct MaterialPBR { albedo : SpectrumRGB, roughness : Fixed<65536>, metallic : Fixed<65536> } def dot3(a : Vec3, b : Vec3) -> Fixed<65536> = a.x * b.x + a.y * b.y + a.z * b.z def clamp_nonneg(v : Fixed<65536>) -> Fixed<65536> = if v < fixed_raw(0) then fixed_raw(0) else v def unit_channel(c : Fixed<65536>) -> Bool = c >= fixed_raw(0) && c <= UNIT_ONE def energy_conserving_brdf(mat : MaterialPBR) -> Bool = unit_channel(mat.albedo.r) && unit_channel(mat.albedo.g) && unit_channel(mat.albedo.b) && mat.roughness >= fixed_raw(1024) && mat.roughness <= UNIT_ONE && unit_channel(mat.metallic) def lambert_radiance(albedo : SpectrumRGB, incident : SpectrumRGB, ndotl : Fixed<65536>) -> SpectrumRGB = let cos_pos = clamp_nonneg(ndotl) in SpectrumRGB { r: (albedo.r * incident.r) * cos_pos, g: (albedo.g * incident.g) * cos_pos, b: (albedo.b * incident.b) * cos_pos } def kajiya_radiance_bound(out_rad : SpectrumRGB, exact_rad : SpectrumRGB, eps : Rat) -> Bool = abs(to_real(out_rad.r) - to_real(exact_rad.r)) <= eps && abs(to_real(out_rad.g) - to_real(exact_rad.g)) <= eps && abs(to_real(out_rad.b) - to_real(exact_rad.b)) <= eps def luminance(c : SpectrumRGB) -> Fixed<65536> = (c.r * 2126 + c.g * 7152 + c.b * 722) / 10000 }",
    "vocab Acoustics { param SAMPLE_RATE_HZ : U64 = 48000 param ACOUSTIC_SCALE : U64 = 65536 param ACOUSTIC_ONE : Fixed<65536> = fixed_raw(65536) param PCM24_MAX : I64 = 8388607 param PCM24_MIN : I64 = -8388608 struct AcousticMedium { wave_speed : Fixed<65536>, grid_dx : Fixed<65536>, dt : Fixed<65536>, damping : Fixed<65536> } def cfl_stable(m : AcousticMedium) -> Bool = m.wave_speed > fixed_raw(0) && m.grid_dx > fixed_raw(0) && m.dt > fixed_raw(0) && (m.wave_speed * m.dt) <= m.grid_dx && m.damping >= fixed_raw(0) && m.damping < ACOUSTIC_ONE def courant_sq(m : AcousticMedium) -> Fixed<65536> = let r = (m.wave_speed * m.dt) / m.grid_dx in r * r def wave_1d_step(p_prev : I64, p_curr : I64, p_left : I64, p_right : I64, r2 : Fixed<65536>, damp : Fixed<65536>) -> I64 = let laplacian = p_left - 2 * p_curr + p_right in let vel = p_curr - p_prev in let accel = to_i64(r2 * laplacian) in let loss = to_i64(damp * vel) in p_curr + vel + accel - loss def passive_energy_bound(energy_next : U64, energy_prev : U64) -> Bool = energy_next <= energy_prev }",
    "vocab CelStyle { use vocab OpticsPBR struct CelPalette { band_count : U64, thresholds : Array<Fixed<65536>>[4], palette : Array<SpectrumRGB>[4], rim_edge_cutoff : Fixed<65536>, hysteresis : Fixed<65536> } def valid_cel_palette(pal : CelPalette) -> Bool = pal.band_count >= 2 && pal.band_count <= 4 && pal.rim_edge_cutoff > fixed_raw(0) && pal.rim_edge_cutoff < fixed_raw(32768) && pal.hysteresis >= fixed_raw(0) && pal.hysteresis <= fixed_raw(4096) && (forall i in 0..pal.band_count: unit_channel(pal.palette[i].r) && unit_channel(pal.palette[i].g) && unit_channel(pal.palette[i].b)) && (forall i in 0..pal.band_count: (i + 1 < pal.band_count) -> (pal.thresholds[i] < pal.thresholds[i + 1])) def quantize_band(lum : Fixed<65536>, pal : CelPalette) -> U64 = count(i in 0..pal.band_count: lum >= pal.thresholds[i]) def is_silhouette_edge(ndotv : Fixed<65536>, pal : CelPalette) -> Bool = ndotv >= fixed_raw(0) && ndotv <= pal.rim_edge_cutoff def temporally_coherent(prev_band : U64, next_band : U64, lum_delta : Fixed<65536>, pal : CelPalette) -> Bool = (abs(lum_delta) < pal.hysteresis) -> (next_band == prev_band) }",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedSpecDigest { pub spec_sha256: Digest, pub behavior_id: BehaviorId, pub deploy_id: DeployId, pub behavior_tlv_sha256: Digest, pub deploy_tlv_sha256: Digest, pub resolved_vocabs: Vec<String> }
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RoundtripError { Lex(String), Parse(String), Tlv(String), Vocab(String), Mismatch(String) }
impl fmt::Display for RoundtripError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { let (k, m) = match self { Self::Lex(m) => ("lex", m), Self::Parse(m) => ("parse", m), Self::Tlv(m) => ("TLV", m), Self::Vocab(m) => ("vocab", m), Self::Mismatch(m) => ("mismatch", m) }; write!(f, "spec roundtrip {k} error: {m}") }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Budget5 { ln: u64, ld: u64, lm: u64, qm: u64, cv: u64 }
impl Budget5 { fn norm(self) -> Self { let (ln, ld) = norm_urat(self.ln, self.ld.max(1)); Self { ln, ld, ..self } } }
#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok { W(Digest), N(u64), S(Digest), Op(u8), P(u8) }
#[derive(Debug, Clone, PartialEq, Eq)]
enum RTok { W(String), N(u64), S(String), Op(u8), P(u8), Semi }

fn h(s: &str) -> Digest { sha256(s.as_bytes()) }
fn kw(s: &str) -> Tok { Tok::W(h(s)) }
fn gcd(mut a: u128, mut b: u128) -> u128 { while b != 0 { let r = a % b; a = b; b = r; } a }
fn cdiv(n: u128, d: u128) -> u128 { n.checked_div(d).map_or(0, |q| q + u128::from(!n.is_multiple_of(d))) }
fn nlog2(n: u64) -> u64 { if n == 0 { 0 } else { 63 - n.leading_zeros() as u64 } }
fn norm_urat(n: u64, d: u64) -> (u64, u64) { if d == 0 { (n, 0) } else if n == 0 { (0, 1) } else { let g = gcd(n as u128, d as u128) as u64; (n / g, d / g) } }
fn norm_rat(num: i64, den: u64) -> (u64, u64) { if num == 0 { return (0, 1); } let (d, an) = (den.max(1) as u128, num.unsigned_abs() as u128); let g = gcd(an, d); let na = (an / g) as u64; (if num < 0 { 0u64.wrapping_sub(na) } else { na }, (d / g) as u64) }
fn opt_n(o: &mut Vec<Tok>, k: &str, v: Option<u64>) { if let Some(n) = v { o.extend([kw(k), Tok::N(n)]); } }
fn opt_w(o: &mut Vec<Tok>, k: &str, v: Option<Digest>) { if let Some(d) = v { o.extend([kw(k), Tok::W(d)]); } }
fn opt_s(o: &mut Vec<Tok>, k: &str, v: Option<Digest>) { if let Some(d) = v { o.extend([kw(k), Tok::S(d)]); } }
fn opt_r(o: &mut Vec<Tok>, k: &str, v: Option<(u64, u64)>) { if let Some((n, d)) = v { o.extend([kw(k), Tok::N(n), Tok::Op(18), Tok::N(d)]); } }
fn opt_blk(o: &mut Vec<Tok>, k: &str, v: Vec<Tok>) { if !v.is_empty() { o.extend([kw(k), Tok::P(b'{')]); o.extend(v); o.push(Tok::P(b'}')); } }
fn words_le(b: &[u8], l: &str) -> Result<Vec<u64>, RoundtripError> { if !b.len().is_multiple_of(8) { return Err(RoundtripError::Tlv(format!("{l} not 8B aligned"))); } Ok(b.as_chunks::<8>().0.iter().map(|&c| u64::from_le_bytes(c)).collect()) }
fn dom_hash(dom: &str, a: &[u8], b: &[u8]) -> Digest { let mut hr = Hasher::new(); hr.update_domain(dom); hr.update_len_prefixed(a); hr.update_len_prefixed(b); hr.finalize() }

// 1. Strict Lexer (rejects non-ASCII outside comments, control bytes, and ALL float literals/tokens)
fn lex_source(bytes: &[u8]) -> Result<Vec<RTok>, RoundtripError> {
    let src = std::str::from_utf8(bytes).map_err(|e| RoundtripError::Lex(format!("bad UTF-8 at {}", e.valid_up_to())))?;
    let (b, mut i, mut out, lerr) = (src.as_bytes(), 0usize, Vec::new(), |m: &str| Err(RoundtripError::Lex(m.into())));
    while i < b.len() {
        while i < b.len() && matches!(b[i], b' '|b'\t'|b'\r'|b'\n') { i += 1; }
        if i >= b.len() { break; }
        if b[i] == b'#' || b.get(i..i+2) == Some(b"//") { while i < b.len() && b[i] != b'\n' { i += 1; } continue; }
        let c = b[i];
        if !c.is_ascii() || !(0x20..=0x7e).contains(&c) { return lerr("non-ASCII or control byte outside comment"); }
        if c.is_ascii_alphabetic() || c == b'_' {
            let s = i; while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') { i += 1; }
            if b.get(i).is_some_and(|x| !x.is_ascii()) { return lerr("non-ASCII in ident"); }
            let w = &src[s..i];
            if matches!(w, "NaN"|"nan"|"NAN"|"inf"|"Inf"|"INF"|"Infinity"|"f32"|"f64"|"F32"|"F64"|"float"|"double") { return lerr("forbidden float token"); }
            out.push(RTok::W(w.to_string()));
        } else if c.is_ascii_digit() {
            let hex = c == b'0' && matches!(b.get(i + 1), Some(b'x'|b'X'));
            let (mut v, base) = (0u64, if hex { i += 2; 16 } else { 10 }); let ds = i;
            while let Some(&x) = b.get(i) {
                let d = match x { b'0'..=b'9' => x - b'0', b'a'..=b'f' if hex => x - b'a' + 10, b'A'..=b'F' if hex => x - b'A' + 10, _ => break };
                v = v.checked_mul(base).and_then(|n| n.checked_add(d as u64)).ok_or_else(|| RoundtripError::Lex("int overflow".into()))?; i += 1;
            }
            if i == ds { return lerr("empty hex"); }
            if b.get(i) == Some(&b'.') && b.get(i + 1) != Some(&b'.') { return lerr("forbidden float literal"); }
            if let Some(&nx) = b.get(i) {
                if !nx.is_ascii() { return lerr("non-ASCII after int"); }
                if (hex && matches!(nx, b'p'|b'P')) || (!hex && matches!(nx, b'e'|b'E') && (b.get(i+1).is_some_and(u8::is_ascii_digit) || (matches!(b.get(i+1), Some(b'+'|b'-')) && b.get(i+2).is_some_and(u8::is_ascii_digit)))) { return lerr("forbidden float exponent"); }
                if nx.is_ascii_alphanumeric() || nx == b'_' { return lerr("bad int suffix"); }
            }
            out.push(RTok::N(v));
        } else if c == b'.' && b.get(i + 1).is_some_and(u8::is_ascii_digit) { return lerr("forbidden leading-dot float"); }
        else if c == b'"' {
            i += 1; let mut s = String::new();
            loop {
                let &ch = b.get(i).ok_or_else(|| RoundtripError::Lex("unterminated string".into()))?;
                if !ch.is_ascii() || matches!(ch, b'\n'|b'\r') || !(0x20..=0x7e).contains(&ch) { return lerr("bad byte in string"); }
                i += 1; if ch == b'"' { break; }
                s.push(if ch == b'\\' { let &e = b.get(i).ok_or_else(|| RoundtripError::Lex("bad esc".into()))?; i += 1; match e { b'"' => '"', b'\\' => '\\', b'n' => '\n', b't' => '\t', _ => return lerr("bad esc") } } else { ch as char });
            }
            out.push(RTok::S(s));
        } else if b.get(i..i + 3) == Some(b"<->") { i += 3; out.push(RTok::Op(0)); }
        else if let Some(t) = match (c, b.get(i + 1).copied()) { (b'-', Some(b'>')) => Some(RTok::Op(1)), (b'|', Some(b'|')) => Some(RTok::Op(2)), (b'&', Some(b'&')) => Some(RTok::Op(3)), (b'=', Some(b'=')) => Some(RTok::Op(4)), (b'!', Some(b'=')) => Some(RTok::Op(5)), (b'<', Some(b'=')) => Some(RTok::Op(7)), (b'>', Some(b'=')) => Some(RTok::Op(9)), (b'<', Some(b'<')) => Some(RTok::Op(13)), (b'>', Some(b'>')) => Some(RTok::Op(14)), (b'.', Some(b'.')) => Some(RTok::P(1)), (b':', Some(b':')) => Some(RTok::P(2)), (b'+', Some(b'-')) => Some(RTok::P(3)), _ => None } { i += 2; out.push(t); }
        else { out.push(match c { b'<' => RTok::Op(6), b'>' => RTok::Op(8), b'|' => RTok::Op(10), b'^' => RTok::Op(11), b'&' => RTok::Op(12), b'+' => RTok::Op(15), b'-' => RTok::Op(16), b'*' => RTok::Op(17), b'/' => RTok::Op(18), b'%' => RTok::Op(19), b';' => RTok::Semi, b'!'|b'~'|b'='|b':'|b','|b'.'|b'{'|b'}'|b'('|b')'|b'['|b']' => RTok::P(c), _ => return lerr("bad char") }); i += 1; }
    } Ok(out)
}

// 2. Canonical Precedence-Aware Expression AST & Budget Lowering
#[derive(Clone)]
enum CExpr { Int(u64), Bool(bool), Unit, Emp, Var(Digest), Field(Box<CExpr>, Digest), Index(Box<CExpr>, Box<CExpr>), Un(u8, Box<CExpr>), Bin(u8, Box<CExpr>, Box<CExpr>), Call(Digest, Vec<CExpr>), Range(Digest, Digest, Box<CExpr>, Box<CExpr>, Box<CExpr>), Quant(bool, Digest, Box<CExpr>, Box<CExpr>, Box<CExpr>), QTyped(bool, Vec<(Digest, Vec<Tok>)>, Box<CExpr>), Ite(Box<CExpr>, Box<CExpr>, Box<CExpr>), Let(Digest, Box<CExpr>, Box<CExpr>), Arr(Vec<CExpr>), Struct(Digest, Vec<(Digest, CExpr)>), EnumV(Digest, Digest, Vec<CExpr>), Chan(Vec<Tok>), Dist(Box<CExpr>, Vec<CExpr>), Do(Option<Digest>, Digest, Box<CExpr>) }
fn bin_prec(op: u8) -> (u8, bool) { match op { 0 => (1, false), 1 => (2, true), 2 => (3, false), 3 => (4, false), 4..=9 => (5, false), 10 => (6, false), 11 => (7, false), 12 => (8, false), 13..=14 => (9, false), 15..=16 => (10, false), 17..=19 => (11, false), _ => (0, false) } }
fn cexpr_prec(e: &CExpr) -> u8 { match e { CExpr::Quant(..)|CExpr::QTyped(..)|CExpr::Ite(..)|CExpr::Let(..) => 0, CExpr::Bin(o, ..) => bin_prec(*o).0, CExpr::Un(..) => 12, CExpr::Field(..)|CExpr::Index(..) => 13, _ => 14 } }
fn emit_csv(es: &[CExpr], o: &mut Vec<Tok>) { for (i, a) in es.iter().enumerate() { if i > 0 { o.push(Tok::P(b',')); } emit_cexpr(a, o); } }
fn emit_cexpr(e: &CExpr, o: &mut Vec<Tok>) {
    let ch = |c: &CExpr, mp: u8, o: &mut Vec<Tok>| { if cexpr_prec(c) < mp { o.push(Tok::P(b'(')); emit_cexpr(c, o); o.push(Tok::P(b')')); } else { emit_cexpr(c, o); } };
    match e {
        CExpr::Int(v) => o.push(Tok::N(*v)), CExpr::Bool(b) => o.push(kw(if *b { "true" } else { "false" })), CExpr::Unit => o.extend([Tok::P(b'('), Tok::P(b')')]), CExpr::Emp => o.push(kw("emp")), CExpr::Var(d) => o.push(Tok::W(*d)),
        CExpr::Field(b, f) => { ch(b, 13, o); o.extend([Tok::P(b'.'), Tok::W(*f)]); } CExpr::Index(b, ix) => { ch(b, 13, o); o.push(Tok::P(b'[')); emit_cexpr(ix, o); o.push(Tok::P(b']')); }
        CExpr::Un(op, x) => { o.push(if *op == b'-' { Tok::Op(16) } else { Tok::P(*op) }); ch(x, 12, o); }
        CExpr::Bin(op, l, r) => { let (p, ra) = bin_prec(*op); ch(l, if p == 5 || ra { p + 1 } else { p }, o); o.push(Tok::Op(*op)); ch(r, if ra { p } else { p + 1 }, o); }
        CExpr::Call(n, a) => { o.extend([Tok::W(*n), Tok::P(b'(')]); emit_csv(a, o); o.push(Tok::P(b')')); }
        CExpr::Range(n, v, l, hi, b) => { o.extend([Tok::W(*n), Tok::P(b'('), Tok::W(*v), kw("in")]); emit_cexpr(l, o); o.push(Tok::P(1)); emit_cexpr(hi, o); o.push(Tok::P(b':')); emit_cexpr(b, o); o.push(Tok::P(b')')); }
        CExpr::Quant(fa, v, l, hi, b) => { o.extend([kw(if *fa { "forall" } else { "exists" }), Tok::W(*v), kw("in")]); emit_cexpr(l, o); o.push(Tok::P(1)); emit_cexpr(hi, o); o.push(Tok::P(b':')); emit_cexpr(b, o); }
        CExpr::QTyped(fa, bs, b) => { o.push(kw(if *fa { "forall" } else { "exists" })); for (i, (v, t)) in bs.iter().enumerate() { if i > 0 { o.push(Tok::P(b',')); } o.extend([Tok::W(*v), Tok::P(b':')]); o.extend(t.iter().cloned()); } o.push(Tok::P(b':')); emit_cexpr(b, o); }
        CExpr::Ite(c, t, el) => { o.push(kw("if")); emit_cexpr(c, o); o.push(kw("then")); emit_cexpr(t, o); o.push(kw("else")); emit_cexpr(el, o); }
        CExpr::Let(v, val, b) => { o.extend([kw("let"), Tok::W(*v), Tok::P(b'=')]); emit_cexpr(val, o); o.push(kw("in")); emit_cexpr(b, o); }
        CExpr::Arr(es) => { o.push(Tok::P(b'[')); emit_csv(es, o); o.push(Tok::P(b']')); }
        CExpr::Struct(n, fs) => { o.extend([Tok::W(*n), Tok::P(b'{')]); for (i, (k, v)) in fs.iter().enumerate() { if i > 0 { o.push(Tok::P(b',')); } o.extend([Tok::W(*k), Tok::P(b':')]); emit_cexpr(v, o); } o.push(Tok::P(b'}')); }
        CExpr::EnumV(en, va, a) => { o.extend([Tok::W(*en), Tok::P(2), Tok::W(*va)]); if !a.is_empty() { o.push(Tok::P(b'(')); emit_csv(a, o); o.push(Tok::P(b')')); } }
        CExpr::Chan(t) => { o.extend([kw("new"), kw("Chan"), Tok::Op(6)]); o.extend(t.iter().cloned()); o.push(Tok::Op(8)); }
        CExpr::Dist(t, os) => { o.extend([kw("Dist"), Tok::P(b'(')]); emit_cexpr(t, o); o.push(kw("over")); emit_csv(os, o); o.push(Tok::P(b')')); }
        CExpr::Do(r, v, val) => { o.extend([kw("do"), Tok::P(b'(')]); if let Some(rn) = r { o.extend([Tok::W(*rn), Tok::P(b',')]); } o.extend([Tok::W(*v), Tok::P(b'=')]); emit_cexpr(val, o); o.push(Tok::P(b')')); }
    }
}
fn eval_u64(e: &CExpr, p: &HashMap<Digest, u64>) -> Option<u64> {
    match e {
        CExpr::Int(v) => Some(*v), CExpr::Var(d) => p.get(d).copied(), CExpr::Un(b'~', x) => Some(!eval_u64(x, p)?),
        CExpr::Call(n, a) if *n == h("min") && a.len() == 2 => Some(eval_u64(&a[0], p)?.min(eval_u64(&a[1], p)?)),
        CExpr::Call(n, a) if *n == h("max") && a.len() == 2 => Some(eval_u64(&a[0], p)?.max(eval_u64(&a[1], p)?)),
        CExpr::Call(n, a) if *n == h("log2") && a.len() == 1 => Some(nlog2(eval_u64(&a[0], p)?)),
        CExpr::Bin(op, l, r) => { let (a, b) = (eval_u64(l, p)?, eval_u64(r, p)?); Some(match op { 15 => a.wrapping_add(b), 16 => a.wrapping_sub(b), 17 => a.wrapping_mul(b), 18 => a.checked_div(b).unwrap_or(0), 19 => a.checked_rem(b).unwrap_or(a), 12 => a & b, 10 => a | b, 11 => a ^ b, 13 => a.wrapping_shl((b & 63) as u32), 14 => a.wrapping_shr((b & 63) as u32), _ => return None }) }
        _ => None,
    }
}
fn is_v2_expr(e: &CExpr) -> bool {
    match e {
        CExpr::Int(_)|CExpr::Bool(_)|CExpr::Unit|CExpr::Var(_) => true, CExpr::Field(b, _) => matches!(**b, CExpr::Var(_)),
        CExpr::Index(b, i) => (matches!(**b, CExpr::Var(_)) || matches!(**b, CExpr::Field(ref b2, _) if matches!(**b2, CExpr::Var(_)))) && is_v2_expr(i),
        CExpr::Un(b'!', x) => is_v2_expr(x), CExpr::Bin(_, l, r) => is_v2_expr(l) && is_v2_expr(r),
        CExpr::Call(n, a) => BUILTIN_CALLS[..10].iter().any(|s| h(s) == *n) && a.iter().all(is_v2_expr),
        CExpr::Range(_, _, l, hi, b)|CExpr::Quant(_, _, l, hi, b) => is_v2_expr(l) && is_v2_expr(hi) && is_v2_expr(b),
        CExpr::Ite(c, t, el) => is_v2_expr(c) && is_v2_expr(t) && is_v2_expr(el), CExpr::Let(_, v, b) => is_v2_expr(v) && is_v2_expr(b), _ => false,
    }
}
#[derive(Clone, Copy)]
enum BTerm { Lin(u64, u64, bool, Digest), Quad(u64, bool, Digest, bool, Digest), Log2(u64, bool, Digest), NLogN(u64, u64, bool, Digest, bool, Digest), Const(u64) }
#[derive(Clone)]
enum BClause { Steps(Vec<BTerm>), Effects(u64), ExpSteps(Vec<BTerm>), Queries(u64), DeltaLen(Digest, u64), ErasedBits(u64), DirSteps(Digest, Vec<BTerm>) }
impl BClause {
    fn is_v3(&self) -> bool { !matches!(self, Self::Steps(_) | Self::Effects(_)) }
    fn emit(&self, o: &mut Vec<Tok>) {
        o.push(kw("budget"));
        match self {
            Self::Steps(t) => { o.extend([kw("steps"), Tok::Op(7)]); emit_bterms(t, o); } Self::Effects(n) => o.extend([kw("effects"), Tok::Op(7), Tok::N(*n)]),
            Self::ExpSteps(t) => { o.extend([kw("expected_steps"), Tok::Op(7)]); emit_bterms(t, o); } Self::Queries(n) => o.extend([kw("queries"), Tok::Op(7), Tok::N(*n)]),
            Self::DeltaLen(d, n) => o.extend([kw("len"), Tok::P(b'('), Tok::W(*d), Tok::P(b')'), Tok::Op(7), Tok::N(*n)]), Self::ErasedBits(n) => o.extend([kw("erased_bits"), Tok::Op(7), Tok::N(*n)]),
            Self::DirSteps(d, t) => { o.extend([Tok::W(*d), Tok::P(b'.'), kw("steps"), Tok::Op(7)]); emit_bterms(t, o); }
        }
    }
}
fn emit_bdim(il: bool, d: Digest, o: &mut Vec<Tok>) { if il { o.extend([kw("len"), Tok::P(b'('), Tok::W(d), Tok::P(b')')]); } else { o.push(Tok::W(d)); } }
fn emit_bterms(ts: &[BTerm], o: &mut Vec<Tok>) {
    for (i, &t) in ts.iter().enumerate() {
        if i > 0 { o.push(Tok::Op(15)); }
        match t {
            BTerm::Lin(n, d, il, a) => { let (rn, rd) = norm_urat(n, d); o.extend([Tok::N(rn), Tok::Op(18), Tok::N(rd), Tok::Op(17)]); emit_bdim(il, a, o); }
            BTerm::Quad(c, i1, d1, i2, d2) => { o.extend([Tok::N(c), Tok::Op(17)]); emit_bdim(i1, d1, o); o.push(Tok::Op(17)); emit_bdim(i2, d2, o); }
            BTerm::Log2(c, il, d) => { o.extend([Tok::N(c), Tok::Op(17), kw("log2"), Tok::P(b'(')]); emit_bdim(il, d, o); o.push(Tok::P(b')')); }
            BTerm::NLogN(n, d, i1, d1, i2, d2) => { let (rn, rd) = norm_urat(n, d); o.extend([Tok::N(rn), Tok::Op(18), Tok::N(rd), Tok::Op(17)]); emit_bdim(i1, d1, o); o.extend([Tok::Op(17), kw("log2"), Tok::P(b'(')]); emit_bdim(i2, d2, o); o.push(Tok::P(b')')); }
            BTerm::Const(c) => o.push(Tok::N(c)),
        }
    }
}
fn lower_bterms(ts: &[BTerm], pm: &HashMap<Digest, u64>, am: &HashMap<Digest, (u64, u64)>) -> Budget5 {
    let (mut ln, mut ld, mut lm, mut qm, mut cv) = (0u128, 1u128, 0u64, 0u64, 0u64);
    let dv = |il: bool, d: Digest| if il { am.get(&d).and_then(|&(a, b)| (a == b).then_some(a)) } else { pm.get(&d).copied() };
    for &t in ts {
        match t {
            BTerm::Lin(n, d, true, _) if n != 0 => { let (rn, rd) = norm_urat(n, d.max(1)); let (rn, rd) = (rn as u128, rd as u128); let g = gcd(ld, rd).max(1); let (nn, nd) = (ln * (rd / g) + rn * (ld / g), ld * (rd / g)); let g2 = gcd(nn, nd).max(1); ln = nn / g2; ld = nd / g2; }
            BTerm::Lin(n, d, false, dm) => if let Some(&c) = pm.get(&dm) { cv = cv.saturating_add(cdiv(n as u128 * c as u128, d.max(1) as u128) as u64); },
            BTerm::Quad(c, i1, d1, i2, d2) => if let (Some(a), Some(b)) = (dv(i1, d1), dv(i2, d2)) { cv = cv.saturating_add(c.saturating_mul(a).saturating_mul(b)); } else { qm = qm.saturating_add(c); },
            BTerm::Log2(c, il, dm) => if il { lm = lm.saturating_add(c); } else if let Some(&v) = pm.get(&dm) { cv = cv.saturating_add(c.saturating_mul(nlog2(v))); },
            BTerm::NLogN(n, d, i1, d1, i2, d2) => if let (Some(a), Some(b)) = (dv(i1, d1), dv(i2, d2)) { cv = cv.saturating_add(cdiv(n as u128 * a as u128 * nlog2(b) as u128, d.max(1) as u128) as u64); } else { qm = qm.saturating_add(cdiv(n as u128, d.max(1) as u128).max(1) as u64); },
            BTerm::Const(c) => cv = cv.saturating_add(c), BTerm::Lin(..) => {}
        }
    } Budget5 { ln: ln as u64, ld: (ld as u64).max(1), lm, qm, cv }.norm()
}

// 3. Compact Unified Source Normalizer
#[derive(Clone)]
enum DimM { Lit(u64), Param(Digest) }
#[derive(Clone)]
struct TyMeta { linear: bool, secret: bool, named: Option<String>, arr: Option<(DimM, DimM)>, inners: Vec<String>, is_v2: bool }
struct StructM { name: String, linear: bool, fields: Vec<TyMeta> }
struct VocabM { name: String, toks: Vec<Tok>, uses: Vec<String>, structs: Vec<StructM>, params: Vec<(Digest, u64)>, externs: Vec<(String, u64)> }
struct BlockM { tag: u64, name: String, toks: Vec<Tok>, params: Vec<(Digest, u64)>, states: Vec<(String, TyMeta)>, inputs: Vec<(String, TyMeta)>, outputs: Vec<TyMeta>, eff_tys: Vec<TyMeta>, hdr_tys: Vec<TyMeta>, effects_cnt: u64, max_emits: u64, externs: Vec<(String, u64)>, assumes_cnt: u64, has_ode: bool, min_rec: Option<u64>, has_hyper: bool, has_persist: bool, within: Option<Vec<BTerm>>, uses: Vec<(String, String)>, spawns: Vec<(String, String)>, exp_eff_empty: bool, max_hops: Option<u64>, budgets: Vec<BClause>, is_v3: bool }
struct DeployM { name: String, toks: Vec<Tok>, budgets: Vec<BClause>, is_v2_only: bool }
enum PItem { Beh(u64, Vec<Tok>), Block(usize), Deploy, Hyper(String, Vec<Tok>), Ext(String, u64, Vec<Tok>) }
struct ParsedFile { items: Vec<PItem>, blocks: Vec<BlockM>, deploys: Vec<DeployM>, strat: u64, top_params: Vec<(Digest, u64)>, top_structs: Vec<StructM>, inline_vocabs: BTreeMap<String, VocabM>, req_vocabs: Vec<String>, has_top_hyper: bool, has_v3_beh: bool, has_vocab_or_def: bool }
fn emit_dim(d: &DimM, o: &mut Vec<Tok>) { match d { DimM::Lit(v) => o.push(Tok::N(*v)), DimM::Param(h) => o.push(Tok::W(*h)) } }

struct SrcP<'a> { t: &'a [RTok], i: usize, pgt: bool, st_ok: bool, d: usize }
impl<'a> SrcP<'a> {
    fn new(t: &'a [RTok]) -> Self { Self { t, i: 0, pgt: false, st_ok: true, d: 0 } }
    fn err<T>(&self, m: &str) -> Result<T, RoundtripError> { Err(RoundtripError::Parse(format!("{m} (tok {})", self.i))) }
    fn peek(&self) -> Option<&'a RTok> { self.t.get(self.i) }
    fn semi(&mut self) { while matches!(self.peek(), Some(RTok::Semi)) { self.i += 1; } }
    fn is_w(&self, s: &str) -> bool { matches!(self.peek(), Some(RTok::W(w)) if w == s) }
    fn eat_w(&mut self, s: &str) -> bool { self.is_w(s) && { self.i += 1; true } }
    fn eat_p(&mut self, p: u8) -> bool { matches!(self.peek(), Some(RTok::P(x)) if *x == p) && { self.i += 1; true } }
    fn eat_op(&mut self, o: u8) -> bool { matches!(self.peek(), Some(RTok::Op(x)) if *x == o) && { self.i += 1; true } }
    fn exp_w(&mut self, s: &str) -> Result<(), RoundtripError> { if self.eat_w(s) { Ok(()) } else { self.err(s) } }
    fn exp_p(&mut self, p: u8) -> Result<(), RoundtripError> { if self.eat_p(p) { Ok(()) } else { self.err("punct") } }
    fn exp_op(&mut self, o: u8) -> Result<(), RoundtripError> { if self.eat_op(o) { Ok(()) } else { self.err("op") } }
    fn exp_gt(&mut self) -> Result<(), RoundtripError> { if self.pgt { self.pgt = false; Ok(()) } else { match self.peek() { Some(RTok::Op(8)) => { self.i += 1; Ok(()) } Some(RTok::Op(14)) => { self.i += 1; self.pgt = true; Ok(()) } _ => self.err(">") } } }
    fn id(&mut self) -> Result<String, RoundtripError> { if let Some(RTok::W(w)) = self.peek() { self.i += 1; Ok(w.clone()) } else { self.err("ident") } }
    fn hid(&mut self) -> Result<Digest, RoundtripError> { Ok(h(&self.id()?)) }
    fn int(&mut self) -> Result<u64, RoundtripError> { if let Some(&RTok::N(v)) = self.peek() { self.i += 1; Ok(v) } else { self.err("int") } }
    fn str_lit(&mut self) -> Result<String, RoundtripError> { if let Some(RTok::S(s)) = self.peek() { self.i += 1; Ok(s.clone()) } else { self.err("str") } }
    fn i64_lit(&mut self) -> Result<i64, RoundtripError> { if self.eat_op(16) { let v = self.int()?; Ok(if v == (i64::MAX as u64) + 1 { i64::MIN } else { -i64::try_from(v).map_err(|_| RoundtripError::Parse("i64".into()))? }) } else { i64::try_from(self.int()?).map_err(|_| RoundtripError::Parse("i64".into())) } }
    fn rat(&mut self) -> Result<(u64, u64), RoundtripError> { let n = self.i64_lit()?; let d = if self.eat_op(18) { let d = self.int()?; if d == 0 { return self.err("0den"); } d } else { 1 }; Ok(norm_rat(n, d)) }
    fn umul(&mut self, v: u64, dur: bool) -> Option<u64> {
        let s = match self.peek() { Some(RTok::W(s)) => s.as_str(), _ => return None };
        let m = if dur { match s { "ns" => 1, "us" => 1_000, "ms" => 1_000_000, "s" => 1_000_000_000, "min" => 60_000_000_000, "hours" => 3_600_000_000_000, "days" => 86_400_000_000_000, _ => return None } } else { match s { "B" => 1, "KiB" => 1024, "MiB" => 1024*1024, "GiB" => 1024*1024*1024, "TiB" => 1024u64.pow(4), _ => return None } };
        self.i += 1; Some(v.saturating_mul(m))
    }
    fn braces(&mut self, mut f: impl FnMut(&mut Self) -> Result<(), RoundtripError>) -> Result<(), RoundtripError> { self.exp_p(b'{')?; self.semi(); while !matches!(self.peek(), Some(RTok::P(b'}')) | None) { f(self)?; self.semi(); } self.exp_p(b'}') }
    fn dim(&mut self, o: &mut Vec<Tok>) -> Result<DimM, RoundtripError> { match self.peek() { Some(&RTok::N(v)) => { self.i += 1; o.push(Tok::N(v)); Ok(DimM::Lit(v)) } Some(RTok::W(_)) => { let d = self.hid()?; o.push(Tok::W(d)); Ok(DimM::Param(d)) } _ => self.err("dim") } }
    fn obrk(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { if self.eat_p(b'[') { o.push(Tok::P(b'[')); self.dim(o)?; self.exp_p(b']')?; o.push(Tok::P(b']')); } Ok(()) }
    fn p_type(&mut self, o: &mut Vec<Tok>) -> Result<TyMeta, RoundtripError> {
        self.d += 1; if self.d > MAX_DEPTH { return self.err("depth"); }
        let lin = self.eat_w("linear"); if lin { o.push(kw("linear")); }
        let (mut inners, mut named, mut arr, mut v2) = (Vec::new(), None, None, !lin);
        let add_in = |tm: TyMeta, ins: &mut Vec<String>| { if let Some(n) = tm.named { ins.push(n); } ins.extend(tm.inners); };
        let w = self.id()?;
        match w.as_str() {
            "U64"|"Bool"|"Unit" => o.push(kw(&w)), "U8"|"I64"|"Rat"|"Entropy"|"Cert" => { v2 = false; o.push(kw(&w)); }
            "Real" => { v2 = false; o.push(kw("Real")); if self.eat_p(3) { let (rn, rd) = self.rat()?; o.extend([Tok::P(3), Tok::N(rn), Tok::Op(18), Tok::N(rd)]); } }
            "Fixed" => { v2 = false; self.exp_op(6)?; let s = self.int()?; self.exp_gt()?; o.extend([kw("Fixed"), Tok::Op(6), Tok::N(s), Tok::Op(8)]); }
            "Bytes" => { v2 = false; o.push(kw("Bytes")); if self.eat_p(b'[') { o.push(Tok::P(b'[')); let lo = self.dim(o)?; o.push(Tok::P(1)); let hi = if self.eat_p(1) { self.dim(o)? } else { emit_dim(&lo, o); lo.clone() }; self.exp_p(b']')?; o.push(Tok::P(b']')); arr = Some((lo, hi)); } }
            "Array" => { o.extend([kw("Array"), Tok::Op(6)]); self.exp_op(6)?; let mut et = Vec::new(); let em = self.p_type(&mut et)?; if et != [kw("U64")] || em.linear || em.secret { v2 = false; } add_in(em, &mut inners); o.extend(et); self.exp_gt()?; self.exp_p(b'[')?; o.extend([Tok::Op(8), Tok::P(b'[')]); let lo = self.dim(o)?; o.push(Tok::P(1)); let hi = if self.eat_p(1) { self.dim(o)? } else { emit_dim(&lo, o); lo.clone() }; self.exp_p(b']')?; o.push(Tok::P(b']')); arr = Some((lo, hi)); }
            "Bitset" => { o.extend([kw("Bitset"), Tok::Op(6)]); self.exp_op(6)?; self.dim(o)?; self.exp_gt()?; o.push(Tok::Op(8)); }
            "Map" => { v2 = false; o.extend([kw("Map"), Tok::Op(6)]); self.exp_op(6)?; let k = self.p_type(o)?; self.exp_p(b',')?; o.push(Tok::P(b',')); let v = self.p_type(o)?; self.exp_gt()?; o.push(Tok::Op(8)); self.obrk(o)?; add_in(k, &mut inners); add_in(v, &mut inners); }
            "Set"|"Option"|"Dist"|"Chan" => { v2 = false; o.extend([kw(&w), Tok::Op(6)]); self.exp_op(6)?; let e = self.p_type(o)?; self.exp_gt()?; o.push(Tok::Op(8)); if w == "Set" { self.obrk(o)?; } add_in(e, &mut inners); }
            "Result" => { v2 = false; o.extend([kw("Result"), Tok::Op(6)]); self.exp_op(6)?; let ok = self.p_type(o)?; self.exp_p(b',')?; o.push(Tok::P(b',')); if self.eat_w("Reject") { o.push(kw("Reject")); } else { let e = self.p_type(o)?; add_in(e, &mut inners); } self.exp_gt()?; o.push(Tok::Op(8)); add_in(ok, &mut inners); }
            "Bag" => { v2 = false; self.exp_op(6)?; let sp = self.hid()?; self.exp_gt()?; o.extend([kw("Bag"), Tok::Op(6), Tok::W(sp), Tok::Op(8)]); self.obrk(o)?; }
            "Spec" => { v2 = false; o.push(kw("Spec")); if self.eat_op(6) { let l = self.int()?; self.exp_gt()?; o.extend([Tok::Op(6), Tok::N(l), Tok::Op(8)]); } }
            other => { v2 = false; named = Some(other.to_string()); o.push(Tok::W(h(other))); }
        }
        let secret = if self.eat_w("secret") { o.push(kw("secret")); v2 = false; true } else { let _ = self.eat_w("public"); false };
        self.d -= 1; Ok(TyMeta { linear: lin, secret, named, arr, inners, is_v2: v2 })
    }
    fn p_vdecl(&mut self, o: &mut Vec<Tok>) -> Result<(String, TyMeta), RoundtripError> { let n = self.id()?; self.exp_p(b':')?; o.extend([Tok::W(h(&n)), Tok::P(b':')]); Ok((n, self.p_type(o)?)) }
    fn p_plist(&mut self, o: &mut Vec<Tok>) -> Result<Vec<TyMeta>, RoundtripError> { let mut ts = Vec::new(); while !matches!(self.peek(), Some(RTok::P(b')')) | None) { if !ts.is_empty() { o.push(Tok::P(b',')); } ts.push(self.p_vdecl(o)?.1); if !self.eat_p(b',') { break; } } Ok(ts) }
    fn p_ilist(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { let mut f = true; while !matches!(self.peek(), Some(RTok::P(b')')) | None) { if !f { o.push(Tok::P(b',')); } f = false; o.push(Tok::W(self.hid()?)); if !self.eat_p(b',') { break; } } Ok(()) }
    fn p_expr(&mut self) -> Result<CExpr, RoundtripError> { self.d += 1; if self.d > MAX_DEPTH { return self.err("depth"); } let r = self.p_bin(1); self.d -= 1; r }
    fn p_expr_st(&mut self, ok: bool) -> Result<CExpr, RoundtripError> { let pr = self.st_ok; self.st_ok = ok; let r = self.p_expr(); self.st_ok = pr; r }
    fn p_bin(&mut self, min_p: u8) -> Result<CExpr, RoundtripError> {
        let mut l = self.p_unary()?;
        while let Some(&RTok::Op(op)) = self.peek() { let (p, ra) = bin_prec(op); if p < min_p { break; } self.i += 1; l = CExpr::Bin(op, Box::new(l), Box::new(self.p_bin(if ra { p } else { p + 1 })?)); if p == 5 && matches!(self.peek(), Some(&RTok::Op(4..=9))) { return self.err("chained cmp"); } }
        Ok(l)
    }
    fn p_unary(&mut self) -> Result<CExpr, RoundtripError> {
        if self.eat_p(b'!') { return Ok(CExpr::Un(b'!', Box::new(self.p_unary()?))); }
        if self.eat_op(16) { return Ok(CExpr::Un(b'-', Box::new(self.p_unary()?))); }
        if self.eat_p(b'~') { return Ok(CExpr::Un(b'~', Box::new(self.p_unary()?))); }
        if self.is_w("forall") || self.is_w("exists") {
            let fa = self.eat_w("forall"); if !fa { self.exp_w("exists")?; } let v0 = self.hid()?;
            if self.eat_p(b':') { let mut t0 = Vec::new(); self.p_type(&mut t0)?; let mut bs = vec![(v0, t0)]; while self.eat_p(b',') { let v = self.hid()?; self.exp_p(b':')?; let mut tt = Vec::new(); self.p_type(&mut tt)?; bs.push((v, tt)); } self.exp_p(b':')?; return Ok(CExpr::QTyped(fa, bs, Box::new(self.p_expr()?))); }
            self.exp_w("in")?; let lo = self.p_expr()?; self.exp_p(1)?; let hi = self.p_expr()?; self.exp_p(b':')?; return Ok(CExpr::Quant(fa, v0, Box::new(lo), Box::new(hi), Box::new(self.p_expr()?)));
        }
        if self.eat_w("if") { let c = self.p_expr()?; self.exp_w("then")?; let t = self.p_expr()?; self.exp_w("else")?; return Ok(CExpr::Ite(Box::new(c), Box::new(t), Box::new(self.p_expr()?))); }
        if self.eat_w("let") { let v = self.hid()?; self.exp_p(b'=')?; let val = self.p_expr()?; self.exp_w("in")?; return Ok(CExpr::Let(v, Box::new(val), Box::new(self.p_expr()?))); }
        let mut e = self.p_atom()?;
        loop { if self.eat_p(b'.') { e = CExpr::Field(Box::new(e), self.hid()?); } else if self.eat_p(b'[') { let ix = self.p_expr_st(true)?; self.exp_p(b']')?; e = CExpr::Index(Box::new(e), Box::new(ix)); } else { break; } } Ok(e)
    }
    fn p_elist(&mut self, cl: u8) -> Result<Vec<CExpr>, RoundtripError> { let mut out = Vec::new(); while !matches!(self.peek(), Some(RTok::P(x)) if *x == cl) && self.peek().is_some() { out.push(self.p_expr_st(true)?); if !self.eat_p(b',') { break; } } Ok(out) }
    fn p_atom(&mut self) -> Result<CExpr, RoundtripError> {
        match self.peek() {
            Some(&RTok::N(v)) => { self.i += 1; Ok(CExpr::Int(v)) }
            Some(RTok::P(b'(')) => { self.i += 1; if self.eat_p(b')') { return Ok(CExpr::Unit); } let e = self.p_expr_st(true)?; self.exp_p(b')')?; Ok(e) }
            Some(RTok::P(b'[')) => { self.i += 1; let es = self.p_elist(b']')?; self.exp_p(b']')?; Ok(CExpr::Arr(es)) }
            Some(RTok::W(_)) => {
                let w = self.id()?;
                match w.as_str() {
                    "true" => Ok(CExpr::Bool(true)), "false" => Ok(CExpr::Bool(false)), "emp" => Ok(CExpr::Emp),
                    "new" => { self.exp_w("Chan")?; self.exp_op(6)?; let mut t = Vec::new(); self.p_type(&mut t)?; self.exp_gt()?; Ok(CExpr::Chan(t)) }
                    "Dist" if matches!(self.peek(), Some(RTok::P(b'('))) => { self.i += 1; let t = self.p_expr()?; self.exp_w("over")?; let os = self.p_elist(b')')?; self.exp_p(b')')?; Ok(CExpr::Dist(Box::new(t), os)) }
                    "do" if matches!(self.peek(), Some(RTok::P(b'('))) => { self.i += 1; let a = self.hid()?; let (r, v) = if self.eat_p(b',') { (Some(a), self.hid()?) } else { (None, a) }; self.exp_p(b'=')?; let val = self.p_expr()?; self.exp_p(b')')?; Ok(CExpr::Do(r, v, Box::new(val))) }
                    "sum"|"count" if matches!(self.peek(), Some(RTok::P(b'('))) && matches!(self.t.get(self.i + 2), Some(RTok::W(s)) if s == "in") => { self.i += 1; let v = self.hid()?; self.exp_w("in")?; let lo = self.p_expr()?; self.exp_p(1)?; let hi = self.p_expr()?; self.exp_p(b':')?; let bd = self.p_expr()?; self.exp_p(b')')?; Ok(CExpr::Range(h(&w), v, Box::new(lo), Box::new(hi), Box::new(bd))) }
                    _ => {
                        let wd = h(&w);
                        if self.eat_p(2) { let va = self.hid()?; let a = if self.eat_p(b'(') { let a = self.p_elist(b')')?; self.exp_p(b')')?; a } else { Vec::new() }; Ok(CExpr::EnumV(wd, va, a)) }
                        else if self.st_ok && self.eat_p(b'{') { let mut fs = Vec::new(); while !matches!(self.peek(), Some(RTok::P(b'}')) | None) { let k = self.hid()?; self.exp_p(b':')?; fs.push((k, self.p_expr_st(true)?)); if !self.eat_p(b',') { break; } } self.exp_p(b'}')?; Ok(CExpr::Struct(wd, fs)) }
                        else if self.eat_p(b'(') { let a = self.p_elist(b')')?; self.exp_p(b')')?; Ok(CExpr::Call(wd, a)) } else { Ok(CExpr::Var(wd)) }
                    }
                }
            } _ => self.err("expr"),
        }
    }
    fn p_lval(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.push(Tok::W(self.hid()?)); loop { if self.eat_p(b'.') { o.extend([Tok::P(b'.'), Tok::W(self.hid()?)]); } else if self.eat_p(b'[') { let ix = self.p_expr_st(true)?; o.push(Tok::P(b'[')); emit_cexpr(&ix, o); o.push(Tok::P(b']')); self.exp_p(b']')?; } else { break; } } Ok(()) }
    fn p_hstmts(&mut self, o: &mut Vec<Tok>, hp: &mut bool, em: &mut u64, v3: &mut bool, ch: bool) -> Result<(), RoundtripError> { o.push(Tok::P(b'{')); self.braces(|p| p.p_hstmt(o, hp, em, v3, ch))?; o.push(Tok::P(b'}')); Ok(()) }
    fn p_hstmt(&mut self, o: &mut Vec<Tok>, hp: &mut bool, em: &mut u64, v3: &mut bool, ch: bool) -> Result<(), RoundtripError> {
        if self.eat_w("label") { self.str_lit()?; }
        else if self.eat_w("require") { let e = self.p_expr()?; o.push(kw("require")); emit_cexpr(&e, o); }
        else if self.eat_w("ensure") { *v3 = true; let e = self.p_expr()?; o.push(kw("ensure")); emit_cexpr(&e, o); }
        else if self.eat_w("let") { *v3 = true; let n = self.hid()?; self.exp_p(b'=')?; let v = self.p_expr()?; o.extend([kw("let"), Tok::W(n), Tok::P(b'=')]); emit_cexpr(&v, o); }
        else if self.eat_w("next") { o.push(kw("next")); self.p_lval(o)?; self.exp_p(b'=')?; o.push(Tok::P(b'=')); let v = self.p_expr()?; emit_cexpr(&v, o); }
        else if self.eat_w("emit") { *em += 1; let pt = self.hid()?; self.exp_p(b'(')?; let a = self.p_elist(b')')?; self.exp_p(b')')?; o.extend([kw("emit"), Tok::W(pt), Tok::P(b'(')]); emit_csv(&a, o); o.push(Tok::P(b')')); }
        else if ch && self.eat_w("reply") { let e = self.p_expr()?; o.push(kw("reply")); emit_cexpr(&e, o); } else if ch { return self.err("chunk stmt"); }
        else if self.eat_w("pick") { let v = self.hid()?; self.exp_w("in")?; let lo = self.p_expr()?; self.exp_p(1)?; let hi = self.p_expr()?; self.exp_w("where")?; let pr = self.p_expr()?; let tie = if self.eat_w("tie") { self.id()? } else { "any".into() }; o.extend([kw("pick"), Tok::W(v), kw("in")]); emit_cexpr(&lo, o); o.push(Tok::P(1)); emit_cexpr(&hi, o); o.push(kw("where")); emit_cexpr(&pr, o); o.extend([kw("tie"), kw(&tie)]); }
        else if self.eat_w("declassify") { *v3 = true; let e = self.p_expr()?; o.push(kw("declassify")); emit_cexpr(&e, o); let to = if self.eat_w("to") { Some(self.hid()?) } else { None }; opt_w(o, "to", to); if self.eat_w("when") { o.push(kw("when")); let w = self.p_expr()?; emit_cexpr(&w, o); } }
        else if self.eat_w("persist_barrier") { *v3 = true; *hp = true; o.push(kw("persist_barrier")); }
        else if self.eat_w("if") { *v3 = true; let c = self.p_expr_st(false)?; o.push(kw("if")); emit_cexpr(&c, o); self.p_hstmts(o, hp, em, v3, false)?; if self.eat_w("else") { o.push(kw("else")); if self.is_w("if") { o.push(Tok::P(b'{')); self.p_hstmt(o, hp, em, v3, false)?; o.push(Tok::P(b'}')); } else { self.p_hstmts(o, hp, em, v3, false)?; } } }
        else if self.eat_w("reply") { o.push(kw("reply")); if self.eat_w("reject") { o.push(kw("reject")); } else { self.exp_w("ok")?; self.exp_p(b'(')?; let e = if self.eat_p(b')') { CExpr::Unit } else { let v = self.p_expr_st(true)?; self.exp_p(b')')?; v }; o.extend([kw("ok"), Tok::P(b'(')]); emit_cexpr(&e, o); o.push(Tok::P(b')')); } }
        else { return self.err("hstmt"); } Ok(())
    }
    fn p_uv(&mut self, o: &mut Vec<Tok>, reqs: &mut Vec<String>) -> Result<(), RoundtripError> { self.exp_w("use")?; self.exp_w("vocab")?; let n = self.id()?; reqs.push(n.clone()); o.extend([kw("use"), kw("vocab"), Tok::W(h(&n))]); if self.eat_w("as") { o.extend([kw("as"), Tok::W(self.hid()?)]); } Ok(()) }
    fn p_param(&mut self, o: &mut Vec<Tok>, pm: &mut HashMap<Digest, u64>) -> Result<(Digest, Option<u64>, bool), RoundtripError> { self.exp_w("param")?; let d = self.hid()?; self.exp_p(b':')?; let mut tt = Vec::new(); self.p_type(&mut tt)?; self.exp_p(b'=')?; let e = self.p_expr()?; o.extend([kw("param"), Tok::W(d), Tok::P(b':')]); o.extend(tt.iter().cloned()); o.push(Tok::P(b'=')); emit_cexpr(&e, o); let u = tt == [kw("U64")]; let v = if u { eval_u64(&e, pm) } else { None }; if let Some(val) = v { pm.insert(d, val); } Ok((d, v, u && matches!(e, CExpr::Int(_)))) }
    fn p_struct(&mut self, o: &mut Vec<Tok>) -> Result<StructM, RoundtripError> { let lin = self.eat_w("linear"); self.exp_w("struct")?; let n = self.id()?; if lin { o.push(kw("linear")); } o.extend([kw("struct"), Tok::W(h(&n)), Tok::P(b'{')]); let mut fs = Vec::new(); self.braces(|p| { if !fs.is_empty() { o.push(Tok::P(b',')); } fs.push(p.p_vdecl(o)?.1); let _ = p.eat_p(b','); Ok(()) })?; o.push(Tok::P(b'}')); Ok(StructM { name: n, linear: lin, fields: fs }) }
    fn p_enum(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { self.exp_w("enum")?; o.extend([kw("enum"), Tok::W(self.hid()?), Tok::P(b'{')]); let mut f = true; self.braces(|p| { if !f { o.push(Tok::P(b',')); } f = false; o.push(Tok::W(p.hid()?)); if p.eat_p(b'(') { let (mut f2, mut pt) = (true, Vec::new()); while !matches!(p.peek(), Some(RTok::P(b')')) | None) { if !f2 { pt.push(Tok::P(b',')); } f2 = false; p.p_type(&mut pt)?; if !p.eat_p(b',') { break; } } p.exp_p(b')')?; if !pt.is_empty() { o.push(Tok::P(b'(')); o.extend(pt); o.push(Tok::P(b')')); } } let _ = p.eat_p(b','); Ok(()) })?; o.push(Tok::P(b'}')); Ok(()) }
    fn p_def(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { self.exp_w("def")?; o.extend([kw("def"), Tok::W(self.hid()?), Tok::P(b'(')]); self.exp_p(b'(')?; self.p_plist(o)?; self.exp_p(b')')?; self.exp_op(1)?; o.extend([Tok::P(b')'), Tok::Op(1)]); self.p_type(o)?; self.exp_p(b'=')?; o.push(Tok::P(b'=')); let b = self.p_expr()?; emit_cexpr(&b, o); Ok(()) }
    fn p_ind(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { self.exp_w("inductive")?; o.extend([kw("inductive"), Tok::W(self.hid()?), Tok::P(b'(')]); self.exp_p(b'(')?; self.p_plist(o)?; self.exp_p(b')')?; o.extend([Tok::P(b')'), Tok::P(b'{')]); self.braces(|p| { if p.eat_w("label") { p.str_lit()?; } else { p.exp_w("case")?; let c = p.hid()?; p.exp_p(b':')?; let e = p.p_expr()?; o.extend([kw("case"), Tok::W(c), Tok::P(b':')]); emit_cexpr(&e, o); } Ok(()) })?; o.push(Tok::P(b'}')); Ok(()) }
    fn p_assume(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { self.exp_w("assume")?; if matches!(self.peek(), Some(RTok::S(_))) { self.str_lit()?; self.exp_p(b':')?; } let e = self.p_expr()?; o.push(kw("assume")); emit_cexpr(&e, o); Ok(()) }
    fn p_eff(&mut self, o: &mut Vec<Tok>) -> Result<Vec<TyMeta>, RoundtripError> { self.exp_w("effect")?; o.extend([kw("effect"), Tok::W(self.hid()?), Tok::P(b'(')]); self.exp_p(b'(')?; let ts = self.p_plist(o)?; self.exp_p(b')')?; o.push(Tok::P(b')')); Ok(ts) }
    fn p_ext(&mut self, o: &mut Vec<Tok>) -> Result<(String, u64), RoundtripError> { self.exp_w("extern")?; self.exp_w("port")?; let n = self.id()?; let (mut ef, mut ev, mut as_, mut ac) = (Vec::new(), Vec::new(), Vec::new(), 0); self.braces(|p| { if p.eat_w("label") { p.str_lit()?; } else if p.is_w("effect") { p.p_eff(&mut ef)?; } else if p.eat_w("event") { ev.extend([kw("event"), Tok::W(p.hid()?), Tok::P(b'(')]); p.exp_p(b'(')?; p.p_plist(&mut ev)?; p.exp_p(b')')?; ev.push(Tok::P(b')')); } else if p.is_w("assume") { p.p_assume(&mut as_)?; ac += 1; } else { return p.err("extern port"); } Ok(()) })?; o.extend([kw("extern"), kw("port"), Tok::W(h(&n)), Tok::P(b'{')]); o.extend(ef); o.extend(ev); o.extend(as_); o.push(Tok::P(b'}')); Ok((n, ac)) }
    fn p_state(&mut self, o: &mut Vec<Tok>) -> Result<(String, TyMeta, bool), RoundtripError> { self.exp_w("state")?; let d = if self.eat_w("durable") { "durable" } else { self.exp_w("ephemeral")?; "ephemeral" }; let n = self.id()?; self.exp_p(b':')?; o.extend([kw("state"), kw(d), Tok::W(h(&n)), Tok::P(b':')]); let tm = self.p_type(o)?; let mut v2 = tm.is_v2; if self.eat_p(b'=') { let e = self.p_expr()?; o.push(Tok::P(b'=')); emit_cexpr(&e, o); let ao = tm.arr.is_some() && matches!(&e, CExpr::Arr(es) if es.iter().all(is_v2_expr)); if !is_v2_expr(&e) && !ao { v2 = false; } } Ok((n, tm, v2)) }
    fn p_hbody(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { if self.eat_w("forall") { let r1 = self.hid()?; self.exp_p(b',')?; let r2 = self.hid()?; self.exp_p(b':')?; let e = self.p_expr()?; o.extend([kw("forall"), Tok::W(r1), Tok::P(b','), Tok::W(r2), Tok::P(b':')]); emit_cexpr(&e, o); } else if self.eat_w("constant_time") { o.push(kw("constant_time")); } else if self.eat_w("diff_private") { self.exp_p(b'(')?; let (rn, rd) = self.rat()?; self.exp_p(b')')?; o.extend([kw("diff_private"), Tok::P(b'('), Tok::N(rn), Tok::Op(18), Tok::N(rd), Tok::P(b')')]); } else { return self.err("hyper"); } Ok(()) }
    fn p_bdim(&mut self) -> Result<(bool, Digest), RoundtripError> { if self.eat_w("len") { self.exp_p(b'(')?; let a = self.hid()?; self.exp_p(b')')?; Ok((true, a)) } else { Ok((false, self.hid()?)) } }
    fn p_bexpr(&mut self) -> Result<Vec<BTerm>, RoundtripError> {
        let mut ts = Vec::new();
        loop {
            let n = self.int()?;
            let t = if self.eat_op(18) || self.eat_op(17) {
                let div = matches!(self.t[self.i - 1], RTok::Op(18));
                let d = if div { let d = self.int()?; if d == 0 { return self.err("0den"); } self.exp_op(17)?; d } else { 1 };
                if !div && self.eat_w("log2") { self.exp_p(b'(')?; let (il, dm) = self.p_bdim()?; self.exp_p(b')')?; BTerm::Log2(n, il, dm) }
                else { let (i1, d1) = self.p_bdim()?; if self.eat_op(17) { if self.eat_w("log2") { self.exp_p(b'(')?; let (i2, d2) = self.p_bdim()?; self.exp_p(b')')?; BTerm::NLogN(n, d, i1, d1, i2, d2) } else { let (i2, d2) = self.p_bdim()?; BTerm::Quad(n / d, i1, d1, i2, d2) } } else { BTerm::Lin(n, d, i1, d1) } }
            } else { BTerm::Const(n) };
            ts.push(t); if !self.eat_op(15) { break; }
        } Ok(ts)
    }
    fn p_budget(&mut self) -> Result<BClause, RoundtripError> {
        self.exp_w("budget")?;
        if self.eat_w("steps") { self.exp_op(7)?; Ok(BClause::Steps(self.p_bexpr()?)) } else if self.eat_w("effects") { self.exp_op(7)?; Ok(BClause::Effects(self.int()?)) }
        else if self.eat_w("expected_steps") { self.exp_op(7)?; Ok(BClause::ExpSteps(self.p_bexpr()?)) } else if self.eat_w("queries") { self.exp_op(7)?; Ok(BClause::Queries(self.int()?)) }
        else if self.eat_w("erased_bits") { self.exp_op(7)?; Ok(BClause::ErasedBits(self.int()?)) } else if self.eat_w("len") { self.exp_p(b'(')?; let a = self.hid()?; self.exp_p(b')')?; self.exp_op(7)?; Ok(BClause::DeltaLen(a, self.int()?)) }
        else { let d = self.hid()?; self.exp_p(b'.')?; self.exp_w("steps")?; self.exp_op(7)?; Ok(BClause::DirSteps(d, self.p_bexpr()?)) }
    }
    fn p_topts(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        let mut f = true;
        while !matches!(self.peek(), Some(RTok::P(b')')) | None) {
            if !f { o.push(Tok::P(b',')); } f = false; let k = self.hid()?; self.exp_p(b'=')?; o.extend([Tok::W(k), Tok::P(b'=')]);
            match self.peek() {
                Some(RTok::S(_)) => o.push(Tok::S(h(&self.str_lit()?))), Some(RTok::W(w)) if w == "true" || w == "false" => o.push(kw(&self.id()?)),
                Some(RTok::Op(16)) => o.extend([kw("i64"), Tok::N(self.i64_lit()? as u64)]),
                Some(&RTok::N(v)) => { self.i += 1; if let Some(ns) = self.umul(v, true) { o.extend([kw("ns"), Tok::N(ns)]); } else if let Some(bs) = self.umul(v, false) { o.extend([kw("B"), Tok::N(bs)]); } else { o.extend([kw("i64"), Tok::N(v)]); } }
                Some(RTok::W(_)) => o.extend([kw("id"), Tok::W(self.hid()?)]), _ => return self.err("topt"),
            }
            if !self.eat_p(b',') { break; }
        } Ok(())
    }
    fn p_target(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { self.exp_w("target")?; self.exp_p(b'(')?; o.extend([kw("target"), Tok::P(b'('), Tok::W(self.hid()?)]); if self.eat_p(b',') { let mut ot = Vec::new(); self.p_topts(&mut ot)?; if !ot.is_empty() { o.push(Tok::P(b',')); o.extend(ot); } } self.exp_p(b')')?; o.push(Tok::P(b')')); Ok(()) }
    fn p_vocab(&mut self) -> Result<VocabM, RoundtripError> {
        self.exp_w("vocab")?; let name = self.id()?; let (mut toks, mut uses, mut structs, mut params, mut externs, mut pm) = (vec![kw("vocab"), Tok::W(h(&name)), Tok::P(b'{')], Vec::new(), Vec::new(), Vec::new(), Vec::new(), HashMap::new());
        self.braces(|p| { if p.eat_w("label") { p.str_lit()?; } else if p.is_w("use") { p.p_uv(&mut toks, &mut uses)?; } else if p.is_w("param") { let (d, v, _) = p.p_param(&mut toks, &mut pm)?; if let Some(val) = v { params.push((d, val)); } } else if p.is_w("linear") || p.is_w("struct") { structs.push(p.p_struct(&mut toks)?); } else if p.is_w("enum") { p.p_enum(&mut toks)?; } else if p.is_w("def") { p.p_def(&mut toks)?; } else if p.is_w("inductive") { p.p_ind(&mut toks)?; } else if p.is_w("extern") { externs.push(p.p_ext(&mut toks)?); } else if p.is_w("assume") { p.p_assume(&mut toks)?; } else if p.eat_w("invariant") { let e = p.p_expr()?; toks.push(kw("invariant")); emit_cexpr(&e, &mut toks); } else { return p.err("vocab item"); } Ok(()) })?;
        toks.push(Tok::P(b'}')); Ok(VocabM { name, toks, uses, structs, params, externs })
    }
    fn p_handler(&mut self, o: &mut Vec<Tok>, hp: &mut bool, me: &mut u64, v3: &mut bool) -> Result<Vec<TyMeta>, RoundtripError> {
        self.exp_w("on")?; o.extend([kw("on"), Tok::W(self.hid()?), Tok::P(b'(')]); self.exp_p(b'(')?; let mut ts = self.p_plist(o)?; self.exp_p(b')')?; self.exp_op(1)?; self.exp_w("Result")?; self.exp_op(6)?;
        o.extend([Tok::P(b')'), Tok::Op(1), kw("Result"), Tok::Op(6)]); ts.push(self.p_type(o)?); self.exp_p(b',')?; self.exp_w("Reject")?; self.exp_gt()?; o.extend([Tok::P(b','), kw("Reject"), Tok::Op(8)]);
        let mut em = 0; self.p_hstmts(o, hp, &mut em, v3, false)?; *me = (*me).max(em); Ok(ts)
    }
    fn p_block(&mut self, tag: u64, is_async: bool, base_p: &HashMap<Digest, u64>, reqs: &mut Vec<String>) -> Result<BlockM, RoundtripError> {
        let name = self.id()?; let mut head = Vec::new(); if is_async { head.push(kw("async")); }
        head.extend([kw(match tag { 3 => "spec", 4 => "machine", 5 => "stream", 6 => "relate", 7 => "compose", 8 => "crn", _ => "protocol" }), Tok::W(h(&name))]);
        let (mut inputs, mut outputs) = (Vec::new(), Vec::new());
        if tag == 6 { self.exp_p(b'(')?; head.push(Tok::P(b'(')); inputs.push(self.p_vdecl(&mut head)?); self.exp_p(b',')?; head.push(Tok::P(b',')); inputs.push(self.p_vdecl(&mut head)?); self.exp_p(b')')?; head.push(Tok::P(b')')); }
        head.push(Tok::P(b'{'));
        let mut s: [Vec<Tok>; 20] = std::array::from_fn(|_| Vec::new());
        let mut bm = BlockM { tag, name, toks: Vec::new(), params: Vec::new(), states: Vec::new(), inputs, outputs: Vec::new(), eff_tys: Vec::new(), hdr_tys: Vec::new(), effects_cnt: 0, max_emits: 0, externs: Vec::new(), assumes_cnt: 0, has_ode: false, min_rec: None, has_hyper: false, has_persist: false, within: None, uses: Vec::new(), spawns: Vec::new(), exp_eff_empty: true, max_hops: None, budgets: Vec::new(), is_v3: is_async || !matches!(tag, 3|4|7) };
        let (mut tie, mut fm, mut nm, mut pm) = ("any".to_string(), None, None, base_p.clone());
        self.braces(|p| {
            if p.eat_w("label") { p.str_lit()?; }
            else if p.is_w("use") && (tag != 7 || matches!(p.t.get(p.i + 1), Some(RTok::W(w)) if w == "vocab")) { bm.is_v3 = true; p.p_uv(&mut s[0], reqs)?; }
            else if tag == 7 && p.eat_w("use") { let al = p.id()?; p.exp_p(b':')?; let m = p.id()?; s[1].extend([kw("use"), Tok::W(h(&al))]); bm.uses.push((al, m)); }
            else if p.is_w("param") { let (d, v, v2) = p.p_param(&mut s[1], &mut pm)?; bm.is_v3 |= !v2 || tag == 3; if let Some(val) = v { bm.params.push((d, val)); } }
            else if p.is_w("enum") { p.p_enum(&mut s[2])?; } else if p.eat_w("role") { s[2].extend([kw("role"), Tok::W(p.hid()?)]); }
            else if p.eat_w("principal") { bm.is_v3 = true; s[2].extend([kw("principal"), Tok::W(p.hid()?)]); p.obrk(&mut s[2])?; }
            else if p.eat_w("population") { let n = p.hid()?; p.exp_p(b':')?; p.exp_w("Bag")?; p.exp_op(6)?; let sp = p.hid()?; p.exp_gt()?; s[3].extend([kw("population"), Tok::W(n), Tok::P(b':'), kw("Bag"), Tok::Op(6), Tok::W(sp), Tok::Op(8)]); p.obrk(&mut s[3])?; }
            else if p.eat_w("channel") { bm.is_v3 = true; let cn = p.hid()?; p.exp_p(b':')?; let ac = p.eat_w("async"); p.exp_w("Chan")?; p.exp_op(6)?; s[3].extend([kw("channel"), Tok::W(cn), Tok::P(b':')]); if ac { s[3].push(kw("async")); } s[3].extend([kw("Chan"), Tok::Op(6)]); p.p_type(&mut s[3])?; p.exp_gt()?; s[3].push(Tok::Op(8)); while matches!(p.peek(), Some(RTok::W(w)) if matches!(w.as_str(), "lossy"|"duplicating"|"reordering"|"reliable")) { s[3].push(kw(&p.id()?)); } }
            else if p.eat_w("new") { bm.is_v3 = true; let cn = p.hid()?; p.exp_p(b':')?; p.exp_w("Chan")?; p.exp_op(6)?; s[4].extend([kw("new"), Tok::W(cn), Tok::P(b':'), kw("Chan"), Tok::Op(6)]); p.p_type(&mut s[4])?; p.exp_gt()?; s[4].push(Tok::Op(8)); }
            else if p.is_w("state") { let (n, tm, v2) = p.p_state(&mut s[4])?; bm.is_v3 |= !v2; bm.states.push((n, tm)); }
            else if p.eat_w("input") { s[5].push(kw("input")); let (n, tm) = p.p_vdecl(&mut s[5])?; bm.is_v3 |= !tm.is_v2; bm.inputs.push((n, tm)); }
            else if p.eat_w("spawn") { bm.is_v3 = true; let al = p.id()?; p.exp_p(b':')?; let m = p.id()?; p.exp_p(b'(')?; let a = p.p_elist(b')')?; p.exp_p(b')')?; s[5].extend([kw("spawn"), Tok::W(h(&al)), Tok::P(b':'), Tok::W(h(&m)), Tok::P(b'(')]); emit_csv(&a, &mut s[5]); s[5].push(Tok::P(b')')); bm.spawns.push((al, m)); }
            else if p.eat_w("entropy") { bm.is_v3 = true; let n = p.hid()?; p.exp_p(b':')?; p.exp_w("Entropy")?; s[6].extend([kw("entropy"), Tok::W(n), Tok::P(b':'), kw("Entropy")]); p.obrk(&mut s[6])?; }
            else if p.eat_w("fault_model") { bm.is_v3 = true; fm = Some(p.hid()?); } else if p.eat_w("network_model") { bm.is_v3 = true; nm = Some(p.hid()?); }
            else if p.eat_w("output") { s[7].push(kw("output")); let (_, tm) = p.p_vdecl(&mut s[7])?; bm.is_v3 |= !tm.is_v2; outputs.push(tm); }
            else if p.is_w("effect") { bm.effects_cnt += 1; let ts = p.p_eff(&mut s[8])?; bm.is_v3 |= ts.iter().any(|t| !t.is_v2); bm.eff_tys.extend(ts); }
            else if p.eat_w("at_most") { bm.is_v3 = true; let f = p.int()?; p.exp_w("of")?; let t = p.int()?; p.exp_w("faulty")?; s[8].extend([kw("at_most"), Tok::N(f), kw("of"), Tok::N(t)]); if p.eat_w("among") { s[8].extend([kw("among"), Tok::W(p.hid()?)]); } }
            else if p.is_w("extern") { bm.is_v3 = true; bm.externs.push(p.p_ext(&mut s[9])?); }
            else if p.eat_w("route") { let sa = p.hid()?; p.exp_p(b'.')?; let se = p.hid()?; p.exp_p(b'(')?; s[9].extend([kw("route"), Tok::W(sa), Tok::P(b'.'), Tok::W(se), Tok::P(b'(')]); p.p_ilist(&mut s[9])?; p.exp_p(b')')?; p.exp_op(1)?; let da = p.hid()?; p.exp_p(b'.')?; let dh = p.hid()?; p.exp_p(b'(')?; s[9].extend([Tok::P(b')'), Tok::Op(1), Tok::W(da), Tok::P(b'.'), Tok::W(dh), Tok::P(b'(')]); p.p_ilist(&mut s[9])?; p.exp_p(b')')?; s[9].push(Tok::P(b')')); }
            else if p.is_w("assume") { bm.is_v3 = true; bm.assumes_cnt += 1; p.p_assume(&mut s[10])?; }
            else if p.eat_w("expose") { if p.eat_w("on") { let hn = p.hid()?; p.exp_p(b'(')?; s[10].extend([kw("expose"), kw("on"), Tok::W(hn), Tok::P(b'(')]); bm.is_v3 |= p.p_plist(&mut s[10])?.iter().any(|t| !t.is_v2); p.exp_p(b')')?; p.exp_op(1)?; let da = p.hid()?; p.exp_p(b'.')?; let dh = p.hid()?; p.exp_p(b'(')?; s[10].extend([Tok::P(b')'), Tok::Op(1), Tok::W(da), Tok::P(b'.'), Tok::W(dh), Tok::P(b'(')]); p.p_ilist(&mut s[10])?; p.exp_p(b')')?; s[10].push(Tok::P(b')')); } else { p.exp_w("effect")?; let sa = p.hid()?; p.exp_p(b'.')?; let se = p.id()?; let ex = if p.eat_w("as") { p.id()? } else { se.clone() }; bm.exp_eff_empty = false; s[11].extend([kw("expose"), kw("effect"), Tok::W(sa), Tok::P(b'.'), Tok::W(h(&se)), kw("as"), Tok::W(h(&ex))]); } }
            else if p.eat_w("ode") { bm.is_v3 = true; bm.has_ode = true; p.exp_w("d")?; p.exp_p(b'(')?; let v = p.hid()?; p.exp_p(b')')?; p.exp_op(18)?; p.exp_w("dt")?; p.exp_op(4)?; let r = p.p_expr()?; s[11].extend([kw("ode"), Tok::W(v), Tok::Op(4)]); emit_cexpr(&r, &mut s[11]); }
            else if p.eat_w("recover") { bm.is_v3 = true; p.exp_w("within")?; let st = p.int()?; p.exp_w("steps")?; bm.min_rec = Some(bm.min_rec.map_or(st, |c| c.min(st))); s[12].extend([kw("recover"), Tok::N(st)]); if p.eat_w("via") { let vn = p.hid()?; p.exp_p(b'(')?; p.exp_p(b')')?; s[12].extend([kw("via"), Tok::W(vn)]); } }
            else if p.eat_w("utility") { bm.is_v3 = true; s[12].extend([kw("utility"), Tok::W(p.hid()?), Tok::P(b'(')]); if p.eat_p(b'(') { p.p_plist(&mut s[12])?; p.exp_p(b')')?; } p.exp_p(b'=')?; s[12].extend([Tok::P(b')'), Tok::P(b'=')]); let e = p.p_expr()?; emit_cexpr(&e, &mut s[12]); }
            else if p.eat_w("rule") { let rn = p.hid()?; p.exp_p(b':')?; s[13].extend([kw("rule"), Tok::W(rn), Tok::P(b':'), Tok::W(p.hid()?)]); while p.eat_op(15) { s[13].extend([Tok::Op(15), Tok::W(p.hid()?)]); } p.exp_op(1)?; s[13].extend([Tok::Op(1), Tok::W(p.hid()?)]); while p.eat_op(15) { s[13].extend([Tok::Op(15), Tok::W(p.hid()?)]); } p.exp_w("rate")?; let (num, den) = p.rat()?; s[13].extend([kw("rate"), Tok::N(num), Tok::Op(18), Tok::N(den)]); }
            else if p.eat_w("refines") { bm.is_v3 = true; s[14].extend([kw("refines"), Tok::W(p.hid()?)]); }
            else if p.eat_w("invariant") { let e = p.p_expr()?; bm.is_v3 |= !is_v2_expr(&e); let sl = if tag == 7 { 15 } else { 14 }; s[sl].push(kw("invariant")); emit_cexpr(&e, &mut s[sl]); }
            else if p.eat_w("require") { let e = p.p_expr()?; bm.is_v3 |= !is_v2_expr(&e); s[15].push(kw("require")); emit_cexpr(&e, &mut s[15]); }
            else if p.eat_w("ensure") { if tag == 7 { bm.is_v3 = true; s[13].push(kw("ensure")); if p.eat_w("incentive_compatible") { p.exp_p(b'(')?; s[13].extend([kw("incentive_compatible"), Tok::P(b'('), Tok::W(p.hid()?), Tok::P(b')')]); p.exp_p(b')')?; } else if p.eat_w("nash_equilibrium") { s[13].push(kw("nash_equilibrium")); } else if p.eat_w("accountable") { p.exp_p(b'(')?; let pr = p.hid()?; p.exp_p(b',')?; let e = p.p_expr()?; p.exp_p(b')')?; s[13].extend([kw("accountable"), Tok::P(b'('), Tok::W(pr), Tok::P(b',')]); emit_cexpr(&e, &mut s[13]); s[13].push(Tok::P(b')')); } else { let e = p.p_expr()?; emit_cexpr(&e, &mut s[13]); } } else { let e = p.p_expr()?; bm.is_v3 |= !is_v2_expr(&e); s[16].push(kw("ensure")); emit_cexpr(&e, &mut s[16]); } }
            else if p.eat_w("roundtrip") { let rn = p.hid()?; p.exp_p(b':')?; let e = p.p_expr()?; s[17].extend([kw("roundtrip"), Tok::W(rn), Tok::P(b':')]); emit_cexpr(&e, &mut s[17]); }
            else if p.eat_w("within") { if !p.eat_w("unbounded") { bm.within = Some(p.p_bexpr()?); } p.exp_w("steps")?; }
            else if p.eat_w("hyper") { bm.is_v3 = true; bm.has_hyper = true; if matches!(p.peek(), Some(RTok::S(_))) { p.str_lit()?; } s[18].push(kw("hyper")); p.p_hbody(&mut s[18])?; }
            else if p.eat_w("tie") { tie = p.id()?; } else if p.eat_w("max_hops") { let v = p.int()?; if bm.max_hops.is_none() { bm.max_hops = Some(v); } }
            else if p.is_w("budget") { bm.budgets.push(p.p_budget()?); }
            else if tag == 5 && p.eat_w("on") { p.exp_w("chunk")?; s[17].extend([kw("on"), kw("chunk")]); let (mut dm, mut v3) = (0, false); p.p_hstmts(&mut s[17], &mut bm.has_persist, &mut dm, &mut v3, true)?; }
            else if p.is_w("on") { let ts = p.p_handler(&mut s[19], &mut bm.has_persist, &mut bm.max_emits, &mut bm.is_v3)?; bm.is_v3 |= ts.iter().any(|t| !t.is_v2); bm.hdr_tys.extend(ts); }
            else if tag == 111 && p.eat_w("step") {
                let sn = p.hid()?; p.exp_w("from")?; let fr = p.hid()?; p.exp_w("to")?; s[19].extend([kw("step"), Tok::W(sn), kw("from"), Tok::W(fr), kw("to"), Tok::W(p.hid()?)]);
                while p.eat_p(b',') { s[19].extend([Tok::P(b','), Tok::W(p.hid()?)]); }
                p.exp_p(b'(')?; s[19].push(Tok::P(b'(')); p.p_plist(&mut s[19])?; p.exp_p(b')')?; p.exp_op(1)?; p.exp_w("Result")?; p.exp_op(6)?;
                s[19].extend([Tok::P(b')'), Tok::Op(1), kw("Result"), Tok::Op(6)]); p.p_type(&mut s[19])?; p.exp_p(b',')?; p.exp_w("Reject")?; p.exp_gt()?;
                let (mut wh, mut bd, mut dm, mut v3) = (Vec::new(), Vec::new(), 0, false);
                p.braces(|p| { if p.eat_w("when") { let e = p.p_expr()?; wh.push(kw("when")); emit_cexpr(&e, &mut wh); Ok(()) } else { p.p_hstmt(&mut bd, &mut bm.has_persist, &mut dm, &mut v3, false) } })?;
                s[19].extend([Tok::P(b','), kw("Reject"), Tok::Op(8), Tok::P(b'{')]); s[19].extend(wh); s[19].extend(bd); s[19].push(Tok::P(b'}'));
            } else { return p.err("block item"); } Ok(())
        })?;
        bm.is_v3 |= tag == 3 && outputs.len() > 1; bm.outputs = outputs; opt_w(&mut s[6], "fault_model", fm); opt_w(&mut s[7], "network_model", nm);
        for (i, v) in s.into_iter().enumerate() { if tag == 5 && i == 18 { head.extend([kw("productive"), Tok::N(u64::from(bm.within.is_some()))]); } head.extend(v); }
        opt_w(&mut head, "tie", (tag == 3).then(|| h(&tie))); opt_n(&mut head, "max_hops", (tag == 7).then(|| bm.max_hops.unwrap_or(8)));
        head.push(Tok::P(b'}')); bm.toks = head; Ok(bm)
    }
    fn p_deploy(&mut self) -> Result<DeployM, RoundtripError> {
        self.exp_w("deploy")?; let name = self.id()?;
        let (mut bs, mut tg, mut op, mut cr, mut rq, mut tl, mut dl, mut tp) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        self.braces(|p| {
            if p.eat_w("label") { p.str_lit()?; } else if p.is_w("budget") { bs.push(p.p_budget()?); }
            else if p.eat_w("within") { let v = p.int()?; dl.extend([kw("within"), Tok::N(p.umul(v, true).ok_or_else(|| RoundtripError::Parse("dur".into()))?)]); }
            else if p.eat_w("jitter") { p.exp_op(7)?; let v = p.int()?; dl.extend([kw("jitter"), Tok::N(p.umul(v, true).ok_or_else(|| RoundtripError::Parse("dur".into()))?)]); }
            else if p.is_w("target") { p.p_target(&mut tg)?; }
            else if p.eat_w("optimize") { op.push(kw("optimize")); if p.eat_w("pareto") { p.exp_p(b'(')?; op.extend([kw("pareto"), Tok::P(b'(')]); let mut f = true; while !matches!(p.peek(), Some(RTok::P(b')')) | None) { if !f { op.push(Tok::P(b',')); } f = false; op.extend([kw(&p.id()?), Tok::W(p.hid()?)]); if !p.eat_p(b',') { break; } } p.exp_p(b')')?; op.push(Tok::P(b')')); } else { op.extend([kw(&p.id()?), Tok::W(p.hid()?)]); } }
            else if p.eat_w("critic") {
                let cn = p.hid()?; let (mut ds, mut ms, mut cf, mut mt) = (None, None, None, Vec::new());
                p.braces(|p| { if p.eat_w("label") { p.str_lit()?; } else if p.eat_w("dataset") { p.exp_p(b'=')?; ds = Some(h(&p.str_lit()?)); } else if p.eat_w("min_samples") { p.exp_p(b'=')?; ms = Some(p.int()?); } else if p.eat_w("confidence") { p.exp_op(9)?; cf = Some(p.rat()?); } else if p.eat_w("metric") { let mn = p.hid()?; p.exp_p(b'=')?; let e = p.p_expr()?; mt.extend([kw("metric"), Tok::W(mn), Tok::P(b'=')]); emit_cexpr(&e, &mut mt); } else { return p.err("critic"); } Ok(()) })?;
                cr.extend([kw("critic"), Tok::W(cn), Tok::P(b'{')]); opt_s(&mut cr, "dataset", ds); opt_n(&mut cr, "min_samples", ms); opt_r(&mut cr, "confidence", cf); cr.extend(mt); cr.push(Tok::P(b'}'));
            } else if p.eat_w("require") {
                let m = p.hid()?; let Some(&RTok::Op(co @ (4 | 6..=9))) = p.peek() else { return p.err("cmp"); }; p.i += 1; rq.extend([kw("require"), Tok::W(m), Tok::Op(co)]);
                if let Some(&RTok::N(v)) = p.peek() { p.i += 1; if let Some(ns) = p.umul(v, true) { rq.extend([kw("ns"), Tok::N(ns)]); } else if let Some(sz) = p.umul(v, false) { rq.extend([kw("B"), Tok::N(sz)]); } else { let d = if p.eat_op(18) { p.int()? } else { 1 }; let (rn, rd) = norm_rat(v as i64, d); rq.extend([kw("rat"), Tok::N(rn), Tok::Op(18), Tok::N(rd)]); } } else { let (rn, rd) = p.rat()?; rq.extend([kw("rat"), Tok::N(rn), Tok::Op(18), Tok::N(rd)]); }
                let cf = if p.eat_w("with") { p.exp_w("confidence")?; p.exp_op(9)?; Some(p.rat()?) } else { None }; opt_r(&mut rq, "confidence", cf);
                let un = if p.eat_w("under") { Some(p.hid()?) } else { None }; opt_w(&mut rq, "under", un);
            } else if p.eat_w("telemetry") {
                let (mut ret, mut msz, mut rep, mut snk, mut ep) = (None, None, None, None, None);
                p.braces(|p| { if p.eat_w("retention") { p.exp_p(b'=')?; let v = p.int()?; ret = p.umul(v, true); } else if p.eat_w("max_size") { p.exp_p(b'=')?; let v = p.int()?; msz = p.umul(v, false); } else if p.eat_w("replays") { p.exp_p(b'=')?; rep = Some(p.hid()?); } else if p.eat_w("sink") { p.exp_p(b'=')?; snk = Some(p.hid()?); if p.eat_p(b'(') { ep = Some(h(&p.str_lit()?)); p.exp_p(b')')?; } } else { return p.err("tel"); } Ok(()) })?;
                tl.extend([kw("telemetry"), Tok::P(b'{')]); opt_n(&mut tl, "retention", ret); opt_n(&mut tl, "max_size", msz); opt_w(&mut tl, "replays", rep); opt_w(&mut tl, "sink", snk); opt_s(&mut tl, "endpoint", ep); tl.push(Tok::P(b'}'));
            } else if p.eat_w("topology") {
                let (mut nd, mut rp, mut fd, mut pl, mut tr, mut co, mut nb, mut mw) = (None, Vec::new(), Vec::new(), Vec::new(), Vec::new(), None, None, None);
                p.braces(|p| {
                    if p.eat_w("nodes") { p.exp_p(b'=')?; nd = Some(p.int()?); }
                    else if p.eat_w("replicas") { p.exp_p(b'=')?; p.braces(|p| { let r = p.hid()?; p.exp_p(b':')?; rp.extend([Tok::W(r), Tok::P(b':'), Tok::N(p.int()?)]); let _ = p.eat_p(b','); Ok(()) })?; }
                    else if p.eat_w("failure_domains") { p.exp_p(b'=')?; fd.extend([kw("failure_domains"), Tok::W(p.hid()?)]); if p.eat_p(b'(') { let mut ot = Vec::new(); p.p_topts(&mut ot)?; p.exp_p(b')')?; if !ot.is_empty() { fd.push(Tok::P(b'(')); fd.extend(ot); fd.push(Tok::P(b')')); } } }
                    else if p.eat_w("placement") { p.braces(|p| { let r = p.hid()?; p.exp_op(1)?; pl.extend([Tok::W(r), Tok::Op(1)]); p.p_target(&mut pl) })?; }
                    else if p.eat_w("transport") { p.braces(|p| { let sc = p.hid()?; p.exp_op(1)?; let pr = p.hid()?; tr.extend([Tok::W(sc), Tok::Op(1), Tok::W(pr)]); if p.eat_p(b'(') { let mut ot = Vec::new(); p.p_topts(&mut ot)?; p.exp_p(b')')?; if !ot.is_empty() { tr.push(Tok::P(b'(')); tr.extend(ot); tr.push(Tok::P(b')')); } } Ok(()) })?; }
                    else if p.eat_w("coord") { p.exp_p(b'=')?; p.exp_p(b'(')?; let x = p.int()?; p.exp_p(b',')?; let y = p.int()?; p.exp_p(b')')?; co = Some((x, y)); }
                    else if p.eat_w("neighborhood") { p.exp_p(b'(')?; nb = Some(p.int()?); p.exp_p(b')')?; } else if p.eat_w("max_wire_length") { p.exp_p(b'=')?; mw = Some(p.int()?); } else { return p.err("topo"); } Ok(())
                })?;
                tp.extend([kw("topology"), Tok::P(b'{')]); opt_n(&mut tp, "nodes", nd); opt_blk(&mut tp, "replicas", rp); tp.extend(fd); opt_blk(&mut tp, "placement", pl); opt_blk(&mut tp, "transport", tr);
                if let Some((x, y)) = co { tp.extend([kw("coord"), Tok::N(x), Tok::N(y)]); } opt_n(&mut tp, "neighborhood", nb); opt_n(&mut tp, "max_wire_length", mw); tp.push(Tok::P(b'}'));
            } else { return p.err("deploy item"); } Ok(())
        })?;
        let is_v2_only = [tg.is_empty(), op.is_empty(), cr.is_empty(), rq.is_empty(), tl.is_empty(), dl.is_empty(), tp.is_empty()].into_iter().all(|x| x) && bs.iter().all(|b| !b.is_v3());
        let mut toks = vec![kw("deploy"), Tok::W(h(&name)), Tok::P(b'{')]; for b in &bs { b.emit(&mut toks); } for v in [tg, op, cr, rq, tl, dl, tp] { toks.extend(v); } toks.push(Tok::P(b'}'));
        Ok(DeployM { name, toks, budgets: bs, is_v2_only })
    }
    fn p_file(&mut self) -> Result<ParsedFile, RoundtripError> {
        let mut pf = ParsedFile { items: Vec::new(), blocks: Vec::new(), deploys: Vec::new(), strat: 0, top_params: Vec::new(), top_structs: Vec::new(), inline_vocabs: BTreeMap::new(), req_vocabs: Vec::new(), has_top_hyper: false, has_v3_beh: false, has_vocab_or_def: false };
        let mut pm = HashMap::new(); self.semi();
        while self.peek().is_some() {
            let mut o = Vec::new();
            if self.eat_w("defaults") { pf.has_v3_beh = true; pf.has_vocab_or_def = true; o.extend([kw("defaults"), Tok::W(self.hid()?), Tok::P(b'{')]); self.braces(|p| { let k = p.id()?; let en = p.hid()?; p.exp_p(b'=')?; let v = p.id()?; o.extend([kw(&k), Tok::W(en), Tok::P(b'='), kw(&v)]); Ok(()) })?; o.push(Tok::P(b'}')); pf.items.push(PItem::Beh(113, o)); }
            else if self.eat_w("import") { pf.has_v3_beh = true; let n = self.id()?; pf.req_vocabs.push(n.clone()); o.extend([kw("import"), Tok::W(h(&n))]); if self.eat_w("as") { o.extend([kw("as"), Tok::W(self.hid()?)]); } pf.items.push(PItem::Beh(100, o)); }
            else if self.is_w("use") { pf.has_v3_beh = true; self.p_uv(&mut o, &mut pf.req_vocabs)?; pf.items.push(PItem::Beh(101, o)); }
            else if self.eat_w("stratified") { pf.has_v3_beh = true; self.exp_w("level")?; let l = self.int()?; pf.strat = l; pf.items.push(PItem::Beh(102, vec![kw("stratified"), kw("level"), Tok::N(l)])); }
            else if self.is_w("param") { pf.has_v3_beh = true; let (d, v, _) = self.p_param(&mut o, &mut pm)?; if let Some(val) = v { pf.top_params.push((d, val)); } pf.items.push(PItem::Beh(103, o)); }
            else if self.eat_w("principal") { pf.has_v3_beh = true; o.extend([kw("principal"), Tok::W(self.hid()?)]); self.obrk(&mut o)?; pf.items.push(PItem::Beh(104, o)); }
            else if self.is_w("vocab") { pf.has_v3_beh = true; pf.has_vocab_or_def = true; let vm = self.p_vocab()?; pf.req_vocabs.extend(vm.uses.iter().cloned()); for &(d, v) in &vm.params { pm.insert(d, v); pf.top_params.push((d, v)); } pf.items.push(PItem::Beh(105, vm.toks.clone())); pf.inline_vocabs.insert(vm.name.clone(), vm); }
            else if self.is_w("extern") { pf.has_v3_beh = true; let (n, ac) = self.p_ext(&mut o)?; pf.items.push(PItem::Ext(n, ac, o)); }
            else if self.is_w("linear") || self.is_w("struct") { pf.has_v3_beh = true; pf.top_structs.push(self.p_struct(&mut o)?); pf.items.push(PItem::Beh(107, o)); }
            else if self.is_w("enum") { pf.has_v3_beh = true; self.p_enum(&mut o)?; pf.items.push(PItem::Beh(108, o)); }
            else if self.is_w("def") { pf.has_v3_beh = true; self.p_def(&mut o)?; pf.items.push(PItem::Beh(109, o)); }
            else if self.is_w("inductive") { pf.has_v3_beh = true; self.p_ind(&mut o)?; pf.items.push(PItem::Beh(110, o)); }
            else if self.eat_w("hyperproperty") { pf.has_v3_beh = true; pf.has_top_hyper = true; let n = self.hid()?; self.exp_w("on")?; let tgt = self.id()?; o.extend([kw("hyperproperty"), Tok::W(n), kw("on"), Tok::W(h(&tgt)), Tok::P(b'{')]); self.braces(|p| { while p.eat_w("label") { p.str_lit()?; p.semi(); } p.p_hbody(&mut o) })?; o.push(Tok::P(b'}')); pf.items.push(PItem::Hyper(tgt, o)); }
            else if self.is_w("deploy") { pf.deploys.push(self.p_deploy()?); pf.items.push(PItem::Deploy); }
            else {
                let (tag, ac) = if self.eat_w("spec") { (3, false) } else if self.eat_w("machine") { (4, false) } else if self.eat_w("stream") { (5, false) } else if self.eat_w("relate") { (6, false) } else if self.eat_w("crn") { (8, false) } else if self.eat_w("protocol") { (111, false) } else if self.eat_w("async") { self.exp_w("compose")?; (7, true) } else if self.eat_w("compose") { (7, false) } else { return self.err("top item"); };
                let bm = self.p_block(tag, ac, &pm, &mut pf.req_vocabs)?; pf.has_v3_beh |= bm.is_v3; let idx = pf.blocks.len(); pf.blocks.push(bm); pf.items.push(PItem::Block(idx));
            }
            self.semi();
        }
        if pf.items.is_empty() { return self.err("empty spec"); } Ok(pf)
    }
}

// 4. Compact Strict TLV Readers & Canonical Unprinters
struct TlvR<'a> { w: &'a [u64], i: usize, d: usize }
impl<'a> TlvR<'a> {
    fn new(w: &'a [u64]) -> Self { Self { w, i: 0, d: 0 } }
    fn err<T>(&self, m: &str) -> Result<T, RoundtripError> { Err(RoundtripError::Tlv(format!("{m} (w{})", self.i))) }
    fn u64(&mut self) -> Result<u64, RoundtripError> { let v = *self.w.get(self.i).ok_or_else(|| RoundtripError::Tlv("EOF".into()))?; self.i += 1; Ok(v) }
    fn cnt(&mut self) -> Result<usize, RoundtripError> { usize::try_from(self.u64()?).map_err(|_| RoundtripError::Tlv("cnt".into())) }
    fn bool(&mut self) -> Result<bool, RoundtripError> { match self.u64()? { 0 => Ok(false), 1 => Ok(true), _ => self.err("bool") } }
    fn dig(&mut self) -> Result<Digest, RoundtripError> { let mut b = [0u8; 32]; for k in 0..4 { b[k*8..(k+1)*8].copy_from_slice(&self.u64()?.to_le_bytes()); } Ok(Digest::from_bytes(b)) }
    fn odig(&mut self) -> Result<Option<Digest>, RoundtripError> { if self.bool()? { Ok(Some(self.dig()?)) } else { Ok(None) } }
    fn rat_t(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { let (n, d) = (self.u64()?, self.u64()?); if d == 0 { return self.err("0den"); } o.extend([Tok::N(n), Tok::Op(18), Tok::N(d)]); Ok(()) }
    fn opt_u(&mut self, k: &str, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { if self.bool()? { o.extend([kw(k), Tok::N(self.u64()?)]); } Ok(()) }
    fn done(&self) -> Result<(), RoundtripError> { if self.i == self.w.len() { Ok(()) } else { self.err("trailing") } }
    fn rep(&mut self, mut f: impl FnMut(&mut Self) -> Result<(), RoundtripError>) -> Result<(), RoundtripError> { for _ in 0..self.cnt()? { f(self)?; } Ok(()) }
    fn sep(&mut self, o: &mut Vec<Tok>, sp: Tok, mut f: impl FnMut(&mut Self, &mut Vec<Tok>) -> Result<(), RoundtripError>) -> Result<(), RoundtripError> { for j in 0..self.cnt()? { if j > 0 { o.push(sp.clone()); } f(self, o)?; } Ok(()) }
    fn wlist(&mut self, o: &mut Vec<Tok>, sp: Tok) -> Result<(), RoundtripError> { self.sep(o, sp, |r, o| { o.push(Tok::W(r.dig()?)); Ok(()) }) }
    fn dim(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { match self.u64()? { 0 => o.push(Tok::N(self.u64()?)), 1 => o.push(Tok::W(self.dig()?)), _ => return self.err("dim") } Ok(()) }
    fn obrk(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { if self.bool()? { o.push(Tok::P(b'[')); self.dim(o)?; o.push(Tok::P(b']')); } Ok(()) }
    fn ty(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        self.d += 1; if self.d > MAX_DEPTH { return self.err("depth"); }
        let g = match self.u64()? { x if x & !5 == 0 => x, _ => return self.err("grade") };
        if g & 4 != 0 { o.push(kw("linear")); }
        match self.u64()? {
            t @ (0..=5 | 8 | 20) => o.push(kw(match t { 0 => "U64", 1 => "Bool", 2 => "Unit", 3 => "U8", 4 => "I64", 5 => "Rat", 8 => "Entropy", _ => "Cert" })),
            6 => { o.push(kw("Real")); if self.bool()? { o.push(Tok::P(3)); self.rat_t(o)?; } }
            7 => o.extend([kw("Fixed"), Tok::Op(6), Tok::N(self.u64()?), Tok::Op(8)]),
            9 => {
                o.push(kw("Bytes")); let (a, mut lo) = (self.bool()?, Vec::new()); if a { self.dim(&mut lo)?; }
                let (b, mut hi) = (self.bool()?, Vec::new()); if b { self.dim(&mut hi)?; }
                if a && b { o.push(Tok::P(b'[')); o.extend(lo); o.push(Tok::P(1)); o.extend(hi); o.push(Tok::P(b']')); } else if a != b { return self.err("bytes"); }
            }
            10 => { o.extend([kw("Array"), Tok::Op(6)]); self.ty(o)?; o.extend([Tok::Op(8), Tok::P(b'[')]); self.dim(o)?; o.push(Tok::P(1)); self.dim(o)?; o.push(Tok::P(b']')); }
            11 => { o.extend([kw("Bitset"), Tok::Op(6)]); self.dim(o)?; o.push(Tok::Op(8)); }
            12 => { o.extend([kw("Map"), Tok::Op(6)]); self.ty(o)?; o.push(Tok::P(b',')); self.ty(o)?; o.push(Tok::Op(8)); self.obrk(o)?; }
            t @ (13|14|16|18) => { o.extend([kw(match t { 13 => "Set", 14 => "Option", 16 => "Dist", _ => "Chan" }), Tok::Op(6)]); self.ty(o)?; o.push(Tok::Op(8)); if t == 13 { self.obrk(o)?; } }
            15 => { o.extend([kw("Result"), Tok::Op(6)]); self.ty(o)?; o.push(Tok::P(b',')); if self.bool()? { self.ty(o)?; } else { o.push(kw("Reject")); } o.push(Tok::Op(8)); }
            17 => { o.extend([kw("Bag"), Tok::Op(6), Tok::W(self.dig()?), Tok::Op(8)]); self.obrk(o)?; }
            19 => { o.push(kw("Spec")); if self.bool()? { o.extend([Tok::Op(6), Tok::N(self.u64()?), Tok::Op(8)]); } }
            21 => o.push(Tok::W(self.dig()?)), _ => return self.err("ty"),
        }
        if g & 1 != 0 { o.push(kw("secret")); } self.d -= 1; Ok(())
    }
    fn vdecl(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([Tok::W(self.dig()?), Tok::P(b':')]); self.ty(o) }
    fn vlist(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { self.sep(o, Tok::P(b','), Self::vdecl) }
    fn elist(&mut self) -> Result<Vec<CExpr>, RoundtripError> { let mut a = Vec::new(); self.rep(|r| { a.push(r.expr()?); Ok(()) })?; Ok(a) }
    fn expr(&mut self) -> Result<CExpr, RoundtripError> {
        self.d += 1; if self.d > MAX_DEPTH { return self.err("depth"); }
        let t = self.u64()?;
        let c = match t {
            0 => CExpr::Int(self.u64()?), 1 => CExpr::Bool(self.bool()?), 2 => CExpr::Unit, 3 => CExpr::Var(self.dig()?),
            4 => CExpr::Field(Box::new(CExpr::Var(self.dig()?)), self.dig()?), 5 => CExpr::Index(Box::new(CExpr::Var(self.dig()?)), Box::new(self.expr()?)),
            6 => CExpr::Index(Box::new(CExpr::Field(Box::new(CExpr::Var(self.dig()?)), self.dig()?)), Box::new(self.expr()?)),
            7|9|14 => CExpr::Call(h(match t { 7 => "len", 9 => "old", _ => "sum" }), vec![CExpr::Var(self.dig()?)]),
            8|13|16 => CExpr::Call(h(match t { 8 => "len", 13 => "old", _ => "sum" }), vec![self.expr()?]),
            10|15 => CExpr::Call(h(if t == 10 { "old" } else { "sum" }), vec![CExpr::Field(Box::new(CExpr::Var(self.dig()?)), self.dig()?)]),
            11 => CExpr::Call(h("old"), vec![CExpr::Index(Box::new(CExpr::Var(self.dig()?)), Box::new(self.expr()?))]),
            12 => CExpr::Call(h("old"), vec![CExpr::Index(Box::new(CExpr::Field(Box::new(CExpr::Var(self.dig()?)), self.dig()?)), Box::new(self.expr()?))]),
            17|25 => CExpr::Range(h(if t == 17 { "sum" } else { "count" }), self.dig()?, Box::new(self.expr()?), Box::new(self.expr()?), Box::new(self.expr()?)),
            18..=24|42|43|46..=50|52..=54|56 => { let (nm, ar) = match t { 18 => ("bit",2), 19 => ("set_bit",2), 20 => ("clear_bit",2), 21 => ("popcount",1), 22 => ("min",2), 23 => ("max",2), 24 => ("log2",1), 42 => ("prob",1), 43 => ("expected",1), 46 => ("happens_before",2), 47 => ("always",1), 48 => ("eventually",1), 49 => ("until",2), 50 => ("fair",1), 52 => ("common_knowledge",1), 53 => ("owns",1), 54 => ("region",2), _ => ("disjoint",2) }; let mut a = Vec::with_capacity(ar); for _ in 0..ar { a.push(self.expr()?); } CExpr::Call(h(nm), a) }
            26..=28 => CExpr::Un(match t { 26 => b'!', 27 => b'-', _ => b'~' }, Box::new(self.expr()?)),
            29 => CExpr::Arr(self.elist()?), 30 => { let nm = self.dig()?; let mut fs = Vec::new(); self.rep(|r| { fs.push((r.dig()?, r.expr()?)); Ok(()) })?; CExpr::Struct(nm, fs) }
            31 => CExpr::EnumV(self.dig()?, self.dig()?, self.elist()?), 32 => { let nm = self.dig()?; if BUILTIN_CALLS.iter().any(|b| h(b) == nm) { return self.err("builtin as Call"); } CExpr::Call(nm, self.elist()?) }
            33 => CExpr::Field(Box::new(self.expr()?), self.dig()?), 34 => CExpr::Index(Box::new(self.expr()?), Box::new(self.expr()?)),
            35 => CExpr::Ite(Box::new(self.expr()?), Box::new(self.expr()?), Box::new(self.expr()?)), 36 => CExpr::Let(self.dig()?, Box::new(self.expr()?), Box::new(self.expr()?)),
            37|38 => CExpr::Quant(t == 37, self.dig()?, Box::new(self.expr()?), Box::new(self.expr()?), Box::new(self.expr()?)),
            39|40 => { let mut bs = Vec::new(); self.rep(|r| { let v = r.dig()?; let mut tt = Vec::new(); r.ty(&mut tt)?; bs.push((v, tt)); Ok(()) })?; CExpr::QTyped(t == 39, bs, Box::new(self.expr()?)) }
            41 => { let mut tt = Vec::new(); self.ty(&mut tt)?; CExpr::Chan(tt) } 44 => CExpr::Dist(Box::new(self.expr()?), self.elist()?),
            45 => CExpr::Do(self.odig()?, self.dig()?, Box::new(self.expr()?)), 51 => CExpr::Call(h("knows"), vec![CExpr::Var(self.dig()?), self.expr()?]),
            55 => CExpr::Emp, 57 => { let op = self.u64()?; if op > 19 { return self.err("op"); } CExpr::Bin(op as u8, Box::new(self.expr()?), Box::new(self.expr()?)) } _ => return self.err("expr"),
        }; self.d -= 1; Ok(c)
    }
    fn ee(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { let e = self.expr()?; emit_cexpr(&e, o); Ok(()) }
    fn kw_es(&mut self, k: &str, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { self.rep(|r| { o.push(kw(k)); r.ee(o) }) }
    fn lval(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { match self.u64()? { 0 => o.push(Tok::W(self.dig()?)), 1 => { o.extend([Tok::W(self.dig()?), Tok::P(b'[')]); self.ee(o)?; o.push(Tok::P(b']')); } 2 => { o.push(Tok::W(self.dig()?)); self.rep(|r| match r.u64()? { 0 => { o.extend([Tok::P(b'.'), Tok::W(r.dig()?)]); Ok(()) } 1 => { o.push(Tok::P(b'[')); r.ee(o)?; o.push(Tok::P(b']')); Ok(()) } _ => r.err("lv") })?; } _ => return self.err("lv") } Ok(()) }
    fn hstmts(&mut self, o: &mut Vec<Tok>, br: bool) -> Result<(), RoundtripError> {
        if br { o.push(Tok::P(b'{')); }
        self.rep(|r| match r.u64()? {
            0 => { o.push(kw("require")); r.ee(o) } 1 => { o.push(kw("ensure")); r.ee(o) } 2 => { o.extend([kw("let"), Tok::W(r.dig()?), Tok::P(b'=')]); r.ee(o) }
            3 => { o.extend([kw("pick"), Tok::W(r.dig()?), kw("in")]); r.ee(o)?; o.push(Tok::P(1)); r.ee(o)?; o.push(kw("where")); r.ee(o)?; o.extend([kw("tie"), kw(match r.u64()? { 0 => "any", 1 => "smallest", 2 => "largest", _ => return r.err("tie") })]); Ok(()) }
            4 => { o.push(kw("declassify")); r.ee(o)?; opt_w(o, "to", r.odig()?); if r.bool()? { o.push(kw("when")); r.ee(o)?; } Ok(()) }
            5 => { o.push(kw("persist_barrier")); Ok(()) } 6 => { o.push(kw("next")); r.lval(o)?; o.push(Tok::P(b'=')); r.ee(o) }
            7 => { o.extend([kw("emit"), Tok::W(r.dig()?), Tok::P(b'(')]); r.sep(o, Tok::P(b','), Self::ee)?; o.push(Tok::P(b')')); Ok(()) }
            8 => { o.push(kw("if")); r.ee(o)?; r.hstmts(o, true)?; if r.bool()? { o.push(kw("else")); r.hstmts(o, true)?; } Ok(()) }
            9 => { o.extend([kw("reply"), kw("ok"), Tok::P(b'(')]); r.ee(o)?; o.push(Tok::P(b')')); Ok(()) } 10 => { o.extend([kw("reply"), kw("reject")]); Ok(()) } _ => r.err("hstmt"),
        })?;
        if br { o.push(Tok::P(b'}')); } Ok(())
    }
    fn uv(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("use"), kw("vocab"), Tok::W(self.dig()?)]); opt_w(o, "as", self.odig()?); Ok(()) }
    fn param(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("param"), Tok::W(self.dig()?), Tok::P(b':')]); self.ty(o)?; o.push(Tok::P(b'=')); self.ee(o) }
    fn stct(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { if self.bool()? { o.push(kw("linear")); } o.extend([kw("struct"), Tok::W(self.dig()?), Tok::P(b'{')]); self.vlist(o)?; o.push(Tok::P(b'}')); Ok(()) }
    fn enm(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("enum"), Tok::W(self.dig()?), Tok::P(b'{')]); self.sep(o, Tok::P(b','), |r, o| { o.push(Tok::W(r.dig()?)); let m = r.cnt()?; if m > 0 { o.push(Tok::P(b'(')); for j in 0..m { if j > 0 { o.push(Tok::P(b',')); } r.ty(o)?; } o.push(Tok::P(b')')); } Ok(()) })?; o.push(Tok::P(b'}')); Ok(()) }
    fn def(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("def"), Tok::W(self.dig()?), Tok::P(b'(')]); self.vlist(o)?; o.extend([Tok::P(b')'), Tok::Op(1)]); self.ty(o)?; o.push(Tok::P(b'=')); self.ee(o) }
    fn ind(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("inductive"), Tok::W(self.dig()?), Tok::P(b'(')]); self.vlist(o)?; o.extend([Tok::P(b')'), Tok::P(b'{')]); self.rep(|r| { o.extend([kw("case"), Tok::W(r.dig()?), Tok::P(b':')]); r.ee(o) })?; o.push(Tok::P(b'}')); Ok(()) }
    fn eff(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("effect"), Tok::W(self.dig()?), Tok::P(b'(')]); self.vlist(o)?; o.push(Tok::P(b')')); Ok(()) }
    fn ext(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("extern"), kw("port"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| r.eff(o))?; self.rep(|r| { o.extend([kw("event"), Tok::W(r.dig()?), Tok::P(b'(')]); r.vlist(o)?; o.push(Tok::P(b')')); Ok(()) })?; self.kw_es("assume", o)?; o.push(Tok::P(b'}')); Ok(()) }
    fn ent(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("entropy"), Tok::W(self.dig()?), Tok::P(b':'), kw("Entropy")]); self.obrk(o) }
    fn state(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { let d = match self.u64()? { 0 => "durable", 1 => "ephemeral", _ => return self.err("dur") }; o.extend([kw("state"), kw(d), Tok::W(self.dig()?), Tok::P(b':')]); self.ty(o)?; if self.bool()? { o.push(Tok::P(b'=')); self.ee(o)?; } Ok(()) }
    fn hbody(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { match self.u64()? { 0 => { o.extend([kw("forall"), Tok::W(self.dig()?), Tok::P(b','), Tok::W(self.dig()?), Tok::P(b':')]); self.ee(o) } 1 => { o.push(kw("constant_time")); Ok(()) } 2 => { o.extend([kw("diff_private"), Tok::P(b'(')]); self.rat_t(o)?; o.push(Tok::P(b')')); Ok(()) } _ => self.err("hyper") } }
    fn hypers(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { self.rep(|r| { o.push(kw("hyper")); r.hbody(o) }) }
    fn handler(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> { o.extend([kw("on"), Tok::W(self.dig()?), Tok::P(b'(')]); self.vlist(o)?; o.extend([Tok::P(b')'), Tok::Op(1), kw("Result"), Tok::Op(6)]); self.ty(o)?; o.extend([Tok::P(b','), kw("Reject"), Tok::Op(8)]); self.hstmts(o, true) }
    fn item(&mut self, cb: &mut Vec<(Digest, BehaviorId)>) -> Result<(u64, Vec<Tok>), RoundtripError> {
        let tag = self.u64()?; let mut o = Vec::new();
        match tag {
            100 => { o.extend([kw("import"), Tok::W(self.dig()?)]); opt_w(&mut o, "as", self.odig()?); } 101 => self.uv(&mut o)?, 102 => o.extend([kw("stratified"), kw("level"), Tok::N(self.u64()?)]), 103 => self.param(&mut o)?, 104 => { o.extend([kw("principal"), Tok::W(self.dig()?)]); self.obrk(&mut o)?; }
            105 => { o.extend([kw("vocab"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| match r.u64()? { 0 => r.uv(&mut o), 1 => r.param(&mut o), 2 => r.stct(&mut o), 3 => r.enm(&mut o), 4 => r.def(&mut o), 5 => r.ind(&mut o), 6 => r.ext(&mut o), 7 => { o.push(kw("assume")); r.ee(&mut o) } 8 => { o.push(kw("invariant")); r.ee(&mut o) } _ => r.err("vi") })?; o.push(Tok::P(b'}')); }
            106 => self.ext(&mut o)?, 107 => self.stct(&mut o)?, 108 => self.enm(&mut o)?, 109 => self.def(&mut o)?, 110 => self.ind(&mut o)?,
            112 => { o.extend([kw("hyperproperty"), Tok::W(self.dig()?), kw("on"), Tok::W(self.dig()?), Tok::P(b'{')]); self.hbody(&mut o)?; o.push(Tok::P(b'}')); }
            113 => { o.extend([kw("defaults"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| { let k = match r.u64()? { 0 => "core", 1 => "default", _ => return r.err("dk") }; o.extend([kw(k), Tok::W(r.dig()?), Tok::P(b'='), kw(if r.bool()? { "true" } else { "false" })]); Ok(()) })?; o.push(Tok::P(b'}')); }
            3 => { o.extend([kw("spec"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| r.uv(&mut o))?; self.rep(|r| r.param(&mut o))?; self.rep(|r| { o.push(kw("input")); r.vdecl(&mut o) })?; self.rep(|r| r.ent(&mut o))?; self.rep(|r| { o.push(kw("output")); r.vdecl(&mut o) })?; self.kw_es("require", &mut o)?; self.kw_es("ensure", &mut o)?; self.hypers(&mut o)?; o.extend([kw("tie"), kw(match self.u64()? { 0 => "any", 1 => "smallest_index", 2 => "largest_index", _ => return self.err("tie") }), Tok::P(b'}')]); }
            4 => { o.extend([kw("machine"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| r.uv(&mut o))?; self.rep(|r| r.param(&mut o))?; self.rep(|r| r.state(&mut o))?; self.rep(|r| r.ent(&mut o))?; self.rep(|r| r.eff(&mut o))?; self.rep(|r| r.ext(&mut o))?; self.kw_es("assume", &mut o)?; self.rep(|r| { o.extend([kw("ode"), Tok::W(r.dig()?), Tok::Op(4)]); r.ee(&mut o) })?; self.rep(|r| { o.extend([kw("recover"), Tok::N(r.u64()?)]); opt_w(&mut o, "via", r.odig()?); Ok(()) })?; self.kw_es("invariant", &mut o)?; self.hypers(&mut o)?; self.rep(|r| r.handler(&mut o))?; o.push(Tok::P(b'}')); }
            5 => { o.extend([kw("stream"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| r.uv(&mut o))?; self.rep(|r| r.param(&mut o))?; self.rep(|r| r.state(&mut o))?; self.rep(|r| { o.push(kw("input")); r.vdecl(&mut o) })?; self.rep(|r| r.ent(&mut o))?; self.rep(|r| { o.push(kw("output")); r.vdecl(&mut o) })?; self.kw_es("invariant", &mut o)?; self.kw_es("require", &mut o)?; self.kw_es("ensure", &mut o)?; if self.bool()? { o.extend([kw("on"), kw("chunk"), Tok::P(b'{')]); self.rep(|r| match r.u64()? { 0 => { o.push(kw("require")); r.ee(&mut o) } 1 => { o.extend([kw("let"), Tok::W(r.dig()?), Tok::P(b'=')]); r.ee(&mut o) } 2 => { o.push(kw("next")); r.lval(&mut o)?; o.push(Tok::P(b'=')); r.ee(&mut o) } 3 => { o.push(kw("ensure")); r.ee(&mut o) } 4 => { o.extend([kw("emit"), Tok::W(r.dig()?), Tok::P(b'(')]); r.sep(&mut o, Tok::P(b','), Self::ee)?; o.push(Tok::P(b')')); Ok(()) } 5 => { o.push(kw("reply")); r.ee(&mut o) } _ => r.err("cs") })?; o.push(Tok::P(b'}')); } let p = self.bool()?; o.extend([kw("productive"), Tok::N(u64::from(p))]); self.hypers(&mut o)?; o.push(Tok::P(b'}')); }
            6 => { o.extend([kw("relate"), Tok::W(self.dig()?), Tok::P(b'(')]); self.vdecl(&mut o)?; o.push(Tok::P(b',')); self.vdecl(&mut o)?; o.extend([Tok::P(b')'), Tok::P(b'{')]); self.rep(|r| r.uv(&mut o))?; self.rep(|r| r.param(&mut o))?; self.kw_es("require", &mut o)?; self.kw_es("ensure", &mut o)?; self.rep(|r| { o.extend([kw("roundtrip"), Tok::W(r.dig()?), Tok::P(b':')]); r.ee(&mut o) })?; self.hypers(&mut o)?; o.push(Tok::P(b'}')); }
            111 => { o.extend([kw("protocol"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| r.uv(&mut o))?; self.rep(|r| r.param(&mut o))?; self.rep(|r| { o.extend([kw("role"), Tok::W(r.dig()?)]); Ok(()) })?; self.rep(|r| r.state(&mut o))?; self.rep(|r| r.eff(&mut o))?; self.kw_es("invariant", &mut o)?; self.hypers(&mut o)?; self.rep(|r| { o.extend([kw("step"), Tok::W(r.dig()?), kw("from"), Tok::W(r.dig()?), kw("to")]); r.wlist(&mut o, Tok::P(b','))?; o.push(Tok::P(b'(')); r.vlist(&mut o)?; o.extend([Tok::P(b')'), Tok::Op(1), kw("Result"), Tok::Op(6)]); r.ty(&mut o)?; o.extend([Tok::P(b','), kw("Reject"), Tok::Op(8), Tok::P(b'{')]); r.kw_es("when", &mut o)?; r.hstmts(&mut o, false)?; o.push(Tok::P(b'}')); Ok(()) })?; o.push(Tok::P(b'}')); }
            8 => { o.extend([kw("crn"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| r.uv(&mut o))?; self.rep(|r| r.param(&mut o))?; self.rep(|r| r.enm(&mut o))?; self.rep(|r| { o.extend([kw("population"), Tok::W(r.dig()?), Tok::P(b':'), kw("Bag"), Tok::Op(6), Tok::W(r.dig()?), Tok::Op(8)]); r.obrk(&mut o) })?; self.rep(|r| r.state(&mut o))?; self.rep(|r| { o.extend([kw("rule"), Tok::W(r.dig()?), Tok::P(b':')]); r.wlist(&mut o, Tok::Op(15))?; o.push(Tok::Op(1)); r.wlist(&mut o, Tok::Op(15))?; o.push(kw("rate")); r.rat_t(&mut o) })?; self.kw_es("invariant", &mut o)?; self.kw_es("ensure", &mut o)?; self.rep(|r| r.handler(&mut o))?; o.push(Tok::P(b'}')); }
            7 => {
                if self.bool()? { o.push(kw("async")); } o.extend([kw("compose"), Tok::W(self.dig()?), Tok::P(b'{')]); self.rep(|r| r.uv(&mut o))?;
                self.rep(|r| { let al = r.dig()?; cb.push((al, BehaviorId(r.dig()?))); o.extend([kw("use"), Tok::W(al)]); Ok(()) })?;
                self.rep(|r| { o.extend([kw("principal"), Tok::W(r.dig()?)]); r.obrk(&mut o) })?;
                self.rep(|r| { let ac = r.bool()?; o.extend([kw("channel"), Tok::W(r.dig()?), Tok::P(b':')]); if ac { o.push(kw("async")); } o.extend([kw("Chan"), Tok::Op(6)]); r.ty(&mut o)?; o.push(Tok::Op(8)); r.rep(|r| { o.push(kw(match r.u64()? { 0 => "lossy", 1 => "duplicating", 2 => "reordering", 3 => "reliable", _ => return r.err("cm") })); Ok(()) }) })?;
                self.rep(|r| { o.extend([kw("new"), Tok::W(r.dig()?), Tok::P(b':'), kw("Chan"), Tok::Op(6)]); r.ty(&mut o)?; o.push(Tok::Op(8)); Ok(()) })?;
                self.rep(|r| { let (al, m) = (r.dig()?, r.dig()?); if r.bool()? { cb.push((al, BehaviorId(r.dig()?))); } o.extend([kw("spawn"), Tok::W(al), Tok::P(b':'), Tok::W(m), Tok::P(b'(')]); r.sep(&mut o, Tok::P(b','), Self::ee)?; o.push(Tok::P(b')')); Ok(()) })?;
                if self.bool()? { o.extend([kw("fault_model"), kw(match self.u64()? { 0 => "crash_stop", 1 => "crash_recovery", 2 => "byzantine", _ => return self.err("fm") })]); }
                if self.bool()? { o.extend([kw("network_model"), kw(match self.u64()? { 0 => "synchronous", 1 => "partial_synchrony", 2 => "asynchronous", _ => return self.err("nm") })]); }
                self.rep(|r| { o.extend([kw("at_most"), Tok::N(r.u64()?), kw("of"), Tok::N(r.u64()?)]); opt_w(&mut o, "among", r.odig()?); Ok(()) })?;
                self.rep(|r| { o.extend([kw("route"), Tok::W(r.dig()?), Tok::P(b'.'), Tok::W(r.dig()?), Tok::P(b'(')]); r.wlist(&mut o, Tok::P(b','))?; o.extend([Tok::P(b')'), Tok::Op(1), Tok::W(r.dig()?), Tok::P(b'.'), Tok::W(r.dig()?), Tok::P(b'(')]); r.wlist(&mut o, Tok::P(b','))?; o.push(Tok::P(b')')); Ok(()) })?;
                self.rep(|r| { o.extend([kw("expose"), kw("on"), Tok::W(r.dig()?), Tok::P(b'(')]); r.vlist(&mut o)?; o.extend([Tok::P(b')'), Tok::Op(1), Tok::W(r.dig()?), Tok::P(b'.'), Tok::W(r.dig()?), Tok::P(b'(')]); r.wlist(&mut o, Tok::P(b','))?; o.push(Tok::P(b')')); Ok(()) })?;
                self.rep(|r| { o.extend([kw("expose"), kw("effect"), Tok::W(r.dig()?), Tok::P(b'.'), Tok::W(r.dig()?), kw("as"), Tok::W(r.dig()?)]); Ok(()) })?;
                self.rep(|r| { o.extend([kw("utility"), Tok::W(r.dig()?), Tok::P(b'(')]); r.vlist(&mut o)?; o.extend([Tok::P(b')'), Tok::P(b'=')]); r.ee(&mut o) })?;
                self.rep(|r| { o.push(kw("ensure")); match r.u64()? { 0 => { o.extend([kw("incentive_compatible"), Tok::P(b'('), Tok::W(r.dig()?), Tok::P(b')')]); Ok(()) } 1 => { o.push(kw("nash_equilibrium")); Ok(()) } 2 => { o.extend([kw("accountable"), Tok::P(b'('), Tok::W(r.dig()?), Tok::P(b',')]); r.ee(&mut o)?; o.push(Tok::P(b')')); Ok(()) } 3 => r.ee(&mut o), _ => r.err("ce") } })?;
                self.rep(|r| { o.extend([kw("refines"), Tok::W(r.dig()?)]); Ok(()) })?; self.kw_es("invariant", &mut o)?; self.hypers(&mut o)?; self.opt_u("max_hops", &mut o)?; o.push(Tok::P(b'}'));
            } _ => return self.err("item"),
        } Ok((tag, o))
    }
    fn budget5(&mut self) -> Result<Budget5, RoundtripError> { let b = Budget5 { ln: self.u64()?, ld: self.u64()?, lm: self.u64()?, qm: self.u64()?, cv: self.u64()? }; if b.ld == 0 { return self.err("0den"); } Ok(b) }
    fn bdim(&mut self) -> Result<(bool, Digest), RoundtripError> { match self.u64()? { 0 => Ok((true, self.dig()?)), 1 => Ok((false, self.dig()?)), _ => self.err("bd") } }
    fn bterms(&mut self) -> Result<Vec<BTerm>, RoundtripError> {
        let mut ts = Vec::new();
        self.rep(|r| { ts.push(match r.u64()? { 0 => { let (n, d, a) = (r.u64()?, r.u64()?, r.dig()?); if d == 0 { return r.err("0den"); } BTerm::Lin(n, d, true, a) } 1 => BTerm::Quad(r.u64()?, true, r.dig()?, true, r.dig()?), 2 => BTerm::Log2(r.u64()?, true, r.dig()?), 3 => BTerm::Const(r.u64()?), 4 => { let (n, d) = (r.u64()?, r.u64()?); if d == 0 { return r.err("0den"); } let (il, dm) = r.bdim()?; BTerm::Lin(n, d, il, dm) } 5 => { let c = r.u64()?; let (i1, d1) = r.bdim()?; let (i2, d2) = r.bdim()?; BTerm::Quad(c, i1, d1, i2, d2) } 6 => { let c = r.u64()?; let (il, dm) = r.bdim()?; BTerm::Log2(c, il, dm) } 7 => { let (n, d) = (r.u64()?, r.u64()?); if d == 0 { return r.err("0den"); } let (i1, d1) = r.bdim()?; let (i2, d2) = r.bdim()?; BTerm::NLogN(n, d, i1, d1, i2, d2) } _ => return r.err("bt") }); Ok(()) })?; Ok(ts)
    }
    fn tname(&mut self) -> Result<Digest, RoundtripError> { match self.u64()? { 0 => CANON_TARGETS.get(self.u64()? as usize).map(|s| h(s)).ok_or_else(|| RoundtripError::Tlv("tgt".into())), 1 => self.dig(), _ => self.err("tgt") } }
    fn topts(&mut self, o: &mut Vec<Tok>, lead: bool) -> Result<bool, RoundtripError> {
        let n = self.cnt()?;
        for j in 0..n { if j > 0 || lead { o.push(Tok::P(b',')); } o.extend([Tok::W(self.dig()?), Tok::P(b'=')]); match self.u64()? { 0 => o.push(Tok::S(self.dig()?)), 1 => o.push(kw(if self.bool()? { "true" } else { "false" })), 2 => o.extend([kw("id"), Tok::W(self.dig()?)]), 3 => o.extend([kw("ns"), Tok::N(self.u64()?)]), 4 => o.extend([kw("B"), Tok::N(self.u64()?)]), 5 => o.extend([kw("i64"), Tok::N(self.u64()?)]), _ => return self.err("topt") } }
        Ok(n > 0)
    }
    fn dclause(&mut self, o: &mut Vec<Tok>) -> Result<(), RoundtripError> {
        match self.u64()? {
            15 => BClause::Steps(self.bterms()?).emit(o), 1 => BClause::Effects(self.u64()?).emit(o), 2 => BClause::ExpSteps(self.bterms()?).emit(o), 3 => BClause::Queries(self.u64()?).emit(o), 4 => BClause::DeltaLen(self.dig()?, self.u64()?).emit(o), 12 => BClause::ErasedBits(self.u64()?).emit(o),
            14 => { let d = match self.u64()? { 0 => h("forward"), 1 => h("inverse"), 2 => h("encode"), 3 => h("decode"), 4 => self.dig()?, _ => return self.err("dir") }; BClause::DirSteps(d, self.bterms()?).emit(o); }
            5 => { o.extend([kw("target"), Tok::P(b'('), Tok::W(self.tname()?)]); self.topts(o, true)?; o.push(Tok::P(b')')); }
            6 => { let (k, n) = (self.u64()?, self.cnt()?); o.push(kw("optimize")); if k == 2 { o.extend([kw("pareto"), Tok::P(b'(')]); } for j in 0..n { if k == 2 && j > 0 { o.push(Tok::P(b',')); } o.extend([kw(if self.bool()? { "maximize" } else { "minimize" }), Tok::W(self.dig()?)]); } if k == 2 { o.push(Tok::P(b')')); } }
            7 => { o.extend([kw("critic"), Tok::W(self.dig()?), Tok::P(b'{')]); opt_s(o, "dataset", self.odig()?); self.opt_u("min_samples", o)?; if self.bool()? { o.push(kw("confidence")); self.rat_t(o)?; } self.rep(|r| { o.extend([kw("metric"), Tok::W(r.dig()?), Tok::P(b'=')]); r.ee(o) })?; o.push(Tok::P(b'}')); }
            8 => { let m = self.dig()?; let op = match self.u64()? { 0 => 4, 1 => 5, 2 => 6, 3 => 7, 4 => 8, 5 => 9, _ => return self.err("cmp") }; o.extend([kw("require"), Tok::W(m), Tok::Op(op)]); match self.u64()? { 0 => o.extend([kw("ns"), Tok::N(self.u64()?)]), 1 => o.extend([kw("B"), Tok::N(self.u64()?)]), 2 => { o.push(kw("rat")); self.rat_t(o)?; } _ => return self.err("mv") } if self.bool()? { o.push(kw("confidence")); self.rat_t(o)?; } opt_w(o, "under", self.odig()?); }
            9 => {
                o.extend([kw("telemetry"), Tok::P(b'{')]); self.opt_u("retention", o)?; self.opt_u("max_size", o)?;
                if self.bool()? { let r = match self.u64()? { 0 => h("none"), 1 => h("on_divergence_or_reject"), 2 => h("on_reject"), 3 => h("all"), 4 => self.dig()?, _ => return self.err("rep") }; o.extend([kw("replays"), Tok::W(r)]); }
                if self.bool()? { let s = match self.u64()? { 0 => h("local_ring"), 1 => h("otlp"), 2 => h("wrela_collector"), 3 => self.dig()?, _ => return self.err("snk") }; o.extend([kw("sink"), Tok::W(s)]); }
                opt_s(o, "endpoint", self.odig()?); o.push(Tok::P(b'}'));
            }
            10 => self.rep(|r| { o.extend([kw(match r.u64()? { 0 => "within", 1 => "jitter", _ => return r.err("dl") }), Tok::N(r.u64()?)]); Ok(()) })?,
            11 => {
                o.extend([kw("topology"), Tok::P(b'{')]); self.opt_u("nodes", o)?;
                let rn = self.cnt()?; if rn > 0 { o.extend([kw("replicas"), Tok::P(b'{')]); for _ in 0..rn { o.extend([Tok::W(self.dig()?), Tok::P(b':'), Tok::N(self.u64()?)]); } o.push(Tok::P(b'}')); }
                if self.bool()? { o.extend([kw("failure_domains"), Tok::W(self.dig()?)]); let mut ot = Vec::new(); if self.topts(&mut ot, false)? { o.push(Tok::P(b'(')); o.extend(ot); o.push(Tok::P(b')')); } }
                let pn = self.cnt()?; if pn > 0 { o.extend([kw("placement"), Tok::P(b'{')]); for _ in 0..pn { o.extend([Tok::W(self.dig()?), Tok::Op(1), kw("target"), Tok::P(b'('), Tok::W(self.tname()?)]); self.topts(o, true)?; o.push(Tok::P(b')')); } o.push(Tok::P(b'}')); }
                let tn = self.cnt()?; if tn > 0 { o.extend([kw("transport"), Tok::P(b'{')]); for _ in 0..tn { o.extend([Tok::W(self.dig()?), Tok::Op(1), Tok::W(self.dig()?)]); let mut ot = Vec::new(); if self.topts(&mut ot, false)? { o.push(Tok::P(b'(')); o.extend(ot); o.push(Tok::P(b')')); } } o.push(Tok::P(b'}')); }
                if self.bool()? { o.extend([kw("coord"), Tok::N(self.u64()?), Tok::N(self.u64()?)]); } self.opt_u("neighborhood", o)?; self.opt_u("max_wire_length", o)?; o.push(Tok::P(b'}'));
            } _ => return self.err("dclause"),
        } Ok(())
    }
}

// 5. Vocab Resolution (Zero .cas/ Reads, Cycle & Unresolved Rejection) + Main Round-Trip Verifier
fn check_no_cas(p: &Path, cas: Option<&Path>) -> Result<(), RoundtripError> {
    if p.components().any(|c| matches!(c, Component::Normal(s) if s == ".cas")) { return Err(RoundtripError::Vocab(format!("forbidden .cas/ vocab path '{}'", p.display()))); }
    if let Some(cr) = cas && fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf()).starts_with(fs::canonicalize(cr).unwrap_or_else(|_| cr.to_path_buf())) { return Err(RoundtripError::Vocab(format!("vocab path '{}' overlaps .cas/", p.display()))); } Ok(())
}
fn parse_vocabs(b: &[u8]) -> Result<Vec<VocabM>, RoundtripError> { Ok(SrcP::new(&lex_source(b)?).p_file()?.inline_vocabs.into_values().collect()) }
fn resolve_vocabs(pf: &ParsedFile, sp: Option<&Path>, vs: &[(&Path, &[u8])], cas: Option<&Path>) -> Result<Vec<VocabM>, RoundtripError> {
    let mut disk: BTreeMap<String, VocabM> = BTreeMap::new();
    for (p, b) in vs { check_no_cas(p, cas)?; for vm in parse_vocabs(b)? { disk.insert(vm.name.clone(), vm); } }
    if let Some(dir) = sp.and_then(Path::parent) && check_no_cas(dir, cas).is_ok() && let Ok(rd) = fs::read_dir(dir) {
        let mut ps: Vec<PathBuf> = rd.filter_map(Result::ok).map(|e| e.path()).filter(|p| p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("wrela") && p.file_name().and_then(|s| s.to_str()).is_some_and(|n| n.starts_with("vocab_"))).collect();
        ps.sort(); for p in ps { check_no_cas(&p, cas)?; if let Ok(b) = fs::read(&p) { for vm in parse_vocabs(&b)? { disk.entry(vm.name.clone()).or_insert(vm); } } }
    }
    let mut bi: BTreeMap<String, VocabM> = BTreeMap::new();
    for s in BUILTIN_VOCAB_SRCS { for vm in parse_vocabs(s.as_bytes())? { bi.insert(vm.name.clone(), vm); } }
    let (mut order, mut ving, mut ved, mut seen) = (Vec::new(), BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    fn dfs(n: &str, inl: &BTreeMap<String, VocabM>, dsk: &BTreeMap<String, VocabM>, bi: &BTreeMap<String, VocabM>, ving: &mut BTreeSet<String>, ved: &mut BTreeSet<String>, ord: &mut Vec<String>) -> Result<(), RoundtripError> {
        if ved.contains(n) { return Ok(()); }
        if !ving.insert(n.to_string()) { return Err(RoundtripError::Vocab(format!("cyclic 'use vocab' involving '{n}'"))); }
        let (vm, is_inl) = if let Some(v) = inl.get(n) { (v, true) } else if let Some(v) = dsk.get(n) { (v, false) } else if let Some(v) = bi.get(n) { (v, false) } else { return Err(RoundtripError::Vocab(format!("unresolved vocab '{n}'"))); };
        for dep in &vm.uses { dfs(dep, inl, dsk, bi, ving, ved, ord)?; }
        ving.remove(n); ved.insert(n.to_string()); if !is_inl { ord.push(n.to_string()); } Ok(())
    }
    for n in &pf.req_vocabs { if seen.insert(n.clone()) { dfs(n, &pf.inline_vocabs, &disk, &bi, &mut ving, &mut ved, &mut order)?; } }
    Ok(order.into_iter().filter_map(|n| disk.remove(&n).or_else(|| bi.remove(&n))).collect())
}

fn pu(v: &mut Vec<Digest>, d: Digest) { if !v.contains(&d) { v.push(d); } }
fn ty_sec(tm: &TyMeta, st: &HashMap<&str, &StructM>, vis: &mut HashSet<String>) -> bool { let chk = |n: &str, vis: &mut HashSet<String>| { if !vis.insert(n.to_string()) { return false; } let r = st.get(n).is_some_and(|s| s.fields.iter().any(|f| ty_sec(f, st, vis))); vis.remove(n); r }; tm.secret || tm.named.as_deref().is_some_and(|n| chk(n, vis)) || tm.inners.iter().any(|n| chk(n, vis)) }
fn ty_bnds(tm: &TyMeta, pm: &HashMap<Digest, u64>) -> Option<(u64, u64)> { let (a, b) = tm.arr.as_ref()?; let ev = |d: &DimM| match d { DimM::Lit(v) => Some(*v), DimM::Param(k) => pm.get(k).copied() }; let mn = ev(a).unwrap_or(1); Some((mn, ev(b).unwrap_or(mn))) }
fn eval_bud(def: Budget5, b1: &[BClause], dep: Option<&DeployM>, pm: &HashMap<Digest, u64>, am: &HashMap<Digest, (u64, u64)>) -> (Budget5, Option<u64>) {
    let (mut sb, mut eff) = (def, None);
    for bs in [Some(b1), dep.map(|d| d.budgets.as_slice())].into_iter().flatten() { let mut hs = false; for b in bs { match b { BClause::Steps(t) => { sb = lower_bterms(t, pm, am); hs = true; } BClause::DirSteps(_, t)|BClause::ExpSteps(t) if !hs => sb = lower_bterms(t, pm, am), BClause::Effects(e) => eff = Some(*e), _ => {} } } }
    (sb.norm(), eff)
}
struct Hdr { kind: u64, strat: u64, prod: bool, rec: u64, hyp: bool, per: bool, ode: bool, secs: Vec<Digest>, lins: Vec<Digest>, exts: Vec<(Digest, u64)> }
fn check_beh_tlv(bw: &[u64], eh: &Hdr, eitems: &[(u64, Vec<Tok>)], evs: &[VocabM]) -> Result<Vec<(Digest, BehaviorId)>, RoundtripError> {
    let mut r = TlvR::new(bw);
    let (k, st, pr, rc, hy, pe, od) = (r.u64()?, r.u64()?, r.bool()?, r.u64()?, r.bool()?, r.bool()?, r.bool()?);
    let (mut sc, mut ln, mut ex) = (Vec::new(), Vec::new(), Vec::new());
    r.rep(|r| { sc.push(r.dig()?); Ok(()) })?; r.rep(|r| { ln.push(r.dig()?); Ok(()) })?; r.rep(|r| { ex.push((r.dig()?, r.u64()?)); Ok(()) })?;
    if (k, st, pr, rc, hy, pe, od) != (eh.kind, eh.strat, eh.prod, eh.rec, eh.hyp, eh.per, eh.ode) || sc != eh.secs || ln != eh.lins || ex != eh.exts { return Err(RoundtripError::Mismatch("BehaviorWire header mismatch".into())); }
    let tot = r.cnt()?; if tot != eitems.len() + evs.len() { return Err(RoundtripError::Mismatch("BehaviorWire item count mismatch".into())); }
    let (mut cbs, mut dec) = (Vec::new(), Vec::with_capacity(tot));
    for _ in 0..tot { let len = r.cnt()?; let end = r.i.checked_add(len).ok_or_else(|| RoundtripError::Tlv("len".into()))?; if end > r.w.len() { return Err(RoundtripError::Tlv("trunc".into())); } let mut ir = TlvR::new(&r.w[r.i..end]); dec.push(ir.item(&mut cbs)?); ir.done()?; r.i = end; }
    r.done()?;
    for (j, ev) in evs.iter().enumerate() { if dec[eitems.len() + j] != (105, ev.toks.clone()) { return Err(RoundtripError::Vocab(format!("external vocab '{}' TLV mismatch", ev.name))); } }
    for (j, (e, d)) in eitems.iter().zip(dec.iter()).enumerate() { if e != d { return Err(RoundtripError::Mismatch(format!("item {j} token mismatch"))); } }
    Ok(cbs)
}

#[allow(clippy::too_many_arguments)]
pub fn verify_spec_roundtrip(
    spec_bytes: &[u8], spec_path: Option<&Path>, vocab_sources: &[(&Path, &[u8])], behavior_tlv_bytes: &[u8],
    deploy_tlv_bytes: &[u8], child_tlvs: &[(&str, &[u8])], defaults_bytes: &[u8], cas_root: Option<&Path>,
) -> Result<VerifiedSpecDigest, RoundtripError> {
    let pf = SrcP::new(&lex_source(spec_bytes)?).p_file()?;
    let evs = resolve_vocabs(&pf, spec_path, vocab_sources, cas_root)?;
    let (mut st_m, mut ls_m, mut bp, mut lins, mut exts) = (HashMap::new(), HashSet::new(), HashMap::new(), Vec::new(), Vec::new());
    for ev in &evs { for &(d, v) in &ev.params { bp.insert(d, v); } for st in &ev.structs { st_m.insert(st.name.as_str(), st); if st.linear { ls_m.insert(st.name.as_str()); } } }
    for &(d, v) in &pf.top_params { bp.insert(d, v); }
    for st in pf.top_structs.iter().chain(pf.inline_vocabs.values().flat_map(|v| v.structs.iter())) { st_m.insert(st.name.as_str(), st); if st.linear { ls_m.insert(st.name.as_str()); pu(&mut lins, h(&st.name)); } }
    let push_vb_ext = |tk: &[Tok], out: &mut Vec<(Digest, u64)>| { if let Some(Tok::W(vd)) = tk.get(1) && let Some(vb) = pf.inline_vocabs.values().find(|v| h(&v.name) == *vd) { for ep in &vb.externs { out.push((h(&ep.0), ep.1)); } } };
    for it in &pf.items { match it { PItem::Ext(n, ac, _) => exts.push((h(n), *ac)), PItem::Beh(105, t) => push_vb_ext(t, &mut exts), _ => {} } }
    let mach_m: HashMap<&str, &BlockM> = pf.blocks.iter().filter(|b| b.tag == 4).map(|b| (b.name.as_str(), b)).collect();
    let dep_m: HashMap<&str, &DeployM> = pf.deploys.iter().map(|d| (d.name.as_str(), d)).collect();
    let comp_used: HashSet<&str> = pf.blocks.iter().filter(|b| b.tag == 7).flat_map(|c| c.uses.iter().map(|(_, m)| m.as_str())).collect();
    let (mut prod, mut hyp, mut per, mut ode, mut rec) = (false, pf.has_top_hyper, false, false, None::<u64>);
    let rl = |tm: &TyMeta, out: &mut Vec<Digest>| { if let Some(ref n) = tm.named && (tm.linear || ls_m.contains(n.as_str())) { pu(out, h(n)); } };
    for b in &pf.blocks {
        prod |= b.within.is_some(); hyp |= b.has_hyper; per |= b.has_persist; ode |= b.has_ode;
        if let Some(r) = b.min_rec { rec = Some(rec.map_or(r, |c| c.min(r))); }
        if matches!(b.tag, 3 | 5) { for (_, tm) in &b.inputs { rl(tm, &mut lins); } for tm in &b.outputs { rl(tm, &mut lins); } }
        if b.tag == 4 { for (_, tm) in &b.states { rl(tm, &mut lins); } for tm in b.eff_tys.iter().chain(b.hdr_tys.iter()) { rl(tm, &mut lins); } for ep in &b.externs { exts.push((h(&ep.0), ep.1)); } if b.assumes_cnt > 0 { exts.push((h(&format!("{}_assumptions", b.name)), b.assumes_cnt)); } }
    }
    let prim = [7u64, 4, 5, 111, 8, 6, 3].into_iter().find_map(|tg| pf.blocks.iter().find(|b| b.tag == tg));
    let (mut secs, mut vis, mut cbuds, mut sw5, ea) = (Vec::new(), HashSet::new(), Vec::new(), None, HashMap::new());
    let (kind, pname, pbud, peff) = if let Some(pb) = prim {
        let mut lp = bp.clone(); for &(d, v) in &pb.params { lp.insert(d, v); }
        let arrs: HashMap<_, _> = pb.inputs.iter().chain(pb.states.iter()).filter_map(|(n, tm)| ty_bnds(tm, &lp).map(|b| (h(n), b))).collect();
        if pb.tag == 7 {
            let (mut seen, mut mce) = (BTreeSet::new(), 0u64);
            for (al, mn) in pb.uses.iter().chain(pb.spawns.iter()) {
                if !seen.insert(al.as_str()) { continue; }
                let m = mach_m.get(mn.as_str()).ok_or_else(|| RoundtripError::Parse(format!("unknown child '{mn}'")))?;
                let mut mp = bp.clone(); for &(d, v) in &m.params { mp.insert(d, v); }
                for (sn, tm) in &m.states { if ty_sec(tm, &st_m, &mut vis) { pu(&mut secs, h(&format!("{al}.{sn}"))); } }
                let (cb, ce) = eval_bud(DEF_MACH_B, &m.budgets, dep_m.get(mn.as_str()).copied(), &mp, &ea);
                let me = ce.unwrap_or(if pf.has_v3_beh { m.effects_cnt } else { m.max_emits }); mce = mce.max(me); cbuds.push((cb, me));
            }
            let (cb, ce) = eval_bud(DEF_COMP_B, &pb.budgets, dep_m.get(pb.name.as_str()).copied(), &bp, &ea);
            let de = if pf.has_v3_beh || pb.exp_eff_empty { 0 } else { mce.max(1).saturating_mul(pb.max_hops.unwrap_or(8) + 1).min(64) };
            (7, pb.name.as_str(), cb, ce.unwrap_or(de))
        } else {
            if pb.tag == 3 { if pf.has_v3_beh { for (n, tm) in &pb.inputs { if ty_sec(tm, &st_m, &mut vis) { pu(&mut secs, h(n)); } } } } else { for (n, tm) in &pb.states { if ty_sec(tm, &st_m, &mut vis) { pu(&mut secs, h(n)); } } }
            if let Some(ref wt) = pb.within { sw5 = Some(lower_bterms(wt, &lp, &arrs)); }
            let def = match pb.tag { 3 | 6 => DEF_PURE_B, 5 => sw5.unwrap_or(DEF_MACH_B), _ => DEF_MACH_B };
            let (b, e) = eval_bud(def, &pb.budgets, dep_m.get(pb.name.as_str()).copied(), &lp, &arrs);
            let de = if pb.tag == 4 { if pf.has_v3_beh { pb.effects_cnt } else { pb.max_emits } } else { 0 };
            (if pb.tag == 111 { 4 } else { pb.tag }, pb.name.as_str(), b, e.unwrap_or(de))
        }
    } else if pf.has_vocab_or_def { (9, "", DEF_PURE_B, 0) } else { return Err(RoundtripError::Parse("no primary spec".into())); };

    let ehdr = Hdr { kind, strat: pf.strat, prod, rec: rec.unwrap_or(0), hyp, per, ode, secs, lins: if pf.has_v3_beh { lins } else { Vec::new() }, exts: if pf.has_v3_beh { exts } else { Vec::new() } };
    let eitems: Vec<_> = pf.items.iter().filter_map(|it| match it { PItem::Beh(t, tk) => Some((*t, tk.clone())), PItem::Ext(_, _, tk) => Some((106, tk.clone())), PItem::Hyper(_, tk) => Some((112, tk.clone())), PItem::Block(bi) => { let b = &pf.blocks[*bi]; (!(b.tag == 4 && comp_used.contains(b.name.as_str()))).then(|| (b.tag, b.toks.clone())) } PItem::Deploy => None }).collect();
    let cbids = check_beh_tlv(&words_le(behavior_tlv_bytes, "behavior TLV")?, &ehdr, &eitems, &evs)?;
    if let Some(c) = prim.filter(|b| b.tag == 7) {
        let cmap: HashMap<&str, &[u8]> = child_tlvs.iter().copied().collect();
        let all_c: Vec<_> = c.uses.iter().chain(c.spawns.iter()).map(|(a, m)| (a.as_str(), m.as_str())).collect();
        if cbids.len() != all_c.len() { return Err(RoundtripError::Mismatch("compose child count".into())); }
        for ((al, mn), &(cd, cbid)) in all_c.iter().zip(cbids.iter()) {
            if h(al) != cd { return Err(RoundtripError::Mismatch("compose child alias".into())); }
            let cb = cmap.get(al).ok_or_else(|| RoundtripError::Mismatch(format!("missing --child-tlv '{al}'")))?;
            if BehaviorId(dom_hash("wrela.behavior.v3", defaults_bytes, cb)) != cbid { return Err(RoundtripError::Mismatch(format!("child '{al}' BehaviorId mismatch"))); }
            let m = mach_m.get(mn).ok_or_else(|| RoundtripError::Parse("unknown child".into()))?;
            let (mut ci, mut cl, mut ce, mut cs, mut ch) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), m.has_hyper);
            for st in pf.top_structs.iter().chain(pf.inline_vocabs.values().chain(evs.iter()).flat_map(|v| v.structs.iter())) { if st.linear { pu(&mut cl, h(&st.name)); } }
            for tm in m.eff_tys.iter().chain(m.hdr_tys.iter()) { rl(tm, &mut cl); }
            for it in &pf.items { match it { PItem::Beh(t @ 100..=110, tk) => { if *t == 105 { push_vb_ext(tk, &mut ce); } ci.push((*t, tk.clone())); } PItem::Ext(n, ac, tk) => { ce.push((h(n), *ac)); ci.push((106, tk.clone())); } PItem::Hyper(t, tk) if t == mn => { ch = true; ci.push((112, tk.clone())); } PItem::Block(bi) if pf.blocks[*bi].tag == 4 && pf.blocks[*bi].name == *mn => ci.push((4, pf.blocks[*bi].toks.clone())), _ => {} } }
            for ep in &m.externs { ce.push((h(&ep.0), ep.1)); } if m.assumes_cnt > 0 { ce.push((h(&format!("{}_assumptions", m.name)), m.assumes_cnt)); }
            for ev in &evs { for ep in &ev.externs { let d = h(&ep.0); if !ce.iter().any(|x| x.0 == d) { ce.push((d, ep.1)); } } }
            for (sn, tm) in &m.states { if ty_sec(tm, &st_m, &mut vis) { pu(&mut cs, h(sn)); } }
            check_beh_tlv(&words_le(cb, "child TLV")?, &Hdr { kind: 4, strat: pf.strat, prod: false, rec: m.min_rec.unwrap_or(0), hyp: ch, per: m.has_persist, ode: m.has_ode, secs: cs, lins: cl, exts: ce }, &ci, &evs)?;
        }
    }
    let dep_w = words_le(deploy_tlv_bytes, "deploy TLV")?; let mut dr = TlvR::new(&dep_w);
    if dr.u64()? != 0 || dr.budget5()? != pbud || dr.u64()? != 1 || dr.u64()? != peff { return Err(RoundtripError::Mismatch("DeployWire Tag 0/1 mismatch".into())); }
    let fstreams: Vec<_> = pf.blocks.iter().filter(|b| b.tag == 5).filter_map(|s| s.within.as_ref().map(|w| (s.name.as_str(), w))).collect();
    if sw5.is_some() || !fstreams.is_empty() {
        if dr.u64()? != 13 || (if dr.bool()? { Some(dr.budget5()?) } else { None }) != sw5 || dr.cnt()? != fstreams.len() { return Err(RoundtripError::Mismatch("DeployWire Tag 13 mismatch".into())); }
        for (sn, wt) in &fstreams { if dr.dig()? != h(sn) { return Err(RoundtripError::Mismatch("stream name mismatch".into())); } let (mut a, mut b) = (Vec::new(), Vec::new()); emit_bterms(wt, &mut a); emit_bterms(&dr.bterms()?, &mut b); if a != b { return Err(RoundtripError::Mismatch("stream within mismatch".into())); } }
    }
    if kind == 7 { if dr.cnt()? != cbuds.len() { return Err(RoundtripError::Mismatch("compose child budget count".into())); } for &(cb, ce) in &cbuds { if dr.u64()? != 0 || dr.budget5()? != cb || dr.u64()? != 1 || dr.u64()? != ce { return Err(RoundtripError::Mismatch("compose child budget mismatch".into())); } } }
    let einl: Vec<_> = pf.items.iter().filter_map(|it| match it { PItem::Block(bi) => { let b = &pf.blocks[*bi]; (matches!(b.tag, 3|4|7) && (b.budgets.iter().any(BClause::is_v3) || (b.name != pname && !b.budgets.is_empty()))).then(|| { let mut tk = Vec::new(); for bc in &b.budgets { bc.emit(&mut tk); } (h(&b.name), tk) }) } _ => None }).collect();
    if dr.cnt()? != einl.len() { return Err(RoundtripError::Mismatch("inline budget block count".into())); }
    for (ed, etk) in &einl { if dr.dig()? != *ed { return Err(RoundtripError::Mismatch("inline budget target".into())); } let mut dtk = Vec::new(); dr.rep(|r| r.dclause(&mut dtk))?; if dtk != *etk { return Err(RoundtripError::Mismatch("inline budget clauses mismatch".into())); } }
    if dr.cnt()? != pf.deploys.len() { return Err(RoundtripError::Mismatch("deploy block count".into())); }
    for d in &pf.deploys {
        let mut dtk = vec![kw("deploy"), Tok::W(dr.dig()?), Tok::P(b'{')];
        dr.rep(|r| { let l = r.cnt()?; let end = r.i.checked_add(l).ok_or_else(|| RoundtripError::Tlv("dlen".into()))?; if end > r.w.len() { return Err(RoundtripError::Tlv("dtrunc".into())); } let mut cr = TlvR::new(&r.w[r.i..end]); cr.dclause(&mut dtk)?; cr.done()?; r.i = end; Ok(()) })?;
        dtk.push(Tok::P(b'}')); if dtk != d.toks { return Err(RoundtripError::Mismatch(format!("deploy '{}' token mismatch", d.name))); }
    }
    dr.done()?;
    let behavior_id = BehaviorId(dom_hash("wrela.behavior.v3", defaults_bytes, behavior_tlv_bytes));
    let pw = if kind == 7 { 9 + 8 * cbuds.len() } else { 8 };
    let v2 = sw5.is_none() && fstreams.is_empty() && einl.is_empty() && (pf.deploys.is_empty() || (pf.deploys.len() == 1 && pf.deploys[0].name == pname && pf.deploys[0].is_v2_only));
    let dep_sl = if v2 && pw * 8 <= deploy_tlv_bytes.len() { &deploy_tlv_bytes[..pw * 8] } else { deploy_tlv_bytes };
    let deploy_id = DeployId(dom_hash("wrela.deploy.v3", behavior_id.as_bytes(), dep_sl));
    Ok(VerifiedSpecDigest { spec_sha256: sha256(spec_bytes), behavior_id, deploy_id, behavior_tlv_sha256: sha256(behavior_tlv_bytes), deploy_tlv_sha256: sha256(deploy_tlv_bytes), resolved_vocabs: evs.into_iter().map(|v| v.name).collect() })
}
