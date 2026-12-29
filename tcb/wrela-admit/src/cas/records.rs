//! Core Tier 0A cost bounds, receipt/archive types, RV64 niche classification,
//! monotone dominance order, and crash-safe CAS record codecs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::elf::{is_rvv_word, is_zkr_seed_word};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{CoreKernelId, TargetConeId, validate_target_module_name};
use crate::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

const HEAD_CHECKSUM_DOMAIN: &str = "wrela.cas.head.v1";
pub const RESERVED_STDLIB_MODULES: &[&str] = &[
    "Init",
    "Std",
    "Lean",
    "Wrela",
    "WrelaCore",
    "WrelaTargets",
    "WrelaCI",
    "Challenge",
    "Solution",
    "Core",
    "Lake",
];
pub fn validate_stdlib_module_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("stdlib module name must be non-empty".into());
    }
    let top = name.split('.').next().unwrap_or("");
    if RESERVED_STDLIB_MODULES.contains(&top) || RESERVED_STDLIB_MODULES.contains(&name) {
        return Err(format!(
            "stdlib module name '{name}' collides with reserved module '{top}'"
        ));
    }
    let mut cs = name.chars();
    if !cs.next().is_some_and(|c| c.is_ascii_alphabetic())
        || !cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(format!(
            "stdlib module name '{name}' must be a valid single-segment ASCII Lean identifier"
        ));
    }
    Ok(())
}
const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
const fn ceil_div_u128(n: u128, d: u128) -> u128 {
    if d == 0 || n == 0 {
        0
    } else {
        let q = n / d;
        if n.is_multiple_of(d) { q } else { q + 1 }
    }
}
const fn nat_log2(n: u64) -> u64 {
    if n <= 1 {
        0
    } else {
        (63 - n.leading_zeros()) as u64
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct CostVec {
    pub alu: u64,
    pub mem: u64,
    pub branch: u64,
    pub mul_div: u64,
}
impl CostVec {
    pub const fn total(&self) -> u64 {
        self.alu
            .saturating_add(self.mem)
            .saturating_add(self.branch)
            .saturating_add(self.mul_div)
    }
    pub const fn le(&self, o: &Self) -> bool {
        self.alu <= o.alu
            && self.mem <= o.mem
            && self.branch <= o.branch
            && self.mul_div <= o.mul_div
    }
    pub const fn dominates(&self, o: &Self) -> bool {
        self.le(o)
            && (self.alu < o.alu
                || self.mem < o.mem
                || self.branch < o.branch
                || self.mul_div < o.mul_div)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AxisBound {
    pub lin_num: u64,
    pub lin_den: u64,
    pub log_mul: u64,
    pub quad_mul: u64,
    pub const_val: u64,
}
impl Default for AxisBound {
    fn default() -> Self {
        Self::zero()
    }
}
impl AxisBound {
    pub const fn zero() -> Self {
        Self {
            lin_num: 0,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 0,
        }
    }
    pub const fn linear(per_n: u64, const_val: u64) -> Self {
        Self {
            lin_num: per_n,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val,
        }
    }
    pub const fn constant(const_val: u64) -> Self {
        Self::linear(0, const_val)
    }
    pub const fn is_valid(&self) -> bool {
        self.lin_den >= 1
    }
    pub const fn eval_u128(&self, n: u64) -> u128 {
        ceil_div_u128((self.lin_num as u128) * (n as u128), self.lin_den as u128)
            .saturating_add((self.log_mul as u128).saturating_mul(nat_log2(n) as u128))
            .saturating_add(
                (self.quad_mul as u128).saturating_mul((n as u128).saturating_mul(n as u128)),
            )
            .saturating_add(self.const_val as u128)
    }
    pub const fn eval(&self, n: u64) -> u64 {
        let t = self.eval_u128(n);
        if t > u64::MAX as u128 {
            u64::MAX
        } else {
            t as u64
        }
    }
    pub const fn normalize(self) -> Self {
        if self.lin_num == 0 {
            Self {
                lin_num: 0,
                lin_den: 1,
                ..self
            }
        } else {
            let d = if self.lin_den == 0 { 1 } else { self.lin_den };
            let g = gcd_u128(self.lin_num as u128, d as u128) as u64;
            Self {
                lin_num: self.lin_num / g,
                lin_den: d / g,
                ..self
            }
        }
    }
    pub fn to_lean_literal(&self) -> String {
        format!(
            "{{ linNum := {}, linDen := {}, logMul := {}, quadMul := {}, constVal := {} }}",
            self.lin_num, self.lin_den, self.log_mul, self.quad_mul, self.const_val
        )
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct CostBound {
    pub alu: AxisBound,
    pub mem: AxisBound,
    pub branch: AxisBound,
    pub mul_div: AxisBound,
}
impl CostBound {
    pub const fn zero() -> Self {
        Self {
            alu: AxisBound::zero(),
            mem: AxisBound::zero(),
            branch: AxisBound::zero(),
            mul_div: AxisBound::zero(),
        }
    }
    #[allow(clippy::too_many_arguments)]
    pub const fn from_linear(
        a1: u64,
        a0: u64,
        m1: u64,
        m0: u64,
        b1: u64,
        b0: u64,
        md1: u64,
        md0: u64,
    ) -> Self {
        Self {
            alu: AxisBound::linear(a1, a0),
            mem: AxisBound::linear(m1, m0),
            branch: AxisBound::linear(b1, b0),
            mul_div: AxisBound::linear(md1, md0),
        }
    }
    pub const fn is_valid(&self) -> bool {
        self.alu.is_valid()
            && self.mem.is_valid()
            && self.branch.is_valid()
            && self.mul_div.is_valid()
    }
    pub const fn eval(&self, n: u64) -> CostVec {
        CostVec {
            alu: self.alu.eval(n),
            mem: self.mem.eval(n),
            branch: self.branch.eval(n),
            mul_div: self.mul_div.eval(n),
        }
    }
    pub const fn total_steps_u128(&self, n: u64) -> u128 {
        self.alu
            .eval_u128(n)
            .saturating_add(self.mem.eval_u128(n))
            .saturating_add(self.branch.eval_u128(n))
            .saturating_add(self.mul_div.eval_u128(n))
    }
    pub const fn dominates_at(&self, n: u64, o: &Self) -> bool {
        let (a1, a2, a3, a4, b1, b2, b3, b4) = (
            self.alu.eval_u128(n),
            self.mem.eval_u128(n),
            self.branch.eval_u128(n),
            self.mul_div.eval_u128(n),
            o.alu.eval_u128(n),
            o.mem.eval_u128(n),
            o.branch.eval_u128(n),
            o.mul_div.eval_u128(n),
        );
        a1 <= b1 && a2 <= b2 && a3 <= b3 && a4 <= b4 && (a1 < b1 || a2 < b2 || a3 < b3 || a4 < b4)
    }
    pub fn parse(csv: &str) -> Result<Self, String> {
        let s = csv.trim();
        if s.is_empty() {
            return Err("empty cost bound".into());
        }
        if s.contains('=') {
            return Self::parse_named(s);
        }
        let vals: Vec<u64> = s
            .split(',')
            .map(str::trim)
            .map(|f| {
                if f.is_empty() || !f.bytes().all(|b| b.is_ascii_digit()) {
                    Err(format!("invalid CSV coefficient '{f}'"))
                } else {
                    f.parse::<u64>()
                        .map_err(|e| format!("invalid CSV coefficient '{f}': {e}"))
                }
            })
            .collect::<Result<_, _>>()?;
        match vals.as_slice() {
            [a1, a0, m1, m0, b1, b0, d1, d0] => {
                Ok(Self::from_linear(*a1, *a0, *m1, *m0, *b1, *b0, *d1, *d0))
            }
            v if v.len() == 20 => {
                let ax = |i: usize, nm: &str| {
                    if v[i + 1] == 0 {
                        Err(format!("axis '{nm}' den == 0"))
                    } else {
                        Ok(AxisBound {
                            lin_num: v[i],
                            lin_den: v[i + 1],
                            log_mul: v[i + 2],
                            quad_mul: v[i + 3],
                            const_val: v[i + 4],
                        })
                    }
                };
                Ok(Self {
                    alu: ax(0, "alu")?,
                    mem: ax(5, "mem")?,
                    branch: ax(10, "branch")?,
                    mul_div: ax(15, "mul_div")?,
                })
            }
            _ => Err(format!(
                "expected 8-field or 20-field CSV cost bound, found {} fields",
                vals.len()
            )),
        }
    }
    fn parse_named(input: &str) -> Result<Self, String> {
        let (mut alu, mut mem, mut branch, mut mul_div) = (None, None, None, None);
        for entry in input.split(',').map(str::trim) {
            let (k, expr) = entry
                .split_once('=')
                .ok_or_else(|| format!("expected 'axis=expr', found '{entry}'"))?;
            let (mut ln, mut ld, mut lm, mut qm, mut cv) = (0u64, 1u64, 0u64, 0u64, 0u64);
            for term in expr.split('+').map(str::trim) {
                let t: String = term.chars().filter(|c| !c.is_whitespace()).collect();
                let pu = |s: &str| s.parse::<u64>().map_err(|_| format!("bad term '{term}'"));
                if let Some(p) = t.strip_suffix("*n^2") {
                    qm = qm.checked_add(pu(p)?).ok_or("overflow")?;
                } else if let Some(p) = t.strip_suffix("*log2(n)") {
                    lm = lm.checked_add(pu(p)?).ok_or("overflow")?;
                } else if let Some(p) = t.strip_suffix("*n") {
                    let (n, d) = if let Some((a, b)) = p.split_once('/') {
                        (pu(a)?, pu(b)?)
                    } else {
                        (pu(p)?, 1)
                    };
                    if d == 0 {
                        return Err("zero denominator".into());
                    }
                    ln = ln
                        .checked_mul(d)
                        .and_then(|x| n.checked_mul(ld).and_then(|y| x.checked_add(y)))
                        .ok_or("overflow")?;
                    ld = ld.checked_mul(d).ok_or("overflow")?;
                } else {
                    cv = cv.checked_add(pu(&t)?).ok_or("overflow")?;
                }
            }
            let ax = AxisBound {
                lin_num: ln,
                lin_den: ld,
                log_mul: lm,
                quad_mul: qm,
                const_val: cv,
            }
            .normalize();
            let slot = match k.trim() {
                "alu" => &mut alu,
                "mem" => &mut mem,
                "branch" => &mut branch,
                "mul_div" | "mulDiv" => &mut mul_div,
                o => return Err(format!("unknown cost axis '{o}'")),
            };
            if slot.replace(ax).is_some() {
                return Err(format!("duplicate cost axis '{}'", k.trim()));
            }
        }
        Ok(Self {
            alu: alu.unwrap_or_default(),
            mem: mem.unwrap_or_default(),
            branch: branch.unwrap_or_default(),
            mul_div: mul_div.unwrap_or_default(),
        })
    }
    pub fn to_csv(&self) -> String {
        self.to_wire_words()
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
    pub fn to_lean_literal(&self) -> String {
        format!(
            "{{ alu := {}, mem := {}, branch := {}, mulDiv := {} }}",
            self.alu.to_lean_literal(),
            self.mem.to_lean_literal(),
            self.branch.to_lean_literal(),
            self.mul_div.to_lean_literal()
        )
    }
    pub const fn to_wire_words(&self) -> [u64; 20] {
        [
            self.alu.lin_num,
            self.alu.lin_den,
            self.alu.log_mul,
            self.alu.quad_mul,
            self.alu.const_val,
            self.mem.lin_num,
            self.mem.lin_den,
            self.mem.log_mul,
            self.mem.quad_mul,
            self.mem.const_val,
            self.branch.lin_num,
            self.branch.lin_den,
            self.branch.log_mul,
            self.branch.quad_mul,
            self.branch.const_val,
            self.mul_div.lin_num,
            self.mul_div.lin_den,
            self.mul_div.log_mul,
            self.mul_div.quad_mul,
            self.mul_div.const_val,
        ]
    }
}
impl fmt::Display for CostBound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_csv())
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DominanceVerdict {
    Dominates,
    Dominated,
    Equal,
    Incomparable,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateMetrics {
    pub receipt_id: Digest,
    pub cost: CostVec,
    pub cost_bound: CostBound,
    pub min_n: u64,
    pub max_n: u64,
    pub code_bytes: usize,
}
pub type ArchiveReceiptRef = CandidateMetrics;
impl CandidateMetrics {
    pub fn from_cost_bound(
        receipt_id: Digest,
        cost_bound: CostBound,
        min_n: u64,
        max_n: u64,
        code_bytes: usize,
    ) -> Self {
        Self {
            receipt_id,
            cost: cost_bound.eval(max_n),
            cost_bound,
            min_n,
            max_n,
            code_bytes,
        }
    }
    pub fn from_constant_cost(receipt_id: Digest, cost: CostVec, code_bytes: usize) -> Self {
        Self {
            receipt_id,
            cost,
            cost_bound: CostBound::from_linear(
                0,
                cost.alu,
                0,
                cost.mem,
                0,
                cost.branch,
                0,
                cost.mul_div,
            ),
            min_n: 1,
            max_n: 1,
            code_bytes,
        }
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("alu", JsonValue::Uint(self.cost.alu)),
            ("mem", JsonValue::Uint(self.cost.mem)),
            ("branch", JsonValue::Uint(self.cost.branch)),
            ("mul_div", JsonValue::Uint(self.cost.mul_div)),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
            ("min_n", JsonValue::Uint(self.min_n)),
            ("max_n", JsonValue::Uint(self.max_n)),
            ("code_bytes", JsonValue::Uint(self.code_bytes as u64)),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let (receipt_id, cost) = (
            req_dig(v, "receipt_id")?,
            CostVec {
                alu: v.req_u64("alu")?,
                mem: v.req_u64("mem")?,
                branch: v.req_u64("branch")?,
                mul_div: v.req_u64("mul_div")?,
            },
        );
        let cost_bound = match v.get("cost_bound_csv") {
            Some(c) => CostBound::parse(c.as_str().ok_or("cost_bound_csv must be string")?)?,
            None => {
                CostBound::from_linear(0, cost.alu, 0, cost.mem, 0, cost.branch, 0, cost.mul_div)
            }
        };
        let min_n = match v.get("min_n") {
            Some(x) => x.as_u64().ok_or("min_n must be u64")?,
            None => 1,
        };
        let max_n = match v.get("max_n") {
            Some(x) => x.as_u64().ok_or("max_n must be u64")?,
            None => min_n,
        };
        if min_n > max_n {
            return Err("invalid archive entry: min_n > max_n".into());
        }
        Ok(Self {
            receipt_id,
            cost,
            cost_bound,
            min_n,
            max_n,
            code_bytes: usize::try_from(v.req_u64("code_bytes")?)
                .map_err(|_| "code_bytes overflow")?,
        })
    }
}

macro_rules! impl_str_enum {
    ($(#[$meta:meta])* $name:ident, $label:literal, $( $var:ident => $s:literal ),+ $(,)?) => {
        $(#[$meta])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $name { $( $var ),+ }
        impl $name {
            pub const fn as_str(self) -> &'static str { match self { $( Self::$var => $s ),+ } }
            pub fn parse(s: &str) -> Result<Self, String> { match s.trim() { $( $s => Ok(Self::$var), )+ o => Err(format!("unknown {} '{o}'", $label)) } }
        }
    };
}
impl_str_enum!(ControlStyle, "control_style", Branchless => "branchless", Branching => "branching");
impl_str_enum!(IsaProfile, "isa_profile", Rv64I => "rv64i", Rv64IM => "rv64im", Rv64IZbb => "rv64i_zbb", Rv64IMZbb => "rv64im_zbb", Rv64IMV => "rv64imv", Rv64Ima => "rv64ima", Rv64ImaZkr => "rv64ima_zkr");
impl_str_enum!(SizeBucket, "size_bucket", Tiny => "tiny", Small => "small", Medium => "medium", Large => "large");
impl_str_enum!(ReuseBucket, "reuse_bucket", Standalone => "standalone", StdlibBacked => "stdlib_backed");
impl_str_enum!(CompositionStyle, "composition_style", Standalone => "standalone", Modular => "modular", Fused => "fused");
#[allow(clippy::derivable_impls)]
impl Default for CompositionStyle {
    fn default() -> Self {
        Self::Standalone
    }
}
impl fmt::Display for CompositionStyle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}
impl FromStr for CompositionStyle {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NicheKey {
    pub control_style: ControlStyle,
    pub isa_profile: IsaProfile,
    pub size_bucket: SizeBucket,
    pub reuse_bucket: ReuseBucket,
    pub composition_style: CompositionStyle,
}
impl NicheKey {
    pub fn to_json(self) -> JsonValue {
        JsonValue::object(vec![
            (
                "control_style",
                JsonValue::from(self.control_style.as_str()),
            ),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("size_bucket", JsonValue::from(self.size_bucket.as_str())),
            ("reuse_bucket", JsonValue::from(self.reuse_bucket.as_str())),
            (
                "composition_style",
                JsonValue::from(self.composition_style.as_str()),
            ),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            control_style: ControlStyle::parse(v.req_str("control_style")?)?,
            isa_profile: IsaProfile::parse(v.req_str("isa_profile")?)?,
            size_bucket: SizeBucket::parse(v.req_str("size_bucket")?)?,
            reuse_bucket: ReuseBucket::parse(v.req_str("reuse_bucket")?)?,
            composition_style: CompositionStyle::parse(v.req_str("composition_style")?)?,
        })
    }
}
impl fmt::Display for NicheKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}/{}/{}/{}/{}",
            self.control_style.as_str(),
            self.isa_profile.as_str(),
            self.size_bucket.as_str(),
            self.reuse_bucket.as_str(),
            self.composition_style.as_str()
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArchiveInsertOutcome {
    InsertedNewNiche,
    ReplacedDominated,
    ReplacedSmallerCode,
    KeptExisting,
}
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MapElitesArchive {
    pub cells: BTreeMap<NicheKey, ArchiveReceiptRef>,
    pub pareto: Vec<ArchiveReceiptRef>,
}
impl MapElitesArchive {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn record(&mut self, niche: NicheKey, cand: CandidateMetrics) -> ArchiveInsertOutcome {
        let out = match self.cells.get(&niche) {
            None => {
                self.cells.insert(niche, cand.clone());
                ArchiveInsertOutcome::InsertedNewNiche
            }
            Some(ex) => {
                let (lo, hi) = (cand.min_n.min(ex.min_n), cand.max_n.max(ex.max_n));
                match compare_cost_bound_range_with_rep(
                    &cand.cost_bound,
                    &ex.cost_bound,
                    lo,
                    hi,
                    hi,
                ) {
                    DominanceVerdict::Dominates => {
                        self.cells.insert(niche, cand.clone());
                        ArchiveInsertOutcome::ReplacedDominated
                    }
                    DominanceVerdict::Equal if cand.code_bytes < ex.code_bytes => {
                        self.cells.insert(niche, cand.clone());
                        ArchiveInsertOutcome::ReplacedSmallerCode
                    }
                    _ => ArchiveInsertOutcome::KeptExisting,
                }
            }
        };
        let mut pool = self.pareto.clone();
        pool.push(cand);
        let keep: BTreeSet<Digest> = pareto_frontier(&pool).into_iter().collect();
        let mut dedup = BTreeMap::new();
        for item in pool {
            if keep.contains(&item.receipt_id) {
                dedup.entry(item.receipt_id).or_insert(item);
            }
        }
        self.pareto = dedup.into_values().collect();
        out
    }
    pub fn referenced_receipts(&self) -> Vec<Digest> {
        self.cells
            .values()
            .chain(self.pareto.iter())
            .map(|c| c.receipt_id)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(2)),
            ("kind", JsonValue::from("archive_snapshot")),
            (
                "cells",
                JsonValue::Array(
                    self.cells
                        .iter()
                        .map(|(n, e)| {
                            JsonValue::object(vec![
                                ("niche", n.to_json()),
                                ("candidate", e.to_json()),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "pareto",
                JsonValue::Array(self.pareto.iter().map(ArchiveReceiptRef::to_json).collect()),
            ),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("kind")? != "archive_snapshot" {
            return Err("expected archive_snapshot".into());
        }
        let mut cells = BTreeMap::new();
        for item in v.req_array("cells")? {
            cells.insert(
                NicheKey::from_json(item.req_object("niche")?)?,
                ArchiveReceiptRef::from_json(item.req_object("candidate")?)?,
            );
        }
        Ok(Self {
            cells,
            pareto: v
                .req_array("pareto")?
                .iter()
                .map(ArchiveReceiptRef::from_json)
                .collect::<Result<_, _>>()?,
        })
    }
}

pub const fn isqrt_floor_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let mut x0 = 1u128 << (128 - n.leading_zeros()).div_ceil(2);
    loop {
        let x1 = (x0 + n / x0) >> 1;
        if x1 >= x0 {
            return x0;
        }
        x0 = x1;
    }
}
fn push_window(out: &mut BTreeSet<u64>, c: u64, r: u64, lo: u64, hi: u64) {
    for n in c.saturating_sub(r).max(lo)..=c.saturating_add(r).min(hi) {
        out.insert(n);
    }
}
const fn cb_le(a: &CostBound, b: &CostBound, n: u64) -> bool {
    a.alu.eval_u128(n) <= b.alu.eval_u128(n)
        && a.mem.eval_u128(n) <= b.mem.eval_u128(n)
        && a.branch.eval_u128(n) <= b.branch.eval_u128(n)
        && a.mul_div.eval_u128(n) <= b.mul_div.eval_u128(n)
}
const fn ax_eq(a: AxisBound, b: AxisBound) -> bool {
    let (a, b) = (a.normalize(), b.normalize());
    a.lin_num == b.lin_num
        && a.lin_den == b.lin_den
        && a.log_mul == b.log_mul
        && a.quad_mul == b.quad_mul
        && a.const_val == b.const_val
}

fn eval_range_order(
    new: &CostBound,
    old: &CostBound,
    min_n: u64,
    max_n: u64,
    rep_n: u64,
    mut nl: bool,
    mut ol: bool,
) -> (bool, bool) {
    if max_n - min_n <= 4096 {
        for n in min_n..=max_n {
            nl &= cb_le(new, old, n);
            ol &= cb_le(old, new, n);
            if !nl && !ol {
                return (false, false);
            }
        }
        return (nl, ol);
    }
    let mut pts = BTreeSet::new();
    push_window(&mut pts, min_n, 64, min_n, max_n);
    push_window(&mut pts, max_n, 64, min_n, max_n);
    push_window(&mut pts, rep_n.clamp(min_n, max_n), 8, min_n, max_n);
    for k in 0u32..64 {
        let p = 1u64 << k;
        if p >= min_n.saturating_sub(2) && p <= max_n.saturating_add(2) {
            push_window(&mut pts, p, 2, min_n, max_n);
        }
    }
    for (a, b) in [
        (&new.alu, &old.alu),
        (&new.mem, &old.mem),
        (&new.branch, &old.branch),
        (&new.mul_div, &old.mul_div),
    ] {
        let (a, b) = (a.normalize(), b.normalize());
        let (dq, dlog, den) = (
            a.quad_mul.abs_diff(b.quad_mul) as u128,
            a.log_mul.abs_diff(b.log_mul) as u128,
            (a.lin_den as u128) * (b.lin_den as u128),
        );
        let dl = ((a.lin_num as u128) * (b.lin_den as u128))
            .abs_diff((b.lin_num as u128) * (a.lin_den as u128));
        if dq > 0
            && dl > 0
            && let Some(ns) = dl.checked_div(dq.saturating_mul(2).saturating_mul(den))
            && ns <= u64::MAX as u128
        {
            push_window(&mut pts, ns as u64, 8, min_n, max_n);
        }
        if dq > 0 && dlog > 0 {
            let ns = isqrt_floor_u128(dlog.saturating_mul(14_427) / dq.saturating_mul(20_000));
            if ns <= u64::MAX as u128 {
                push_window(&mut pts, ns as u64, 8, min_n, max_n);
            }
        }
        if dl > 0
            && dlog > 0
            && let Some(ns) = dlog
                .saturating_mul(14_427)
                .saturating_mul(den)
                .checked_div(dl.saturating_mul(10_000))
            && ns <= u64::MAX as u128
        {
            push_window(&mut pts, ns as u64, 8, min_n, max_n);
        }
    }
    for n in pts {
        nl &= cb_le(new, old, n);
        ol &= cb_le(old, new, n);
        if !nl && !ol {
            return (false, false);
        }
    }
    if nl
        && ol
        && !(ax_eq(new.alu, old.alu)
            && ax_eq(new.mem, old.mem)
            && ax_eq(new.branch, old.branch)
            && ax_eq(new.mul_div, old.mul_div))
    {
        return (false, false);
    }
    (nl, ol)
}
pub fn compare_cost_bound_range_with_rep(
    new: &CostBound,
    old: &CostBound,
    min_n: u64,
    max_n: u64,
    rep_n: u64,
) -> DominanceVerdict {
    if min_n > max_n {
        return DominanceVerdict::Incomparable;
    }
    match eval_range_order(new, old, min_n, max_n, rep_n, true, true) {
        (true, true) => DominanceVerdict::Equal,
        (true, false) if new.dominates_at(rep_n, old) => DominanceVerdict::Dominates,
        (false, true) if old.dominates_at(rep_n, new) => DominanceVerdict::Dominated,
        _ => DominanceVerdict::Incomparable,
    }
}
pub fn compare_5d_cost_bound_range(
    new: &CostBound,
    nb: usize,
    old: &CostBound,
    ob: usize,
    min_n: u64,
    max_n: u64,
    rep_n: u64,
) -> DominanceVerdict {
    if min_n > max_n {
        return DominanceVerdict::Incomparable;
    }
    match eval_range_order(new, old, min_n, max_n, rep_n, nb <= ob, ob <= nb) {
        (true, true) => DominanceVerdict::Equal,
        (true, false) if new.dominates_at(rep_n, old) || (cb_le(new, old, rep_n) && nb < ob) => {
            DominanceVerdict::Dominates
        }
        (false, true) if old.dominates_at(rep_n, new) || (cb_le(old, new, rep_n) && ob < nb) => {
            DominanceVerdict::Dominated
        }
        _ => DominanceVerdict::Incomparable,
    }
}
pub fn pareto_frontier(candidates: &[CandidateMetrics]) -> Vec<Digest> {
    let list: Vec<&CandidateMetrics> = candidates
        .iter()
        .map(|c| (c.receipt_id, c))
        .collect::<BTreeMap<_, _>>()
        .into_values()
        .collect();
    let mut kept: Vec<&CandidateMetrics> = Vec::new();
    for (i, c) in list.iter().enumerate() {
        let dom = list.iter().enumerate().any(|(j, o)| {
            i != j
                && compare_5d_cost_bound_range(
                    &o.cost_bound,
                    o.code_bytes,
                    &c.cost_bound,
                    c.code_bytes,
                    o.min_n.min(c.min_n),
                    o.max_n.max(c.max_n),
                    o.max_n.max(c.max_n),
                ) == DominanceVerdict::Dominates
        });
        if !dom
            && !kept.iter().any(|k| {
                compare_5d_cost_bound_range(
                    &k.cost_bound,
                    k.code_bytes,
                    &c.cost_bound,
                    c.code_bytes,
                    k.min_n.min(c.min_n),
                    k.max_n.max(c.max_n),
                    k.max_n.max(c.max_n),
                ) == DominanceVerdict::Equal
            })
        {
            kept.push(c);
        }
    }
    let mut out: Vec<Digest> = kept.into_iter().map(|c| c.receipt_id).collect();
    out.sort();
    out
}

pub fn classify_rv64_niche(
    words: &[u32],
    uses_stdlib: bool,
    composition_style: CompositionStyle,
) -> NicheKey {
    let (mut vis, mut wl) = (vec![false; words.len()], Vec::new());
    if !words.is_empty() {
        vis[0] = true;
        wl.push(0usize);
    }
    let push = |tb: i64, vis: &mut [bool], wl: &mut Vec<usize>| {
        if tb >= 0 && tb % 4 == 0 {
            let i = (tb / 4) as usize;
            if i < vis.len() && !vis[i] {
                vis[i] = true;
                wl.push(i);
            }
        }
    };
    let (mut br, mut m, mut zbb, mut v, mut a, mut zkr) =
        (false, false, false, false, false, false);
    while let Some(pc) = wl.pop() {
        let w = words[pc];
        let (op, rd, f3, rs1, f7, imm12, pb) = (
            w & 0x7f,
            (w >> 7) & 0x1f,
            (w >> 12) & 7,
            (w >> 15) & 0x1f,
            w >> 25,
            w >> 20,
            (pc as i64) * 4,
        );
        m |= (op == 0x33 || op == 0x3b) && f7 == 1;
        zbb |= (op == 0x13 && f3 == 1 && matches!(imm12, 0x600..=0x602))
            || (op == 0x33 && f7 == 5 && matches!(f3, 5 | 7));
        v |= is_rvv_word(w);
        a |= op == 0x2f || (op == 0x0f && f3 == 0 && rd == 0 && rs1 == 0);
        zkr |= is_zkr_seed_word(w);
        match op {
            0x63 => {
                br = true;
                let u = (((w >> 31) & 1) << 12)
                    | (((w >> 7) & 1) << 11)
                    | (((w >> 25) & 0x3f) << 5)
                    | (((w >> 8) & 0xf) << 1);
                push(pb + 4, &mut vis, &mut wl);
                push(pb + ((((u as i32) << 19) >> 19) as i64), &mut vis, &mut wl);
            }
            0x6f => {
                br = true;
                let u = (((w >> 31) & 1) << 20)
                    | (((w >> 12) & 0xff) << 12)
                    | (((w >> 20) & 1) << 11)
                    | (((w >> 21) & 0x3ff) << 1);
                push(pb + ((((u as i32) << 11) >> 11) as i64), &mut vis, &mut wl);
                if rd != 0 {
                    push(pb + 4, &mut vis, &mut wl);
                }
            }
            0x67 => {
                if w != 0x0000_8067 {
                    br = true;
                    if rd != 0 {
                        push(pb + 4, &mut vis, &mut wl);
                    }
                }
            }
            _ => push(pb + 4, &mut vis, &mut wl),
        }
    }
    let cb = words.len().saturating_mul(4);
    NicheKey {
        control_style: if br {
            ControlStyle::Branching
        } else {
            ControlStyle::Branchless
        },
        isa_profile: if zkr {
            IsaProfile::Rv64ImaZkr
        } else if v {
            IsaProfile::Rv64IMV
        } else if a {
            IsaProfile::Rv64Ima
        } else if m && zbb {
            IsaProfile::Rv64IMZbb
        } else if zbb {
            IsaProfile::Rv64IZbb
        } else if m {
            IsaProfile::Rv64IM
        } else {
            IsaProfile::Rv64I
        },
        size_bucket: if cb <= 32 {
            SizeBucket::Tiny
        } else if cb <= 64 {
            SizeBucket::Small
        } else if cb <= 128 {
            SizeBucket::Medium
        } else {
            SizeBucket::Large
        },
        reuse_bucket: if uses_stdlib {
            ReuseBucket::StdlibBacked
        } else {
            ReuseBucket::Standalone
        },
        composition_style,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CasError {
    Io {
        path: PathBuf,
        message: String,
    },
    NotFound {
        what: String,
    },
    CorruptObject {
        expected: Digest,
        actual: Digest,
        path: PathBuf,
    },
    CorruptHead {
        path: PathBuf,
        reason: String,
    },
    CorruptReceipt {
        path: PathBuf,
        reason: String,
    },
    CorruptRecord {
        digest: Digest,
        reason: String,
    },
    CoreKernelIdMismatch {
        expected: CoreKernelId,
        actual: CoreKernelId,
        context: String,
    },
    TargetConeIdMismatch {
        expected: TargetConeId,
        actual: TargetConeId,
        target_modules: Vec<String>,
        context: String,
    },
    RecoveryRequired {
        reason: String,
        behavior_id: Option<BehaviorId>,
        orphan_receipts: Vec<Digest>,
    },
    PromotionRejected {
        verdict: DominanceVerdict,
        reason: String,
    },
    MigrationRequired {
        head_path: PathBuf,
        legacy_record_digest: Digest,
        legacy_receipt_id: Option<Digest>,
        reason: String,
    },
    MixedHeadKind {
        path: PathBuf,
        expected_kind: String,
        actual_kind: String,
        reason: String,
    },
    UnauthorizedNamespace {
        package_name: String,
        reason: String,
    },
    MissingCompiler,
    InvalidInput(String),
}
impl fmt::Display for CasError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, message } => {
                write!(f, "CAS I/O error at {}: {message}", path.display())
            }
            Self::NotFound { what } => write!(f, "CAS item not found: {what}"),
            Self::CorruptObject {
                expected,
                actual,
                path,
            } => write!(
                f,
                "corrupt verified object {}: expected {expected}, found {actual}",
                path.display()
            ),
            Self::CorruptHead { path, reason } => {
                write!(f, "corrupt head {}: {reason}", path.display())
            }
            Self::CorruptReceipt { path, reason } => {
                write!(f, "corrupt receipt {}: {reason}", path.display())
            }
            Self::CorruptRecord { digest, reason } => {
                write!(f, "corrupt record {digest}: {reason}")
            }
            Self::CoreKernelIdMismatch {
                expected,
                actual,
                context,
            } => write!(
                f,
                "core_kernel_id mismatch ({context}): expected {expected}, found {actual}"
            ),
            Self::TargetConeIdMismatch {
                expected,
                actual,
                target_modules,
                context,
            } => write!(
                f,
                "target_cone_id mismatch ({context}, {target_modules:?}): expected {expected}, found {actual}"
            ),
            Self::RecoveryRequired {
                reason,
                behavior_id,
                orphan_receipts,
            } => {
                write!(f, "RecoveryRequired: {reason}")?;
                if let Some(b) = behavior_id {
                    write!(f, " (behavior_id={b})")?;
                }
                write!(f, " [{} orphan(s)]", orphan_receipts.len())
            }
            Self::PromotionRejected { verdict, reason } => {
                write!(f, "promotion rejected ({verdict:?}): {reason}")
            }
            Self::MigrationRequired {
                head_path,
                legacy_record_digest,
                legacy_receipt_id,
                reason,
            } => {
                write!(
                    f,
                    "MigrationRequired at {} (legacy_record={legacy_record_digest}",
                    head_path.display()
                )?;
                if let Some(rid) = legacy_receipt_id {
                    write!(f, ", legacy_receipt={rid}")?;
                }
                write!(
                    f,
                    "): {reason}. Run `wrela migrate-stdlib-heads` (see docs/MIGRATING_STDLIB_TO_PROOFLIB.md)."
                )
            }
            Self::MixedHeadKind {
                path,
                expected_kind,
                actual_kind,
                reason,
            } => write!(
                f,
                "MixedHeadKind at {}: expected {expected_kind}, found {actual_kind}: {reason}",
                path.display()
            ),
            Self::UnauthorizedNamespace {
                package_name,
                reason,
            } => write!(f, "UnauthorizedNamespace for '{package_name}': {reason}"),
            Self::MissingCompiler => {
                f.write_str("no verified Stage-2 compiler installed in .cas/heads/compiler")
            }
            Self::InvalidInput(m) => write!(f, "invalid CAS input: {m}"),
        }
    }
}
impl std::error::Error for CasError {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HeadSlot {
    App(BehaviorId),
    Archive(BehaviorId),
    Refutation(BehaviorId),
    Lift(BehaviorId),
    Checker(Digest),
    Compiler,
    Stdlib,
    Prooflib,
}
impl_str_enum!(InstallKind, "InstallKind", App => "app_head", Archive => "archive_head", Refutation => "refutation_head", Lift => "lift_head", Checker => "checker_head", Compiler => "compiler_head", Stdlib => "stdlib_head", SpecStdlib => "spec_stdlib_head", Prooflib => "prooflib_head");
impl HeadSlot {
    pub fn kind(&self) -> InstallKind {
        match self {
            Self::App(_) => InstallKind::App,
            Self::Archive(_) => InstallKind::Archive,
            Self::Refutation(_) => InstallKind::Refutation,
            Self::Lift(_) => InstallKind::Lift,
            Self::Checker(_) => InstallKind::Checker,
            Self::Compiler => InstallKind::Compiler,
            Self::Stdlib => InstallKind::SpecStdlib,
            Self::Prooflib => InstallKind::Prooflib,
        }
    }
    pub fn canonical_slot_key(&self) -> String {
        match self {
            Self::App(b) => format!("app/{b}"),
            Self::Archive(b) => format!("archive/{b}"),
            Self::Refutation(b) => format!("refutation/{b}"),
            Self::Lift(b) => format!("lift/{b}"),
            Self::Checker(d) => format!("checker/{d}"),
            Self::Compiler => "compiler".into(),
            Self::Stdlib => "stdlib".into(),
            Self::Prooflib => "prooflib".into(),
        }
    }
    pub fn rel_path(&self) -> PathBuf {
        match self {
            Self::App(b) => PathBuf::from("app").join(b.to_hex()),
            Self::Archive(b) => PathBuf::from("archive").join(b.to_hex()),
            Self::Refutation(b) => PathBuf::from("refutation").join(b.to_hex()),
            Self::Lift(b) => PathBuf::from("lift").join(b.to_hex()),
            Self::Checker(d) => PathBuf::from("checker").join(d.to_hex()),
            Self::Compiler => PathBuf::from("compiler"),
            Self::Stdlib => PathBuf::from("stdlib"),
            Self::Prooflib => PathBuf::from("prooflib"),
        }
    }
    pub fn parse_slot_key(raw: &str) -> Result<Self, CasError> {
        let s = raw.trim();
        let e = |err: crate::sha256::DigestParseError| CasError::InvalidInput(err.to_string());
        if s == "compiler" {
            Ok(Self::Compiler)
        } else if s == "stdlib" {
            Ok(Self::Stdlib)
        } else if s == "prooflib" {
            Ok(Self::Prooflib)
        } else if let Some(h) = s.strip_prefix("app/") {
            BehaviorId::from_hex(h).map(Self::App).map_err(e)
        } else if let Some(h) = s.strip_prefix("archive/") {
            BehaviorId::from_hex(h).map(Self::Archive).map_err(e)
        } else if let Some(h) = s.strip_prefix("refutation/") {
            BehaviorId::from_hex(h).map(Self::Refutation).map_err(e)
        } else if let Some(h) = s.strip_prefix("lift/") {
            BehaviorId::from_hex(h).map(Self::Lift).map_err(e)
        } else if let Some(h) = s.strip_prefix("checker/") {
            Digest::from_hex(h).map(Self::Checker).map_err(e)
        } else {
            Err(CasError::InvalidInput(format!(
                "unrecognized head slot '{s}'"
            )))
        }
    }
}

pub(super) fn req_dig(v: &JsonValue, k: &str) -> Result<Digest, String> {
    Digest::from_hex(v.req_str(k)?).map_err(|e| e.to_string())
}
pub(super) fn opt_digest(v: &JsonValue, k: &str) -> Result<Option<Digest>, String> {
    match v.get(k) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => Digest::from_hex(s)
            .map(Some)
            .map_err(|e| format!("invalid {k}: {e}")),
        Some(_) => Err(format!("field '{k}' must be string or null")),
    }
}
pub(super) fn parse_str_vec(v: &JsonValue, k: &str) -> Result<Vec<String>, String> {
    v.req_array(k)?
        .iter()
        .map(|i| {
            i.as_str()
                .map(ToOwned::to_owned)
                .ok_or_else(|| format!("{k} entries must be strings"))
        })
        .collect()
}
pub(super) fn jopt(d: Option<Digest>) -> JsonValue {
    d.map_or(JsonValue::Null, |v| JsonValue::Str(v.to_hex()))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallRecord {
    pub schema_version: u64,
    pub kind: InstallKind,
    pub slot: String,
    pub target_digest: Digest,
    pub prev_record_digest: Option<Digest>,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub reason: String,
}
impl InstallRecord {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from("install_record")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("kind", JsonValue::from(self.kind.as_str())),
            ("slot", JsonValue::from(self.slot.as_str())),
            ("target_digest", JsonValue::Str(self.target_digest.to_hex())),
            ("prev_record_digest", jopt(self.prev_record_digest)),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
            ("reason", JsonValue::from(self.reason.as_str())),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != "install_record" {
            return Err("not an install_record".into());
        }
        Ok(Self {
            schema_version: v.req_u64("schema_version")?,
            kind: InstallKind::parse(v.req_str("kind")?)?,
            slot: v.req_str("slot")?.into(),
            target_digest: req_dig(v, "target_digest")?,
            prev_record_digest: opt_digest(v, "prev_record_digest")?,
            core_kernel_id: CoreKernelId::new(req_dig(v, "core_kernel_id")?),
            target_cone_id: TargetConeId::new(req_dig(v, "target_cone_id")?),
            reason: v.req_str("reason")?.into(),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChecksummedHead {
    pub record_digest: Digest,
    pub head_sha256: Digest,
}
impl ChecksummedHead {
    pub fn compute_checksum(slot_key: &str, record_digest: Digest) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(HEAD_CHECKSUM_DOMAIN);
        h.update_len_prefixed(slot_key.as_bytes());
        h.update_len_prefixed(record_digest.as_bytes());
        h.finalize()
    }
    pub fn new(slot_key: &str, record_digest: Digest) -> Self {
        Self {
            record_digest,
            head_sha256: Self::compute_checksum(slot_key, record_digest),
        }
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_digest", JsonValue::Str(self.record_digest.to_hex())),
            ("head_sha256", JsonValue::Str(self.head_sha256.to_hex())),
        ])
    }
    pub fn parse_and_verify(slot_key: &str, bytes: &[u8], path: &Path) -> Result<Self, CasError> {
        let mk = |r: String| CasError::CorruptHead {
            path: path.to_path_buf(),
            reason: r,
        };
        let v = parse_json(std::str::from_utf8(bytes).map_err(|e| mk(e.to_string()))?)
            .map_err(|e| mk(e.to_string()))?;
        let (rd, hs) = (
            req_dig(&v, "record_digest").map_err(mk)?,
            req_dig(&v, "head_sha256").map_err(mk)?,
        );
        if hs != Self::compute_checksum(slot_key, rd) {
            return Err(mk(format!("head_sha256 mismatch for '{slot_key}'")));
        }
        Ok(Self {
            record_digest: rd,
            head_sha256: hs,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthoredProvenance {
    pub authored_sha256: Digest,
    pub import_lock_digest: Digest,
    pub witness_digest: Digest,
}
impl AuthoredProvenance {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "authored_sha256",
                JsonValue::Str(self.authored_sha256.to_hex()),
            ),
            (
                "import_lock_digest",
                JsonValue::Str(self.import_lock_digest.to_hex()),
            ),
            (
                "witness_digest",
                JsonValue::Str(self.witness_digest.to_hex()),
            ),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            authored_sha256: req_dig(v, "authored_sha256")?,
            import_lock_digest: req_dig(v, "import_lock_digest")?,
            witness_digest: req_dig(v, "witness_digest")?,
        })
    }
}

impl_str_enum!(#[allow(clippy::enum_variant_names)] ReceiptKind, "receipt kind", AppAdmission => "app_admission", RefutationAdmission => "refutation_admission", LiftAdmission => "lift_admission", CheckerAdmission => "checker_admission", CompilerAdmission => "compiler_admission", StdlibAdmission => "stdlib_admission", SpecStdlibAdmission => "spec_stdlib_admission", ProoflibAdmission => "prooflib_admission");
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptBody {
    pub schema_version: u64,
    pub kind: ReceiptKind,
    pub behavior_id: Option<BehaviorId>,
    pub deploy_id: Option<DeployId>,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub checker_mode: String,
    pub sandboxed: bool,
    pub spec_digest: Option<Digest>,
    pub bin_digest: Digest,
    pub challenge_export_digest: Option<Digest>,
    pub proof_export_digest: Option<Digest>,
    pub solution_source_digest: Option<Digest>,
    pub stdlib_digest: Option<Digest>,
    pub cost_bound: CostBound,
    pub min_n: u64,
    pub representative_n: u64,
    pub representative_cost: CostVec,
    pub code_bytes: u64,
    pub composition_style: CompositionStyle,
    pub niche: NicheKey,
    pub kernels_ok: u64,
    pub kernels_total: u64,
    pub kernel_names: Vec<String>,
    pub source_authority: Option<String>,
    pub checker_version: Option<u64>,
    pub authored_provenance: Option<AuthoredProvenance>,
}
impl ReceiptBody {
    pub fn canonical_json_bytes(&self) -> Vec<u8> {
        self.to_json().to_canonical_string().into_bytes()
    }
    pub fn receipt_id(&self) -> Digest {
        sha256(&self.canonical_json_bytes())
    }
    pub fn validate_target_cone_fields(&self) -> Result<(), String> {
        for m in &self.target_modules {
            validate_target_module_name(m).map_err(|e| e.to_string())?;
        }
        if self.target_modules.is_empty() != self.target_cone_id.is_empty() {
            return Err(format!(
                "inconsistent target_modules ({:?}) vs target_cone_id ({})",
                self.target_modules, self.target_cone_id
            ));
        }
        Ok(())
    }
    pub fn to_json(&self) -> JsonValue {
        let (mut names, mut tmods) = (self.kernel_names.clone(), self.target_modules.clone());
        names.sort();
        tmods.sort();
        tmods.dedup();
        let mut fields = vec![
            ("record_type", JsonValue::from("receipt_body")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("kind", JsonValue::from(self.kind.as_str())),
            ("behavior_id", jopt(self.behavior_id.map(|b| b.digest()))),
            ("deploy_id", jopt(self.deploy_id.map(|d| d.digest()))),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
            (
                "target_modules",
                JsonValue::Array(tmods.into_iter().map(JsonValue::Str).collect()),
            ),
            ("checker_mode", JsonValue::from(self.checker_mode.as_str())),
            ("sandboxed", JsonValue::Bool(self.sandboxed)),
            ("spec_digest", jopt(self.spec_digest)),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            (
                "challenge_export_digest",
                jopt(self.challenge_export_digest),
            ),
            ("proof_export_digest", jopt(self.proof_export_digest)),
            ("solution_source_digest", jopt(self.solution_source_digest)),
            ("stdlib_digest", jopt(self.stdlib_digest)),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
            ("min_n", JsonValue::Uint(self.min_n)),
            ("representative_n", JsonValue::Uint(self.representative_n)),
            (
                "representative_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(self.representative_cost.alu)),
                    ("mem", JsonValue::Uint(self.representative_cost.mem)),
                    ("branch", JsonValue::Uint(self.representative_cost.branch)),
                    ("mul_div", JsonValue::Uint(self.representative_cost.mul_div)),
                ]),
            ),
            ("code_bytes", JsonValue::Uint(self.code_bytes)),
            (
                "composition_style",
                JsonValue::from(self.composition_style.as_str()),
            ),
            ("niche", self.niche.to_json()),
            ("kernels_ok", JsonValue::Uint(self.kernels_ok)),
            ("kernels_total", JsonValue::Uint(self.kernels_total)),
            (
                "kernel_names",
                JsonValue::Array(names.into_iter().map(JsonValue::Str).collect()),
            ),
        ];
        if let Some(ref sa) = self.source_authority {
            fields.push(("source_authority", JsonValue::Str(sa.clone())));
        }
        if let Some(cv) = self.checker_version {
            fields.push(("checker_version", JsonValue::Uint(cv)));
        }
        if let Some(ref prov) = self.authored_provenance {
            fields.push(("provenance", prov.to_json()));
        }
        JsonValue::object(fields)
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != "receipt_body" {
            return Err("not a receipt_body".into());
        }
        let (mut target_modules, rc) = (
            parse_str_vec(v, "target_modules")?,
            v.req_object("representative_cost")?,
        );
        target_modules.sort();
        target_modules.dedup();
        let source_authority = match v.get("source_authority") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) => Some(s.clone()),
            Some(_) => return Err("field 'source_authority' must be string or null".into()),
        };
        let checker_version = match v.get("checker_version") {
            None | Some(JsonValue::Null) => None,
            Some(x) => Some(
                x.as_u64()
                    .ok_or_else(|| "field 'checker_version' must be u64 or null".to_string())?,
            ),
        };
        let authored_provenance = match v.get("provenance") {
            None | Some(JsonValue::Null) => None,
            Some(obj @ JsonValue::Object(_)) => Some(AuthoredProvenance::from_json(obj)?),
            Some(_) => return Err("field 'provenance' must be object or null".into()),
        };
        match (&source_authority, checker_version, &authored_provenance) {
            (None, None, None) => {}
            (Some(sa), Some(cv), None)
                if sa == crate::canon_v4_roundtrip::CANONICAL_ONLY_AUTHORITY =>
            {
                if cv != crate::canon_v4_roundtrip::CANON_V4_CHECKER_VERSION {
                    return Err(format!(
                        "unsupported receipt checker_version {cv} (expected {})",
                        crate::canon_v4_roundtrip::CANON_V4_CHECKER_VERSION
                    ));
                }
            }
            (Some(sa), Some(cv), Some(_))
                if sa == crate::canon_v4_roundtrip::AUTHORED_CERTIFIED_AUTHORITY =>
            {
                if cv != crate::canon_v4_roundtrip::CANON_V4_CHECKER_VERSION {
                    return Err(format!(
                        "unsupported receipt checker_version {cv} (expected {})",
                        crate::canon_v4_roundtrip::CANON_V4_CHECKER_VERSION
                    ));
                }
            }
            (Some(sa), Some(_), None)
                if sa == crate::canon_v4_roundtrip::AUTHORED_CERTIFIED_AUTHORITY =>
            {
                return Err(
                    "receipt_body with source_authority='authored_certified' requires provenance"
                        .into(),
                );
            }
            (Some(sa), Some(_), Some(_))
                if sa == crate::canon_v4_roundtrip::CANONICAL_ONLY_AUTHORITY =>
            {
                return Err(
                    "receipt_body with source_authority='canonical_only' forbids provenance".into(),
                );
            }
            (Some(sa), Some(_), _) => {
                return Err(format!(
                    "unsupported receipt source_authority '{sa}' (expected '{}' or '{}')",
                    crate::canon_v4_roundtrip::CANONICAL_ONLY_AUTHORITY,
                    crate::canon_v4_roundtrip::AUTHORED_CERTIFIED_AUTHORITY
                ));
            }
            _ => {
                return Err(
                    "receipt_body must set source_authority, checker_version, and provenance consistently"
                        .into(),
                );
            }
        }
        let b = Self {
            schema_version: v.req_u64("schema_version")?,
            kind: ReceiptKind::parse(v.req_str("kind")?)?,
            behavior_id: opt_digest(v, "behavior_id")?.map(BehaviorId::new),
            deploy_id: opt_digest(v, "deploy_id")?.map(DeployId::new),
            core_kernel_id: CoreKernelId::new(req_dig(v, "core_kernel_id")?),
            target_cone_id: TargetConeId::new(req_dig(v, "target_cone_id")?),
            target_modules,
            checker_mode: v.req_str("checker_mode")?.into(),
            sandboxed: v.req_bool("sandboxed")?,
            spec_digest: opt_digest(v, "spec_digest")?,
            bin_digest: req_dig(v, "bin_digest")?,
            challenge_export_digest: opt_digest(v, "challenge_export_digest")?,
            proof_export_digest: opt_digest(v, "proof_export_digest")?,
            solution_source_digest: opt_digest(v, "solution_source_digest")?,
            stdlib_digest: opt_digest(v, "stdlib_digest")?,
            cost_bound: CostBound::parse(v.req_str("cost_bound_csv")?)?,
            min_n: v.req_u64("min_n")?,
            representative_n: v.req_u64("representative_n")?,
            representative_cost: CostVec {
                alu: rc.req_u64("alu")?,
                mem: rc.req_u64("mem")?,
                branch: rc.req_u64("branch")?,
                mul_div: rc.req_u64("mul_div")?,
            },
            code_bytes: v.req_u64("code_bytes")?,
            composition_style: CompositionStyle::parse(v.req_str("composition_style")?)?,
            niche: NicheKey::from_json(v.req_object("niche")?)?,
            kernels_ok: v.req_u64("kernels_ok")?,
            kernels_total: v.req_u64("kernels_total")?,
            kernel_names: parse_str_vec(v, "kernel_names")?,
            source_authority,
            checker_version,
            authored_provenance,
        };
        if b.min_n > b.representative_n {
            return Err(format!(
                "invalid receipt_body: min_n ({}) > representative_n ({})",
                b.min_n, b.representative_n
            ));
        }
        b.validate_target_cone_fields()?;
        Ok(b)
    }
    pub fn export_object_digests(&self) -> Vec<Digest> {
        [self.challenge_export_digest, self.proof_export_digest]
            .into_iter()
            .flatten()
            .collect()
    }
    pub fn non_export_object_digests(&self) -> Vec<Digest> {
        std::iter::once(self.bin_digest)
            .chain(
                [
                    self.spec_digest,
                    self.solution_source_digest,
                    self.stdlib_digest,
                ]
                .into_iter()
                .flatten(),
            )
            .collect()
    }
    pub fn to_candidate_metrics(&self, receipt_id: Digest) -> ArchiveReceiptRef {
        CandidateMetrics {
            receipt_id,
            cost: self.representative_cost,
            cost_bound: self.cost_bound,
            min_n: self.min_n,
            max_n: self.representative_n,
            code_bytes: self.code_bytes as usize,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptTelemetry {
    pub wall_time_ms: u64,
    pub recorded_unix_secs: u64,
}
impl ReceiptTelemetry {
    pub fn now(wall_time_ms: u64) -> Self {
        Self {
            wall_time_ms,
            recorded_unix_secs: SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_secs())
                .unwrap_or(0),
        }
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("wall_time_ms", JsonValue::Uint(self.wall_time_ms)),
            (
                "recorded_unix_secs",
                JsonValue::Uint(self.recorded_unix_secs),
            ),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            wall_time_ms: v.req_u64("wall_time_ms")?,
            recorded_unix_secs: v.req_u64("recorded_unix_secs")?,
        })
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmissionReceipt {
    pub receipt_id: Digest,
    pub body: ReceiptBody,
    pub telemetry: ReceiptTelemetry,
}
impl AdmissionReceipt {
    pub fn new(body: ReceiptBody, telemetry: ReceiptTelemetry) -> Self {
        Self {
            receipt_id: body.receipt_id(),
            body,
            telemetry,
        }
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("canonical_body", self.body.to_json()),
            ("telemetry", self.telemetry.to_json()),
        ])
    }
    pub fn parse_and_verify(
        expected_id: Digest,
        bytes: &[u8],
        path: &Path,
    ) -> Result<Self, CasError> {
        let mk = |r: String| CasError::CorruptReceipt {
            path: path.to_path_buf(),
            reason: r,
        };
        let v = parse_json(std::str::from_utf8(bytes).map_err(|e| mk(e.to_string()))?)
            .map_err(|e| mk(e.to_string()))?;
        let (claimed, body, telemetry) = (
            req_dig(&v, "receipt_id").map_err(mk)?,
            ReceiptBody::from_json(v.req_object("canonical_body").map_err(mk)?).map_err(mk)?,
            ReceiptTelemetry::from_json(v.req_object("telemetry").map_err(mk)?).map_err(mk)?,
        );
        let actual = body.receipt_id();
        if claimed != expected_id || actual != expected_id {
            return Err(mk(format!(
                "receipt digest mismatch: {expected_id} vs {actual}"
            )));
        }
        if body.kind == ReceiptKind::SpecStdlibAdmission {
            if body.checker_mode != crate::cas::SPEC_STDLIB_CHECKER_MODE
                || body.sandboxed
                || body.kernels_ok != 0
                || body.kernels_total != 0
                || !body.kernel_names.is_empty()
                || !body.target_cone_id.is_empty()
                || !body.target_modules.is_empty()
            {
                return Err(mk(format!(
                    "invalid SpecStdlibAdmission attestation (expected checker_mode='{}', sandboxed=false, kernels=0/0, kernel_names=[], empty target cone; got checker_mode='{}', sandboxed={}, kernels={}/{}, kernel_names_len={})",
                    crate::cas::SPEC_STDLIB_CHECKER_MODE,
                    body.checker_mode,
                    body.sandboxed,
                    body.kernels_ok,
                    body.kernels_total,
                    body.kernel_names.len()
                )));
            }
        } else if !body.sandboxed {
            return Err(mk("receipt sandboxed=false".into()));
        }
        Ok(Self {
            receipt_id: actual,
            body,
            telemetry,
        })
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StdlibModuleEntry {
    pub module_name: String,
    pub source_digest: Digest,
    pub olean_digest: Digest,
    pub export_digest: Digest,
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub library_size: u64,
}
impl StdlibModuleEntry {
    pub fn to_json(&self) -> JsonValue {
        let (mut cs, mut ds) = (self.const_names.clone(), self.deps.clone());
        cs.sort();
        cs.dedup();
        ds.sort();
        ds.dedup();
        JsonValue::object(vec![
            ("module_name", JsonValue::from(self.module_name.as_str())),
            ("source_digest", JsonValue::Str(self.source_digest.to_hex())),
            ("olean_digest", JsonValue::Str(self.olean_digest.to_hex())),
            ("export_digest", JsonValue::Str(self.export_digest.to_hex())),
            (
                "const_names",
                JsonValue::Array(cs.into_iter().map(JsonValue::Str).collect()),
            ),
            (
                "deps",
                JsonValue::Array(ds.into_iter().map(JsonValue::Str).collect()),
            ),
            ("library_size", JsonValue::Uint(self.library_size)),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            module_name: v.req_str("module_name")?.into(),
            source_digest: req_dig(v, "source_digest")?,
            olean_digest: req_dig(v, "olean_digest")?,
            export_digest: req_dig(v, "export_digest")?,
            const_names: parse_str_vec(v, "const_names")?,
            deps: parse_str_vec(v, "deps")?,
            library_size: v.req_u64("library_size")?,
        })
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StdlibManifest {
    pub schema_version: u64,
    pub modules: Vec<StdlibModuleEntry>,
    pub spec_behavior_ids: Vec<BehaviorId>,
    pub mdl_before_total: u64,
    pub mdl_after_total: u64,
    pub mdl_saved_units: u64,
}
impl StdlibManifest {
    pub fn validate_dag(&self) -> Result<(), String> {
        if self.modules.is_empty() {
            return Err("StdlibManifest must contain at least one module".into());
        }
        let mut seen = BTreeSet::new();
        for m in &self.modules {
            validate_stdlib_module_name(&m.module_name)?;
            for dep in &m.deps {
                if !seen.contains(dep.as_str()) {
                    return Err(format!(
                        "StdlibManifest DAG violation: '{}' depends on '{dep}'",
                        m.module_name
                    ));
                }
            }
            if !seen.insert(m.module_name.as_str()) {
                return Err(format!("duplicate stdlib module '{}'", m.module_name));
            }
        }
        Ok(())
    }
    pub fn all_const_names(&self) -> Vec<String> {
        self.modules
            .iter()
            .flat_map(|m| m.const_names.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }
    pub fn non_export_blob_digests(&self) -> Vec<Digest> {
        self.modules
            .iter()
            .flat_map(|m| [m.source_digest, m.olean_digest])
            .collect()
    }
    pub fn export_blob_digests(&self) -> Vec<Digest> {
        self.modules.iter().map(|m| m.export_digest).collect()
    }
    pub fn to_json(&self) -> JsonValue {
        let mut ids = self.spec_behavior_ids.clone();
        ids.sort();
        ids.dedup();
        JsonValue::object(vec![
            ("record_type", JsonValue::from("stdlib_manifest")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            (
                "modules",
                JsonValue::Array(
                    self.modules
                        .iter()
                        .map(StdlibModuleEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "spec_behavior_ids",
                JsonValue::Array(
                    ids.into_iter()
                        .map(|b| JsonValue::Str(b.to_hex()))
                        .collect(),
                ),
            ),
            ("mdl_before_total", JsonValue::Uint(self.mdl_before_total)),
            ("mdl_after_total", JsonValue::Uint(self.mdl_after_total)),
            ("mdl_saved_units", JsonValue::Uint(self.mdl_saved_units)),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != "stdlib_manifest" {
            return Err("not a stdlib_manifest".into());
        }
        let modules = v
            .req_array("modules")?
            .iter()
            .map(StdlibModuleEntry::from_json)
            .collect::<Result<_, _>>()?;
        let spec_behavior_ids = parse_str_vec(v, "spec_behavior_ids")?
            .into_iter()
            .map(|s| BehaviorId::from_hex(&s).map_err(|e| e.to_string()))
            .collect::<Result<_, _>>()?;
        let m = Self {
            schema_version: v.req_u64("schema_version")?,
            modules,
            spec_behavior_ids,
            mdl_before_total: v.req_u64("mdl_before_total")?,
            mdl_after_total: v.req_u64("mdl_after_total")?,
            mdl_saved_units: v.req_u64("mdl_saved_units")?,
        };
        m.validate_dag()?;
        Ok(m)
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiftReceipt {
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub source_receipt_id: Digest,
    pub source_core_kernel_id: CoreKernelId,
    pub source_target_cone_id: TargetConeId,
    pub target_core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub bin_digest: Digest,
    pub cost_bound: CostBound,
    pub lift_challenge_export_digest: Digest,
    pub lift_proof_export_digest: Digest,
    pub lift_solution_source_digest: Digest,
}
impl LiftReceipt {
    pub fn canonical_json_bytes(&self) -> Vec<u8> {
        self.to_json().to_canonical_string().into_bytes()
    }
    pub fn digest(&self) -> Digest {
        sha256(&self.canonical_json_bytes())
    }
    pub fn export_object_digests(&self) -> [Digest; 2] {
        [
            self.lift_challenge_export_digest,
            self.lift_proof_export_digest,
        ]
    }
    pub fn non_export_object_digests(&self) -> [Digest; 3] {
        [
            self.source_receipt_id,
            self.bin_digest,
            self.lift_solution_source_digest,
        ]
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from("lift_receipt")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "source_receipt_id",
                JsonValue::Str(self.source_receipt_id.to_hex()),
            ),
            (
                "source_core_kernel_id",
                JsonValue::Str(self.source_core_kernel_id.to_hex()),
            ),
            (
                "source_target_cone_id",
                JsonValue::Str(self.source_target_cone_id.to_hex()),
            ),
            (
                "target_core_kernel_id",
                JsonValue::Str(self.target_core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
            (
                "lift_challenge_export_digest",
                JsonValue::Str(self.lift_challenge_export_digest.to_hex()),
            ),
            (
                "lift_proof_export_digest",
                JsonValue::Str(self.lift_proof_export_digest.to_hex()),
            ),
            (
                "lift_solution_source_digest",
                JsonValue::Str(self.lift_solution_source_digest.to_hex()),
            ),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != "lift_receipt" {
            return Err("not a lift_receipt".into());
        }
        Ok(Self {
            schema_version: v.req_u64("schema_version")?,
            behavior_id: BehaviorId::new(req_dig(v, "behavior_id")?),
            source_receipt_id: req_dig(v, "source_receipt_id")?,
            source_core_kernel_id: CoreKernelId::new(req_dig(v, "source_core_kernel_id")?),
            source_target_cone_id: TargetConeId::new(req_dig(v, "source_target_cone_id")?),
            target_core_kernel_id: CoreKernelId::new(req_dig(v, "target_core_kernel_id")?),
            target_cone_id: TargetConeId::new(req_dig(v, "target_cone_id")?),
            bin_digest: req_dig(v, "bin_digest")?,
            cost_bound: CostBound::parse(v.req_str("cost_bound_csv")?)?,
            lift_challenge_export_digest: req_dig(v, "lift_challenge_export_digest")?,
            lift_proof_export_digest: req_dig(v, "lift_proof_export_digest")?,
            lift_solution_source_digest: req_dig(v, "lift_solution_source_digest")?,
        })
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedExecutable {
    pub receipt: AdmissionReceipt,
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub bin_bytes: Vec<u8>,
    pub words: Vec<u32>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedLiftRecord {
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub receipt: AdmissionReceipt,
    pub lift_manifest: LiftReceipt,
    pub source_receipt: AdmissionReceipt,
    pub bin_bytes: Vec<u8>,
    pub words: Vec<u32>,
}
