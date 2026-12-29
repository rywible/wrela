//! Core Tier 0A cost bounds, receipt/archive types, RV64 niche classification,
//! monotone dominance order, and crash-safe CAS record codecs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::cas::selector::{CandidateIndexEntry, RejectedCandidate};
use crate::cas::target::{
    EXEC_PLAN_KIND_SERIAL, ExecutionPlanDescriptor, ExecutionPlanId, INSTALL_RECORD_SCHEMA_KIND,
    MemoryMode, RECEIPT_SCHEMA_KIND, RV64_COST_MODEL, TargetDescriptor, TargetId,
};
use crate::elf::{Rv64ElfProfile, is_rvv_word, is_zkr_seed_word};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{CoreKernelId, TargetConeId, validate_target_module_name};
use crate::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

const HEAD_CHECKSUM_DOMAIN: &str = "wrela.cas.head";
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
    pub target_id: TargetId,
    pub cost_model: String,
    pub cost: CostVec,
    pub cost_bound: CostBound,
    pub min_n: u64,
    pub max_n: u64,
    pub code_bytes: usize,
}
pub type ArchiveReceiptRef = CandidateMetrics;
impl CandidateMetrics {
    pub fn from_target_cost_bound(
        receipt_id: Digest,
        target_id: TargetId,
        cost_model: impl Into<String>,
        cost_bound: CostBound,
        min_n: u64,
        max_n: u64,
        code_bytes: usize,
    ) -> Self {
        Self {
            receipt_id,
            target_id,
            cost_model: cost_model.into(),
            cost: cost_bound.eval(max_n),
            cost_bound,
            min_n,
            max_n,
            code_bytes,
        }
    }
    pub fn from_cost_bound(
        receipt_id: Digest,
        cost_bound: CostBound,
        min_n: u64,
        max_n: u64,
        code_bytes: usize,
    ) -> Self {
        Self::from_target_cost_bound(
            receipt_id,
            TargetDescriptor::rv64im_default().target_id(),
            RV64_COST_MODEL,
            cost_bound,
            min_n,
            max_n,
            code_bytes,
        )
    }
    pub fn from_constant_cost(receipt_id: Digest, cost: CostVec, code_bytes: usize) -> Self {
        Self {
            receipt_id,
            target_id: TargetDescriptor::rv64im_default().target_id(),
            cost_model: RV64_COST_MODEL.into(),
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
    pub fn with_target(mut self, target_id: TargetId, cost_model: impl Into<String>) -> Self {
        self.target_id = target_id;
        self.cost_model = cost_model.into();
        self
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("cost_model", JsonValue::from(self.cost_model.as_str())),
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
        let (receipt_id, target_id, cost_model, cost) = (
            req_dig(v, "receipt_id")?,
            TargetId::new(req_dig(v, "target_id")?),
            v.req_str("cost_model")?.to_string(),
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
            target_id,
            cost_model,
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
impl_str_enum!(IsaProfile, "isa_profile", Rv64I => "rv64i", Rv64IM => "rv64im", Rv64IZbb => "rv64i_zbb", Rv64IMZbb => "rv64im_zbb", Rv64IMV => "rv64imv", Rv64Ima => "rv64ima", Rv64ImaZkr => "rv64ima_zkr", WasmInt => "wasm_int", WasmSimd128 => "wasm_simd128", WasmSharedRegions => "wasm_shared_regions", WasmSharedRegionsSimd128 => "wasm_shared_regions_simd128", WasmFrameAdapter => "wasm_frame_adapter");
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

/// Partition key ensuring MAP-Elites and Pareto dominance only compare candidates
/// within the same `(TargetId, cost_model, NicheKey)` cell.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArchiveCellKey {
    pub target_id: TargetId,
    pub cost_model: String,
    pub niche: NicheKey,
}

impl ArchiveCellKey {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("cost_model", JsonValue::from(self.cost_model.as_str())),
            ("niche", self.niche.to_json()),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            target_id: TargetId::new(req_dig(v, "target_id")?),
            cost_model: v.req_str("cost_model")?.to_string(),
            niche: NicheKey::from_json(v.req_object("niche")?)?,
        })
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
    pub cells: BTreeMap<ArchiveCellKey, ArchiveReceiptRef>,
    pub pareto: Vec<ArchiveReceiptRef>,
}
impl MapElitesArchive {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn record(&mut self, niche: NicheKey, cand: CandidateMetrics) -> ArchiveInsertOutcome {
        let key = ArchiveCellKey {
            target_id: cand.target_id,
            cost_model: cand.cost_model.clone(),
            niche,
        };
        let out = match self.cells.get(&key) {
            None => {
                self.cells.insert(key, cand.clone());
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
                        self.cells.insert(key, cand.clone());
                        ArchiveInsertOutcome::ReplacedDominated
                    }
                    DominanceVerdict::Equal if cand.code_bytes < ex.code_bytes => {
                        self.cells.insert(key, cand.clone());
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
    pub fn pareto_for_cell(
        &self,
        target_id: TargetId,
        cost_model: &str,
    ) -> Vec<&ArchiveReceiptRef> {
        self.pareto
            .iter()
            .filter(|c| c.target_id == target_id && c.cost_model == cost_model)
            .collect()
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
            ("schema_version", JsonValue::Uint(1)),
            ("kind", JsonValue::from("archive_snapshot")),
            (
                "cells",
                JsonValue::Array(
                    self.cells
                        .iter()
                        .map(|(k, e)| {
                            JsonValue::object(vec![
                                ("cell", k.to_json()),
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
                ArchiveCellKey::from_json(item.req_object("cell")?)?,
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
/// Computes the 5D Pareto frontier strictly partitioned by `(TargetId, cost_model)`.
/// Candidates from distinct targets or cost models never dominate each other.
pub fn pareto_frontier(candidates: &[CandidateMetrics]) -> Vec<Digest> {
    let mut by_cell: BTreeMap<(TargetId, &str), BTreeMap<Digest, &CandidateMetrics>> =
        BTreeMap::new();
    for c in candidates {
        by_cell
            .entry((c.target_id, c.cost_model.as_str()))
            .or_default()
            .insert(c.receipt_id, c);
    }
    let mut out = Vec::new();
    for cell_map in by_cell.into_values() {
        let list: Vec<&CandidateMetrics> = cell_map.into_values().collect();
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
        out.extend(kept.into_iter().map(|c| c.receipt_id));
    }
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

pub fn classify_wasm_niche(
    raw_bytes: &[u8],
    uses_stdlib: bool,
    composition_style: CompositionStyle,
) -> NicheKey {
    let cb = raw_bytes.len();
    NicheKey {
        control_style: ControlStyle::Branching,
        isa_profile: IsaProfile::WasmInt,
        size_bucket: if cb <= 128 {
            SizeBucket::Tiny
        } else if cb <= 512 {
            SizeBucket::Small
        } else if cb <= 4096 {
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

pub fn classify_wasm_simd_niche(
    raw_bytes: &[u8],
    uses_stdlib: bool,
    composition_style: CompositionStyle,
) -> NicheKey {
    let cb = raw_bytes.len();
    NicheKey {
        control_style: ControlStyle::Branching,
        isa_profile: IsaProfile::WasmSimd128,
        size_bucket: if cb <= 128 {
            SizeBucket::Tiny
        } else if cb <= 512 {
            SizeBucket::Small
        } else if cb <= 4096 {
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

pub fn classify_wasm_shared_regions_niche(
    raw_bytes: &[u8],
    is_simd: bool,
    uses_stdlib: bool,
    composition_style: CompositionStyle,
) -> NicheKey {
    let cb = raw_bytes.len();
    NicheKey {
        control_style: ControlStyle::Branching,
        isa_profile: if is_simd {
            IsaProfile::WasmSharedRegionsSimd128
        } else {
            IsaProfile::WasmSharedRegions
        },
        size_bucket: if cb <= 128 {
            SizeBucket::Tiny
        } else if cb <= 512 {
            SizeBucket::Small
        } else if cb <= 4096 {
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

pub fn classify_wasm_adapter_niche(raw_bytes: &[u8]) -> NicheKey {
    let cb = raw_bytes.len();
    NicheKey {
        control_style: ControlStyle::Branching,
        isa_profile: IsaProfile::WasmFrameAdapter,
        size_bucket: if cb <= 512 {
            SizeBucket::Small
        } else if cb <= 4096 {
            SizeBucket::Medium
        } else {
            SizeBucket::Large
        },
        reuse_bucket: ReuseBucket::Standalone,
        composition_style: CompositionStyle::Standalone,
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
    SelectionFailed {
        behavior_id: BehaviorId,
        reason: String,
        rejected: Vec<RejectedCandidate>,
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
                    "): {reason}. Recreate the .cas/ store from scratch with canonical admission."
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
            Self::SelectionFailed {
                behavior_id,
                reason,
                rejected,
            } => write!(
                f,
                "SelectionFailed for behavior {behavior_id}: {reason} ({} candidate(s) rejected)",
                rejected.len()
            ),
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
    Candidates(BehaviorId),
    Archive(BehaviorId),
    Refutation(BehaviorId),
    Checker(Digest),
    Adapter(Digest),
    Compiler,
    Stdlib,
    Prooflib,
}
impl_str_enum!(InstallKind, "InstallKind", Candidates => "candidate_index_head", Archive => "archive_head", Refutation => "refutation_head", Checker => "checker_head", Adapter => "adapter_head", Compiler => "compiler_head", SpecStdlib => "spec_stdlib_head", Prooflib => "prooflib_head");
impl HeadSlot {
    pub fn kind(&self) -> InstallKind {
        match self {
            Self::Candidates(_) => InstallKind::Candidates,
            Self::Archive(_) => InstallKind::Archive,
            Self::Refutation(_) => InstallKind::Refutation,
            Self::Checker(_) => InstallKind::Checker,
            Self::Adapter(_) => InstallKind::Adapter,
            Self::Compiler => InstallKind::Compiler,
            Self::Stdlib => InstallKind::SpecStdlib,
            Self::Prooflib => InstallKind::Prooflib,
        }
    }
    pub fn canonical_slot_key(&self) -> String {
        match self {
            Self::Candidates(b) => format!("candidates/{b}"),
            Self::Archive(b) => format!("archive/{b}"),
            Self::Refutation(b) => format!("refutation/{b}"),
            Self::Checker(d) => format!("checker/{d}"),
            Self::Adapter(d) => format!("adapter/{d}"),
            Self::Compiler => "compiler".into(),
            Self::Stdlib => "stdlib".into(),
            Self::Prooflib => "prooflib".into(),
        }
    }
    pub fn rel_path(&self) -> PathBuf {
        match self {
            Self::Candidates(b) => PathBuf::from("candidates").join(b.to_hex()),
            Self::Archive(b) => PathBuf::from("archive").join(b.to_hex()),
            Self::Refutation(b) => PathBuf::from("refutation").join(b.to_hex()),
            Self::Checker(d) => PathBuf::from("checker").join(d.to_hex()),
            Self::Adapter(d) => PathBuf::from("adapter").join(d.to_hex()),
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
        } else if let Some(h) = s.strip_prefix("candidates/") {
            BehaviorId::from_hex(h).map(Self::Candidates).map_err(e)
        } else if let Some(h) = s.strip_prefix("archive/") {
            BehaviorId::from_hex(h).map(Self::Archive).map_err(e)
        } else if let Some(h) = s.strip_prefix("refutation/") {
            BehaviorId::from_hex(h).map(Self::Refutation).map_err(e)
        } else if let Some(h) = s.strip_prefix("checker/") {
            Digest::from_hex(h).map(Self::Checker).map_err(e)
        } else if let Some(h) = s.strip_prefix("adapter/") {
            Digest::from_hex(h).map(Self::Adapter).map_err(e)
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
            ("record_type", JsonValue::from(INSTALL_RECORD_SCHEMA_KIND)),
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
        if v.req_str("record_type")? != INSTALL_RECORD_SCHEMA_KIND {
            return Err(format!("not a {INSTALL_RECORD_SCHEMA_KIND}"));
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

impl_str_enum!(#[allow(clippy::enum_variant_names)] ReceiptKind, "receipt kind", AppAdmission => "app_admission", AdapterAdmission => "adapter_admission", RefutationAdmission => "refutation_admission", CheckerAdmission => "checker_admission", CompilerAdmission => "compiler_admission", SpecStdlibAdmission => "spec_stdlib_admission", ProoflibAdmission => "prooflib_admission");

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptBody {
    pub schema_version: u64,
    pub kind: ReceiptKind,
    pub behavior_id: Option<BehaviorId>,
    pub deploy_id: Option<DeployId>,
    pub target_id: Option<TargetId>,
    pub target_descriptor: Option<TargetDescriptor>,
    pub execution_plan_id: Option<ExecutionPlanId>,
    pub execution_plan: Option<ExecutionPlanDescriptor>,
    pub memory_mode: MemoryMode,
    pub target_arch: String,
    pub isa_profile: String,
    pub mem_profile: String,
    pub artifact_format: String,
    pub artifact_sha256: Digest,
    pub artifact_len: u64,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub checker_mode: String,
    pub sandboxed: bool,
    pub spec_digest: Option<Digest>,
    pub challenge_export_digest: Option<Digest>,
    pub proof_export_digest: Option<Digest>,
    pub solution_source_digest: Option<Digest>,
    pub stdlib_digest: Option<Digest>,
    pub prooflib_deps: Vec<Digest>,
    pub cost_bound: CostBound,
    pub min_n: u64,
    pub representative_n: u64,
    pub representative_cost: CostVec,
    pub composition_style: CompositionStyle,
    pub niche: NicheKey,
    pub kernels_ok: u64,
    pub kernels_total: u64,
    pub kernel_names: Vec<String>,
    pub source_authority: Option<String>,
    pub checker_version: Option<u64>,
    pub authored_provenance: Option<AuthoredProvenance>,
}
/// Checks that a Wasm (`wasm_int` or `wasm_frame_adapter`) receipt's `target_modules`
/// explicitly binds BOTH `WrelaTargets.Isa.Wasm` AND `WrelaTargets.Isa.WasmTarget`.
pub fn has_required_wasm_target_modules(mods: &[String]) -> bool {
    mods.iter().any(|m| m == "WrelaTargets.Isa.Wasm")
        && mods.iter().any(|m| m == "WrelaTargets.Isa.WasmTarget")
}

/// Checks that a `wasm_simd128` receipt's `target_modules` explicitly binds the full
/// SIMD target cone (`WrelaTargets.Isa.Wasm`, `WrelaTargets.Isa.WasmTarget`,
/// `WrelaTargets.Isa.WasmSeqTarget`, `WrelaTargets.Isa.WasmSimd`, and
/// `WrelaTargets.Isa.WasmSimdTarget`).
pub fn has_required_wasm_simd_target_modules(mods: &[String]) -> bool {
    has_required_wasm_target_modules(mods)
        && mods.iter().any(|m| m == "WrelaTargets.Isa.WasmSeqTarget")
        && mods.iter().any(|m| m == "WrelaTargets.Isa.WasmSimd")
        && mods.iter().any(|m| m == "WrelaTargets.Isa.WasmSimdTarget")
}

/// Checks that a Level 3 `shared_regions` (`wasm_shared_regions` or
/// `wasm_shared_regions_simd128`) receipt's `target_modules` explicitly binds the full
/// Level 3 target cone (`WrelaTargets.Isa.Wasm`, `WasmTarget`, `WasmSeqTarget`, `WasmSimd`,
/// `WasmSimdTarget`, `WasmSharedRegions`, and `WasmSharedRegionsTarget`).
pub fn has_required_wasm_shared_regions_target_modules(mods: &[String]) -> bool {
    has_required_wasm_simd_target_modules(mods)
        && mods
            .iter()
            .any(|m| m == "WrelaTargets.Isa.WasmSharedRegions")
        && mods
            .iter()
            .any(|m| m == "WrelaTargets.Isa.WasmSharedRegionsTarget")
}

impl ReceiptBody {
    pub fn canonical_json_bytes(&self) -> Vec<u8> {
        self.to_json().to_canonical_string().into_bytes()
    }
    pub fn receipt_id(&self) -> Digest {
        sha256(&self.canonical_json_bytes())
    }
    pub fn requires_executable_binding(&self) -> bool {
        matches!(
            self.kind,
            ReceiptKind::AppAdmission
                | ReceiptKind::AdapterAdmission
                | ReceiptKind::CheckerAdmission
                | ReceiptKind::CompilerAdmission
        )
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
    /// Verifies structural consistency of `target_id`, `target_descriptor`, `execution_plan_id`,
    /// `execution_plan`, `memory_mode`, verified target projections, and `artifact_sha256`/`artifact_len`.
    pub fn validate_bindings(&self) -> Result<(), String> {
        self.validate_target_cone_fields()?;
        if self.min_n > self.representative_n {
            return Err(format!(
                "invalid receipt: min_n ({}) > representative_n ({})",
                self.min_n, self.representative_n
            ));
        }
        if self.requires_executable_binding() {
            let tid = self
                .target_id
                .ok_or_else(|| format!("{} receipt missing target_id", self.kind.as_str()))?;
            let td = self.target_descriptor.as_ref().ok_or_else(|| {
                format!("{} receipt missing target_descriptor", self.kind.as_str())
            })?;
            if td.target_id() != tid {
                return Err(format!(
                    "receipt target_id ({tid}) != target_descriptor.target_id() ({})",
                    td.target_id()
                ));
            }
            if td.memory_mode != self.memory_mode {
                return Err(format!(
                    "receipt memory_mode '{}' != target_descriptor memory_mode '{}'",
                    self.memory_mode, td.memory_mode
                ));
            }
            if self.target_arch != td.target_arch
                || self.isa_profile != td.isa_profile
                || self.mem_profile != td.mem_profile
                || self.artifact_format != td.artifact_format
            {
                return Err(format!(
                    "receipt verified projections ({}/{}/{}/{}) diverge from target_descriptor ({}/{}/{}/{})",
                    self.target_arch,
                    self.isa_profile,
                    self.mem_profile,
                    self.artifact_format,
                    td.target_arch,
                    td.isa_profile,
                    td.mem_profile,
                    td.artifact_format
                ));
            }
            if self.artifact_len == 0 || self.artifact_len > td.max_code_bytes {
                return Err(format!(
                    "receipt artifact_len ({}) outside 1..={}",
                    self.artifact_len, td.max_code_bytes
                ));
            }
            let epid = self.execution_plan_id.ok_or_else(|| {
                format!("{} receipt missing execution_plan_id", self.kind.as_str())
            })?;
            let ep = self
                .execution_plan
                .as_ref()
                .ok_or_else(|| format!("{} receipt missing execution_plan", self.kind.as_str()))?;
            if ep.execution_plan_id() != epid {
                return Err(format!(
                    "receipt execution_plan_id ({epid}) != execution_plan.execution_plan_id() ({})",
                    ep.execution_plan_id()
                ));
            }
            if ep.target_id != tid {
                return Err(format!(
                    "substituted execution plan: plan target_id ({}) != receipt target_id ({tid})",
                    ep.target_id
                ));
            }
            if ep.artifact_digest != self.artifact_sha256 {
                return Err(format!(
                    "substituted execution plan: plan artifact_digest ({}) != receipt artifact_sha256 ({})",
                    ep.artifact_digest, self.artifact_sha256
                ));
            }
        }
        Ok(())
    }
    /// Strict admission-time validation: enforces registered target (or restricted
    /// `wasm_frame_adapter` strictly for `AdapterAdmission`), private memory mode,
    /// mandatory Wasm target cone when targeting Wasm, and valid serial execution plan
    /// with zero substituted fields or component receipts.
    pub fn validate_for_admission(&self) -> Result<(), String> {
        self.validate_bindings()?;
        if self.requires_executable_binding() {
            let tid = self.target_id.unwrap();
            let td = self.target_descriptor.as_ref().unwrap();
            let ep = self.execution_plan.as_ref().unwrap();
            match self.kind {
                ReceiptKind::AdapterAdmission => {
                    td.validate_registered_adapter()?;
                    if self.target_cone_id.is_empty()
                        || !has_required_wasm_target_modules(&self.target_modules)
                    {
                        return Err(
                            "AdapterAdmission receipt must bind non-empty target_cone_id covering WrelaTargets.Isa.Wasm and WrelaTargets.Isa.WasmTarget".into(),
                        );
                    }
                    ep.validate_serial(tid, self.artifact_sha256, td)?;
                }
                ReceiptKind::AppAdmission => {
                    let kind = td.validate_registered_target()?;
                    if matches!(kind, crate::cas::RegisteredTargetKind::WasmPrivate)
                        && (self.target_cone_id.is_empty()
                            || !has_required_wasm_target_modules(&self.target_modules))
                    {
                        return Err(
                            "Wasm AppAdmission receipt must bind non-empty target_cone_id covering WrelaTargets.Isa.Wasm and WrelaTargets.Isa.WasmTarget".into(),
                        );
                    }
                    if matches!(kind, crate::cas::RegisteredTargetKind::WasmSimdPrivate)
                        && (self.target_cone_id.is_empty()
                            || !has_required_wasm_simd_target_modules(&self.target_modules))
                    {
                        return Err(
                            "wasm_simd128 AppAdmission receipt must bind non-empty target_cone_id covering WrelaTargets.Isa.Wasm, WrelaTargets.Isa.WasmTarget, WrelaTargets.Isa.WasmSeqTarget, WrelaTargets.Isa.WasmSimd, and WrelaTargets.Isa.WasmSimdTarget".into(),
                        );
                    }
                    if matches!(
                        kind,
                        crate::cas::RegisteredTargetKind::WasmSharedRegionsScalar
                            | crate::cas::RegisteredTargetKind::WasmSharedRegionsSimd
                    ) && (self.target_cone_id.is_empty()
                        || !has_required_wasm_shared_regions_target_modules(&self.target_modules))
                    {
                        return Err(
                            "wasm_shared_regions AppAdmission receipt must bind non-empty target_cone_id covering WrelaTargets.Isa.Wasm, WasmTarget, WasmSeqTarget, WasmSimd, WasmSimdTarget, WasmSharedRegions, and WasmSharedRegionsTarget".into(),
                        );
                    }
                    let _ = ep.validate_checked(tid, self.artifact_sha256, td)?;
                }
                ReceiptKind::CheckerAdmission | ReceiptKind::CompilerAdmission => {
                    let _ = td.validate_registered()?;
                    ep.validate_serial(tid, self.artifact_sha256, td)?;
                }
                _ => {}
            }
        }
        Ok(())
    }
    pub fn to_candidate_index_entry(
        &self,
        receipt_id: Digest,
    ) -> Result<CandidateIndexEntry, String> {
        self.validate_bindings()?;
        let tid = self
            .target_id
            .ok_or_else(|| "cannot index receipt without target_id".to_string())?;
        let td = self
            .target_descriptor
            .as_ref()
            .ok_or_else(|| "cannot index receipt without target_descriptor".to_string())?;
        let epid = self
            .execution_plan_id
            .ok_or_else(|| "cannot index receipt without execution_plan_id".to_string())?;
        let ep = self
            .execution_plan
            .as_ref()
            .ok_or_else(|| "cannot index receipt without execution_plan".to_string())?;
        let mut required_engine_features = td.required_engine_features.clone();
        required_engine_features.sort();
        required_engine_features.dedup();
        Ok(CandidateIndexEntry {
            receipt_id,
            deploy_id: self.deploy_id,
            target_id: tid,
            execution_plan_id: epid,
            plan_kind: ep.kind.clone(),
            memory_mode: self.memory_mode,
            target_arch: self.target_arch.clone(),
            isa_profile: self.isa_profile.clone(),
            mem_profile: self.mem_profile.clone(),
            artifact_format: self.artifact_format.clone(),
            guest_abi: td.guest_abi.clone(),
            obs_model: td.obs_model.clone(),
            cost_model: td.cost_model.clone(),
            required_engine_features,
            max_code_bytes: td.max_code_bytes,
            max_mem_bytes: td.max_mem_bytes,
            artifact_sha256: self.artifact_sha256,
            artifact_len: self.artifact_len,
            cost_bound: self.cost_bound,
            min_n: self.min_n,
            representative_n: self.representative_n,
            representative_cost: self.representative_cost,
            core_kernel_id: self.core_kernel_id,
            target_cone_id: self.target_cone_id,
        })
    }
    pub fn to_json(&self) -> JsonValue {
        let (mut names, mut tmods, mut pdeps) = (
            self.kernel_names.clone(),
            self.target_modules.clone(),
            self.prooflib_deps.clone(),
        );
        names.sort();
        tmods.sort();
        tmods.dedup();
        pdeps.sort();
        pdeps.dedup();
        let mut fields = vec![
            ("record_type", JsonValue::from(RECEIPT_SCHEMA_KIND)),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("kind", JsonValue::from(self.kind.as_str())),
            ("behavior_id", jopt(self.behavior_id.map(|b| b.digest()))),
            ("deploy_id", jopt(self.deploy_id.map(|d| d.digest()))),
            ("target_id", jopt(self.target_id.map(|t| t.digest()))),
            (
                "target_descriptor",
                self.target_descriptor
                    .as_ref()
                    .map_or(JsonValue::Null, TargetDescriptor::to_json),
            ),
            (
                "execution_plan_id",
                jopt(self.execution_plan_id.map(|e| e.digest())),
            ),
            (
                "execution_plan",
                self.execution_plan
                    .as_ref()
                    .map_or(JsonValue::Null, ExecutionPlanDescriptor::to_json),
            ),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("target_arch", JsonValue::from(self.target_arch.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("mem_profile", JsonValue::from(self.mem_profile.as_str())),
            (
                "artifact_format",
                JsonValue::from(self.artifact_format.as_str()),
            ),
            (
                "artifact_sha256",
                JsonValue::Str(self.artifact_sha256.to_hex()),
            ),
            ("artifact_len", JsonValue::Uint(self.artifact_len)),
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
            (
                "challenge_export_digest",
                jopt(self.challenge_export_digest),
            ),
            ("proof_export_digest", jopt(self.proof_export_digest)),
            ("solution_source_digest", jopt(self.solution_source_digest)),
            ("stdlib_digest", jopt(self.stdlib_digest)),
            (
                "prooflib_deps",
                JsonValue::Array(
                    pdeps
                        .into_iter()
                        .map(|d| JsonValue::Str(d.to_hex()))
                        .collect(),
                ),
            ),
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
        if v.req_str("record_type")? != RECEIPT_SCHEMA_KIND {
            return Err(format!("not a {RECEIPT_SCHEMA_KIND}"));
        }
        let (mut target_modules, rc) = (
            parse_str_vec(v, "target_modules")?,
            v.req_object("representative_cost")?,
        );
        target_modules.sort();
        target_modules.dedup();
        let mut prooflib_deps = parse_str_vec(v, "prooflib_deps")?
            .into_iter()
            .map(|s| Digest::from_hex(&s).map_err(|e| format!("invalid prooflib_dep: {e}")))
            .collect::<Result<Vec<_>, _>>()?;
        prooflib_deps.sort();
        prooflib_deps.dedup();
        let target_descriptor = match v.get("target_descriptor") {
            None | Some(JsonValue::Null) => None,
            Some(obj @ JsonValue::Object(_)) => Some(TargetDescriptor::from_json(obj)?),
            Some(_) => return Err("field 'target_descriptor' must be object or null".into()),
        };
        let execution_plan = match v.get("execution_plan") {
            None | Some(JsonValue::Null) => None,
            Some(obj @ JsonValue::Object(_)) => Some(ExecutionPlanDescriptor::from_json(obj)?),
            Some(_) => return Err("field 'execution_plan' must be object or null".into()),
        };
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
                if sa == crate::canon_roundtrip::CANONICAL_ONLY_AUTHORITY =>
            {
                if cv != crate::canon_roundtrip::CANON_CHECKER_VERSION {
                    return Err(format!(
                        "unsupported receipt checker_version {cv} (expected {})",
                        crate::canon_roundtrip::CANON_CHECKER_VERSION
                    ));
                }
            }
            (Some(sa), Some(cv), Some(_))
                if sa == crate::canon_roundtrip::AUTHORED_CERTIFIED_AUTHORITY =>
            {
                if cv != crate::canon_roundtrip::CANON_CHECKER_VERSION {
                    return Err(format!(
                        "unsupported receipt checker_version {cv} (expected {})",
                        crate::canon_roundtrip::CANON_CHECKER_VERSION
                    ));
                }
            }
            (Some(sa), Some(_), None)
                if sa == crate::canon_roundtrip::AUTHORED_CERTIFIED_AUTHORITY =>
            {
                return Err(
                    "receipt with source_authority='authored_certified' requires provenance".into(),
                );
            }
            (Some(sa), Some(_), Some(_))
                if sa == crate::canon_roundtrip::CANONICAL_ONLY_AUTHORITY =>
            {
                return Err(
                    "receipt with source_authority='canonical_only' forbids provenance".into(),
                );
            }
            (Some(sa), Some(_), _) => {
                return Err(format!(
                    "unsupported receipt source_authority '{sa}' (expected '{}' or '{}')",
                    crate::canon_roundtrip::CANONICAL_ONLY_AUTHORITY,
                    crate::canon_roundtrip::AUTHORED_CERTIFIED_AUTHORITY
                ));
            }
            _ => {
                return Err(
                    "receipt must set source_authority, checker_version, and provenance consistently"
                        .into(),
                );
            }
        }
        let b = Self {
            schema_version: v.req_u64("schema_version")?,
            kind: ReceiptKind::parse(v.req_str("kind")?)?,
            behavior_id: opt_digest(v, "behavior_id")?.map(BehaviorId::new),
            deploy_id: opt_digest(v, "deploy_id")?.map(DeployId::new),
            target_id: opt_digest(v, "target_id")?.map(TargetId::new),
            target_descriptor,
            execution_plan_id: opt_digest(v, "execution_plan_id")?.map(ExecutionPlanId::new),
            execution_plan,
            memory_mode: MemoryMode::parse(v.req_str("memory_mode")?)?,
            target_arch: v.req_str("target_arch")?.into(),
            isa_profile: v.req_str("isa_profile")?.into(),
            mem_profile: v.req_str("mem_profile")?.into(),
            artifact_format: v.req_str("artifact_format")?.into(),
            artifact_sha256: req_dig(v, "artifact_sha256")?,
            artifact_len: v.req_u64("artifact_len")?,
            core_kernel_id: CoreKernelId::new(req_dig(v, "core_kernel_id")?),
            target_cone_id: TargetConeId::new(req_dig(v, "target_cone_id")?),
            target_modules,
            checker_mode: v.req_str("checker_mode")?.into(),
            sandboxed: v.req_bool("sandboxed")?,
            spec_digest: opt_digest(v, "spec_digest")?,
            challenge_export_digest: opt_digest(v, "challenge_export_digest")?,
            proof_export_digest: opt_digest(v, "proof_export_digest")?,
            solution_source_digest: opt_digest(v, "solution_source_digest")?,
            stdlib_digest: opt_digest(v, "stdlib_digest")?,
            prooflib_deps,
            cost_bound: CostBound::parse(v.req_str("cost_bound_csv")?)?,
            min_n: v.req_u64("min_n")?,
            representative_n: v.req_u64("representative_n")?,
            representative_cost: CostVec {
                alu: rc.req_u64("alu")?,
                mem: rc.req_u64("mem")?,
                branch: rc.req_u64("branch")?,
                mul_div: rc.req_u64("mul_div")?,
            },
            composition_style: CompositionStyle::parse(v.req_str("composition_style")?)?,
            niche: NicheKey::from_json(v.req_object("niche")?)?,
            kernels_ok: v.req_u64("kernels_ok")?,
            kernels_total: v.req_u64("kernels_total")?,
            kernel_names: parse_str_vec(v, "kernel_names")?,
            source_authority,
            checker_version,
            authored_provenance,
        };
        b.validate_bindings()?;
        Ok(b)
    }
    pub fn export_object_digests(&self) -> Vec<Digest> {
        [self.challenge_export_digest, self.proof_export_digest]
            .into_iter()
            .flatten()
            .collect()
    }
    pub fn non_export_object_digests(&self) -> Vec<Digest> {
        let mut out: Vec<Digest> = std::iter::once(self.artifact_sha256)
            .chain(
                [
                    self.spec_digest,
                    self.solution_source_digest,
                    self.stdlib_digest,
                ]
                .into_iter()
                .flatten(),
            )
            .collect();
        if let Some(ref ep) = self.execution_plan {
            out.extend(ep.component_receipts.iter().copied());
        }
        out
    }
    pub fn to_candidate_metrics(&self, receipt_id: Digest) -> ArchiveReceiptRef {
        let (tid, cm) = match (&self.target_id, &self.target_descriptor) {
            (Some(t), Some(td)) => (*t, td.cost_model.clone()),
            _ => (
                TargetDescriptor::rv64im_default().target_id(),
                RV64_COST_MODEL.into(),
            ),
        };
        CandidateMetrics {
            receipt_id,
            target_id: tid,
            cost_model: cm,
            cost: self.representative_cost,
            cost_bound: self.cost_bound,
            min_n: self.min_n,
            max_n: self.representative_n,
            code_bytes: self.artifact_len as usize,
        }
    }

    /// Generic helper constructor for executable receipts (RV64, `wasm_int`, or `wasm_frame_adapter`)
    /// with a canonical `TargetDescriptor` and serial execution plan.
    /// Attaches a checked composite `ExecutionPlanDescriptor` to an executable receipt body,
    /// updating `execution_plan_id` deterministically.
    pub fn with_execution_plan(mut self, plan: ExecutionPlanDescriptor) -> Self {
        let epid = plan.execution_plan_id();
        self.execution_plan_id = Some(epid);
        self.execution_plan = Some(plan);
        self
    }

    #[allow(clippy::too_many_arguments)]
    pub fn executable(
        kind: ReceiptKind,
        behavior_id: Option<BehaviorId>,
        deploy_id: Option<DeployId>,
        target: TargetDescriptor,
        artifact_sha256: Digest,
        artifact_len: u64,
        max_effects: u64,
        core_kernel_id: CoreKernelId,
        target_cone_id: TargetConeId,
        target_modules: Vec<String>,
        checker_mode: String,
        sandboxed: bool,
        spec_digest: Option<Digest>,
        challenge_export_digest: Option<Digest>,
        proof_export_digest: Option<Digest>,
        solution_source_digest: Option<Digest>,
        prooflib_deps: Vec<Digest>,
        cost_bound: CostBound,
        min_n: u64,
        representative_n: u64,
        composition_style: CompositionStyle,
        niche: NicheKey,
        kernels_ok: u64,
        kernels_total: u64,
        kernel_names: Vec<String>,
        source_authority: Option<String>,
        checker_version: Option<u64>,
        authored_provenance: Option<AuthoredProvenance>,
    ) -> Self {
        let plan =
            ExecutionPlanDescriptor::serial_for_target(&target, artifact_sha256, max_effects);
        let target_id = target.target_id();
        let execution_plan_id = plan.execution_plan_id();
        let memory_mode = target.memory_mode;
        let target_arch = target.target_arch.clone();
        let isa_profile = target.isa_profile.clone();
        let mem_profile = target.mem_profile.clone();
        let artifact_format = target.artifact_format.clone();
        let _ = EXEC_PLAN_KIND_SERIAL;
        Self {
            schema_version: 1,
            kind,
            behavior_id,
            deploy_id,
            target_id: Some(target_id),
            target_descriptor: Some(target),
            execution_plan_id: Some(execution_plan_id),
            execution_plan: Some(plan),
            memory_mode,
            target_arch,
            isa_profile,
            mem_profile,
            artifact_format,
            artifact_sha256,
            artifact_len,
            core_kernel_id,
            target_cone_id,
            target_modules,
            checker_mode,
            sandboxed,
            spec_digest,
            challenge_export_digest,
            proof_export_digest,
            solution_source_digest,
            stdlib_digest: None,
            prooflib_deps,
            cost_bound,
            min_n,
            representative_n,
            representative_cost: cost_bound.eval(representative_n),
            composition_style,
            niche,
            kernels_ok,
            kernels_total,
            kernel_names,
            source_authority,
            checker_version,
            authored_provenance,
        }
    }

    /// Helper constructor for executable receipts with registered RV64 target and serial execution plan.
    #[allow(clippy::too_many_arguments)]
    pub fn executable_rv64(
        kind: ReceiptKind,
        behavior_id: Option<BehaviorId>,
        deploy_id: Option<DeployId>,
        target: TargetDescriptor,
        artifact_sha256: Digest,
        artifact_len: u64,
        max_effects: u64,
        core_kernel_id: CoreKernelId,
        target_cone_id: TargetConeId,
        target_modules: Vec<String>,
        checker_mode: String,
        sandboxed: bool,
        spec_digest: Option<Digest>,
        challenge_export_digest: Option<Digest>,
        proof_export_digest: Option<Digest>,
        solution_source_digest: Option<Digest>,
        prooflib_deps: Vec<Digest>,
        cost_bound: CostBound,
        min_n: u64,
        representative_n: u64,
        composition_style: CompositionStyle,
        niche: NicheKey,
        kernels_ok: u64,
        kernels_total: u64,
        kernel_names: Vec<String>,
        source_authority: Option<String>,
        checker_version: Option<u64>,
        authored_provenance: Option<AuthoredProvenance>,
    ) -> Self {
        Self::executable(
            kind,
            behavior_id,
            deploy_id,
            target,
            artifact_sha256,
            artifact_len,
            max_effects,
            core_kernel_id,
            target_cone_id,
            target_modules,
            checker_mode,
            sandboxed,
            spec_digest,
            challenge_export_digest,
            proof_export_digest,
            solution_source_digest,
            prooflib_deps,
            cost_bound,
            min_n,
            representative_n,
            composition_style,
            niche,
            kernels_ok,
            kernels_total,
            kernel_names,
            source_authority,
            checker_version,
            authored_provenance,
        )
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
pub enum VerifiedPayload {
    Rv64 {
        profile: Rv64ElfProfile,
        words: Vec<u32>,
    },
    Wasm {
        raw_bytes: Vec<u8>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedExecutable {
    pub receipt: AdmissionReceipt,
    pub target: TargetDescriptor,
    pub execution_plan: ExecutionPlanDescriptor,
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub artifact_bytes: Vec<u8>,
    pub payload: VerifiedPayload,
}

impl VerifiedExecutable {
    pub fn is_wasm(&self) -> bool {
        matches!(self.payload, VerifiedPayload::Wasm { .. })
    }

    pub fn rv64_words(&self) -> Result<&[u32], CasError> {
        match &self.payload {
            VerifiedPayload::Rv64 { words, .. } => Ok(words.as_slice()),
            VerifiedPayload::Wasm { .. } => Err(CasError::InvalidInput(format!(
                "verified receipt {} targets '{}' (wasm32), not RV64",
                self.receipt.receipt_id, self.target.isa_profile
            ))),
        }
    }

    pub fn rv64_profile(&self) -> Result<Rv64ElfProfile, CasError> {
        match &self.payload {
            VerifiedPayload::Rv64 { profile, .. } => Ok(*profile),
            VerifiedPayload::Wasm { .. } => Err(CasError::InvalidInput(format!(
                "verified receipt {} targets '{}' (wasm32), not RV64",
                self.receipt.receipt_id, self.target.isa_profile
            ))),
        }
    }

    pub fn rv64_parts(&self) -> Result<(Rv64ElfProfile, &[u32]), CasError> {
        match &self.payload {
            VerifiedPayload::Rv64 { profile, words } => Ok((*profile, words.as_slice())),
            VerifiedPayload::Wasm { .. } => Err(CasError::InvalidInput(format!(
                "verified receipt {} targets '{}' (wasm32), not RV64",
                self.receipt.receipt_id, self.target.isa_profile
            ))),
        }
    }

    pub fn into_rv64_parts(self) -> Result<(Rv64ElfProfile, Vec<u32>), CasError> {
        match self.payload {
            VerifiedPayload::Rv64 { profile, words } => Ok((profile, words)),
            VerifiedPayload::Wasm { .. } => Err(CasError::InvalidInput(format!(
                "verified receipt {} targets '{}' (wasm32), not RV64",
                self.receipt.receipt_id, self.target.isa_profile
            ))),
        }
    }

    pub fn wasm_bytes(&self) -> Result<&[u8], CasError> {
        match &self.payload {
            VerifiedPayload::Wasm { raw_bytes } => Ok(raw_bytes.as_slice()),
            VerifiedPayload::Rv64 { .. } => Err(CasError::InvalidInput(format!(
                "verified receipt {} targets '{}' (rv64), not wasm32",
                self.receipt.receipt_id, self.target.isa_profile
            ))),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedAdapter {
    pub receipt: AdmissionReceipt,
    pub target: TargetDescriptor,
    pub execution_plan: ExecutionPlanDescriptor,
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub artifact_bytes: Vec<u8>,
}
