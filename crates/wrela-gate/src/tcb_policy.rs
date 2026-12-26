//! TCB-audited archive, niche classification, monotone cost-bound dominance, and
//! Wake-Sleep MDL lemma distillation types and logic.
//!
//! INCLUDED in `kernel_id` (`wrela.kernel_id.v3`) because `cas/mod.rs`, `cas/records.rs`,
//! and `wrela-cli` directly depend on these definitions for receipt anchoring, promotion,
//! niche embedding in `ReceiptBody`, and `wrela distill` gating.
//!
//! Re-exported from `crate::policy` for 100% API compatibility with downstream crates.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;

use wrela_spec::{AxisBound, BehaviorId, CostBound, CostVec, Digest};

use crate::elf::is_zkr_seed_word;
use crate::json::JsonValue;

/// Monotone partial-order dominance comparison verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DominanceVerdict {
    Dominates,
    Dominated,
    Equal,
    Incomparable,
}

/// Compares two 4-axis runtime `CostVec`s under strict componentwise monotone dominance.
///
/// Returns `Dominates` iff `new <= old` on every axis of `(alu, mem, branch, mul_div)`
/// and strictly `<` on at least one axis. Trading cheaper ALU for higher `mul_div`,
/// `mem`, or `branch` returns `Incomparable` and is never promoted.
pub const fn compare_runtime_cost(new: CostVec, old: CostVec) -> DominanceVerdict {
    if new.alu == old.alu
        && new.mem == old.mem
        && new.branch == old.branch
        && new.mul_div == old.mul_div
    {
        DominanceVerdict::Equal
    } else if new.dominates(&old) {
        DominanceVerdict::Dominates
    } else if old.dominates(&new) {
        DominanceVerdict::Dominated
    } else {
        DominanceVerdict::Incomparable
    }
}

/// Exact integer floor square root in `u128` for O(1) critical-point computation.
const fn isqrt_floor_u128_tcb(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros()).div_ceil(2);
    let mut x0 = 1u128 << shift;
    loop {
        let x1 = (x0 + n / x0) >> 1;
        if x1 >= x0 {
            return x0;
        }
        x0 = x1;
    }
}

/// Threshold below which `[min_n..=max_n]` is checked exhaustively at every integer `n`.
/// Above this span, O(1) endpoint + power-of-2 jump + quadratic/linear/log vertex sampling
/// eliminates linear DoS on huge `max_n` (up to `u64::MAX`).
const EXHAUSTIVE_RANGE_THRESHOLD: u64 = 4096;

fn push_clamped_window(out: &mut BTreeSet<u64>, center: u64, radius: u64, min_n: u64, max_n: u64) {
    let lo = center.saturating_sub(radius).max(min_n);
    let hi = center.saturating_add(radius).min(max_n);
    if lo <= hi {
        for n in lo..=hi {
            out.insert(n);
        }
    }
}

fn collect_axis_critical_points(
    a: &AxisBound,
    b: &AxisBound,
    min_n: u64,
    max_n: u64,
    out: &mut BTreeSet<u64>,
) {
    let a = a.normalize();
    let b = b.normalize();

    let dq = a.quad_mul.abs_diff(b.quad_mul) as u128;
    let dlog = a.log_mul.abs_diff(b.log_mul) as u128;
    let lhs = (a.lin_num as u128) * (b.lin_den as u128);
    let rhs = (b.lin_num as u128) * (a.lin_den as u128);
    let den = (a.lin_den as u128) * (b.lin_den as u128);
    let dl_num = lhs.abs_diff(rhs);

    // 1. Quadratic vs linear vertex: n* = |dl| / (2 * |dq|)
    if dq > 0 && dl_num > 0 {
        let denom = dq.saturating_mul(2).saturating_mul(den);
        if let Some(n_star) = dl_num.checked_div(denom)
            && n_star <= u64::MAX as u128
        {
            push_clamped_window(out, n_star as u64, 8, min_n, max_n);
        }
    }

    // 2. Quadratic vs log2 vertex: 2 * dq * n^2 ≈ dlog / ln(2) ≈ 14427 * dlog / 10000
    if dq > 0 && dlog > 0 {
        let num = dlog.saturating_mul(14_427);
        let denom = dq.saturating_mul(20_000);
        let n_star = isqrt_floor_u128_tcb(num / denom);
        if n_star <= u64::MAX as u128 {
            push_clamped_window(out, n_star as u64, 8, min_n, max_n);
        }
    }

    // 3. Linear vs log2 vertex: (dl_num / den) * n ≈ dlog / ln(2)
    if dl_num > 0 && dlog > 0 {
        let num = dlog.saturating_mul(14_427).saturating_mul(den);
        let denom = dl_num.saturating_mul(10_000);
        if let Some(n_star) = num.checked_div(denom)
            && n_star <= u64::MAX as u128
        {
            push_clamped_window(out, n_star as u64, 8, min_n, max_n);
        }
    }
}

fn collect_cost_bound_sample_points(
    new: &CostBound,
    old: &CostBound,
    min_n: u64,
    max_n: u64,
    rep_n: u64,
) -> Vec<u64> {
    let mut pts = BTreeSet::new();
    // Endpoints (64-point windows also cover small-denominator ceil periods).
    push_clamped_window(&mut pts, min_n, 64, min_n, max_n);
    push_clamped_window(&mut pts, max_n, 64, min_n, max_n);
    push_clamped_window(&mut pts, rep_n.clamp(min_n, max_n), 8, min_n, max_n);

    // Every power-of-2 boundary where `nat_log2(n)` jumps.
    for k in 0u32..64 {
        let p = 1u64 << k;
        if p >= min_n.saturating_sub(2) && p <= max_n.saturating_add(2) {
            push_clamped_window(&mut pts, p, 2, min_n, max_n);
        }
    }

    // Continuous stationary vertices for each of the 4 axes.
    collect_axis_critical_points(&new.alu, &old.alu, min_n, max_n, &mut pts);
    collect_axis_critical_points(&new.mem, &old.mem, min_n, max_n, &mut pts);
    collect_axis_critical_points(&new.branch, &old.branch, min_n, max_n, &mut pts);
    collect_axis_critical_points(&new.mul_div, &old.mul_div, min_n, max_n, &mut pts);

    pts.into_iter().collect()
}

const fn cost_bound_le_at_u128(a: &CostBound, b: &CostBound, n: u64) -> bool {
    a.alu.eval_u128(n) <= b.alu.eval_u128(n)
        && a.mem.eval_u128(n) <= b.mem.eval_u128(n)
        && a.branch.eval_u128(n) <= b.branch.eval_u128(n)
        && a.mul_div.eval_u128(n) <= b.mul_div.eval_u128(n)
}

const fn axis_bounds_identical(a: &CostBound, b: &CostBound) -> bool {
    let na = a.alu.normalize();
    let oa = b.alu.normalize();
    let nm = a.mem.normalize();
    let om = b.mem.normalize();
    let nb = a.branch.normalize();
    let ob = b.branch.normalize();
    let nmd = a.mul_div.normalize();
    let omd = b.mul_div.normalize();
    na.lin_num == oa.lin_num
        && na.lin_den == oa.lin_den
        && na.log_mul == oa.log_mul
        && na.quad_mul == oa.quad_mul
        && na.const_val == oa.const_val
        && nm.lin_num == om.lin_num
        && nm.lin_den == om.lin_den
        && nm.log_mul == om.log_mul
        && nm.quad_mul == om.quad_mul
        && nm.const_val == om.const_val
        && nb.lin_num == ob.lin_num
        && nb.lin_den == ob.lin_den
        && nb.log_mul == ob.log_mul
        && nb.quad_mul == ob.quad_mul
        && nb.const_val == ob.const_val
        && nmd.lin_num == omd.lin_num
        && nmd.lin_den == omd.lin_den
        && nmd.log_mul == omd.log_mul
        && nmd.quad_mul == omd.quad_mul
        && nmd.const_val == omd.const_val
}

fn evaluate_range_order(
    new: &CostBound,
    old: &CostBound,
    min_n: u64,
    max_n: u64,
    rep_n: u64,
    init_new_le_old: bool,
    init_old_le_new: bool,
) -> (bool, bool) {
    let mut new_le_old = init_new_le_old;
    let mut old_le_new = init_old_le_new;

    if max_n - min_n <= EXHAUSTIVE_RANGE_THRESHOLD {
        for n in min_n..=max_n {
            if !cost_bound_le_at_u128(new, old, n) {
                new_le_old = false;
            }
            if !cost_bound_le_at_u128(old, new, n) {
                old_le_new = false;
            }
            if !new_le_old && !old_le_new {
                return (false, false);
            }
        }
        return (new_le_old, old_le_new);
    }

    // Large range: O(1) critical-point evaluation (endpoints, 64-pt endpoint windows,
    // all power-of-2 log2 boundaries, and quadratic/linear/log vertices).
    let pts = collect_cost_bound_sample_points(new, old, min_n, max_n, rep_n);
    for n in pts {
        if !cost_bound_le_at_u128(new, old, n) {
            new_le_old = false;
        }
        if !cost_bound_le_at_u128(old, new, n) {
            old_le_new = false;
        }
        if !new_le_old && !old_le_new {
            return (false, false);
        }
    }
    if new_le_old && old_le_new && !axis_bounds_identical(new, old) {
        // Distinct formulas that happened to match on sample points cannot be claimed equal.
        return (false, false);
    }
    (new_le_old, old_le_new)
}

/// Compares two unified `CostBound`s over `[min_n..=max_n]` with representative point `rep_n`
/// using exact `u128` evaluation (exhaustive for `max_n - min_n <= 4096`, O(1) critical-point
/// checked for huge ranges so large `max_n` can never cause linear CPU DoS).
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
    let (new_le_old, old_le_new) =
        evaluate_range_order(new, old, min_n, max_n, rep_n, true, true);
    if new_le_old && old_le_new {
        DominanceVerdict::Equal
    } else if new_le_old {
        if new.dominates_at(rep_n, old) {
            DominanceVerdict::Dominates
        } else {
            DominanceVerdict::Incomparable
        }
    } else if old_le_new {
        if old.dominates_at(rep_n, new) {
            DominanceVerdict::Dominated
        } else {
            DominanceVerdict::Incomparable
        }
    } else {
        DominanceVerdict::Incomparable
    }
}

/// Compares two unified `CostBound`s plus `code_bytes` across all 5 monotone axes over
/// `[min_n..=max_n]` using exact `u128` evaluation (exhaustive up to 4096 span, O(1)
/// endpoint + power-of-2 jump + continuous vertex checked for larger spans to prevent DoS).
///
/// 5D dominance requires `<=` across ALL `n in min_n..=max_n` (and `new_bytes <= old_bytes`)
/// plus strict `<` on at least one of the 5 axes at `rep_n` (consistent with
/// `compare_cost_bound_range_with_rep`).
pub fn compare_5d_cost_bound_range(
    new: &CostBound,
    new_bytes: usize,
    old: &CostBound,
    old_bytes: usize,
    min_n: u64,
    max_n: u64,
    rep_n: u64,
) -> DominanceVerdict {
    if min_n > max_n {
        return DominanceVerdict::Incomparable;
    }
    let (new_le_old, old_le_new) = evaluate_range_order(
        new,
        old,
        min_n,
        max_n,
        rep_n,
        new_bytes <= old_bytes,
        old_bytes <= new_bytes,
    );
    if new_le_old && old_le_new {
        DominanceVerdict::Equal
    } else if new_le_old {
        let strict_at_rep = new.dominates_at(rep_n, old)
            || (cost_bound_le_at_u128(new, old, rep_n) && new_bytes < old_bytes);
        if strict_at_rep {
            DominanceVerdict::Dominates
        } else {
            DominanceVerdict::Incomparable
        }
    } else if old_le_new {
        let strict_at_rep = old.dominates_at(rep_n, new)
            || (cost_bound_le_at_u128(old, new, rep_n) && old_bytes < new_bytes);
        if strict_at_rep {
            DominanceVerdict::Dominated
        } else {
            DominanceVerdict::Incomparable
        }
    } else {
        DominanceVerdict::Incomparable
    }
}

/// Verified candidate metrics persisted in MAP-Elites cells and 5-axis Pareto frontier,
/// carrying full `[min_n..=max_n]` `CostBound` metadata for exact `u128` dominance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateMetrics {
    pub receipt_id: Digest,
    pub cost: CostVec,
    pub cost_bound: CostBound,
    pub min_n: u64,
    pub max_n: u64,
    pub code_bytes: usize,
}

/// Alias emphasizing full-range `[min_n..=max_n]` archive entry persistence.
#[allow(dead_code)]
pub type ArchiveEntry = CandidateMetrics;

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
        let cost_bound = CostBound::from_linear(
            0,
            cost.alu,
            0,
            cost.mem,
            0,
            cost.branch,
            0,
            cost.mul_div,
        );
        Self {
            receipt_id,
            cost,
            cost_bound,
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

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let receipt_id = Digest::from_hex(val.req_str("receipt_id")?)
            .map_err(|e| format!("invalid candidate receipt_id: {e}"))?;
        let cost = CostVec {
            alu: val.req_u64("alu")?,
            mem: val.req_u64("mem")?,
            branch: val.req_u64("branch")?,
            mul_div: val.req_u64("mul_div")?,
        };
        let cost_bound = match val.get("cost_bound_csv") {
            Some(v) => {
                let s = v
                    .as_str()
                    .ok_or_else(|| "field 'cost_bound_csv' must be a string".to_string())?;
                CostBound::parse(s)
                    .map_err(|e| format!("invalid candidate cost_bound_csv: {e}"))?
            }
            None => CostBound::from_linear(
                0,
                cost.alu,
                0,
                cost.mem,
                0,
                cost.branch,
                0,
                cost.mul_div,
            ),
        };
        let min_n = match val.get("min_n") {
            Some(v) => v
                .as_u64()
                .ok_or_else(|| "field 'min_n' must be a u64".to_string())?,
            None => 1,
        };
        let max_n = match val.get("max_n") {
            Some(v) => v
                .as_u64()
                .ok_or_else(|| "field 'max_n' must be a u64".to_string())?,
            None => min_n,
        };
        if min_n > max_n {
            return Err(format!(
                "invalid archive entry range: min_n ({min_n}) > max_n ({max_n})"
            ));
        }
        let code_bytes = usize::try_from(val.req_u64("code_bytes")?)
            .map_err(|_| "code_bytes overflows usize".to_string())?;
        Ok(Self {
            receipt_id,
            cost,
            cost_bound,
            min_n,
            max_n,
            code_bytes,
        })
    }
}

/// Computes the 5-axis Pareto frontier (`alu`, `mem`, `branch`, `mul_div`, `code_bytes`) using
/// full `[min_n..=max_n]` exact `u128` `CostBound` dominance, deduplicating equal 5D bounds so
/// equal-cost receipts do not accumulate.
pub fn pareto_frontier(candidates: &[CandidateMetrics]) -> Vec<Digest> {
    let mut unique: BTreeMap<Digest, &CandidateMetrics> = BTreeMap::new();
    for c in candidates {
        unique.entry(c.receipt_id).or_insert(c);
    }
    let list: Vec<&CandidateMetrics> = unique.values().copied().collect();
    let mut kept: Vec<&CandidateMetrics> = Vec::new();
    for (i, c) in list.iter().enumerate() {
        let is_dominated = list.iter().enumerate().any(|(j, other)| {
            if i == j {
                return false;
            }
            let lo = other.min_n.min(c.min_n);
            let hi = other.max_n.max(c.max_n);
            compare_5d_cost_bound_range(
                &other.cost_bound,
                other.code_bytes,
                &c.cost_bound,
                c.code_bytes,
                lo,
                hi,
                hi,
            ) == DominanceVerdict::Dominates
        });
        if !is_dominated {
            let already_equal = kept.iter().any(|k| {
                let lo = k.min_n.min(c.min_n);
                let hi = k.max_n.max(c.max_n);
                compare_5d_cost_bound_range(
                    &k.cost_bound,
                    k.code_bytes,
                    &c.cost_bound,
                    c.code_bytes,
                    lo,
                    hi,
                    hi,
                ) == DominanceVerdict::Equal
            });
            if !already_equal {
                kept.push(c);
            }
        }
    }
    let mut frontier: Vec<Digest> = kept.into_iter().map(|c| c.receipt_id).collect();
    frontier.sort();
    frontier
}

// ---------------------------------------------------------------------------
// MAP-Elites structural diversity classification (raw RV64 inspection)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ControlStyle {
    Branchless,
    Branching,
}

impl ControlStyle {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Branchless => "branchless",
            Self::Branching => "branching",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "branchless" => Ok(Self::Branchless),
            "branching" => Ok(Self::Branching),
            other => Err(format!("unknown control_style '{other}'")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IsaProfile {
    Rv64I,
    Rv64IM,
    Rv64IZbb,
    Rv64IMZbb,
    Rv64IMV,
    Rv64Ima,
    Rv64ImaZkr,
}

impl IsaProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rv64I => "rv64i",
            Self::Rv64IM => "rv64im",
            Self::Rv64IZbb => "rv64i_zbb",
            Self::Rv64IMZbb => "rv64im_zbb",
            Self::Rv64IMV => "rv64imv",
            Self::Rv64Ima => "rv64ima",
            Self::Rv64ImaZkr => "rv64ima_zkr",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "rv64i" => Ok(Self::Rv64I),
            "rv64im" => Ok(Self::Rv64IM),
            "rv64i_zbb" => Ok(Self::Rv64IZbb),
            "rv64im_zbb" => Ok(Self::Rv64IMZbb),
            "rv64imv" => Ok(Self::Rv64IMV),
            "rv64ima" => Ok(Self::Rv64Ima),
            "rv64ima_zkr" => Ok(Self::Rv64ImaZkr),
            other => Err(format!("unknown isa_profile '{other}'")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SizeBucket {
    Tiny,
    Small,
    Medium,
    Large,
}

impl SizeBucket {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tiny => "tiny",
            Self::Small => "small",
            Self::Medium => "medium",
            Self::Large => "large",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "tiny" => Ok(Self::Tiny),
            "small" => Ok(Self::Small),
            "medium" => Ok(Self::Medium),
            "large" => Ok(Self::Large),
            other => Err(format!("unknown size_bucket '{other}'")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReuseBucket {
    Standalone,
    StdlibBacked,
}

impl ReuseBucket {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Standalone => "standalone",
            Self::StdlibBacked => "stdlib_backed",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "standalone" => Ok(Self::Standalone),
            "stdlib_backed" => Ok(Self::StdlibBacked),
            other => Err(format!("unknown reuse_bucket '{other}'")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum CompositionStyle {
    #[default]
    Standalone,
    Modular,
    Fused,
}

impl CompositionStyle {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Standalone => "standalone",
            Self::Modular => "modular",
            Self::Fused => "fused",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim() {
            "standalone" => Ok(Self::Standalone),
            "modular" => Ok(Self::Modular),
            "fused" => Ok(Self::Fused),
            other => Err(format!(
                "unknown composition_style '{other}' (expected 'standalone', 'modular', or 'fused')"
            )),
        }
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

/// Structural diversity niche key for MAP-Elites archiving.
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
            ("control_style", JsonValue::from(self.control_style.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("size_bucket", JsonValue::from(self.size_bucket.as_str())),
            ("reuse_bucket", JsonValue::from(self.reuse_bucket.as_str())),
            (
                "composition_style",
                JsonValue::from(self.composition_style.as_str()),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            control_style: ControlStyle::parse(val.req_str("control_style")?)?,
            isa_profile: IsaProfile::parse(val.req_str("isa_profile")?)?,
            size_bucket: SizeBucket::parse(val.req_str("size_bucket")?)?,
            reuse_bucket: ReuseBucket::parse(val.req_str("reuse_bucket")?)?,
            composition_style: CompositionStyle::parse(val.req_str("composition_style")?)?,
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

/// Classifies raw verified 32-bit RV64 machine words into a MAP-Elites structural niche
/// by tracing CFG-reachable instructions starting from word `0`.
///
/// Detects ONLY reachable extension instructions (ignoring dead instructions after `ret`):
/// - M-extension (`opcode in {0x33, 0x3b}, funct7 == 0x01`),
/// - Zbb bitmanip (`clz`/`ctz`/`cpop`, `minu`/`maxu`),
/// - RVV 1.0 vector (`opcode == 0x57`, or `vle64.v`/`vse64.v`),
/// - RV64A atomics & fences (`opcode == 0x2f`, `FENCE`, `FENCE.TSO`),
/// - Zkr entropy (`csrrw rd, seed(0x015), x0`).
pub fn classify_rv64_niche(
    words: &[u32],
    uses_stdlib: bool,
    composition_style: CompositionStyle,
) -> NicheKey {
    const RET_INSN: u32 = 0x0000_8067;

    let mut visited = vec![false; words.len()];
    let mut worklist = Vec::new();
    if !words.is_empty() {
        visited[0] = true;
        worklist.push(0usize);
    }

    let push_byte_target = |target_byte: i64, visited: &mut [bool], worklist: &mut Vec<usize>| {
        if target_byte >= 0 && target_byte % 4 == 0 {
            let idx = (target_byte / 4) as usize;
            if idx < visited.len() && !visited[idx] {
                visited[idx] = true;
                worklist.push(idx);
            }
        }
    };

    let mut has_branching = false;
    let mut has_m_ext = false;
    let mut has_zbb_ext = false;
    let mut has_v_ext = false;
    let mut has_a_ext = false;
    let mut has_zkr_ext = false;

    while let Some(pc) = worklist.pop() {
        let w = words[pc];
        let opcode = w & 0x7f;
        let rd = (w >> 7) & 0x1f;
        let funct3 = (w >> 12) & 0x7;
        let rs1 = (w >> 15) & 0x1f;
        let funct7 = (w >> 25) & 0x7f;
        let imm12 = w >> 20;
        let pc_byte = (pc as i64) * 4;

        if (opcode == 0x33 || opcode == 0x3b) && funct7 == 0x01 {
            has_m_ext = true;
        }
        // Zbb bitmanip (`Wrela.Isa.Rv64Zbb`): clz (0x600), ctz (0x601), cpop (0x602), minu, maxu.
        if (opcode == 0x13 && funct3 == 0x1 && matches!(imm12, 0x600..=0x602))
            || (opcode == 0x33 && funct7 == 0x05 && matches!(funct3, 0x5 | 0x7))
        {
            has_zbb_ext = true;
        }
        // RVV 1.0 vector (`Wrela.Isa.Rv64V`): OP-V (0x57) and vle64.v/vse64.v (0x07/0x27, f3=7).
        if opcode == 0x57
            || ((opcode == 0x07 || opcode == 0x27)
                && funct3 == 0x7
                && ((w >> 20) & 0x1f) == 0
                && (w >> 26) == 0)
        {
            has_v_ext = true;
        }
        // RV64A atomics & FENCE / FENCE.TSO (`Wrela.Isa.Rv64A`).
        if opcode == 0x2f || (opcode == 0x0f && funct3 == 0x0 && rd == 0 && rs1 == 0) {
            has_a_ext = true;
        }
        // Zkr entropy CSR (`csrrw rd, seed(0x015), x0`).
        if is_zkr_seed_word(w) {
            has_zkr_ext = true;
        }

        match opcode {
            // B-type conditional branch
            0x63 => {
                has_branching = true;
                let b12 = (w >> 31) & 1;
                let b11 = (w >> 7) & 1;
                let b10_5 = (w >> 25) & 0x3f;
                let b4_1 = (w >> 8) & 0x0f;
                let imm_u = (b12 << 12) | (b11 << 11) | (b10_5 << 5) | (b4_1 << 1);
                let sext13 = (((imm_u as i32) << 19) >> 19) as i64;
                push_byte_target(pc_byte + 4, &mut visited, &mut worklist);
                push_byte_target(pc_byte + sext13, &mut visited, &mut worklist);
            }
            // JAL unconditional jump / call
            0x6f => {
                has_branching = true;
                let b20 = (w >> 31) & 1;
                let b10_1 = (w >> 21) & 0x3ff;
                let b11 = (w >> 20) & 1;
                let b19_12 = (w >> 12) & 0xff;
                let imm_u = (b20 << 20) | (b19_12 << 12) | (b11 << 11) | (b10_1 << 1);
                let sext21 = (((imm_u as i32) << 11) >> 11) as i64;
                push_byte_target(pc_byte + sext21, &mut visited, &mut worklist);
                if rd != 0 {
                    push_byte_target(pc_byte + 4, &mut visited, &mut worklist);
                }
            }
            // JALR indirect jump / return
            0x67 => {
                if w != RET_INSN {
                    has_branching = true;
                    if rd != 0 {
                        push_byte_target(pc_byte + 4, &mut visited, &mut worklist);
                    }
                }
            }
            _ => {
                push_byte_target(pc_byte + 4, &mut visited, &mut worklist);
            }
        }
    }

    let code_bytes = words.len().saturating_mul(4);
    let size_bucket = if code_bytes <= 32 {
        SizeBucket::Tiny
    } else if code_bytes <= 64 {
        SizeBucket::Small
    } else if code_bytes <= 128 {
        SizeBucket::Medium
    } else {
        SizeBucket::Large
    };

    NicheKey {
        control_style: if has_branching {
            ControlStyle::Branching
        } else {
            ControlStyle::Branchless
        },
        isa_profile: if has_zkr_ext {
            IsaProfile::Rv64ImaZkr
        } else if has_v_ext {
            IsaProfile::Rv64IMV
        } else if has_a_ext {
            IsaProfile::Rv64Ima
        } else if has_m_ext && has_zbb_ext {
            IsaProfile::Rv64IMZbb
        } else if has_zbb_ext {
            IsaProfile::Rv64IZbb
        } else if has_m_ext {
            IsaProfile::Rv64IM
        } else {
            IsaProfile::Rv64I
        },
        size_bucket,
        reuse_bucket: if uses_stdlib {
            ReuseBucket::StdlibBacked
        } else {
            ReuseBucket::Standalone
        },
        composition_style,
    }
}

/// Result of attempting to insert a verified candidate into a MAP-Elites niche cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArchiveInsertOutcome {
    InsertedNewNiche,
    ReplacedDominated,
    ReplacedSmallerCode,
    KeptExisting,
}

/// MAP-Elites structural niche archive paired with a 5-axis Pareto frontier.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MapElitesArchive {
    pub cells: BTreeMap<NicheKey, CandidateMetrics>,
    pub pareto: Vec<CandidateMetrics>,
}

impl MapElitesArchive {
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts a verified candidate into its MAP-Elites niche cell (replacing only when
    /// empty, strictly dominating across the full `[min_n..=max_n]` exact `u128` `CostBound`
    /// range, or equal `CostBound` across `[min_n..=max_n]` with smaller `code_bytes`) and
    /// updates the full-range 5-axis Pareto frontier.
    pub fn record(
        &mut self,
        niche: NicheKey,
        candidate: CandidateMetrics,
    ) -> ArchiveInsertOutcome {
        let outcome = match self.cells.get(&niche) {
            None => {
                self.cells.insert(niche, candidate.clone());
                ArchiveInsertOutcome::InsertedNewNiche
            }
            Some(existing) => {
                let lo = candidate.min_n.min(existing.min_n);
                let hi = candidate.max_n.max(existing.max_n);
                match compare_cost_bound_range_with_rep(
                    &candidate.cost_bound,
                    &existing.cost_bound,
                    lo,
                    hi,
                    hi,
                ) {
                    DominanceVerdict::Dominates => {
                        self.cells.insert(niche, candidate.clone());
                        ArchiveInsertOutcome::ReplacedDominated
                    }
                    DominanceVerdict::Equal if candidate.code_bytes < existing.code_bytes => {
                        self.cells.insert(niche, candidate.clone());
                        ArchiveInsertOutcome::ReplacedSmallerCode
                    }
                    _ => ArchiveInsertOutcome::KeptExisting,
                }
            }
        };

        // Recompute 5-axis Pareto frontier over previous frontier + new candidate.
        let mut pool = self.pareto.clone();
        pool.push(candidate);
        let keep_ids: BTreeSet<Digest> = pareto_frontier(&pool).into_iter().collect();
        let mut dedup: BTreeMap<Digest, CandidateMetrics> = BTreeMap::new();
        for item in pool {
            if keep_ids.contains(&item.receipt_id) {
                dedup.entry(item.receipt_id).or_insert(item);
            }
        }
        self.pareto = dedup.into_values().collect();
        outcome
    }

    /// Returns every verified receipt digest referenced by either MAP-Elites cells or Pareto frontier.
    pub fn referenced_receipts(&self) -> Vec<Digest> {
        let mut set = BTreeSet::new();
        for c in self.cells.values() {
            set.insert(c.receipt_id);
        }
        for c in &self.pareto {
            set.insert(c.receipt_id);
        }
        set.into_iter().collect()
    }

    pub fn to_json(&self) -> JsonValue {
        let cells_arr = self
            .cells
            .iter()
            .map(|(niche, entry)| {
                JsonValue::object(vec![
                    ("niche", niche.to_json()),
                    ("candidate", entry.to_json()),
                ])
            })
            .collect();
        let pareto_arr = self.pareto.iter().map(CandidateMetrics::to_json).collect();
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(2)),
            ("kind", JsonValue::from("archive_snapshot")),
            ("cells", JsonValue::Array(cells_arr)),
            ("pareto", JsonValue::Array(pareto_arr)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let kind = val.req_str("kind")?;
        if kind != "archive_snapshot" {
            return Err(format!("expected archive_snapshot, found '{kind}'"));
        }
        let mut cells = BTreeMap::new();
        for item in val.req_array("cells")? {
            let niche = NicheKey::from_json(item.req_object("niche")?)?;
            let cand = CandidateMetrics::from_json(item.req_object("candidate")?)?;
            cells.insert(niche, cand);
        }
        let mut pareto = Vec::new();
        for item in val.req_array("pareto")? {
            pareto.push(CandidateMetrics::from_json(item)?);
        }
        Ok(Self { cells, pareto })
    }
}

// ---------------------------------------------------------------------------
// Wake-Sleep MDL lemma distillation gate
// ---------------------------------------------------------------------------

/// Baseline vs refactored proof pair for a single verified spec behavior.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DistillPair {
    pub behavior_id: BehaviorId,
    pub baseline_proof: String,
    pub refactored_proof: String,
}

/// Summary report returned when a candidate stdlib passes the MDL compression gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MdlReport {
    pub lib_name: String,
    pub lib_size: usize,
    pub before_total: usize,
    pub after_total: usize,
    pub saved_units: usize,
    pub spec_count: usize,
}

impl MdlReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("lib_name", JsonValue::from(self.lib_name.as_str())),
            ("lib_size", JsonValue::from(self.lib_size)),
            ("before_total", JsonValue::from(self.before_total)),
            ("after_total", JsonValue::from(self.after_total)),
            ("saved_units", JsonValue::from(self.saved_units)),
            ("spec_count", JsonValue::from(self.spec_count)),
        ])
    }
}

/// Policy rejection error for Wake-Sleep MDL distillation or promotion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolicyError {
    EmptyLibraryName,
    EmptyLibraryBody,
    InsufficientSpecs { found: usize, required: usize },
    DuplicateBehaviorId { behavior_id: BehaviorId },
    UnusedLibrary { lib_name: String, behavior_id: BehaviorId },
    NoMdlCompression {
        lib_size: usize,
        before_total: usize,
        after_total: usize,
    },
}

impl fmt::Display for PolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyLibraryName => f.write_str("distilled library name must be non-empty"),
            Self::EmptyLibraryBody => {
                f.write_str("distilled library has zero normalized proof tokens")
            }
            Self::InsufficientSpecs { found, required } => write!(
                f,
                "MDL distillation requires at least {required} distinct specs, found {found}"
            ),
            Self::DuplicateBehaviorId { behavior_id } => write!(
                f,
                "duplicate behavior_id {behavior_id} in distillation set"
            ),
            Self::UnusedLibrary {
                lib_name,
                behavior_id,
            } => write!(
                f,
                "refactored proof for behavior {behavior_id} does not import or use '{lib_name}'"
            ),
            Self::NoMdlCompression {
                lib_size,
                before_total,
                after_total,
            } => write!(
                f,
                "MDL compression gate rejected: lib_size ({lib_size}) + refactored proofs = {after_total} >= baseline total {before_total}"
            ),
        }
    }
}

impl std::error::Error for PolicyError {}

fn is_lean_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '\''
}

fn match_lean_char_literal(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.first() != Some(&b'\'') {
        return None;
    }
    let rest = &s[1..];
    let first = rest.chars().next()?;
    if first == '\\' {
        let after_bs = &rest[1..];
        let esc = after_bs.chars().next()?;
        match esc {
            'x' => {
                let hex = after_bs.get(1..3)?;
                if hex.bytes().all(|b| b.is_ascii_hexdigit())
                    && after_bs.as_bytes().get(3) == Some(&b'\'')
                {
                    return Some(6);
                }
                None
            }
            'u' => {
                let hex = after_bs.get(1..5)?;
                if hex.bytes().all(|b| b.is_ascii_hexdigit())
                    && after_bs.as_bytes().get(5) == Some(&b'\'')
                {
                    return Some(8);
                }
                None
            }
            '\n' | '\r' => None,
            c => {
                let close_idx = 2 + c.len_utf8();
                if bytes.get(close_idx) == Some(&b'\'') {
                    Some(close_idx + 1)
                } else {
                    None
                }
            }
        }
    } else if first == '\'' || first == '\n' || first == '\r' {
        None
    } else {
        let close_idx = 1 + first.len_utf8();
        if bytes.get(close_idx) == Some(&b'\'') {
            Some(close_idx + 1)
        } else {
            None
        }
    }
}

fn match_lean_raw_string(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.first() != Some(&b'r') {
        return None;
    }
    let mut hashes = 0usize;
    while bytes.get(1 + hashes) == Some(&b'#') {
        hashes += 1;
    }
    if bytes.get(1 + hashes) != Some(&b'"') {
        return None;
    }
    let mut i = 1 + hashes + 1;
    while i < bytes.len() {
        if bytes[i] == b'"'
            && i + 1 + hashes <= bytes.len()
            && bytes[i + 1..i + 1 + hashes].iter().all(|&b| b == b'#')
        {
            return Some(i + 1 + hashes);
        }
        i += 1;
    }
    Some(bytes.len())
}

fn match_lean_guillemet_ident(s: &str) -> Option<usize> {
    if !s.starts_with('«') {
        return None;
    }
    let open_len = '«'.len_utf8();
    match s[open_len..].find('»') {
        Some(rel) => Some(open_len + rel + '»'.len_utf8()),
        None => Some(s.len()),
    }
}

/// Strips Lean 4 line comments (`-- ...`) and nested block comments (`/- ... -/`),
/// preserving string literals, raw string literals (`r#*"..."#*`), French guillemet
/// identifiers (`«...»`), and character literals verbatim.
pub fn strip_lean_comments(lean_src: &str) -> String {
    let bytes = lean_src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;
    let mut prev_is_ident = false;

    while i < len {
        if in_string {
            let b = bytes[i];
            if b == b'\\' && i + 1 < len {
                out.push('\\');
                let ch = lean_src[i + 1..].chars().next().unwrap_or(' ');
                out.push(ch);
                i += 1 + ch.len_utf8();
                continue;
            }
            let ch = lean_src[i..].chars().next().unwrap();
            out.push(ch);
            if ch == '"' {
                in_string = false;
                prev_is_ident = false;
            }
            i += ch.len_utf8();
            continue;
        }

        if block_depth > 0 {
            if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
                if block_depth == 0 {
                    out.push(' ');
                    prev_is_ident = false;
                }
            } else {
                let ch = lean_src[i..].chars().next().unwrap();
                i += ch.len_utf8();
            }
            continue;
        }

        if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            out.push('\n');
            prev_is_ident = false;
            continue;
        }

        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }

        if let Some(glen) = match_lean_guillemet_ident(&lean_src[i..]) {
            out.push_str(&lean_src[i..i + glen]);
            prev_is_ident = true;
            i += glen;
            continue;
        }

        if !prev_is_ident
            && let Some(rlen) = match_lean_raw_string(&lean_src[i..])
        {
            out.push_str(&lean_src[i..i + rlen]);
            prev_is_ident = false;
            i += rlen;
            continue;
        }

        if bytes[i] == b'\''
            && !prev_is_ident
            && let Some(clen) = match_lean_char_literal(&lean_src[i..])
        {
            out.push_str(&lean_src[i..i + clen]);
            prev_is_ident = false;
            i += clen;
            continue;
        }

        let ch = lean_src[i..].chars().next().unwrap();
        if ch == '"' {
            in_string = true;
            prev_is_ident = false;
        } else {
            prev_is_ident = is_lean_ident_char(ch);
        }
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

fn strip_lean_comments_and_literals(lean_src: &str) -> String {
    let stripped = strip_lean_comments(lean_src);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut prev_is_ident = false;

    while i < len {
        if let Some(glen) = match_lean_guillemet_ident(&stripped[i..]) {
            out.push_str(&stripped[i..i + glen]);
            prev_is_ident = true;
            i += glen;
            continue;
        }
        if !prev_is_ident
            && let Some(rlen) = match_lean_raw_string(&stripped[i..])
        {
            out.push_str(" \"\" ");
            i += rlen;
            prev_is_ident = false;
            continue;
        }
        if bytes[i] == b'"' {
            out.push_str(" \"\" ");
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    let ch = stripped[i + 1..].chars().next().unwrap_or(' ');
                    i += 1 + ch.len_utf8();
                    continue;
                }
                let ch = stripped[i..].chars().next().unwrap();
                i += ch.len_utf8();
                if ch == '"' {
                    break;
                }
            }
            prev_is_ident = false;
            continue;
        }
        if bytes[i] == b'\''
            && !prev_is_ident
            && let Some(clen) = match_lean_char_literal(&stripped[i..])
        {
            out.push_str(" '' ");
            i += clen;
            prev_is_ident = false;
            continue;
        }
        let ch = stripped[i..].chars().next().unwrap();
        out.push(ch);
        prev_is_ident = is_lean_ident_char(ch);
        i += ch.len_utf8();
    }

    out
}

/// Computes the deterministic comment-stripped, whitespace-normalized proof description length.
pub fn normalized_proof_size(lean_src: &str) -> usize {
    let stripped = strip_lean_comments(lean_src);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut normalized = String::with_capacity(len);
    let mut prev_was_ws = false;
    let mut prev_was_word = false;
    let mut prev_char_was_ident = false;
    let mut i = 0usize;

    while i < len {
        if let Some(glen) = match_lean_guillemet_ident(&stripped[i..]) {
            if prev_was_ws && prev_was_word {
                normalized.push(' ');
            }
            normalized.push_str(&stripped[i..i + glen]);
            prev_was_ws = false;
            prev_was_word = true;
            prev_char_was_ident = true;
            i += glen;
            continue;
        }

        if !prev_char_was_ident
            && let Some(rlen) = match_lean_raw_string(&stripped[i..])
        {
            if prev_was_ws && prev_was_word {
                normalized.push(' ');
            }
            normalized.push_str("\"\"");
            prev_was_ws = false;
            prev_was_word = false;
            prev_char_was_ident = false;
            i += rlen;
            continue;
        }

        if bytes[i] == b'\''
            && !prev_char_was_ident
            && let Some(clen) = match_lean_char_literal(&stripped[i..])
        {
            normalized.push_str(&stripped[i..i + clen]);
            prev_was_ws = false;
            prev_was_word = false;
            prev_char_was_ident = false;
            i += clen;
            continue;
        }

        let ch = stripped[i..].chars().next().unwrap();
        i += ch.len_utf8();

        if ch.is_whitespace() {
            prev_was_ws = true;
            prev_char_was_ident = false;
            continue;
        }

        if ch == '"' {
            normalized.push_str("\"\"");
            let mut escape = false;
            while i < len {
                let sc = stripped[i..].chars().next().unwrap();
                i += sc.len_utf8();
                if escape {
                    escape = false;
                } else if sc == '\\' {
                    escape = true;
                } else if sc == '"' {
                    break;
                }
            }
            prev_was_ws = false;
            prev_was_word = false;
            prev_char_was_ident = false;
            continue;
        }

        let is_word = ch.is_alphanumeric() || ch == '_' || ch == '\'' || ch == '.';
        if prev_was_ws && prev_was_word && is_word {
            normalized.push(' ');
        }
        prev_char_was_ident = is_lean_ident_char(ch);
        normalized.push(ch);
        prev_was_ws = false;
        prev_was_word = is_word;
    }

    normalized.len()
}

#[derive(Debug, Clone)]
struct LeanToken {
    text: String,
    is_ident: bool,
    line: usize,
}

fn tokenize_lean_code(code: &str) -> Vec<LeanToken> {
    let bytes = code.as_bytes();
    let len = bytes.len();
    let mut tokens = Vec::new();
    let mut i = 0usize;
    let mut line = 1usize;

    while i < len {
        let ch = code[i..].chars().next().unwrap();
        if ch.is_whitespace() {
            if ch == '\n' {
                line += 1;
            }
            i += ch.len_utf8();
            continue;
        }

        if ch == '@' && bytes.get(i + 1) == Some(&b'[') {
            i += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if let Some(glen) = match_lean_guillemet_ident(&code[i..]) {
                    for c in code[i..i + glen].chars() {
                        if c == '\n' {
                            line += 1;
                        }
                    }
                    i += glen;
                    continue;
                }
                let c = code[i..].chars().next().unwrap();
                if c == '\n' {
                    line += 1;
                } else if c == '[' {
                    depth += 1;
                } else if c == ']' {
                    depth -= 1;
                }
                i += c.len_utf8();
            }
            continue;
        }

        if ch == '«' || ch.is_alphabetic() || ch == '_' {
            let start_line = line;
            let mut ident = String::new();
            loop {
                if let Some(glen) = match_lean_guillemet_ident(&code[i..]) {
                    for c in code[i..i + glen].chars() {
                        if c == '\n' {
                            line += 1;
                        }
                    }
                    ident.push_str(&code[i..i + glen]);
                    i += glen;
                } else if i < len {
                    let c = code[i..].chars().next().unwrap();
                    if c.is_alphanumeric() || c == '_' || c == '\'' {
                        ident.push(c);
                        i += c.len_utf8();
                        while i < len {
                            let c2 = code[i..].chars().next().unwrap();
                            if is_lean_ident_char(c2) {
                                ident.push(c2);
                                i += c2.len_utf8();
                            } else {
                                break;
                            }
                        }
                    } else {
                        break;
                    }
                } else {
                    break;
                }

                if i < len && bytes[i] == b'.' && i + 1 < len {
                    let next_ch = code[i + 1..].chars().next().unwrap();
                    if next_ch == '«' || next_ch.is_alphabetic() || next_ch == '_' {
                        ident.push('.');
                        i += 1;
                        continue;
                    }
                }
                break;
            }
            tokens.push(LeanToken {
                text: ident,
                is_ident: true,
                line: start_line,
            });
            continue;
        }

        tokens.push(LeanToken {
            text: ch.to_string(),
            is_ident: false,
            line,
        });
        i += ch.len_utf8();
    }

    tokens
}

fn split_lean_name_segments(name: &str) -> Vec<&str> {
    let bytes = name.as_bytes();
    let len = bytes.len();
    let mut segs = Vec::new();
    let mut seg_start = 0usize;
    let mut i = 0usize;
    while i < len {
        if let Some(glen) = match_lean_guillemet_ident(&name[i..]) {
            i += glen;
            continue;
        }
        if bytes[i] == b'.' {
            if i > seg_start {
                segs.push(&name[seg_start..i]);
            }
            i += 1;
            seg_start = i;
            continue;
        }
        let ch = name[i..].chars().next().unwrap();
        i += ch.len_utf8();
    }
    if seg_start < len {
        segs.push(&name[seg_start..]);
    }
    segs
}

/// Extracts concrete public/protected declaration names from a Lean 4 library source file.
pub fn extract_lean_declared_names(lib_src: &str) -> BTreeSet<String> {
    const MODIFIERS: &[&str] = &[
        "private",
        "protected",
        "noncomputable",
        "partial",
        "unsafe",
        "scoped",
        "local",
        "meta",
    ];
    const DECL_KEYWORDS: &[&str] = &[
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "inductive",
        "class",
        "instance",
    ];

    let code = strip_lean_comments_and_literals(lib_src);
    let tokens = tokenize_lean_code(&code);
    let mut declared = BTreeSet::new();
    let mut scopes: Vec<Option<String>> = Vec::new();

    let mut i = 0usize;
    let mut is_private = false;

    while i < tokens.len() {
        let tok = &tokens[i];
        if !tok.is_ident {
            is_private = false;
            i += 1;
            continue;
        }
        let word = tok.text.as_str();

        if word == "namespace" {
            is_private = false;
            if let Some(next) = tokens.get(i + 1)
                && next.is_ident
                && next.line == tok.line
            {
                for seg in split_lean_name_segments(&next.text) {
                    scopes.push(Some(seg.to_string()));
                }
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }

        if word == "section" {
            is_private = false;
            scopes.push(None);
            if let Some(next) = tokens.get(i + 1)
                && next.is_ident
                && next.line == tok.line
                && !DECL_KEYWORDS.contains(&next.text.as_str())
                && !MODIFIERS.contains(&next.text.as_str())
            {
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }

        if word == "end" {
            is_private = false;
            if let Some(next) = tokens.get(i + 1)
                && next.is_ident
                && next.line == tok.line
                && !DECL_KEYWORDS.contains(&next.text.as_str())
                && !MODIFIERS.contains(&next.text.as_str())
                && !matches!(next.text.as_str(), "namespace" | "section" | "end")
            {
                let count = split_lean_name_segments(&next.text).len().max(1);
                for _ in 0..count {
                    scopes.pop();
                }
                i += 2;
                continue;
            }
            scopes.pop();
            i += 1;
            continue;
        }

        if MODIFIERS.contains(&word) {
            if word == "private" {
                is_private = true;
            }
            i += 1;
            continue;
        }

        if DECL_KEYWORDS.contains(&word) {
            let skip_private = is_private;
            is_private = false;
            if let Some(name_tok) = tokens.get(i + 1)
                && name_tok.is_ident
                && !DECL_KEYWORDS.contains(&name_tok.text.as_str())
                && !MODIFIERS.contains(&name_tok.text.as_str())
            {
                if !skip_private {
                    let mut full_segs: Vec<String> =
                        scopes.iter().filter_map(|s| s.clone()).collect();
                    for seg in split_lean_name_segments(&name_tok.text) {
                        full_segs.push(seg.to_string());
                    }
                    for start in 0..full_segs.len() {
                        declared.insert(full_segs[start..].join("."));
                    }
                }
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }

        is_private = false;
        i += 1;
    }

    declared
}

fn contains_qualified_lib_ref(
    line: &str,
    lib_name: &str,
    declared_names: &BTreeSet<String>,
) -> bool {
    let prefix = format!("{lib_name}.");
    for tok in tokenize_lean_code(line) {
        if !tok.is_ident {
            continue;
        }
        if let Some(rest) = tok.text.strip_prefix(&prefix)
            && !rest.is_empty()
        {
            if declared_names.is_empty() {
                return true;
            }
            if declared_names.contains(&tok.text) || declared_names.contains(rest) {
                return true;
            }
            let segs = split_lean_name_segments(rest);
            if segs
                .first()
                .is_some_and(|first| declared_names.contains(*first))
            {
                return true;
            }
        }
    }
    false
}

fn snippet_references_declared_name(snippet: &str, declared_names: &BTreeSet<String>) -> bool {
    if declared_names.is_empty() {
        return false;
    }
    for tok in tokenize_lean_code(snippet) {
        if !tok.is_ident {
            continue;
        }
        if declared_names.contains(&tok.text) {
            return true;
        }
        let segs = split_lean_name_segments(&tok.text);
        if segs.len() > 1
            && segs
                .first()
                .is_some_and(|first| declared_names.contains(*first))
        {
            return true;
        }
    }
    false
}

fn line_opens_lib<'a>(line: &'a str, lib_name: &str) -> (bool, Option<&'a str>) {
    let trimmed = line.trim();
    let Some(after_open) = trimmed
        .strip_prefix("open")
        .filter(|rest| rest.starts_with(char::is_whitespace))
    else {
        return (false, None);
    };
    let (header, inline_after_in) = match after_open.find(" in ") {
        Some(idx) => (&after_open[..idx], Some(&after_open[idx + 4..])),
        None => match after_open.strip_suffix(" in") {
            Some(h) => (h, Some("")),
            None => (after_open, None),
        },
    };
    let prefix = format!("{lib_name}.");
    let opens = header.split_whitespace().any(|tok| {
        let clean = tok.trim_matches(|c: char| matches!(c, '(' | ')' | '{' | '}' | ','));
        clean == lib_name || clean.starts_with(&prefix)
    });
    (opens, inline_after_in)
}

/// Checks that `refactored_src` BOTH imports `lib_name` AND references a concrete declaration
/// from `lib_src`.
pub fn proof_uses_library(refactored_src: &str, lib_name: &str, lib_src: &str) -> bool {
    let declared_names = extract_lean_declared_names(lib_src);
    if declared_names.is_empty() {
        return false;
    }

    let code = strip_lean_comments_and_literals(refactored_src);
    let prefix = format!("{lib_name}.");

    let has_import = code.lines().any(|line| {
        let mut parts = line.split_whitespace();
        matches!(
            (parts.next(), parts.next(), parts.next()),
            (Some("import"), Some(target), None)
                if target == lib_name || target.starts_with(&prefix)
        )
    });
    if !has_import {
        return false;
    }

    let mut opened = false;
    let mut in_body = false;

    for line in code.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let first_tok = trimmed.split_whitespace().next().unwrap_or("");
        if first_tok == "import" {
            continue;
        }
        let (line_is_open, inline_rest) = line_opens_lib(trimmed, lib_name);
        if line_is_open {
            opened = true;
            if let Some(rest) = inline_rest
                && !rest.trim().is_empty()
                && (contains_qualified_lib_ref(rest, lib_name, &declared_names)
                    || snippet_references_declared_name(rest, &declared_names))
            {
                return true;
            }
            continue;
        }
        if first_tok == "open" {
            continue;
        }

        if contains_qualified_lib_ref(trimmed, lib_name, &declared_names) {
            return true;
        }

        if opened {
            let starts_decl = matches!(
                first_tok,
                "def"
                    | "theorem"
                    | "lemma"
                    | "abbrev"
                    | "example"
                    | "instance"
                    | "private"
                    | "protected"
                    | "noncomputable"
            );
            if starts_decl {
                in_body = false;
            }
            if let Some(idx) = trimmed.find(":=") {
                in_body = true;
                let rhs = &trimmed[idx + 2..];
                if snippet_references_declared_name(rhs, &declared_names) {
                    return true;
                }
            } else if in_body && snippet_references_declared_name(trimmed, &declared_names) {
                return true;
            }
        }
    }

    false
}

/// Evaluates the Wake-Sleep Minimum Description Length (MDL) compression gate for `wrela distill`.
pub fn check_mdl_distill(
    lib_name: &str,
    lib_src: &str,
    pairs: &[DistillPair],
) -> Result<MdlReport, PolicyError> {
    let lib_name = lib_name.trim();
    if lib_name.is_empty() {
        return Err(PolicyError::EmptyLibraryName);
    }
    let lib_size = normalized_proof_size(lib_src);
    if lib_size == 0 {
        return Err(PolicyError::EmptyLibraryBody);
    }
    if pairs.len() < 2 {
        return Err(PolicyError::InsufficientSpecs {
            found: pairs.len(),
            required: 2,
        });
    }

    let mut seen = BTreeSet::new();
    let mut before_total = 0usize;
    let mut after_proofs_total = 0usize;

    for pair in pairs {
        if !seen.insert(pair.behavior_id) {
            return Err(PolicyError::DuplicateBehaviorId {
                behavior_id: pair.behavior_id,
            });
        }
        if !proof_uses_library(&pair.refactored_proof, lib_name, lib_src) {
            return Err(PolicyError::UnusedLibrary {
                lib_name: lib_name.to_string(),
                behavior_id: pair.behavior_id,
            });
        }
        before_total = before_total.saturating_add(normalized_proof_size(&pair.baseline_proof));
        after_proofs_total =
            after_proofs_total.saturating_add(normalized_proof_size(&pair.refactored_proof));
    }

    let after_total = lib_size.saturating_add(after_proofs_total);
    if after_total >= before_total {
        return Err(PolicyError::NoMdlCompression {
            lib_size,
            before_total,
            after_total,
        });
    }

    Ok(MdlReport {
        lib_name: lib_name.to_string(),
        lib_size,
        before_total,
        after_total,
        saved_units: before_total - after_total,
        spec_count: pairs.len(),
    })
}
