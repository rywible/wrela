//! TCB-audited archive, niche classification, monotone cost-bound dominance,
//! Wake-Sleep MDL lemma distillation, and exact float-free statistical promotion
//! gate (`deploy optimize` / `critic`) types and logic.
//!
//! INCLUDED in `kernel_id` (`wrela.kernel_id.v3`) because `cas/mod.rs`, `cas/records.rs`,
//! `comparator/mod.rs`, and `wrela-cli` directly depend on these definitions for receipt
//! anchoring, promotion (including `--critic-eval`), niche embedding in `ReceiptBody`,
//! and `wrela distill` gating.
//!
//! Re-exported from `crate::policy` ONLY for external backward compatibility; all TCB
//! modules import directly from `crate::tcb_policy` / `wrela_gate::tcb_policy`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;

use wrela_spec::{AxisBound, BehaviorId, CostBound, CostVec, Digest};

use crate::elf::{is_rvv_word, is_zkr_seed_word};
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
        // Zbb bitmanip (`WrelaCore.Isa.Rv64`): clz (0x600), ctz (0x601), cpop (0x602), minu, maxu.
        if (opcode == 0x13 && funct3 == 0x1 && matches!(imm12, 0x600..=0x602))
            || (opcode == 0x33 && funct7 == 0x05 && matches!(funct3, 0x5 | 0x7))
        {
            has_zbb_ext = true;
        }
        // RVV 1.0 vector (`WrelaCore.Isa.Rv64`): exact 10 modeled integer RVV instructions.
        if is_rvv_word(w) {
            has_v_ext = true;
        }
        // RV64A atomics & FENCE / FENCE.TSO (`WrelaCore.Isa.Rv64`).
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

// ---------------------------------------------------------------------------
// Exact Float-Free Statistical Promotion Gates (`deploy optimize` / `critic`)
// Anti-Goodharting: Wilson Score CI, Hoeffding CI, Empirical-Bernstein CI,
// and Wald Sequential Probability Ratio Test (SPRT) using exact integer math.
// ---------------------------------------------------------------------------

/// Fixed-point parts-per-million scale (`1_000_000` == 1.000000) for float-free probabilities.
pub const STAT_SCALE_PPM: u64 = 1_000_000;

/// Maximum binomial trial count guaranteed overflow-free in `u128` Wilson score arithmetic.
pub const MAX_STAT_TRIALS: u64 = 100_000_000;

/// Conservative float-free confidence tiers matching `.wrela` `confidence >= p / q`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConfidenceLevel {
    /// 95% confidence (`alpha = 0.05`).
    Confidence95,
    /// 99% confidence (`alpha = 0.01`).
    Confidence99,
    /// 99.9% confidence (`alpha = 0.001`).
    Confidence999,
}

impl ConfidenceLevel {
    /// Selects the tightest conservative tier satisfying `tier >= num / den`.
    pub fn from_rational(num: u64, den: u64) -> Result<Self, StatisticalGateError> {
        if den == 0 || num == 0 || num >= den {
            return Err(StatisticalGateError::InvalidConfig(format!(
                "confidence rational {num}/{den} must lie strictly in (0, 1)"
            )));
        }
        let n = num as u128;
        let d = den as u128;
        if n * 100 <= 95 * d {
            Ok(Self::Confidence95)
        } else if n * 100 <= 99 * d {
            Ok(Self::Confidence99)
        } else if n * 1000 <= 999 * d {
            Ok(Self::Confidence999)
        } else {
            Err(StatisticalGateError::InvalidConfig(format!(
                "requested confidence {num}/{den} exceeds maximum supported tier 999/1000"
            )))
        }
    }

    /// Type-I error rate `alpha` scaled by `STAT_SCALE_PPM`.
    pub const fn alpha_ppm(self) -> u64 {
        match self {
            Self::Confidence95 => 50_000,
            Self::Confidence99 => 10_000,
            Self::Confidence999 => 1_000,
        }
    }

    /// Conservative ceiling of two-sided normal critical value squared `z_{1 - alpha/2}^2 * 10^6`.
    pub const fn z_squared_ppm(self) -> u64 {
        match self {
            Self::Confidence95 => 3_841_460,  // 1.959964^2 = 3.841459
            Self::Confidence99 => 6_634_900,  // 2.575829^2 = 6.634897
            Self::Confidence999 => 10_827_570, // 3.290527^2 = 10.827568
        }
    }

    /// Conservative ceiling of `ln(2 / alpha) * 10^6` for two-sided Hoeffding intervals.
    pub const fn ln_two_over_alpha_ppm(self) -> u64 {
        match self {
            Self::Confidence95 => 3_688_880, // ln(40) = 3.6888795
            Self::Confidence99 => 5_298_318, // ln(200) = 5.2983174
            Self::Confidence999 => 7_600_903, // ln(2000) = 7.6009025
        }
    }

    /// Conservative ceiling of `ln(4 / alpha) * 10^6` for Maurer-Pontil Empirical-Bernstein CIs.
    pub const fn ln_four_over_alpha_ppm(self) -> u64 {
        match self {
            Self::Confidence95 => 4_382_027, // ln(80) = 4.3820266
            Self::Confidence99 => 5_991_465, // ln(400) = 5.9914645
            Self::Confidence999 => 8_294_050, // ln(4000) = 8.2940496
        }
    }
}

/// Optimization direction for empirical `deploy optimize` objectives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptimizationDirection {
    Maximize,
    Minimize,
}

/// Error returned when statistical gate inputs are malformed or out of domain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatisticalGateError {
    InvalidSample(String),
    InvalidConfig(String),
}

impl fmt::Display for StatisticalGateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidSample(msg) => write!(f, "invalid statistical sample: {msg}"),
            Self::InvalidConfig(msg) => write!(f, "invalid statistical gate config: {msg}"),
        }
    }
}

impl std::error::Error for StatisticalGateError {}

/// Exact integer floor square root `floor(sqrt(n))` in `u128` (zero floats).
pub const fn isqrt_floor_u128(n: u128) -> u128 {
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

/// Exact integer ceiling square root `ceil(sqrt(n))` in `u128` (zero floats).
pub const fn isqrt_ceil_u128(n: u128) -> u128 {
    let r = isqrt_floor_u128(n);
    if r * r < n { r + 1 } else { r }
}

/// Exact float-free natural logarithm `ln(num / den)` scaled by `1_000_000_000` (nanoscale, `10^9`).
///
/// Uses binary argument reduction into `[1, 2)` and the rapidly convergent odd Taylor series
/// `ln((1 + u) / (1 - u)) = 2 * sum_{m >= 0} u^{2m+1} / (2m+1)` for `u = (r - 1) / (r + 1) in [0, 1/3)`.
/// Accurate to within `<= 2` units in the 9th decimal place with zero floating-point operations.
pub fn ln_ratio_nano(num: u128, den: u128) -> Result<i128, StatisticalGateError> {
    const INTERNAL_SCALE: u128 = 1_000_000_000_000; // 10^12
    const LN2_INTERNAL: u128 = 693_147_180_560; // ln(2) * 10^12 = 693147180559.9453

    if num == 0 || den == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "ln_ratio_nano requires strictly positive numerator and denominator".to_string(),
        ));
    }
    if num == den {
        return Ok(0);
    }
    if num < den {
        return ln_ratio_nano(den, num).map(|v| -v);
    }

    // Reduce `(num, den)` so both fit cleanly below 2^60 before scaling by 10^12.
    let mut a = num;
    let mut b = den;
    while a > (1u128 << 60) && b > (1u128 << 60) {
        a >>= 1;
        b >>= 1;
    }

    // Compute `k = floor(log2(a / b))` and bring `a / b'` into `[1, 2)`.
    let mut k: u128 = 0;
    while b <= (u128::MAX >> 1) && (b << 1) <= a {
        b <<= 1;
        k += 1;
    }
    // If `a` is still >= 2*b because `b` approached `u128::MAX / 2`, right-shift `a`
    // using overflow-free `(a >> 1) >= b` (equivalent to `a >= 2*b` for all `u128`).
    while (a >> 1) >= b {
        a >>= 1;
        k += 1;
    }
    // Keep `a + b` safely below 2^62 so `(a - b) * 10^12` never overflows `u128`.
    while a > (1u128 << 60) {
        a >>= 1;
        b >>= 1;
        if b == 0 {
            b = 1;
        }
    }

    // `u = (a - b) / (a + b) in [0, 1/3)`.
    let diff = a.saturating_sub(b);
    let sum_ab = a + b;
    let u = (diff * INTERNAL_SCALE) / sum_ab;
    let u2 = (u * u) / INTERNAL_SCALE;

    let mut term = u;
    let mut series: u128 = 0;
    for m in 0u128..20 {
        if term == 0 {
            break;
        }
        series = series.saturating_add(term / (2 * m + 1));
        term = (term * u2) / INTERNAL_SCALE;
    }

    let total_internal = k
        .saturating_mul(LN2_INTERNAL)
        .saturating_add(series.saturating_mul(2));
    let total_nano = (total_internal + 500) / 1_000;
    i128::try_from(total_nano).map_err(|_| {
        StatisticalGateError::InvalidSample("ln_ratio_nano result overflowed i128".to_string())
    })
}

/// Provably sound lower bound on `ln(a / b) * 10^12` (picoscale) for `a >= b >= 1`.
fn ln_ge1_pico_floor(mut a: u128, mut b: u128) -> u128 {
    const PICO_SCALE: u128 = 1_000_000_000_000; // 10^12
    const LN2_PICO_FLOOR: u128 = 693_147_180_559; // floor(ln(2) * 10^12)

    while a > (1u128 << 60) && b > (1u128 << 60) {
        a >>= 1;
        b = b.div_ceil(2);
    }
    if a <= b {
        return 0;
    }
    let mut k: u128 = 0;
    while b <= (u128::MAX >> 1) && (b << 1) <= a {
        b <<= 1;
        k += 1;
    }
    while (a >> 1) >= b {
        a >>= 1;
        k += 1;
    }
    while a > (1u128 << 60) {
        a >>= 1;
        b = b.div_ceil(2);
    }
    if a <= b {
        return k.saturating_mul(LN2_PICO_FLOOR);
    }

    let diff = a - b;
    let sum_ab = a + b;
    let u = (diff * PICO_SCALE) / sum_ab;
    let u2 = (u * u) / PICO_SCALE;

    let mut term = u;
    let mut series: u128 = 0;
    for m in 0u128..20 {
        if term == 0 {
            break;
        }
        series = series.saturating_add(term / (2 * m + 1));
        term = (term * u2) / PICO_SCALE;
    }
    k.saturating_mul(LN2_PICO_FLOOR)
        .saturating_add(series.saturating_mul(2))
}

/// Provably sound upper bound on `ln(a / b) * 10^12` (picoscale) for `a >= b >= 1`.
fn ln_ge1_pico_ceil(mut a: u128, mut b: u128) -> u128 {
    const PICO_SCALE: u128 = 1_000_000_000_000; // 10^12
    const LN2_PICO_CEIL: u128 = 693_147_180_560; // ceil(ln(2) * 10^12)

    while a > (1u128 << 60) && b > (1u128 << 60) {
        a = a.div_ceil(2);
        b >>= 1;
        if b == 0 {
            b = 1;
        }
    }
    let mut k: u128 = 0;
    while b <= (u128::MAX >> 1) && (b << 1) <= a {
        b <<= 1;
        k += 1;
    }
    while (a >> 1) >= b {
        a = a.div_ceil(2);
        k += 1;
    }
    while a > (1u128 << 60) {
        a = a.div_ceil(2);
        b >>= 1;
        if b == 0 {
            b = 1;
        }
    }
    while (a >> 1) >= b {
        a = a.div_ceil(2);
        k += 1;
    }
    if a <= b {
        return k.saturating_mul(LN2_PICO_CEIL);
    }

    let diff = a - b;
    let sum_ab = a + b;
    let u = (diff * PICO_SCALE).div_ceil(sum_ab);
    let u2 = (u * u).div_ceil(PICO_SCALE);

    let mut term = u;
    let mut series: u128 = 0;
    let mut bounded_early = false;
    for m in 0u128..20 {
        series = series.saturating_add(term.div_ceil(2 * m + 1));
        let prod = term.saturating_mul(u2);
        if prod <= PICO_SCALE {
            // Next term <= 1 pico and ratio < 1/8, so entire remaining tail
            // sum_{j >= m+1} u^{2j+1}/(2j+1) * 10^12 <= (1 / (2m+3)) * (8/7) <= 8/21 < 1 pico.
            series = series.saturating_add(1);
            bounded_early = true;
            break;
        }
        term = prod.div_ceil(PICO_SCALE);
    }
    if !bounded_early {
        series = series.saturating_add(term.saturating_mul(8).div_ceil(7 * 41));
    }
    k.saturating_mul(LN2_PICO_CEIL)
        .saturating_add(series.saturating_mul(2))
}

/// Returns mathematically sound directional bounds `(lo_pico, hi_pico)` at `10^12` precision
/// such that `lo_pico / 10^12 <= ln(num / den) <= hi_pico / 10^12` for all positive `(num, den)`.
fn ln_ratio_pico_bounds(num: u128, den: u128) -> Result<(i128, i128), StatisticalGateError> {
    if num == 0 || den == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "ln_ratio_pico_bounds requires strictly positive numerator and denominator".to_string(),
        ));
    }
    if num == den {
        return Ok((0, 0));
    }
    if num < den {
        let (lo, hi) = ln_ratio_pico_bounds(den, num)?;
        return Ok((-hi, -lo));
    }
    let lo_u = ln_ge1_pico_floor(num, den);
    let hi_u = ln_ge1_pico_ceil(num, den);
    let lo = i128::try_from(lo_u).map_err(|_| {
        StatisticalGateError::InvalidSample("ln_ratio_pico_bounds lower overflowed i128".to_string())
    })?;
    let hi = i128::try_from(hi_u).map_err(|_| {
        StatisticalGateError::InvalidSample("ln_ratio_pico_bounds upper overflowed i128".to_string())
    })?;
    Ok((lo, hi))
}

/// Exact integer ceiling division `ceil(n / d)` for signed `n` and strictly positive `d`.
const fn div_ceil_pos_i128(n: i128, d: i128) -> i128 {
    -((-n).div_euclid(d))
}

/// Exact widening 128x128 -> 256-bit unsigned product `(hi, lo)`.
const fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let mask = (1u128 << 64) - 1;
    let a_lo = a & mask;
    let a_hi = a >> 64;
    let b_lo = b & mask;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let (mid1, c1) = p1.overflowing_add(p2);
    let (mid2, c2) = mid1.overflowing_add(p0 >> 64);
    let lo = (p0 & mask) | (mid2 << 64);
    let hi = p3 + (mid2 >> 64) + ((c1 as u128 + c2 as u128) << 64);
    (hi, lo)
}

/// Computes exact `ceil(w * sqrt(l2 / den))` without squaring `w` into `u128` overflow
/// for any `w: u64`, `l2 < 4 * den` (`l2 <= 7_600_903`, `den = 2 * trials * 10^6`).
const fn hoeffding_half_width_exact_u128(w: u128, l2: u128, den: u128) -> u128 {
    // Fast exact path when `w^2 * l2` fits in `u128`.
    if let Some(w2) = w.checked_mul(w)
        && let Some(num) = w2.checked_mul(l2)
    {
        return isqrt_ceil_u128(num.div_ceil(den));
    }
    // Exact 256-bit binary search for smallest `h in [0, 2*w]` with `h^2 * den >= w^2 * l2`.
    // Guaranteed `h <= 2*w < 2^65` because `l2 / den <= 7_600_903 / 2_000_000 < 4`.
    let w2 = w * w; // `w <= u64::MAX => w^2 < 2^128`
    let rhs = mul_u128_wide(w2, l2);
    let mut lo: u128 = 0;
    let mut hi: u128 = w * 2;
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        let (m2_hi, m2_lo) = mul_u128_wide(mid, mid);
        let (p_hi, p_lo) = mul_u128_wide(m2_lo, den);
        // `mid < 2^65 => m2_hi <= 3`, `den < 2^86 => m2_hi * den + p_hi < 2^88` (overflow-free).
        let lhs = (m2_hi * den + p_hi, p_lo);
        if lhs.0 > rhs.0 || (lhs.0 == rhs.0 && lhs.1 >= rhs.1) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// Computes conservative `(half_width_scaled, lower_scaled, upper_scaled)` in full `i128`
/// arithmetic so `half_u128 > i64::MAX` NEVER clamps `half` in the unsafe direction.
const fn scalar_ci_bounds(mean_scaled: i64, half_u128: u128) -> (u64, i64, i64) {
    if half_u128 > u64::MAX as u128 {
        return (u64::MAX, i64::MIN, i64::MAX);
    }
    let half_width_scaled = half_u128 as u64;
    let half_i128 = half_u128 as i128;
    let mean_i128 = mean_scaled as i128;
    let lo_i128 = mean_i128.saturating_sub(half_i128);
    let hi_i128 = mean_i128.saturating_add(half_i128);
    let lower_scaled = if lo_i128 < i64::MIN as i128 {
        i64::MIN
    } else if lo_i128 > i64::MAX as i128 {
        i64::MAX
    } else {
        lo_i128 as i64
    };
    let upper_scaled = if hi_i128 < i64::MIN as i128 {
        i64::MIN
    } else if hi_i128 > i64::MAX as i128 {
        i64::MAX
    } else {
        hi_i128 as i64
    };
    (half_width_scaled, lower_scaled, upper_scaled)
}

/// Conservative integer-scaled Wilson confidence interval over `[0, 1_000_000]` (ppm).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConfidenceIntervalPpm {
    pub successes: u64,
    pub trials: u64,
    pub point_ppm: u64,
    pub lower_ppm: u64,
    pub upper_ppm: u64,
    pub confidence: ConfidenceLevel,
}

impl ConfidenceIntervalPpm {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("successes", JsonValue::Uint(self.successes)),
            ("trials", JsonValue::Uint(self.trials)),
            ("point_ppm", JsonValue::Uint(self.point_ppm)),
            ("lower_ppm", JsonValue::Uint(self.lower_ppm)),
            ("upper_ppm", JsonValue::Uint(self.upper_ppm)),
            ("alpha_ppm", JsonValue::Uint(self.confidence.alpha_ppm())),
        ])
    }
}

/// Computes an exact float-free **Wilson score confidence interval** in parts-per-million (`[0, 1_000_000]`).
///
/// The lower bound rounds strictly **down** (floor) and the upper bound rounds strictly **up** (ceil),
/// guaranteeing the integer interval is a mathematically conservative superset of the real Wilson CI.
pub fn wilson_interval_ppm(
    successes: u64,
    trials: u64,
    confidence: ConfidenceLevel,
) -> Result<ConfidenceIntervalPpm, StatisticalGateError> {
    if trials == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "Wilson interval requires trials >= 1".to_string(),
        ));
    }
    if trials > MAX_STAT_TRIALS {
        return Err(StatisticalGateError::InvalidSample(format!(
            "trial count {trials} exceeds MAX_STAT_TRIALS ({MAX_STAT_TRIALS})"
        )));
    }
    if successes > trials {
        return Err(StatisticalGateError::InvalidSample(format!(
            "successes ({successes}) cannot exceed trials ({trials})"
        )));
    }

    let s = STAT_SCALE_PPM as u128;
    let n = trials as u128;
    let k = successes as u128;
    let z2 = confidence.z_squared_ppm() as u128;

    // Exact Wilson score formula with z^2 = z2 / S:
    //   center = (2*n*k*S + n*z2) / (2*n*(n*S + z2))
    //   radius = sqrt(4*n*S*z2*k*(n - k) + n^2*z2^2) / (2*n*(n*S + z2))
    let denom = 2u128
        .checked_mul(n)
        .and_then(|v| v.checked_mul(n * s + z2))
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson denominator overflow".to_string()))?;

    let center_num = 2u128
        .checked_mul(n)
        .and_then(|v| v.checked_mul(k))
        .and_then(|v| v.checked_mul(s))
        .and_then(|v| v.checked_add(n * z2))
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson center overflow".to_string()))?;

    let var_term = 4u128
        .checked_mul(n)
        .and_then(|v| v.checked_mul(s))
        .and_then(|v| v.checked_mul(z2))
        .and_then(|v| v.checked_mul(k))
        .and_then(|v| v.checked_mul(n - k))
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson variance term overflow".to_string()))?;

    let z_term = (n * z2)
        .checked_mul(n * z2)
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson z^4 term overflow".to_string()))?;

    let radicand = var_term
        .checked_add(z_term)
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson radicand overflow".to_string()))?;

    // Ceiling sqrt ensures conservative outward expansion on both ends.
    let rad_num = isqrt_ceil_u128(radicand);

    let lower_ppm = (center_num.saturating_sub(rad_num) * s) / denom;
    let upper_ppm = ((center_num + rad_num) * s).div_ceil(denom).min(s);
    let point_ppm = (k * s) / n;

    Ok(ConfidenceIntervalPpm {
        successes,
        trials,
        point_ppm: point_ppm as u64,
        lower_ppm: lower_ppm as u64,
        upper_ppm: upper_ppm as u64,
        confidence,
    })
}

/// Conservative integer-scaled confidence interval for a bounded continuous/fixed-point metric
/// (e.g., cross-entropy in milli-bits, regret in fixed-point units, or latency in microseconds).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarConfidenceInterval {
    pub trials: u64,
    pub mean_scaled: i64,
    pub half_width_scaled: u64,
    pub lower_scaled: i64,
    pub upper_scaled: i64,
    pub confidence: ConfidenceLevel,
}

impl ScalarConfidenceInterval {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("trials", JsonValue::Uint(self.trials)),
            ("mean_scaled", JsonValue::Int(self.mean_scaled)),
            ("half_width_scaled", JsonValue::Uint(self.half_width_scaled)),
            ("lower_scaled", JsonValue::Int(self.lower_scaled)),
            ("upper_scaled", JsonValue::Int(self.upper_scaled)),
            ("alpha_ppm", JsonValue::Uint(self.confidence.alpha_ppm())),
        ])
    }
}

/// Computes an exact float-free **Hoeffding confidence interval** for an empirical mean of `trials`
/// independent observations bounded in an interval of width `range_width` (`b - a`).
///
/// Half-width: `ceil(range_width * sqrt(ln(2 / alpha) / (2 * trials)))`.
pub fn hoeffding_interval(
    mean_scaled: i64,
    trials: u64,
    range_width: u64,
    confidence: ConfidenceLevel,
) -> Result<ScalarConfidenceInterval, StatisticalGateError> {
    if trials == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "Hoeffding interval requires trials >= 1".to_string(),
        ));
    }
    if range_width == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "Hoeffding interval requires range_width >= 1".to_string(),
        ));
    }
    let w = range_width as u128;
    let l2 = confidence.ln_two_over_alpha_ppm() as u128;
    let den = 2u128
        .checked_mul(trials as u128)
        .and_then(|v| v.checked_mul(STAT_SCALE_PPM as u128))
        .ok_or_else(|| StatisticalGateError::InvalidSample("Hoeffding denominator overflow".to_string()))?;

    let half_u128 = hoeffding_half_width_exact_u128(w, l2, den);
    let (half_width_scaled, lower_scaled, upper_scaled) = scalar_ci_bounds(mean_scaled, half_u128);

    Ok(ScalarConfidenceInterval {
        trials,
        mean_scaled,
        half_width_scaled,
        lower_scaled,
        upper_scaled,
        confidence,
    })
}

/// Computes an exact float-free **Maurer-Pontil Empirical-Bernstein confidence interval**
/// for `trials >= 2` independent observations bounded in an interval of width `range_width`,
/// with sample variance `sample_variance_scaled` (in squared fixed-point units).
///
/// Half-width:
/// `ceil(sqrt(2 * sample_variance * ln(4 / alpha) / n)) + ceil(7 * range_width * ln(4 / alpha) / (3 * (n - 1)))`.
///
/// Tight low-variance metrics achieve narrow intervals, while high-variance noisy metrics
/// expand aggressively and block Goodharted promotions!
pub fn empirical_bernstein_interval(
    mean_scaled: i64,
    sample_variance_scaled: u64,
    trials: u64,
    range_width: u64,
    confidence: ConfidenceLevel,
) -> Result<ScalarConfidenceInterval, StatisticalGateError> {
    if trials < 2 {
        return Err(StatisticalGateError::InvalidSample(
            "Empirical-Bernstein interval requires trials >= 2".to_string(),
        ));
    }
    if range_width == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "Empirical-Bernstein interval requires range_width >= 1".to_string(),
        ));
    }

    // Popoviciu upper bound on Bessel-corrected sample variance for `trials` samples bounded
    // in an interval of width `W = range_width`:
    //   s^2 <= ((floor(n/2) * ceil(n/2)) / (n * (n - 1))) * W^2
    // Checked via exact 256-bit multiplication so `range_width == u64::MAX` never overflows.
    let n = trials as u128;
    let half_lo = (trials / 2) as u128;
    let half_hi = (trials - trials / 2) as u128;
    let w = range_width as u128;
    let lhs = mul_u128_wide(sample_variance_scaled as u128, n * (n - 1));
    let rhs = mul_u128_wide(half_lo * half_hi, w * w);
    if lhs.0 > rhs.0 || (lhs.0 == rhs.0 && lhs.1 > rhs.1) {
        return Err(StatisticalGateError::InvalidSample(format!(
            "sample_variance_scaled ({sample_variance_scaled}) exceeds Popoviciu upper bound for range_width={range_width}, trials={trials}"
        )));
    }

    let s = STAT_SCALE_PPM as u128;
    let l4 = confidence.ln_four_over_alpha_ppm() as u128;

    let var_num = 2u128
        .checked_mul(sample_variance_scaled as u128)
        .and_then(|v| v.checked_mul(l4))
        .ok_or_else(|| {
            StatisticalGateError::InvalidSample(
                "Empirical-Bernstein variance term overflow".to_string(),
            )
        })?;
    let var_den = n.checked_mul(s).ok_or_else(|| {
        StatisticalGateError::InvalidSample(
            "Empirical-Bernstein variance denominator overflow".to_string(),
        )
    })?;
    let var_rad = isqrt_ceil_u128(var_num.div_ceil(var_den));

    let tail_num = 7u128
        .checked_mul(range_width as u128)
        .and_then(|v| v.checked_mul(l4))
        .ok_or_else(|| {
            StatisticalGateError::InvalidSample("Empirical-Bernstein tail term overflow".to_string())
        })?;
    let tail_den = 3u128
        .checked_mul(n - 1)
        .and_then(|v| v.checked_mul(s))
        .ok_or_else(|| {
            StatisticalGateError::InvalidSample(
                "Empirical-Bernstein tail denominator overflow".to_string(),
            )
        })?;
    let tail_rad = tail_num.div_ceil(tail_den);

    let half_u128 = var_rad.saturating_add(tail_rad);
    let (half_width_scaled, lower_scaled, upper_scaled) = scalar_ci_bounds(mean_scaled, half_u128);

    Ok(ScalarConfidenceInterval {
        trials,
        mean_scaled,
        half_width_scaled,
        lower_scaled,
        upper_scaled,
        confidence,
    })
}

/// Decision of a float-free Wald Sequential Probability Ratio Test (SPRT).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SprtVerdict {
    /// Log-likelihood ratio reached upper boundary `A = ln((1 - beta) / alpha)`: accept `H1`.
    AcceptH1,
    /// Log-likelihood ratio reached lower boundary `B = ln(beta / (1 - alpha))`: accept `H0` (reject `H1`).
    RejectH1,
    /// Evidence remains between `(B, A)`: insufficient evidence to promote; keep sampling.
    ContinueSampling,
}

/// Full report of a float-free Bernoulli Wald SPRT evaluation (nanoscale `10^9` log-likelihood ratio).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SprtReport {
    pub verdict: SprtVerdict,
    pub llr_nano: i128,
    pub upper_boundary_nano: i128,
    pub lower_boundary_nano: i128,
    pub successes: u64,
    pub trials: u64,
}

/// Runs an exact float-free **Wald Sequential Probability Ratio Test (SPRT)** testing
/// `H0: p = p0_ppm / 10^6` against `H1: p = p1_ppm / 10^6` with Type-I error `alpha_ppm`
/// and Type-II error `beta_ppm`.
pub fn wald_sprt_bernoulli(
    successes: u64,
    trials: u64,
    p0_ppm: u64,
    p1_ppm: u64,
    alpha_ppm: u64,
    beta_ppm: u64,
) -> Result<SprtReport, StatisticalGateError> {
    if trials == 0 || successes > trials {
        return Err(StatisticalGateError::InvalidSample(format!(
            "invalid SPRT sample: successes={successes}, trials={trials}"
        )));
    }
    if p0_ppm == 0
        || p0_ppm >= STAT_SCALE_PPM
        || p1_ppm == 0
        || p1_ppm >= STAT_SCALE_PPM
        || p0_ppm == p1_ppm
    {
        return Err(StatisticalGateError::InvalidConfig(format!(
            "SPRT hypotheses p0_ppm={p0_ppm} and p1_ppm={p1_ppm} must be distinct and strictly in (0, {STAT_SCALE_PPM})"
        )));
    }
    if alpha_ppm == 0
        || beta_ppm == 0
        || alpha_ppm >= STAT_SCALE_PPM / 2
        || beta_ppm >= STAT_SCALE_PPM / 2
    {
        return Err(StatisticalGateError::InvalidConfig(format!(
            "SPRT error rates alpha_ppm={alpha_ppm}, beta_ppm={beta_ppm} must lie in (0, 500_000)"
        )));
    }

    let s = STAT_SCALE_PPM as u128;
    let (ln_p1_p0_lo, ln_p1_p0_hi) = ln_ratio_pico_bounds(p1_ppm as u128, p0_ppm as u128)?;
    let (ln_q1_q0_lo, ln_q1_q0_hi) =
        ln_ratio_pico_bounds(s - p1_ppm as u128, s - p0_ppm as u128)?;

    let k = successes as i128;
    let f = (trials - successes) as i128;
    // Directionally conservative picoscale (10^12) interval arithmetic:
    // `llr_lo_pico <= true LLR * 10^12 <= llr_hi_pico` for ALL trial counts (zero rounding drift!).
    let llr_lo_pico = k
        .checked_mul(ln_p1_p0_lo)
        .and_then(|a| f.checked_mul(ln_q1_q0_lo).and_then(|b| a.checked_add(b)))
        .ok_or_else(|| StatisticalGateError::InvalidSample("SPRT LLR overflow".to_string()))?;
    let llr_hi_pico = k
        .checked_mul(ln_p1_p0_hi)
        .and_then(|a| f.checked_mul(ln_q1_q0_hi).and_then(|b| a.checked_add(b)))
        .ok_or_else(|| StatisticalGateError::InvalidSample("SPRT LLR overflow".to_string()))?;

    let (_, upper_hi_pico) = ln_ratio_pico_bounds(s - beta_ppm as u128, alpha_ppm as u128)?;
    let (lower_lo_pico, _) = ln_ratio_pico_bounds(beta_ppm as u128, s - alpha_ppm as u128)?;

    let upper_boundary_nano = div_ceil_pos_i128(upper_hi_pico, 1_000);
    let lower_boundary_nano = lower_lo_pico.div_euclid(1_000);

    // AcceptH1 requires provable `true LLR >= upper_boundary_nano >= true A`;
    // RejectH1 requires provable `true LLR <= lower_boundary_nano <= true B`.
    let upper_thresh_pico = upper_boundary_nano.saturating_mul(1_000);
    let lower_thresh_pico = lower_boundary_nano.saturating_mul(1_000);
    let (verdict, llr_nano) = if llr_lo_pico >= upper_thresh_pico {
        (SprtVerdict::AcceptH1, llr_lo_pico.div_euclid(1_000))
    } else if llr_hi_pico <= lower_thresh_pico {
        (SprtVerdict::RejectH1, div_ceil_pos_i128(llr_hi_pico, 1_000))
    } else {
        (SprtVerdict::ContinueSampling, llr_lo_pico.div_euclid(1_000))
    };

    Ok(SprtReport {
        verdict,
        llr_nano,
        upper_boundary_nano,
        lower_boundary_nano,
        successes,
        trials,
    })
}

/// Configuration for a float-free anti-Goodharting statistical promotion gate (`deploy optimize`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StatisticalGateConfig {
    pub direction: OptimizationDirection,
    pub confidence: ConfidenceLevel,
    pub min_held_out_samples: u64,
    /// Minimum required gap between disjoint confidence intervals (`ppm` for binomial, fixed-point units for scalar).
    pub min_effect_margin: u64,
    /// Optional absolute threshold (`require metric >= T` for Maximize or `<= T` for Minimize with confidence).
    pub required_threshold: Option<i64>,
    /// When `true` on binomial gates, additionally requires Wald SPRT `AcceptH1` above baseline.
    pub require_sprt: bool,
    /// Type-II error rate `beta` in ppm for SPRT (defaults to matching `confidence.alpha_ppm()`).
    pub sprt_beta_ppm: u64,
}

impl StatisticalGateConfig {
    pub const fn new(
        direction: OptimizationDirection,
        confidence: ConfidenceLevel,
        min_held_out_samples: u64,
    ) -> Self {
        Self {
            direction,
            confidence,
            min_held_out_samples,
            min_effect_margin: 0,
            required_threshold: None,
            require_sprt: true,
            sprt_beta_ppm: confidence.alpha_ppm(),
        }
    }
}

/// Binomial empirical evaluation sample (held-out split required; optional training split for Goodharting audit).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinomialEvalSample {
    pub held_out_successes: u64,
    pub held_out_trials: u64,
    pub held_out_dataset_digest: Option<Digest>,
    pub train_successes: Option<u64>,
    pub train_trials: Option<u64>,
    pub train_dataset_digest: Option<Digest>,
}

impl BinomialEvalSample {
    pub const fn held_out_only(successes: u64, trials: u64) -> Self {
        Self {
            held_out_successes: successes,
            held_out_trials: trials,
            held_out_dataset_digest: None,
            train_successes: None,
            train_trials: None,
            train_dataset_digest: None,
        }
    }
}

/// Bounded continuous/fixed-point empirical evaluation sample (e.g. cross-entropy in milli-bits).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarMetricSample {
    pub held_out_mean_scaled: i64,
    /// Optional sample variance in squared fixed-point units (enables variance-aware Empirical-Bernstein CI).
    pub held_out_variance_scaled: Option<u64>,
    pub held_out_trials: u64,
    pub range_width_scaled: u64,
    pub held_out_dataset_digest: Option<Digest>,
    pub train_mean_scaled: Option<i64>,
    pub train_dataset_digest: Option<Digest>,
}

/// Specific anti-Goodharting rejection reason returned by statistical promotion gates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatisticalRejectionReason {
    TrainHeldOutLeakage,
    HeldOutDatasetMismatch {
        candidate: Option<Digest>,
        baseline: Option<Digest>,
    },
    RangeWidthMismatch {
        candidate_range_width: u64,
        baseline_range_width: u64,
    },
    InsufficientHeldOutSamples {
        candidate_trials: u64,
        baseline_trials: u64,
        required: u64,
    },
    TrainOnlyGoodharting {
        detail: String,
    },
    OverlappingConfidenceIntervals {
        detail: String,
    },
    EffectMarginTooSmall {
        observed_gap: i64,
        required_margin: u64,
    },
    ThresholdNotMet {
        bound_value: i64,
        required_threshold: i64,
    },
    SprtNotAccepted {
        verdict: SprtVerdict,
        llr_nano: i128,
        upper_boundary_nano: i128,
    },
}

/// Outcome of a binomial (`wilson` + `SPRT`) held-out statistical promotion gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinomialPromotionDecision {
    pub accepted: bool,
    pub candidate_ci: ConfidenceIntervalPpm,
    pub baseline_ci: ConfidenceIntervalPpm,
    pub sprt: Option<SprtReport>,
    pub rejection: Option<StatisticalRejectionReason>,
}

/// Outcome of a scalar metric (`Empirical-Bernstein` / `Hoeffding`) held-out statistical promotion gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarPromotionDecision {
    pub accepted: bool,
    pub candidate_ci: ScalarConfidenceInterval,
    pub baseline_ci: ScalarConfidenceInterval,
    pub rejection: Option<StatisticalRejectionReason>,
}

fn check_dataset_leakage(
    cand_held: Option<Digest>,
    cand_train: Option<Digest>,
    base_held: Option<Digest>,
    base_train: Option<Digest>,
) -> bool {
    let helds = [cand_held, base_held];
    let trains = [cand_train, base_train];
    for h in helds.into_iter().flatten() {
        for t in trains.into_iter().flatten() {
            if h == t {
                return true;
            }
        }
    }
    false
}

fn held_out_datasets_mismatch(cand_held: Option<Digest>, base_held: Option<Digest>) -> bool {
    match (cand_held, base_held) {
        (None, None) => false,
        (Some(c), Some(b)) => c != b,
        (Some(_), None) | (None, Some(_)) => true,
    }
}

/// Evaluates an anti-Goodharting binomial held-out promotion gate (Wilson score CI + Wald SPRT).
///
/// Accepts ONLY when:
/// 1. Held-out and training datasets are disjoint (no dataset-digest leakage).
/// 2. Both candidate and baseline have `>= config.min_held_out_samples` held-out samples.
/// 3. Candidate's conservative Wilson CI is strictly disjoint from and improves upon baseline's
///    Wilson CI by at least `config.min_effect_margin` ppm (rejecting noisy small-`n` lucky seeds
///    and training-only Goodharting).
/// 4. Optional absolute `required_threshold` is met by the conservative worst-case bound.
/// 5. When `config.require_sprt` is enabled, Wald SPRT reaches `SprtVerdict::AcceptH1`.
pub fn evaluate_binomial_promotion(
    candidate: &BinomialEvalSample,
    baseline: &BinomialEvalSample,
    config: &StatisticalGateConfig,
) -> Result<BinomialPromotionDecision, StatisticalGateError> {
    let cand_ci = wilson_interval_ppm(
        candidate.held_out_successes,
        candidate.held_out_trials,
        config.confidence,
    )?;
    let base_ci = wilson_interval_ppm(
        baseline.held_out_successes,
        baseline.held_out_trials,
        config.confidence,
    )?;

    if check_dataset_leakage(
        candidate.held_out_dataset_digest,
        candidate.train_dataset_digest,
        baseline.held_out_dataset_digest,
        baseline.train_dataset_digest,
    ) {
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(StatisticalRejectionReason::TrainHeldOutLeakage),
        });
    }

    if held_out_datasets_mismatch(
        candidate.held_out_dataset_digest,
        baseline.held_out_dataset_digest,
    ) {
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(StatisticalRejectionReason::HeldOutDatasetMismatch {
                candidate: candidate.held_out_dataset_digest,
                baseline: baseline.held_out_dataset_digest,
            }),
        });
    }

    if candidate.held_out_trials < config.min_held_out_samples
        || baseline.held_out_trials < config.min_held_out_samples
    {
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(StatisticalRejectionReason::InsufficientHeldOutSamples {
                candidate_trials: candidate.held_out_trials,
                baseline_trials: baseline.held_out_trials,
                required: config.min_held_out_samples,
            }),
        });
    }

    let train_improved = match (
        candidate.train_successes,
        candidate.train_trials,
        baseline.train_successes,
        baseline.train_trials,
    ) {
        (Some(cs), Some(ct), Some(bs), Some(bt)) if ct > 0 && bt > 0 => match config.direction {
            OptimizationDirection::Maximize => (cs as u128) * (bt as u128) > (bs as u128) * (ct as u128),
            OptimizationDirection::Minimize => (cs as u128) * (bt as u128) < (bs as u128) * (ct as u128),
        },
        _ => false,
    };

    let (strictly_disjoint, observed_gap, worst_bound_for_threshold) = match config.direction {
        OptimizationDirection::Maximize => (
            cand_ci.lower_ppm > base_ci.upper_ppm,
            cand_ci.lower_ppm as i64 - base_ci.upper_ppm as i64,
            cand_ci.lower_ppm as i64,
        ),
        OptimizationDirection::Minimize => (
            cand_ci.upper_ppm < base_ci.lower_ppm,
            base_ci.lower_ppm as i64 - cand_ci.upper_ppm as i64,
            cand_ci.upper_ppm as i64,
        ),
    };

    if !strictly_disjoint {
        let reason = if train_improved {
            StatisticalRejectionReason::TrainOnlyGoodharting {
                detail: format!(
                    "training split improved but held-out Wilson CIs overlap: candidate=[{}, {}] ppm vs baseline=[{}, {}] ppm",
                    cand_ci.lower_ppm, cand_ci.upper_ppm, base_ci.lower_ppm, base_ci.upper_ppm
                ),
            }
        } else {
            StatisticalRejectionReason::OverlappingConfidenceIntervals {
                detail: format!(
                    "held-out Wilson CIs overlap or fail direction: candidate=[{}, {}] ppm vs baseline=[{}, {}] ppm",
                    cand_ci.lower_ppm, cand_ci.upper_ppm, base_ci.lower_ppm, base_ci.upper_ppm
                ),
            }
        };
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(reason),
        });
    }

    if (observed_gap as u64) < config.min_effect_margin {
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(StatisticalRejectionReason::EffectMarginTooSmall {
                observed_gap,
                required_margin: config.min_effect_margin,
            }),
        });
    }

    if let Some(req_thresh) = config.required_threshold {
        let meets = match config.direction {
            OptimizationDirection::Maximize => worst_bound_for_threshold >= req_thresh,
            OptimizationDirection::Minimize => worst_bound_for_threshold <= req_thresh,
        };
        if !meets {
            return Ok(BinomialPromotionDecision {
                accepted: false,
                candidate_ci: cand_ci,
                baseline_ci: base_ci,
                sprt: None,
                rejection: Some(StatisticalRejectionReason::ThresholdNotMet {
                    bound_value: worst_bound_for_threshold,
                    required_threshold: req_thresh,
                }),
            });
        }
    }

    let sprt_report = if config.require_sprt {
        // Test H0 = baseline conservative bound vs pre-specified H1 = p0 +/- delta
        // strictly independent of candidate sample data (prevents data-peeking inflation).
        const DEFAULT_SPRT_EFFECT_DELTA_PPM: u64 = 50_000;
        let raw_delta = if config.min_effect_margin > 0 {
            config.min_effect_margin
        } else {
            DEFAULT_SPRT_EFFECT_DELTA_PPM
        };
        let (p0, p1) = match config.direction {
            OptimizationDirection::Maximize => {
                let p0 = base_ci.upper_ppm.clamp(1, STAT_SCALE_PPM - 2);
                let max_step = ((STAT_SCALE_PPM - p0) / 2).max(1);
                let p1 = p0
                    .saturating_add(raw_delta.min(max_step))
                    .min(STAT_SCALE_PPM - 1);
                (p0, p1)
            }
            OptimizationDirection::Minimize => {
                let p0 = base_ci.lower_ppm.clamp(2, STAT_SCALE_PPM - 1);
                let max_step = (p0 / 2).max(1);
                let p1 = p0.saturating_sub(raw_delta.min(max_step)).max(1);
                (p0, p1)
            }
        };
        if p0 == p1 {
            return Ok(BinomialPromotionDecision {
                accepted: false,
                candidate_ci: cand_ci,
                baseline_ci: base_ci,
                sprt: None,
                rejection: Some(StatisticalRejectionReason::OverlappingConfidenceIntervals {
                    detail: "SPRT boundary probabilities collapsed to equal values".to_string(),
                }),
            });
        }
        let rep = wald_sprt_bernoulli(
            candidate.held_out_successes,
            candidate.held_out_trials,
            p0,
            p1,
            config.confidence.alpha_ppm(),
            config.sprt_beta_ppm,
        )?;
        if rep.verdict != SprtVerdict::AcceptH1 {
            return Ok(BinomialPromotionDecision {
                accepted: false,
                candidate_ci: cand_ci,
                baseline_ci: base_ci,
                sprt: Some(rep),
                rejection: Some(StatisticalRejectionReason::SprtNotAccepted {
                    verdict: rep.verdict,
                    llr_nano: rep.llr_nano,
                    upper_boundary_nano: rep.upper_boundary_nano,
                }),
            });
        }
        Some(rep)
    } else {
        None
    };

    Ok(BinomialPromotionDecision {
        accepted: true,
        candidate_ci: cand_ci,
        baseline_ci: base_ci,
        sprt: sprt_report,
        rejection: None,
    })
}

/// Evaluates an anti-Goodharting scalar-metric held-out promotion gate (e.g. cross-entropy,
/// regret, or fixed-point score) using Empirical-Bernstein CIs when sample variance is supplied
/// or Hoeffding CIs otherwise.
pub fn evaluate_metric_promotion(
    candidate: &ScalarMetricSample,
    baseline: &ScalarMetricSample,
    config: &StatisticalGateConfig,
) -> Result<ScalarPromotionDecision, StatisticalGateError> {
    let cand_ci = match candidate.held_out_variance_scaled {
        Some(var) => empirical_bernstein_interval(
            candidate.held_out_mean_scaled,
            var,
            candidate.held_out_trials,
            candidate.range_width_scaled,
            config.confidence,
        )?,
        None => hoeffding_interval(
            candidate.held_out_mean_scaled,
            candidate.held_out_trials,
            candidate.range_width_scaled,
            config.confidence,
        )?,
    };
    let base_ci = match baseline.held_out_variance_scaled {
        Some(var) => empirical_bernstein_interval(
            baseline.held_out_mean_scaled,
            var,
            baseline.held_out_trials,
            baseline.range_width_scaled,
            config.confidence,
        )?,
        None => hoeffding_interval(
            baseline.held_out_mean_scaled,
            baseline.held_out_trials,
            baseline.range_width_scaled,
            config.confidence,
        )?,
    };

    if check_dataset_leakage(
        candidate.held_out_dataset_digest,
        candidate.train_dataset_digest,
        baseline.held_out_dataset_digest,
        baseline.train_dataset_digest,
    ) {
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::TrainHeldOutLeakage),
        });
    }

    if held_out_datasets_mismatch(
        candidate.held_out_dataset_digest,
        baseline.held_out_dataset_digest,
    ) {
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::HeldOutDatasetMismatch {
                candidate: candidate.held_out_dataset_digest,
                baseline: baseline.held_out_dataset_digest,
            }),
        });
    }

    if candidate.range_width_scaled != baseline.range_width_scaled {
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::RangeWidthMismatch {
                candidate_range_width: candidate.range_width_scaled,
                baseline_range_width: baseline.range_width_scaled,
            }),
        });
    }

    if candidate.held_out_trials < config.min_held_out_samples
        || baseline.held_out_trials < config.min_held_out_samples
    {
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::InsufficientHeldOutSamples {
                candidate_trials: candidate.held_out_trials,
                baseline_trials: baseline.held_out_trials,
                required: config.min_held_out_samples,
            }),
        });
    }

    let train_improved = match (candidate.train_mean_scaled, baseline.train_mean_scaled) {
        (Some(cm), Some(bm)) => match config.direction {
            OptimizationDirection::Maximize => cm > bm,
            OptimizationDirection::Minimize => cm < bm,
        },
        _ => false,
    };

    let (strictly_disjoint, observed_gap_i128, worst_bound_for_threshold) = match config.direction {
        OptimizationDirection::Maximize => (
            cand_ci.lower_scaled > base_ci.upper_scaled,
            i128::from(cand_ci.lower_scaled) - i128::from(base_ci.upper_scaled),
            cand_ci.lower_scaled,
        ),
        OptimizationDirection::Minimize => (
            cand_ci.upper_scaled < base_ci.lower_scaled,
            i128::from(base_ci.lower_scaled) - i128::from(cand_ci.upper_scaled),
            cand_ci.upper_scaled,
        ),
    };

    if !strictly_disjoint {
        let reason = if train_improved {
            StatisticalRejectionReason::TrainOnlyGoodharting {
                detail: format!(
                    "training metric improved but held-out CIs overlap: candidate=[{}, {}] vs baseline=[{}, {}]",
                    cand_ci.lower_scaled, cand_ci.upper_scaled, base_ci.lower_scaled, base_ci.upper_scaled
                ),
            }
        } else {
            StatisticalRejectionReason::OverlappingConfidenceIntervals {
                detail: format!(
                    "held-out metric CIs overlap or fail direction: candidate=[{}, {}] vs baseline=[{}, {}]",
                    cand_ci.lower_scaled, cand_ci.upper_scaled, base_ci.lower_scaled, base_ci.upper_scaled
                ),
            }
        };
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(reason),
        });
    }

    let gap_u128 = u128::try_from(observed_gap_i128).unwrap_or(0);
    if gap_u128 < u128::from(config.min_effect_margin) {
        let clamped_gap = i64::try_from(observed_gap_i128).unwrap_or(i64::MAX);
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::EffectMarginTooSmall {
                observed_gap: clamped_gap,
                required_margin: config.min_effect_margin,
            }),
        });
    }

    if let Some(req_thresh) = config.required_threshold {
        let meets = match config.direction {
            OptimizationDirection::Maximize => worst_bound_for_threshold >= req_thresh,
            OptimizationDirection::Minimize => worst_bound_for_threshold <= req_thresh,
        };
        if !meets {
            return Ok(ScalarPromotionDecision {
                accepted: false,
                candidate_ci: cand_ci,
                baseline_ci: base_ci,
                rejection: Some(StatisticalRejectionReason::ThresholdNotMet {
                    bound_value: worst_bound_for_threshold,
                    required_threshold: req_thresh,
                }),
            });
        }
    }

    Ok(ScalarPromotionDecision {
        accepted: true,
        candidate_ci: cand_ci,
        baseline_ci: base_ci,
        rejection: None,
    })
}

/// Result of evaluating a JSON critic evaluation document (`wrela promote --critic-eval`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CriticEvalReport {
    pub kind: String,
    pub accepted: bool,
    pub rejection_reason: Option<String>,
    pub detail_json: JsonValue,
}

fn parse_optional_digest(obj: &JsonValue, key: &str) -> Result<Option<Digest>, String> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => {
            let s = v
                .as_str()
                .ok_or_else(|| format!("critic eval field '{key}' must be a hex string or null"))?;
            Digest::from_hex(s)
                .map(Some)
                .map_err(|e| format!("invalid hex digest in critic eval field '{key}': {e}"))
        }
    }
}

fn parse_confidence_json(val: &JsonValue) -> Result<ConfidenceLevel, String> {
    match val {
        JsonValue::Str(s) => match s.trim() {
            "95" | "0.95" | "95%" => Ok(ConfidenceLevel::Confidence95),
            "99" | "0.99" | "99%" => Ok(ConfidenceLevel::Confidence99),
            "99.9" | "0.999" | "99.9%" => Ok(ConfidenceLevel::Confidence999),
            other => Err(format!(
                "invalid confidence '{other}' (expected '95', '99', '99.9', or {{\"num\":p,\"den\":q}})"
            )),
        },
        JsonValue::Object(_) => {
            let num = val.req_u64("num")?;
            let den = val.req_u64("den")?;
            ConfidenceLevel::from_rational(num, den).map_err(|e| e.to_string())
        }
        _ => Err("critic eval field 'confidence' must be string or {num,den} object".to_string()),
    }
}

fn parse_direction_json(s: &str) -> Result<OptimizationDirection, String> {
    match s.trim() {
        "maximize" | "max" => Ok(OptimizationDirection::Maximize),
        "minimize" | "min" => Ok(OptimizationDirection::Minimize),
        other => Err(format!(
            "invalid critic eval direction '{other}' (expected 'maximize' or 'minimize')"
        )),
    }
}

fn parse_optional_i64(obj: &JsonValue, key: &str) -> Result<Option<i64>, String> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => v
            .as_i64()
            .map(Some)
            .ok_or_else(|| format!("critic eval field '{key}' must be an i64 or null")),
    }
}

fn parse_optional_u64(obj: &JsonValue, key: &str) -> Result<Option<u64>, String> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => v
            .as_u64()
            .map(Some)
            .ok_or_else(|| format!("critic eval field '{key}' must be a u64 or null")),
    }
}

/// Evaluates a structured JSON critic evaluation file (`--critic-eval <eval.json>`) using
/// Wrela's exact float-free statistical promotion gates (Wilson CI + Wald SPRT for `"binomial"`,
/// or Empirical-Bernstein / Hoeffding CI for `"scalar"`).
pub fn evaluate_critic_eval_json(val: &JsonValue) -> Result<CriticEvalReport, String> {
    let kind = val.req_str("kind")?.trim().to_string();
    let direction = parse_direction_json(val.req_str("direction")?)?;
    let conf_val = val
        .get("confidence")
        .ok_or_else(|| "missing required field 'confidence' in critic eval JSON".to_string())?;
    let confidence = parse_confidence_json(conf_val)?;
    let min_held_out_samples = val.req_u64("min_held_out_samples")?;
    let min_effect_margin = parse_optional_u64(val, "min_effect_margin")?.unwrap_or(0);
    let required_threshold = parse_optional_i64(val, "required_threshold")?;
    let require_sprt = match val.get("require_sprt") {
        None | Some(JsonValue::Null) => true,
        Some(v) => v
            .as_bool()
            .ok_or_else(|| "critic eval field 'require_sprt' must be a bool".to_string())?,
    };
    let sprt_beta_ppm =
        parse_optional_u64(val, "sprt_beta_ppm")?.unwrap_or(confidence.alpha_ppm());

    let mut cfg = StatisticalGateConfig::new(direction, confidence, min_held_out_samples);
    cfg.min_effect_margin = min_effect_margin;
    cfg.required_threshold = required_threshold;
    cfg.require_sprt = require_sprt;
    cfg.sprt_beta_ppm = sprt_beta_ppm;

    let cand_obj = val.req_object("candidate")?;
    let base_obj = val.req_object("baseline")?;

    match kind.as_str() {
        "binomial" => {
            let parse_bin = |o: &JsonValue| -> Result<BinomialEvalSample, String> {
                Ok(BinomialEvalSample {
                    held_out_successes: o.req_u64("held_out_successes")?,
                    held_out_trials: o.req_u64("held_out_trials")?,
                    held_out_dataset_digest: parse_optional_digest(o, "held_out_dataset_digest")?,
                    train_successes: parse_optional_u64(o, "train_successes")?,
                    train_trials: parse_optional_u64(o, "train_trials")?,
                    train_dataset_digest: parse_optional_digest(o, "train_dataset_digest")?,
                })
            };
            let cand = parse_bin(cand_obj)?;
            let base = parse_bin(base_obj)?;
            let dec = evaluate_binomial_promotion(&cand, &base, &cfg).map_err(|e| e.to_string())?;
            let rejection_reason = dec.rejection.as_ref().map(|r| format!("{r:?}"));
            let detail_json = JsonValue::object(vec![
                ("kind", JsonValue::from("binomial")),
                ("accepted", JsonValue::Bool(dec.accepted)),
                ("candidate_ci", dec.candidate_ci.to_json()),
                ("baseline_ci", dec.baseline_ci.to_json()),
                (
                    "sprt",
                    match dec.sprt {
                        Some(s) => JsonValue::object(vec![
                            ("verdict", JsonValue::from(format!("{:?}", s.verdict))),
                            ("successes", JsonValue::Uint(s.successes)),
                            ("trials", JsonValue::Uint(s.trials)),
                        ]),
                        None => JsonValue::Null,
                    },
                ),
                (
                    "rejection",
                    match &rejection_reason {
                        Some(r) => JsonValue::Str(r.clone()),
                        None => JsonValue::Null,
                    },
                ),
            ]);
            Ok(CriticEvalReport {
                kind,
                accepted: dec.accepted,
                rejection_reason,
                detail_json,
            })
        }
        "scalar" => {
            let parse_scalar = |o: &JsonValue| -> Result<ScalarMetricSample, String> {
                let held_out_mean_scaled = o
                    .get("held_out_mean_scaled")
                    .and_then(JsonValue::as_i64)
                    .ok_or_else(|| "missing or non-i64 field 'held_out_mean_scaled'".to_string())?;
                Ok(ScalarMetricSample {
                    held_out_mean_scaled,
                    held_out_variance_scaled: parse_optional_u64(o, "held_out_variance_scaled")?,
                    held_out_trials: o.req_u64("held_out_trials")?,
                    range_width_scaled: o.req_u64("range_width_scaled")?,
                    held_out_dataset_digest: parse_optional_digest(o, "held_out_dataset_digest")?,
                    train_mean_scaled: parse_optional_i64(o, "train_mean_scaled")?,
                    train_dataset_digest: parse_optional_digest(o, "train_dataset_digest")?,
                })
            };
            let cand = parse_scalar(cand_obj)?;
            let base = parse_scalar(base_obj)?;
            let dec = evaluate_metric_promotion(&cand, &base, &cfg).map_err(|e| e.to_string())?;
            let rejection_reason = dec.rejection.as_ref().map(|r| format!("{r:?}"));
            let detail_json = JsonValue::object(vec![
                ("kind", JsonValue::from("scalar")),
                ("accepted", JsonValue::Bool(dec.accepted)),
                ("candidate_ci", dec.candidate_ci.to_json()),
                ("baseline_ci", dec.baseline_ci.to_json()),
                (
                    "rejection",
                    match &rejection_reason {
                        Some(r) => JsonValue::Str(r.clone()),
                        None => JsonValue::Null,
                    },
                ),
            ]);
            Ok(CriticEvalReport {
                kind,
                accepted: dec.accepted,
                rejection_reason,
                detail_json,
            })
        }
        other => Err(format!(
            "unsupported critic eval kind '{other}' (expected 'binomial' or 'scalar')"
        )),
    }
}
