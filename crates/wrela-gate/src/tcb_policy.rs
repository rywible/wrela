//! Minimal Tier 0A receipt, archive snapshot, deterministic RV64 niche classification, and
//! monotone cost-bound / 5-axis Pareto dominance module included in `CoreKernelId`.
//!
//! Contains ONLY the deterministic data structures and functions directly invoked by Tier 0A
//! admission, CAS promotion/archiving, and RV64 ISA decoding paths (`NicheKey`,
//! `ArchiveReceiptRef` / `CandidateMetrics`, `MapElitesArchive` codec + `record`,
//! `DominanceVerdict`, `ArchiveInsertOutcome`, `MdlReport`, `classify_rv64_niche`,
//! `compare_cost_bound_range_with_rep`, `compare_5d_cost_bound_range`, `pareto_frontier`, and
//! `isqrt_floor_u128`).
//!
//! All non-TCB heuristics (Wake-Sleep MDL distillation scoring, float-free statistical/critic
//! promotion gates, search/diversity selection heuristics) live in unhashed `policy.rs`
//! (strictly excluded from `CoreKernelId`), and ZERO Tier 0 admission/CAS/decoding paths call
//! into `policy.rs`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;

use wrela_spec::{AxisBound, CostBound, CostVec, Digest};

use crate::elf::{is_rvv_word, is_zkr_seed_word};
use crate::json::JsonValue;

/// Monotone partial-order dominance verdict tag carried by `CasError::PromotionRejected`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DominanceVerdict {
    Dominates,
    Dominated,
    Equal,
    Incomparable,
}

/// Verified candidate receipt reference persisted in `.cas/` archive snapshots.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateMetrics {
    pub receipt_id: Digest,
    pub cost: CostVec,
    pub cost_bound: CostBound,
    pub min_n: u64,
    pub max_n: u64,
    pub code_bytes: usize,
}

/// Canonical receipt reference alias for `.cas/` archive snapshots.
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

/// Structural diversity niche key embedded in verified `.cas/` admission receipts.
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

/// Result tag of inserting a verified candidate into a MAP-Elites niche cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArchiveInsertOutcome {
    InsertedNewNiche,
    ReplacedDominated,
    ReplacedSmallerCode,
    KeptExisting,
}

/// Storage container, deterministic cell/Pareto update, and canonical JSON codec for `.cas/`
/// MAP-Elites archive snapshots.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MapElitesArchive {
    pub cells: BTreeMap<NicheKey, ArchiveReceiptRef>,
    pub pareto: Vec<ArchiveReceiptRef>,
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
        let pareto_arr = self.pareto.iter().map(ArchiveReceiptRef::to_json).collect();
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
            let cand = ArchiveReceiptRef::from_json(item.req_object("candidate")?)?;
            cells.insert(niche, cand);
        }
        let mut pareto = Vec::new();
        for item in val.req_array("pareto")? {
            pareto.push(ArchiveReceiptRef::from_json(item)?);
        }
        Ok(Self { cells, pareto })
    }
}

/// Summary metadata persisted in `StdlibManifest` after non-TCB MDL distillation scoring passes.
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

// ---------------------------------------------------------------------------
// Deterministic Tier 0A monotone cost-bound dominance & Pareto frontier
// ---------------------------------------------------------------------------

/// Threshold below which `[min_n..=max_n]` is checked exhaustively at every integer `n`.
/// Above this span, O(1) endpoint + power-of-2 jump + quadratic/linear/log vertex sampling
/// eliminates linear DoS on huge `max_n` (up to `u64::MAX`).
const EXHAUSTIVE_RANGE_THRESHOLD: u64 = 4096;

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

    if dq > 0 && dl_num > 0 {
        let denom = dq.saturating_mul(2).saturating_mul(den);
        if let Some(n_star) = dl_num.checked_div(denom)
            && n_star <= u64::MAX as u128
        {
            push_clamped_window(out, n_star as u64, 8, min_n, max_n);
        }
    }

    if dq > 0 && dlog > 0 {
        let num = dlog.saturating_mul(14_427);
        let denom = dq.saturating_mul(20_000);
        let n_star = isqrt_floor_u128(num / denom);
        if n_star <= u64::MAX as u128 {
            push_clamped_window(out, n_star as u64, 8, min_n, max_n);
        }
    }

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
    push_clamped_window(&mut pts, min_n, 64, min_n, max_n);
    push_clamped_window(&mut pts, max_n, 64, min_n, max_n);
    push_clamped_window(&mut pts, rep_n.clamp(min_n, max_n), 8, min_n, max_n);

    for k in 0u32..64 {
        let p = 1u64 << k;
        if p >= min_n.saturating_sub(2) && p <= max_n.saturating_add(2) {
            push_clamped_window(&mut pts, p, 2, min_n, max_n);
        }
    }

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

const fn axis_identical(a: AxisBound, b: AxisBound) -> bool {
    let a = a.normalize();
    let b = b.normalize();
    a.lin_num == b.lin_num
        && a.lin_den == b.lin_den
        && a.log_mul == b.log_mul
        && a.quad_mul == b.quad_mul
        && a.const_val == b.const_val
}

const fn axis_bounds_identical(a: &CostBound, b: &CostBound) -> bool {
    axis_identical(a.alu, b.alu)
        && axis_identical(a.mem, b.mem)
        && axis_identical(a.branch, b.branch)
        && axis_identical(a.mul_div, b.mul_div)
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
/// `[min_n..=max_n]` using exact `u128` evaluation.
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

/// Classifies raw verified 32-bit RV64 machine words into a MAP-Elites structural niche
/// by tracing CFG-reachable instructions starting from word `0`.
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
        if (opcode == 0x13 && funct3 == 0x1 && matches!(imm12, 0x600..=0x602))
            || (opcode == 0x33 && funct7 == 0x05 && matches!(funct3, 0x5 | 0x7))
        {
            has_zbb_ext = true;
        }
        if is_rvv_word(w) {
            has_v_ext = true;
        }
        if opcode == 0x2f || (opcode == 0x0f && funct3 == 0x0 && rd == 0 && rs1 == 0) {
            has_a_ext = true;
        }
        if is_zkr_seed_word(w) {
            has_zkr_ext = true;
        }

        match opcode {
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
