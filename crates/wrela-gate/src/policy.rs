//! Anti-goodharting promotion, MAP-Elites structural diversity, 5-axis Pareto frontier,
//! and Wake-Sleep MDL lemma distillation policy.
//!
//! Explicitly excluded from `kernel_id` (`kernel_id.rs`) so tuning promotion and
//! diversity policy does not invalidate verified proofs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;

use wrela_spec::{BehaviorId, CostBound, CostVec, Digest};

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
#[cfg(test)]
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

/// Compares two unified `CostBound`s over `[min_n..=max_n]` with representative point `rep_n`
/// using exact `u128` evaluation via `wrela_spec::CostBound::dominates_range_with_rep`.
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
    if new.dominates_range_with_rep(min_n, max_n, rep_n, old) {
        return DominanceVerdict::Dominates;
    }
    if old.dominates_range_with_rep(min_n, max_n, rep_n, new) {
        return DominanceVerdict::Dominated;
    }
    let all_eq = (min_n..=max_n).all(|n| {
        new.alu.eval_u128(n) == old.alu.eval_u128(n)
            && new.mem.eval_u128(n) == old.mem.eval_u128(n)
            && new.branch.eval_u128(n) == old.branch.eval_u128(n)
            && new.mul_div.eval_u128(n) == old.mul_div.eval_u128(n)
    });
    if all_eq {
        DominanceVerdict::Equal
    } else {
        DominanceVerdict::Incomparable
    }
}

const fn cost_bound_le_at_u128(a: &CostBound, b: &CostBound, n: u64) -> bool {
    a.alu.eval_u128(n) <= b.alu.eval_u128(n)
        && a.mem.eval_u128(n) <= b.mem.eval_u128(n)
        && a.branch.eval_u128(n) <= b.branch.eval_u128(n)
        && a.mul_div.eval_u128(n) <= b.mul_div.eval_u128(n)
}

/// Compares two unified `CostBound`s plus `code_bytes` across all 5 monotone axes over every
/// `n in min_n..=max_n` using exact `u128` evaluation (catches small-`n` and interior
/// rational/logarithmic/quadratic crossings).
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
    let mut new_le_old = new_bytes <= old_bytes;
    let mut old_le_new = old_bytes <= new_bytes;
    for n in min_n..=max_n {
        let (na, nm, nb, nmd) = (
            new.alu.eval_u128(n),
            new.mem.eval_u128(n),
            new.branch.eval_u128(n),
            new.mul_div.eval_u128(n),
        );
        let (oa, om, ob, omd) = (
            old.alu.eval_u128(n),
            old.mem.eval_u128(n),
            old.branch.eval_u128(n),
            old.mul_div.eval_u128(n),
        );
        if na > oa || nm > om || nb > ob || nmd > omd {
            new_le_old = false;
        }
        if oa > na || om > nm || ob > nb || omd > nmd {
            old_le_new = false;
        }
        if !new_le_old && !old_le_new {
            return DominanceVerdict::Incomparable;
        }
    }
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
    #[cfg(test)]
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

    #[cfg(test)]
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
///
/// Returns the canonically sorted receipt digests of all candidates that are not strictly
/// 5D-dominated over `[min_n..=max_n]` by any other candidate in `candidates`.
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
// MAP-Elites structural diversity classification (raw RV64IM inspection)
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
}

impl IsaProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rv64I => "rv64i",
            Self::Rv64IM => "rv64im",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "rv64i" => Ok(Self::Rv64I),
            "rv64im" => Ok(Self::Rv64IM),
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

/// Classifies raw verified 32-bit RV64IM machine words into a MAP-Elites structural niche
/// by tracing CFG-reachable instructions starting from word `0`.
///
/// - B-type (`0x63`) marks `Branching` and follows both fallthrough and signed 13-bit target.
/// - `JAL` (`0x6f`) marks `Branching`, follows signed 21-bit target, and follows fallthrough if `rd != x0`.
/// - Exact `ret` (`0x0000_8067` = `JALR x0, x1, 0`) ends the current path without marking `Branching`;
///   any other `JALR` (`0x67`) marks `Branching` (and follows fallthrough if `rd != x0`).
/// - `IsaProfile::Rv64IM` is triggered ONLY by reachable M-extension instructions (ignoring dead
///   unreachable `MUL`/`DIV` instructions placed after `ret`).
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

    while let Some(pc) = worklist.pop() {
        let w = words[pc];
        let opcode = w & 0x7f;
        let rd = (w >> 7) & 0x1f;
        let funct7 = (w >> 25) & 0x7f;
        let pc_byte = (pc as i64) * 4;

        if (opcode == 0x33 || opcode == 0x3b) && funct7 == 0x01 {
            has_m_ext = true;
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
        isa_profile: if has_m_ext {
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

/// If `s` starts with a Lean 4 character literal (`'a'`, `'\"'`, `'\\'`, `'\''`, `'\x41'`, `'\u0041'`),
/// returns its exact byte length.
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
                    return Some(1 + 1 + 1 + 2 + 1);
                }
                None
            }
            'u' => {
                let hex = after_bs.get(1..5)?;
                if hex.bytes().all(|b| b.is_ascii_hexdigit())
                    && after_bs.as_bytes().get(5) == Some(&b'\'')
                {
                    return Some(1 + 1 + 1 + 4 + 1);
                }
                None
            }
            '\n' | '\r' => None,
            c => {
                let close_idx = 1 + 1 + c.len_utf8();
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

/// If `s` starts with a Lean 4 raw string literal (`r#*"..."#*`, where `\` does NOT escape `"`),
/// returns its exact byte length.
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

/// If `s` starts with a Lean 4 French guillemet identifier (`«...»`), returns its exact byte length.
/// Inside `«...»`, quotes and comment markers do NOT start strings or comments.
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
/// identifiers (`«...»`), and character literals (`'\"'`, `'\\'`, `'\''`, `'"'`) verbatim.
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

/// Strips Lean comments AND replaces string/raw-string/char literal contents with empty
/// placeholders (`""` / `''`), while preserving French guillemet identifiers (`«...»`),
/// so literal contents can never spoof `import`, `open`, or library token checks.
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
///
/// Comment padding, indentation inflation, and string-literal payload inflation add zero extra
/// units (every standard `"..."` or raw `r#*"..."#*` string literal counts as a fixed 2 units),
/// preventing trivial MDL baseline gaming.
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
            // Count any raw string literal as a fixed constant size (2 units).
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
            // Count any standard string literal as a fixed constant size (2 units).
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

        // Skip `@[...]` attribute blocks so modifiers/declarations immediately following are visible.
        if ch == '@' && bytes.get(i + 1) == Some(&b'[') {
            i += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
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

        // Dotted or guillemet identifier (e.g. `Foo.bar`, `«a b».c`, `helper'`).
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

                // Continue across `.` if followed by another identifier segment.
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

/// Extracts concrete public/protected declaration names from a Lean 4 library source file
/// (ignoring comments, string/raw-string/char literals, and `private` declarations).
///
/// For each declaration, records its full namespace-qualified name as well as every dotted
/// suffix (including the leaf identifier) so both qualified (`<Lib>.foo`) and `open <Lib>`
/// unqualified (`foo`) references can be checked strictly against real declarations.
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
    // Each entry is Some(ns_segment) for a `namespace` segment or None for a `section`.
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
                    // Record full qualified name and every dotted suffix (including leaf).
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
            // Also allow nested member access on a declared structure/inductive (e.g. `Lib.Pair.mk`).
            let segs = split_lean_name_segments(rest);
            if segs.first().is_some_and(|first| declared_names.contains(*first)) {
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
            && segs.first().is_some_and(|first| declared_names.contains(*first))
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

/// Checks that `refactored_src` BOTH actually imports `lib_name` (via an `import <Lib>` line
/// outside comments/strings) AND contains a real code reference to a concrete declaration from
/// `lib_src` — either qualified (`<Lib>.<decl>`) or after `open <Lib>` referencing a declared
/// name from `extract_lean_declared_names(lib_src)` outside comments/strings/import/open lines.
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

        // Qualified `<Lib>.<decl>` outside comments, strings, and import/open directives.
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
///
/// Requires:
/// 1. At least 2 distinct `BehaviorId`s.
/// 2. Every refactored proof imports or references `lib_name` (after stripping comments).
/// 3. Strict compression: `size(L) + sum(size(P'_i)) < sum(size(P_i))`.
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

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_spec::sha256;

    #[test]
    fn monotone_dominance_rejects_alu_for_muldiv_tradeoff() {
        let old = CostVec {
            alu: 10,
            mem: 4,
            branch: 2,
            mul_div: 0,
        };
        // Strictly better on ALU, equal elsewhere -> dominates.
        let better = CostVec {
            alu: 8,
            mem: 4,
            branch: 2,
            mul_div: 0,
        };
        assert_eq!(compare_runtime_cost(better, old), DominanceVerdict::Dominates);
        assert_eq!(compare_runtime_cost(old, better), DominanceVerdict::Dominated);
        assert_eq!(compare_runtime_cost(old, old), DominanceVerdict::Equal);

        // Fewer ALU ops, but introduced 1 mul_div -> INCOMPARABLE (anti-goodharting).
        let tradeoff = CostVec {
            alu: 2,
            mem: 4,
            branch: 2,
            mul_div: 1,
        };
        assert_eq!(
            compare_runtime_cost(tradeoff, old),
            DominanceVerdict::Incomparable
        );
    }

    #[test]
    fn pareto_frontier_5d_preserves_incomparable_and_drops_dominated() {
        let c1 = CandidateMetrics::from_constant_cost(
            sha256(b"c1"),
            CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
            32,
        );
        let c2 = CandidateMetrics::from_constant_cost(
            sha256(b"c2"),
            CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
            40, // strictly dominated by c1 on both alu and code_bytes
        );
        let c3 = CandidateMetrics::from_constant_cost(
            sha256(b"c3"),
            CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
            64, // faster alu than c1, larger code -> Pareto incomparable
        );
        let c4 = CandidateMetrics::from_constant_cost(
            sha256(b"c4"),
            CostVec { alu: 10, mem: 3, branch: 2, mul_div: 0 },
            32, // strictly dominates c1 (fewer mem, same else)
        );

        let frontier = pareto_frontier(&[c1.clone(), c2.clone(), c3.clone(), c4.clone()]);
        assert_eq!(frontier.len(), 2);
        assert!(frontier.contains(&c3.receipt_id));
        assert!(frontier.contains(&c4.receipt_id));
        assert!(!frontier.contains(&c1.receipt_id));
        assert!(!frontier.contains(&c2.receipt_id));
    }

    #[test]
    fn map_elites_classifies_rv64im_words_and_updates_cells() {
        // Branchless RV64I tiny program: 2 instructions (8 bytes)
        let addi = 0x00100513u32; // addi a0, x0, 1
        let ret = 0x00008067u32;  // jalr x0, ra, 0
        let n1 = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Standalone);
        assert_eq!(n1.control_style, ControlStyle::Branchless);
        assert_eq!(n1.isa_profile, IsaProfile::Rv64I);
        assert_eq!(n1.size_bucket, SizeBucket::Tiny);
        assert_eq!(n1.reuse_bucket, ReuseBucket::Standalone);
        assert_eq!(n1.composition_style, CompositionStyle::Standalone);

        // Branching RV64IM small program: 10 instructions (40 bytes) with BEQ (0x63) + MUL (op=0x33, f7=1)
        let beq = 0x00050463u32;
        let mul = (0x01 << 25) | 0x33;
        let mut prog = vec![addi; 8];
        prog.push(beq);
        prog.push(mul);
        let n2 = classify_rv64_niche(&prog, true, CompositionStyle::Modular);
        assert_eq!(n2.control_style, ControlStyle::Branching);
        assert_eq!(n2.isa_profile, IsaProfile::Rv64IM);
        assert_eq!(n2.size_bucket, SizeBucket::Small);
        assert_eq!(n2.reuse_bucket, ReuseBucket::StdlibBacked);
        assert_eq!(n2.composition_style, CompositionStyle::Modular);

        // Distinct CompositionStyle occupies its own MAP-Elites cell and round-trips JSON/Display.
        let n_fused = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Fused);
        assert_ne!(n1, n_fused);
        assert_eq!(n_fused.to_string(), "branchless/rv64i/tiny/standalone/fused");
        assert_eq!(NicheKey::from_json(&n_fused.to_json()).unwrap(), n_fused);
        assert_eq!("standalone".parse::<CompositionStyle>().unwrap(), CompositionStyle::Standalone);
        assert_eq!("modular".parse::<CompositionStyle>().unwrap(), CompositionStyle::Modular);
        assert_eq!("fused".parse::<CompositionStyle>().unwrap(), CompositionStyle::Fused);
        assert!("bogus".parse::<CompositionStyle>().is_err());

        let mut archive = MapElitesArchive::new();
        let e1 = CandidateMetrics::from_constant_cost(
            sha256(b"e1"),
            CostVec { alu: 10, mem: 2, branch: 1, mul_div: 0 },
            16,
        );
        assert_eq!(archive.record(n1, e1.clone()), ArchiveInsertOutcome::InsertedNewNiche);

        // Equal runtime cost, smaller code -> replaces in cell
        let e2 = CandidateMetrics::from_constant_cost(sha256(b"e2"), e1.cost, 8);
        assert_eq!(archive.record(n1, e2.clone()), ArchiveInsertOutcome::ReplacedSmallerCode);
        assert_eq!(archive.cells[&n1].receipt_id, e2.receipt_id);

        // Incomparable runtime cost -> does not overwrite cell, but kept on Pareto frontier!
        let e3 = CandidateMetrics::from_constant_cost(
            sha256(b"e3"),
            CostVec { alu: 8, mem: 3, branch: 1, mul_div: 0 },
            12,
        );
        assert_eq!(archive.record(n1, e3.clone()), ArchiveInsertOutcome::KeptExisting);
        assert_eq!(archive.cells[&n1].receipt_id, e2.receipt_id);
        assert!(archive.pareto.iter().any(|p| p.receipt_id == e3.receipt_id));
    }

    #[test]
    fn mdl_distill_accepts_compression_and_blocks_gaming() {
        let shared_body = "\
theorem loop_inv_step (a b c d : Nat) (h1 : a <= b) (h2 : b <= c) (h3 : c <= d) :\n\
    a + b <= c + d := by\n\
  have h13 : a <= c := Nat.le_trans h1 h2\n\
  have h24 : b <= d := Nat.le_trans h2 h3\n\
  exact Nat.add_le_add h13 h24\n";
        let baseline_1 = format!(
            "-- huge fake comment padding\n/- nested /- block -/ comment -/\n{shared_body}\
             theorem spec1 (x y z w : Nat) (hx : x <= y) (hy : y <= z) (hz : z <= w) : x + y <= z + w := loop_inv_step x y z w hx hy hz\n"
        );
        let baseline_2 = format!(
            "{shared_body}\
             theorem spec2 (p q r s : Nat) (hp : p <= q) (hq : q <= r) (hr : r <= s) : p + q <= r + s := loop_inv_step p q r s hp hq hr\n"
        );
        let ref_1 = "import SharedLib\ntheorem spec1 (x y z w : Nat) (hx : x <= y) (hy : y <= z) (hz : z <= w) : x + y <= z + w := SharedLib.loop_inv_step x y z w hx hy hz\n";
        let ref_2 = "import SharedLib\ntheorem spec2 (p q r s : Nat) (hp : p <= q) (hq : q <= r) (hr : r <= s) : p + q <= r + s := SharedLib.loop_inv_step p q r s hp hq hr\n";

        let b1 = BehaviorId(sha256(b"spec1"));
        let b2 = BehaviorId(sha256(b"spec2"));

        // Comment padding must NOT change normalized size.
        assert_eq!(
            normalized_proof_size(shared_body),
            normalized_proof_size(&format!("-- comment\n/- nested /- x -/ -/\n   {shared_body}   "))
        );

        // Real compression across 2 distinct specs succeeds.
        let report = check_mdl_distill(
            "SharedLib",
            shared_body,
            &[
                DistillPair {
                    behavior_id: b1,
                    baseline_proof: baseline_1.clone(),
                    refactored_proof: ref_1.to_string(),
                },
                DistillPair {
                    behavior_id: b2,
                    baseline_proof: baseline_2.clone(),
                    refactored_proof: ref_2.to_string(),
                },
            ],
        )
        .expect("real MDL compression must succeed");
        assert!(report.after_total < report.before_total);
        assert_eq!(report.spec_count, 2);

        // Single spec rejected.
        assert!(matches!(
            check_mdl_distill(
                "SharedLib",
                shared_body,
                &[DistillPair {
                    behavior_id: b1,
                    baseline_proof: baseline_1.clone(),
                    refactored_proof: ref_1.to_string(),
                }]
            ),
            Err(PolicyError::InsufficientSpecs { found: 1, required: 2 })
        ));

        // Duplicate behavior_id rejected.
        assert!(matches!(
            check_mdl_distill(
                "SharedLib",
                shared_body,
                &[
                    DistillPair {
                        behavior_id: b1,
                        baseline_proof: baseline_1.clone(),
                        refactored_proof: ref_1.to_string(),
                    },
                    DistillPair {
                        behavior_id: b1,
                        baseline_proof: baseline_2.clone(),
                        refactored_proof: ref_2.to_string(),
                    },
                ]
            ),
            Err(PolicyError::DuplicateBehaviorId { .. })
        ));

        // Spam library mentioned only in comment rejected.
        assert!(matches!(
            check_mdl_distill(
                "SharedLib",
                shared_body,
                &[
                    DistillPair {
                        behavior_id: b1,
                        baseline_proof: baseline_1.clone(),
                        refactored_proof: "-- import SharedLib\ntheorem spec1 : True := trivial".to_string(),
                    },
                    DistillPair {
                        behavior_id: b2,
                        baseline_proof: baseline_2.clone(),
                        refactored_proof: ref_2.to_string(),
                    },
                ]
            ),
            Err(PolicyError::UnusedLibrary { .. })
        ));

        // No compression (bloated library) rejected.
        let bloated_lib = format!("{shared_body}\n{shared_body}\n{shared_body}\n");
        assert!(matches!(
            check_mdl_distill(
                "SharedLib",
                &bloated_lib,
                &[
                    DistillPair {
                        behavior_id: b1,
                        baseline_proof: baseline_1,
                        refactored_proof: ref_1.to_string(),
                    },
                    DistillPair {
                        behavior_id: b2,
                        baseline_proof: baseline_2,
                        refactored_proof: ref_2.to_string(),
                    },
                ]
            ),
            Err(PolicyError::NoMdlCompression { .. })
        ));
    }

    #[test]
    fn c1_strip_comments_handles_char_literals_and_proof_uses_library_blocks_spoofing() {
        // Char literals `'\"'`, `'"'`, `'\\'`, `'\''` must NEVER open a string literal.
        let src_with_chars = "\
def q1 : Char := '\\\"' -- comment after escaped quote
def q2 : Char := '\"'  -- comment after raw quote
def bs : Char := '\\\\' /- block comment -/
def sq : Char := '\\'' -- comment after escaped single quote
theorem prime' (x' : Nat) : x' = x' := rfl -- comment after prime ident
";
        let stripped = strip_lean_comments(src_with_chars);
        assert!(!stripped.contains("comment after"), "got:\n{stripped}");
        assert!(!stripped.contains("block comment"), "got:\n{stripped}");
        assert!(stripped.contains("'\\\"'"));
        assert!(stripped.contains("'\"'"));
        assert!(stripped.contains("'\\\\'"));
        assert!(stripped.contains("'\\''"));
        assert!(stripped.contains("theorem prime'"));

        let shared_lib_src = "namespace SharedLib\ntheorem helper : Nat := 0\nend SharedLib\n";

        // String literal `"Init."` or `"SharedLib.foo"` must NOT count as library usage!
        assert!(!proof_uses_library(
            "import SharedLib\ndef s := \"SharedLib.helper\"\n",
            "SharedLib",
            shared_lib_src,
        ));
        assert!(!proof_uses_library(
            "import Init\ndef s := \"Init.foo\"\n",
            "Init",
            "def foo : Nat := 0\n",
        ));

        // Bare `import SharedLib` without any code usage MUST be rejected!
        assert!(!proof_uses_library(
            "import SharedLib\ntheorem p : True := trivial\n",
            "SharedLib",
            shared_lib_src,
        ));

        // Qualified reference without `import SharedLib` MUST be rejected!
        assert!(!proof_uses_library(
            "theorem p : Nat := SharedLib.helper\n",
            "SharedLib",
            shared_lib_src,
        ));

        // Char literal `'\"'` cannot be used to smuggle commented-out `SharedLib.helper`!
        assert!(!proof_uses_library(
            "import SharedLib\ndef c := '\\\"'\n-- SharedLib.helper\n",
            "SharedLib",
            shared_lib_src,
        ));

        // Bare `open SharedLib` with zero code usage (or only string literal) MUST be rejected!
        assert!(!proof_uses_library(
            "import SharedLib\nopen SharedLib\n",
            "SharedLib",
            shared_lib_src,
        ));
        assert!(!proof_uses_library(
            "import SharedLib\nopen SharedLib\ndef s := \"helper\"\n",
            "SharedLib",
            shared_lib_src,
        ));

        // Valid `import` + qualified `<Lib>.<ident>` succeeds.
        assert!(proof_uses_library(
            "import SharedLib\ntheorem p : Nat := SharedLib.helper\n",
            "SharedLib",
            shared_lib_src,
        ));

        // Valid `import` + `open <Lib>` + real code usage of declared name succeeds.
        assert!(proof_uses_library(
            "import SharedLib\nopen SharedLib\ntheorem p : Nat := by\n  exact helper\n",
            "SharedLib",
            shared_lib_src,
        ));
    }

    #[test]
    fn h4_raw_strings_guillemets_and_unused_open_junk_lib_spoofing_blocked() {
        // 1. Raw strings (`r#"\"#` and `r#"\""#`): `\` does NOT escape `"`!
        let raw_str_src = "def a := r#\"\\\"# -- trailing comment 1\ndef b := r#\"\\\"\"# /- block -/\ndef c := r\"\\\"\n";
        let stripped_raw = strip_lean_comments(raw_str_src);
        assert!(
            !stripped_raw.contains("trailing comment"),
            "raw string `r#\"\\\"#` must close before comment, got:\n{stripped_raw}"
        );
        assert!(
            !stripped_raw.contains("block"),
            "raw string `r#\"\\\"\"#` must close before block comment, got:\n{stripped_raw}"
        );
        assert!(stripped_raw.contains("r#\"\\\"#"));
        assert!(stripped_raw.contains("r#\"\\\"\"#"));

        // Normalized proof size must NOT inflate via comments after `r#"\"#` or `r#"\""#`!
        let base_raw = "def a := r#\"\\\"#\ndef b := r#\"\\\"\"#\n";
        let padded_raw = "def a := r#\"\\\"# -- huge comment padding 1234567890\ndef b := r#\"\\\"\"# /- huge block comment -/\n";
        assert_eq!(normalized_proof_size(base_raw), normalized_proof_size(padded_raw));

        // 2. French guillemet identifiers (`«"»`, `«-- x»`): `"` inside `«...»` must NOT start a string!
        let guil_src = "def «\"» : Nat := 1 -- comment after guillemet quote\ndef «-- not comment» : Nat := 2\n";
        let stripped_guil = strip_lean_comments(guil_src);
        assert!(
            !stripped_guil.contains("comment after guillemet"),
            "guillemet `«\"»` must not open string literal, got:\n{stripped_guil}"
        );
        assert!(stripped_guil.contains("«-- not comment»"));

        let base_guil = "def «\"» : Nat := 1\n";
        let padded_guil = "def «\"» : Nat := 1 -- massive fake padding for MDL gaming\n";
        assert_eq!(normalized_proof_size(base_guil), normalized_proof_size(padded_guil));

        // 3. Raw strings and guillemets CANNOT smuggle fake library usage!
        let junk_lib_src = "\
namespace JunkLib
private theorem secret_only : True := trivial
theorem unused_helper : True := trivial
end JunkLib
";
        assert!(!proof_uses_library(
            "import JunkLib\ndef s := r#\"\\\"#\n-- JunkLib.unused_helper\n",
            "JunkLib",
            junk_lib_src,
        ));
        assert!(!proof_uses_library(
            "import JunkLib\ndef s := r#\"JunkLib.unused_helper\"#\n",
            "JunkLib",
            junk_lib_src,
        ));
        assert!(!proof_uses_library(
            "import JunkLib\ndef «\"» := 1\n-- JunkLib.unused_helper\n",
            "JunkLib",
            junk_lib_src,
        ));

        // 4. Unused `open JunkLib` with ordinary code identifiers (e.g. `trivial`, `Nat.add`) MUST be rejected!
        assert!(!proof_uses_library(
            "import JunkLib\nopen JunkLib\ntheorem p : True := trivial\n",
            "JunkLib",
            junk_lib_src,
        ));
        assert!(!proof_uses_library(
            "import JunkLib\nopen JunkLib\ntheorem p (x : Nat) : x = x := by\n  exact rfl\n",
            "JunkLib",
            junk_lib_src,
        ));
        // Referencing a `private` declaration from JunkLib does NOT count!
        assert!(!proof_uses_library(
            "import JunkLib\nopen JunkLib\ntheorem p : True := secret_only\n",
            "JunkLib",
            junk_lib_src,
        ));
        // Referencing a real public declaration from JunkLib DOES succeed!
        assert!(proof_uses_library(
            "import JunkLib\nopen JunkLib\ntheorem p : True := unused_helper\n",
            "JunkLib",
            junk_lib_src,
        ));
    }

    #[test]
    fn stage3_string_literal_cap_cfg_niche_and_5d_pareto_dedup() {
        // 1. String literal size capping blocks 5KB baseline padding in both standard and raw strings.
        let small_pad = "def _mdl_pad : String := \"A\"\ntheorem ok : True := trivial\n";
        let huge_pad = format!(
            "def _mdl_pad : String := \"{}\"\ntheorem ok : True := trivial\n",
            "A".repeat(5000)
        );
        let huge_raw_pad = format!(
            "def _mdl_pad : String := r#\"{}\"#\ntheorem ok : True := trivial\n",
            "B".repeat(5000)
        );
        assert_eq!(normalized_proof_size(small_pad), normalized_proof_size(&huge_pad));
        assert_eq!(normalized_proof_size(small_pad), normalized_proof_size(&huge_raw_pad));

        // 2. CFG-reachable `classify_rv64_niche`:
        //    a) JALR loop (with zero 0x63 B-type branches) is classified as Branching.
        let auipc_t0_0 = 0x0000_0297u32; // auipc t0, 0
        let jalr_x0_t0 = 0x0002_8067u32; // jalr x0, t0, 0 (NOT ret!)
        let n_jalr = classify_rv64_niche(&[auipc_t0_0, jalr_x0_t0], false, CompositionStyle::Standalone);
        assert_eq!(n_jalr.control_style, ControlStyle::Branching);
        assert_eq!(n_jalr.isa_profile, IsaProfile::Rv64I);

        //    b) JAL loop is classified as Branching.
        let jal_self = 0x0000_006fu32; // jal x0, 0
        let n_jal = classify_rv64_niche(&[jal_self], false, CompositionStyle::Standalone);
        assert_eq!(n_jal.control_style, ControlStyle::Branching);

        //    c) Dead unreachable MUL placed after `ret` (0x0000_8067) is ignored -> Rv64I + Branchless!
        let addi = 0x0010_0513u32;
        let ret = 0x0000_8067u32;
        let mul = (0x01 << 25) | 0x33;
        let n_dead_mul = classify_rv64_niche(&[addi, ret, mul], false, CompositionStyle::Standalone);
        assert_eq!(n_dead_mul.control_style, ControlStyle::Branchless);
        assert_eq!(n_dead_mul.isa_profile, IsaProfile::Rv64I);

        //    d) Reachable MUL via conditional branch IS classified as Branching + Rv64IM!
        let beq_plus8 = 0x0000_0463u32; // beq x0, x0, +8 -> jumps to word 2 (mul)
        let n_live_mul = classify_rv64_niche(&[beq_plus8, ret, mul, ret], false, CompositionStyle::Standalone);
        assert_eq!(n_live_mul.control_style, ControlStyle::Branching);
        assert_eq!(n_live_mul.isa_profile, IsaProfile::Rv64IM);

        // 3. 5D-metric Pareto deduplication prevents equal-cost duplicate receipts piling up.
        let mut archive = MapElitesArchive::new();
        let cost = CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 };
        let niche = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Standalone);
        for i in 0u8..5 {
            archive.record(
                niche,
                CandidateMetrics::from_constant_cost(sha256(&[b'd', i]), cost, 32),
            );
        }
        assert_eq!(
            archive.pareto.len(),
            1,
            "identical 5D metric tuples must deduplicate to 1 Pareto entry"
        );

        // 4. Unified CostBound dominance rejects n=1 regressions even when n=max improves,
        //    and handles rational/logarithmic bounds via exact u128 `dominates_range_with_rep`!
        let old_b = CostBound::from_linear(5, 0, 1, 0, 3, 0, 0, 0);
        let reg_b = CostBound::from_linear(3, 13, 1, 0, 2, 0, 0, 0); // 3.2x ALU regression at n=1!
        assert_eq!(
            compare_5d_cost_bound_range(&reg_b, 56, &old_b, 56, 1, 1024, 1024),
            DominanceVerdict::Incomparable
        );
        assert_eq!(
            compare_cost_bound_range_with_rep(&reg_b, &old_b, 1, 1024, 1024),
            DominanceVerdict::Incomparable
        );
        let better_b = CostBound::parse("alu=3/2*n+0,mem=1*n+0,branch=2*n+0,mul_div=0").unwrap();
        assert_eq!(
            compare_5d_cost_bound_range(&better_b, 56, &old_b, 56, 1, 1024, 1024),
            DominanceVerdict::Dominates
        );
        assert_eq!(
            compare_cost_bound_range_with_rep(&better_b, &old_b, 1, 1024, 1024),
            DominanceVerdict::Dominates
        );

        // Modular vs Fused coexist in distinct MAP-Elites cells without overwriting each other.
        let n_mod = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Modular);
        let n_fus = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Fused);
        let mut comp_archive = MapElitesArchive::new();
        assert_eq!(
            comp_archive.record(
                n_mod,
                CandidateMetrics::from_constant_cost(
                    sha256(b"mod"),
                    CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
                    64,
                ),
            ),
            ArchiveInsertOutcome::InsertedNewNiche
        );
        assert_eq!(
            comp_archive.record(
                n_fus,
                CandidateMetrics::from_constant_cost(
                    sha256(b"fus"),
                    CostVec { alu: 8, mem: 3, branch: 1, mul_div: 0 },
                    96,
                ),
            ),
            ArchiveInsertOutcome::InsertedNewNiche
        );
        assert_eq!(comp_archive.cells.len(), 2);
        assert_eq!(comp_archive.pareto.len(), 2);
    }

    #[test]
    fn audit_m8_5d_range_dominance_and_archive_n1_regression_blocking() {
        // 1. compare_5d_cost_bound_range: `new <= old` everywhere across [1..=1024], strictly
        //    smaller at n=1, EQUAL at rep_n=1024, and equal code_bytes -> Incomparable (not Dominates!).
        let old_eq_rep = CostBound::from_linear(1, 1024, 1, 0, 1, 0, 0, 0); // alu(1)=1025, alu(1024)=2048
        let new_eq_rep = CostBound::from_linear(2, 0, 1, 0, 1, 0, 0, 0); // alu(1)=2, alu(1024)=2048
        assert_eq!(
            compare_cost_bound_range_with_rep(&new_eq_rep, &old_eq_rep, 1, 1024, 1024),
            DominanceVerdict::Incomparable
        );
        assert_eq!(
            compare_5d_cost_bound_range(&new_eq_rep, 64, &old_eq_rep, 64, 1, 1024, 1024),
            DominanceVerdict::Incomparable
        );
        assert_eq!(
            compare_5d_cost_bound_range(&old_eq_rep, 64, &new_eq_rep, 64, 1, 1024, 1024),
            DominanceVerdict::Incomparable
        );
        // With strictly smaller code_bytes, `new` DOES strictly dominate on axis 5!
        assert_eq!(
            compare_5d_cost_bound_range(&new_eq_rep, 60, &old_eq_rep, 64, 1, 1024, 1024),
            DominanceVerdict::Dominates
        );
        assert_eq!(
            compare_5d_cost_bound_range(&old_eq_rep, 64, &new_eq_rep, 60, 1, 1024, 1024),
            DominanceVerdict::Dominated
        );

        // 2. MapElitesArchive full [min_n..=max_n] dominance blocks n=1 regression!
        let addi = 0x0010_0513u32;
        let ret = 0x0000_8067u32;
        let niche = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Standalone);
        let base_bound = CostBound::from_linear(5, 0, 1, 0, 3, 0, 0, 0); // n=1: alu=5; n=1024: alu=5120
        let reg_bound = CostBound::from_linear(3, 13, 1, 0, 2, 0, 0, 0); // n=1: alu=16 (>5!); n=1024: alu=3085
        let dom_bound = CostBound::from_linear(3, 0, 1, 0, 2, 0, 0, 0); // dominates at EVERY n in 1..=1024

        let base_entry = ArchiveEntry::from_cost_bound(sha256(b"base"), base_bound, 1, 1024, 56);
        let reg_entry = ArchiveEntry::from_cost_bound(sha256(b"reg"), reg_bound, 1, 1024, 56);
        let dom_entry = ArchiveEntry::from_cost_bound(sha256(b"dom"), dom_bound, 1, 1024, 56);

        let mut archive = MapElitesArchive::new();
        assert_eq!(
            archive.record(niche, base_entry.clone()),
            ArchiveInsertOutcome::InsertedNewNiche
        );
        // n=1 regression MUST NOT replace cell and MUST NOT evict baseline from Pareto frontier!
        assert_eq!(
            archive.record(niche, reg_entry.clone()),
            ArchiveInsertOutcome::KeptExisting
        );
        assert_eq!(archive.cells[&niche].receipt_id, base_entry.receipt_id);
        assert_eq!(archive.pareto.len(), 2);
        assert!(archive.pareto.iter().any(|p| p.receipt_id == base_entry.receipt_id));
        assert!(archive.pareto.iter().any(|p| p.receipt_id == reg_entry.receipt_id));

        // JSON round-trip preserves full CostBound, min_n, and max_n!
        let roundtrip = MapElitesArchive::from_json(&archive.to_json()).unwrap();
        assert_eq!(roundtrip, archive);
        assert_eq!(roundtrip.cells[&niche].cost_bound, base_bound);
        assert_eq!(roundtrip.cells[&niche].min_n, 1);
        assert_eq!(roundtrip.cells[&niche].max_n, 1024);

        // Truly dominating bound across ALL n in 1..=1024 DOES replace cell and evicts BOTH others!
        assert_eq!(
            archive.record(niche, dom_entry.clone()),
            ArchiveInsertOutcome::ReplacedDominated
        );
        assert_eq!(archive.cells[&niche].receipt_id, dom_entry.receipt_id);
        assert_eq!(archive.pareto.len(), 1);
        assert_eq!(archive.pareto[0].receipt_id, dom_entry.receipt_id);
    }
}
