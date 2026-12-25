//! Anti-goodharting promotion, MAP-Elites structural diversity, 5-axis Pareto frontier,
//! and Wake-Sleep MDL lemma distillation policy.
//!
//! Explicitly excluded from `kernel_id` (`kernel_id.rs`) so tuning promotion and
//! diversity policy does not invalidate verified proofs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use wrela_spec::{BehaviorId, CostVec, Digest};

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

/// Compares two candidates across all 5 monotone axes `(alu, mem, branch, mul_div, code_bytes)`.
pub const fn compare_5d_cost(
    new: CostVec,
    new_bytes: usize,
    old: CostVec,
    old_bytes: usize,
) -> DominanceVerdict {
    let new_b = new_bytes as u64;
    let old_b = old_bytes as u64;
    if new.alu == old.alu
        && new.mem == old.mem
        && new.branch == old.branch
        && new.mul_div == old.mul_div
        && new_b == old_b
    {
        return DominanceVerdict::Equal;
    }
    let new_le_old = new.alu <= old.alu
        && new.mem <= old.mem
        && new.branch <= old.branch
        && new.mul_div <= old.mul_div
        && new_b <= old_b;
    if new_le_old {
        return DominanceVerdict::Dominates;
    }
    let old_le_new = old.alu <= new.alu
        && old.mem <= new.mem
        && old.branch <= new.branch
        && old.mul_div <= new.mul_div
        && old_b <= new_b;
    if old_le_new {
        return DominanceVerdict::Dominated;
    }
    DominanceVerdict::Incomparable
}

/// Verified candidate metrics used for 5-axis Pareto frontier and MAP-Elites ranking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateMetrics {
    pub receipt_id: Digest,
    pub cost: CostVec,
    pub code_bytes: usize,
}

impl CandidateMetrics {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("alu", JsonValue::Uint(self.cost.alu)),
            ("mem", JsonValue::Uint(self.cost.mem)),
            ("branch", JsonValue::Uint(self.cost.branch)),
            ("mul_div", JsonValue::Uint(self.cost.mul_div)),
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
        let code_bytes = usize::try_from(val.req_u64("code_bytes")?)
            .map_err(|_| "code_bytes overflows usize".to_string())?;
        Ok(Self {
            receipt_id,
            cost,
            code_bytes,
        })
    }
}

/// Computes the 5-axis Pareto frontier (`alu`, `mem`, `branch`, `mul_div`, `code_bytes`).
///
/// Returns the canonically sorted receipt digests of all candidates that are not strictly
/// 5D-dominated by any other candidate in `candidates`.
pub fn pareto_frontier(candidates: &[CandidateMetrics]) -> Vec<Digest> {
    let mut unique: BTreeMap<Digest, &CandidateMetrics> = BTreeMap::new();
    for c in candidates {
        unique.entry(c.receipt_id).or_insert(c);
    }
    let list: Vec<&CandidateMetrics> = unique.values().copied().collect();
    let mut frontier = Vec::new();
    for (i, c) in list.iter().enumerate() {
        let is_dominated = list.iter().enumerate().any(|(j, other)| {
            i != j
                && compare_5d_cost(other.cost, other.code_bytes, c.cost, c.code_bytes)
                    == DominanceVerdict::Dominates
        });
        if !is_dominated {
            frontier.push(c.receipt_id);
        }
    }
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

/// Structural diversity niche key for MAP-Elites archiving.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NicheKey {
    pub control_style: ControlStyle,
    pub isa_profile: IsaProfile,
    pub size_bucket: SizeBucket,
    pub reuse_bucket: ReuseBucket,
}

impl NicheKey {
    pub fn to_json(self) -> JsonValue {
        JsonValue::object(vec![
            ("control_style", JsonValue::from(self.control_style.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("size_bucket", JsonValue::from(self.size_bucket.as_str())),
            ("reuse_bucket", JsonValue::from(self.reuse_bucket.as_str())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            control_style: ControlStyle::parse(val.req_str("control_style")?)?,
            isa_profile: IsaProfile::parse(val.req_str("isa_profile")?)?,
            size_bucket: SizeBucket::parse(val.req_str("size_bucket")?)?,
            reuse_bucket: ReuseBucket::parse(val.req_str("reuse_bucket")?)?,
        })
    }
}

impl fmt::Display for NicheKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}/{}/{}/{}",
            self.control_style.as_str(),
            self.isa_profile.as_str(),
            self.size_bucket.as_str(),
            self.reuse_bucket.as_str()
        )
    }
}

/// Classifies raw verified 32-bit RV64IM machine words into a MAP-Elites structural niche.
pub fn classify_rv64_niche(words: &[u32], uses_stdlib: bool) -> NicheKey {
    let has_cond_branch = words.iter().any(|&w| (w & 0x7f) == 0x63);
    let has_m_ext = words.iter().any(|&w| {
        let opcode = w & 0x7f;
        let funct7 = (w >> 25) & 0x7f;
        (opcode == 0x33 || opcode == 0x3b) && funct7 == 0x01
    });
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
        control_style: if has_cond_branch {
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
    /// empty, strictly dominating on runtime `CostVec`, or equal runtime cost with smaller
    /// `code_bytes`) and updates the 5-axis Pareto frontier.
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
            Some(existing) => match compare_runtime_cost(candidate.cost, existing.cost) {
                DominanceVerdict::Dominates => {
                    self.cells.insert(niche, candidate.clone());
                    ArchiveInsertOutcome::ReplacedDominated
                }
                DominanceVerdict::Equal if candidate.code_bytes < existing.code_bytes => {
                    self.cells.insert(niche, candidate.clone());
                    ArchiveInsertOutcome::ReplacedSmallerCode
                }
                _ => ArchiveInsertOutcome::KeptExisting,
            },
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
            ("schema_version", JsonValue::Uint(1)),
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

/// Strips Lean 4 line comments (`-- ...`) and nested block comments (`/- ... -/`),
/// preserving string literals verbatim.
pub fn strip_lean_comments(lean_src: &str) -> String {
    let bytes = lean_src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;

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
            continue;
        }

        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }

        let ch = lean_src[i..].chars().next().unwrap();
        if ch == '"' {
            in_string = true;
        }
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

/// Computes the deterministic comment-stripped, whitespace-normalized proof description length.
///
/// Comment padding and indentation inflation add zero units, preventing trivial MDL gaming.
pub fn normalized_proof_size(lean_src: &str) -> usize {
    let stripped = strip_lean_comments(lean_src);
    let mut normalized = String::with_capacity(stripped.len());
    let mut prev_was_ws = false;
    let mut prev_was_word = false;
    let mut in_string = false;
    let mut escape = false;

    for ch in stripped.chars() {
        if in_string {
            normalized.push(ch);
            if escape {
                escape = false;
            } else if ch == '\\' {
                escape = true;
            } else if ch == '"' {
                in_string = false;
                prev_was_word = false;
            }
            continue;
        }

        if ch.is_whitespace() {
            prev_was_ws = true;
            continue;
        }

        let is_word = ch.is_alphanumeric() || ch == '_' || ch == '\'' || ch == '.';
        if prev_was_ws && prev_was_word && is_word {
            normalized.push(' ');
        }
        if ch == '"' {
            in_string = true;
        }
        normalized.push(ch);
        prev_was_ws = false;
        prev_was_word = is_word;
    }

    normalized.len()
}

fn proof_uses_library(refactored_src: &str, lib_name: &str) -> bool {
    let stripped = strip_lean_comments(refactored_src);
    let import_match = stripped.lines().any(|line| {
        let mut parts = line.split_whitespace();
        match (parts.next(), parts.next()) {
            (Some("import"), Some(target)) => target == lib_name || target.starts_with(&format!("{lib_name}.")),
            (Some("open"), Some(target)) => target == lib_name || target.starts_with(&format!("{lib_name}.")),
            _ => false,
        }
    });
    if import_match {
        return true;
    }
    let qualified = format!("{lib_name}.");
    stripped.contains(&qualified)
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
        if !proof_uses_library(&pair.refactored_proof, lib_name) {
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
        let c1 = CandidateMetrics {
            receipt_id: sha256(b"c1"),
            cost: CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
            code_bytes: 32,
        };
        let c2 = CandidateMetrics {
            receipt_id: sha256(b"c2"),
            cost: CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
            code_bytes: 40, // strictly dominated by c1 on both alu and code_bytes
        };
        let c3 = CandidateMetrics {
            receipt_id: sha256(b"c3"),
            cost: CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
            code_bytes: 64, // faster alu than c1, larger code -> Pareto incomparable
        };
        let c4 = CandidateMetrics {
            receipt_id: sha256(b"c4"),
            cost: CostVec { alu: 10, mem: 3, branch: 2, mul_div: 0 },
            code_bytes: 32, // strictly dominates c1 (fewer mem, same else)
        };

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
        let n1 = classify_rv64_niche(&[addi, ret], false);
        assert_eq!(n1.control_style, ControlStyle::Branchless);
        assert_eq!(n1.isa_profile, IsaProfile::Rv64I);
        assert_eq!(n1.size_bucket, SizeBucket::Tiny);
        assert_eq!(n1.reuse_bucket, ReuseBucket::Standalone);

        // Branching RV64IM small program: 10 instructions (40 bytes) with BEQ (0x63) + MUL (op=0x33, f7=1)
        let beq = 0x00050463u32;
        let mul = (0x01 << 25) | 0x33;
        let mut prog = vec![addi; 8];
        prog.push(beq);
        prog.push(mul);
        let n2 = classify_rv64_niche(&prog, true);
        assert_eq!(n2.control_style, ControlStyle::Branching);
        assert_eq!(n2.isa_profile, IsaProfile::Rv64IM);
        assert_eq!(n2.size_bucket, SizeBucket::Small);
        assert_eq!(n2.reuse_bucket, ReuseBucket::StdlibBacked);

        let mut archive = MapElitesArchive::new();
        let e1 = CandidateMetrics {
            receipt_id: sha256(b"e1"),
            cost: CostVec { alu: 10, mem: 2, branch: 1, mul_div: 0 },
            code_bytes: 16,
        };
        assert_eq!(archive.record(n1, e1.clone()), ArchiveInsertOutcome::InsertedNewNiche);

        // Equal runtime cost, smaller code -> replaces in cell
        let e2 = CandidateMetrics {
            receipt_id: sha256(b"e2"),
            cost: e1.cost,
            code_bytes: 8,
        };
        assert_eq!(archive.record(n1, e2.clone()), ArchiveInsertOutcome::ReplacedSmallerCode);
        assert_eq!(archive.cells[&n1].receipt_id, e2.receipt_id);

        // Incomparable runtime cost -> does not overwrite cell, but kept on Pareto frontier!
        let e3 = CandidateMetrics {
            receipt_id: sha256(b"e3"),
            cost: CostVec { alu: 8, mem: 3, branch: 1, mul_div: 0 },
            code_bytes: 12,
        };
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
}
