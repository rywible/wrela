//! Minimal Tier 0A receipt and archive snapshot data structures included in `CoreKernelId`.
//!
//! Contains ONLY pure, zero-heuristic types required to serialize, parse, and trace `.cas/`
//! receipts and archive snapshots (`NicheKey`, `ArchiveReceiptRef` / `CandidateMetrics`,
//! `MapElitesArchive` storage codec, `DominanceVerdict`, `ArchiveInsertOutcome`, `MdlReport`).
//!
//! All promotion heuristics, monotone cost-bound dominance evaluation, MAP-Elites cell scoring,
//! Pareto frontier selection, RV64 niche classification, Wake-Sleep MDL distillation scoring,
//! and float-free statistical/critic promotion gates live in non-TCB `crate::policy`
//! (strictly excluded from `CoreKernelId`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;

use wrela_spec::{CostBound, CostVec, Digest};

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

/// Pure storage container and canonical JSON codec for `.cas/` MAP-Elites archive snapshots.
///
/// Scoring, cell replacement, and Pareto dominance updates live in non-TCB `crate::policy`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MapElitesArchive {
    pub cells: BTreeMap<NicheKey, ArchiveReceiptRef>,
    pub pareto: Vec<ArchiveReceiptRef>,
}

impl MapElitesArchive {
    pub fn new() -> Self {
        Self::default()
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
