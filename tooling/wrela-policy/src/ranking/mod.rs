//! Tier 2A compatibility-aware eligibility filter, Pareto frontier, and MAP-Elites
//! niche ranker (`AU-O2`, Design Contract F).
//!
//! Hard architectural & trust-boundary invariants:
//! - Strictly Tier 2A (`#![forbid(unsafe_code)]`, zero third-party crates, zero Tier 0A/0B/1 edits).
//! - Zero IEEE-754 floating-point arithmetic (`f32`/`f64`) anywhere in eligibility, Pareto
//!   dominance, MAP-Elites niche archiving, statistical promotion gates, or tie-breaking:
//!   all calculations use exact `u64`/`u128`/`i64`/`i128` fixed-point / integer arithmetic.
//! - **Strict 2-stage eligibility separation:**
//!   1. Cheap Stage-1 prefiltering via an untrusted [`ExperimentalCompatibilityIndex`]
//!      (strictly outside `.cas/`, optionally backed by [`crate::evidence_index::ReverseEvidenceIndex`]).
//!   2. Authoritative Stage-2 full eligibility backed by real Tier 0A
//!      [`wrela_admit::evidence::validate_admission_root`] forward closure verification,
//!      target/ABI/cost-model/SIMD/plan checks, fail-closed residual assumption approval,
//!      and host measurement freshness/binding verification.
//!
//!   Deleting or maliciously corrupting the experimental index loses ZERO verified candidates
//!   and produces bit-for-bit identical eligibility and ranking outputs via exhaustive fallback.
//! - **Strict promotion vs. activation separation:**
//!   Ranking produces strictly advisory [`RankingRecommendation`] records tagged with
//!   [`RecommendationAuthority::AdvisoryRankingOnly`]. It holds ZERO write authority over
//!   `.cas/heads/` and NEVER authorizes live activation.

#![forbid(unsafe_code)]

pub mod eligibility;
pub mod niche;
pub mod ranker;
pub mod stats;

pub use eligibility::{
    CandidateInput, EligibilityReport, EligibleCandidate, ExperimentalCompatibilityIndex,
    HostEligibilityContext, HostMeasurementEvidence, IndexedCandidateHint, IneligibilityReason,
    IneligibleCandidate, LookupMode, ParityCheckReport, PrefilterResult, PrefilterStats,
    ResidualApprovalPolicy, ResidualStatus, evaluate_eligibility_exhaustive,
    evaluate_eligibility_with_index, evaluate_single_candidate_authoritative,
    verify_index_exhaustive_parity,
};
pub use niche::{
    AxisProvenance, AxisValue, CompatibilityMapElitesArchive, CompatibilityPartitionKey,
    MetricAxis, NicheCandidateEntry, NicheRecordOutcome, PartitionFrontierReport,
    ProvedCostProfile, StructuralNicheKey, compare_axis_pareto,
    compare_proved_cost_profiles_over_range, compute_evidence_closure_digest, eval_cost_axis_u128,
    evidence_memory_mode_as_str, evidence_memory_mode_from_cas, evidence_memory_mode_parse,
    evidence_memory_mode_to_cas, plan_kind_as_str, plan_kind_parse,
};
pub use ranker::{
    EpochTransitionRecord, PreferenceSwitchReport, RankingObjective, RankingOutcome, RankingPolicy,
    RankingRecommendation, RankingReport, RankingSession, TieBreakPreference, TieBreakRule,
    rank_candidates,
};
pub use stats::{
    HeldOutEvaluationBundle, MAX_STAT_SEEDS, STATISTICAL_PROTOCOL_VERSION, SeedMeasurement,
    StatisticalGateRejection, StatisticalGateVerdict, StatisticalProtocolConfig,
    evaluate_statistical_promotion,
};

use std::fmt;

use wrela_admit::evidence::{AdmissionRootId, EvidenceError};
use wrela_admit::json::JsonValue;
use wrela_admit::sha256::Digest;

pub const RANKING_SCHEMA_KIND: &str = "wrela.ranking.report";
pub const RANKING_SCHEMA_VERSION: u32 = 1;
pub const RANKING_POLICY_VERSION: u32 = 1;
pub const TIE_BREAK_RULE_VERSION: u32 = 1;
pub const EXPERIMENTAL_INDEX_SCHEMA_KIND: &str = "wrela.ranking.experimental_index";
pub const EXPERIMENTAL_INDEX_SCHEMA_VERSION: u32 = 1;
pub const EXPERIMENTAL_INDEX_DOMAIN: &str = "wrela.ranking.experimental_index.v1";
pub const RANKING_AUTHORITY_ADVISORY_ONLY: &str = "advisory_ranking_only";
pub const MAX_RANKING_ID_LEN: usize = 128;

/// Sealed authority tag guaranteeing ranking output NEVER authorizes activation or mutates `.cas/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RecommendationAuthority {
    AdvisoryRankingOnly,
}

impl RecommendationAuthority {
    pub const fn as_str(self) -> &'static str {
        RANKING_AUTHORITY_ADVISORY_ONLY
    }

    pub const fn activation_authorized(self) -> bool {
        false
    }

    pub const fn cas_mutated(self) -> bool {
        false
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            RANKING_AUTHORITY_ADVISORY_ONLY => Ok(Self::AdvisoryRankingOnly),
            other => Err(format!(
                "refusing non-advisory ranking authority '{other}' (only '{RANKING_AUTHORITY_ADVISORY_ONLY}' permitted)"
            )),
        }
    }
}

/// Unified error type for Tier 2A compatibility-aware eligibility, Pareto/MAP-Elites ranking,
/// experimental index persistence, statistical protocol validation, and preference switching.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RankingError {
    InvalidPolicy(String),
    InvalidCandidate(String),
    InvalidMeasurement(String),
    InvalidStatisticalConfig(String),
    IncompatibleComparison {
        left: String,
        right: String,
        reason: String,
    },
    AxisUnavailable {
        candidate_root_id: AdmissionRootId,
        axis: MetricAxis,
        reason: String,
    },
    CasPathOverlap(String),
    StorageIo(String),
    CorruptExperimentalIndex(String),
    EpochTransitionError(String),
    ParityMismatch(String),
    EvidenceValidationError(Box<EvidenceError>),
}

impl fmt::Display for RankingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPolicy(msg) => write!(f, "invalid ranking policy: {msg}"),
            Self::InvalidCandidate(msg) => write!(f, "invalid ranking candidate: {msg}"),
            Self::InvalidMeasurement(msg) => write!(f, "invalid host measurement: {msg}"),
            Self::InvalidStatisticalConfig(msg) => {
                write!(f, "invalid statistical promotion protocol config: {msg}")
            }
            Self::IncompatibleComparison {
                left,
                right,
                reason,
            } => write!(
                f,
                "refusing incomparable comparison ({left} vs {right}): {reason}"
            ),
            Self::AxisUnavailable {
                candidate_root_id,
                axis,
                reason,
            } => write!(
                f,
                "axis '{}' unavailable for candidate {candidate_root_id}: {reason}",
                axis.as_str()
            ),
            Self::CasPathOverlap(msg) => {
                write!(
                    f,
                    "experimental ranking index overlaps verified .cas/: {msg}"
                )
            }
            Self::StorageIo(msg) => write!(f, "experimental ranking index I/O error: {msg}"),
            Self::CorruptExperimentalIndex(msg) => {
                write!(f, "corrupt experimental ranking index: {msg}")
            }
            Self::EpochTransitionError(msg) => {
                write!(f, "invalid preference epoch transition: {msg}")
            }
            Self::ParityMismatch(msg) => {
                write!(
                    f,
                    "indexed vs exhaustive eligibility parity mismatch: {msg}"
                )
            }
            Self::EvidenceValidationError(err) => {
                write!(f, "Tier 0A evidence validation error: {err}")
            }
        }
    }
}

impl std::error::Error for RankingError {}

impl From<EvidenceError> for RankingError {
    fn from(value: EvidenceError) -> Self {
        Self::EvidenceValidationError(Box::new(value))
    }
}

pub(crate) fn validate_bounded_ranking_id(value: &str, label: &str) -> Result<(), String> {
    if value.is_empty() || value.len() > MAX_RANKING_ID_LEN {
        return Err(format!(
            "{label} length {} outside valid range 1..={MAX_RANKING_ID_LEN}",
            value.len()
        ));
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':' | b'/'))
    {
        return Err(format!(
            "{label} '{value}' contains disallowed non-identifier characters"
        ));
    }
    Ok(())
}

pub(crate) fn check_allowed_object_keys(
    val: &JsonValue,
    allowed: &[&str],
    ctx: &str,
) -> Result<(), String> {
    let entries = val
        .as_object()
        .ok_or_else(|| format!("{ctx} must be a JSON object"))?;
    for (k, _) in entries {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("unknown field '{k}' in {ctx} (fail-closed)"));
        }
    }
    Ok(())
}

pub(crate) fn req_digest_field(val: &JsonValue, key: &str) -> Result<Digest, String> {
    let s = val.req_str(key)?;
    Digest::from_hex(s).map_err(|e| format!("invalid digest field '{key}': {e}"))
}

pub(crate) fn opt_digest_field(val: &JsonValue, key: &str) -> Result<Option<Digest>, String> {
    match val.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => Digest::from_hex(s)
            .map(Some)
            .map_err(|e| format!("invalid optional digest field '{key}': {e}")),
        Some(_) => Err(format!("field '{key}' must be a hex string or null")),
    }
}

pub(crate) fn opt_u64_field(val: &JsonValue, key: &str) -> Result<Option<u64>, String> {
    match val.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => v
            .as_u64()
            .map(Some)
            .ok_or_else(|| format!("field '{key}' must be u64 or null")),
    }
}
