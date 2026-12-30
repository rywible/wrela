//! Versioned, float-free statistical promotion thresholds, held-out evaluation protocol,
//! and anti-Goodharting lucky-seed overfitting guards (`AU-O2`, Design Contract F).
//!
//! Hard invariants:
//! - Zero IEEE-754 floating-point arithmetic (`f32`/`f64`): all pooled means, within/between-seed
//!   variances, confidence intervals (`Empirical-Bernstein` / `Hoeffding`), win rates (`ppm`),
//!   and effect margins (`bps`) use exact `u64`/`u128`/`i64`/`i128` integer arithmetic.
//! - Rejects single-seed lucky winners, insufficient distinct held-out seeds, train/search
//!   leakage into held-out panels, repeated-look budget exhaustion, single-seed regressions,
//!   and overlapping held-out confidence intervals.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use wrela_admit::json::JsonValue;
use wrela_admit::sha256::{Digest, Hasher};

use crate::bridge::to_spec_digest;
use crate::policy::{
    ConfidenceLevel, OptimizationDirection, STAT_SCALE_PPM, ScalarConfidenceInterval,
    ScalarMetricSample, StatisticalGateConfig, StatisticalRejectionReason,
    evaluate_metric_promotion,
};
use crate::ranking::niche::MetricAxis;
use crate::ranking::{
    RankingError, check_allowed_object_keys, opt_digest_field, opt_u64_field, req_digest_field,
};

pub const STATISTICAL_PROTOCOL_VERSION: u32 = 1;
pub const STATISTICAL_PROTOCOL_DOMAIN: &str = "wrela.ranking.statistical_protocol.v1";
pub const BPS_SCALE: u64 = 10_000;
pub const MAX_STAT_SEEDS: usize = 1024;
pub const MAX_METRIC_SCALED_VALUE: u64 = 1_000_000_000_000; // 10^12, strictly overflow-free in i64 & u128 squares

/// Exact 256-bit unsigned product `(hi, lo)` of two `u128` values (overflow-free, float-free).
const fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a as u64 as u128;
    let a_hi = a >> 64;
    let b_lo = b as u64 as u128;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid = (p0 >> 64) + (p1 as u64 as u128) + (p2 as u64 as u128);
    let lo = (p0 as u64 as u128) | (mid << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

/// Returns true iff 256-bit `lhs > rhs`.
const fn u256_gt(lhs: (u128, u128), rhs: (u128, u128)) -> bool {
    lhs.0 > rhs.0 || (lhs.0 == rhs.0 && lhs.1 > rhs.1)
}

/// Single-seed exact integer empirical measurement for one candidate on one metric axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeedMeasurement {
    pub seed_id: u64,
    pub sample_count: u64,
    pub mean_value: u64,
    pub variance_scaled: Option<u64>,
    pub p99_value: Option<u64>,
}

impl SeedMeasurement {
    pub fn validate(&self, range_width_scaled: u64) -> Result<(), RankingError> {
        if self.sample_count == 0 {
            return Err(RankingError::InvalidMeasurement(format!(
                "seed {} requires sample_count >= 1",
                self.seed_id
            )));
        }
        if self.mean_value > MAX_METRIC_SCALED_VALUE {
            return Err(RankingError::InvalidMeasurement(format!(
                "seed {} mean_value {} exceeds MAX_METRIC_SCALED_VALUE ({MAX_METRIC_SCALED_VALUE})",
                self.seed_id, self.mean_value
            )));
        }
        if let Some(var) = self.variance_scaled {
            if self.sample_count < 2 {
                return Err(RankingError::InvalidMeasurement(format!(
                    "seed {} with sample_variance requires sample_count >= 2",
                    self.seed_id
                )));
            }
            // Exact 256-bit Popoviciu upper bound check for within-seed sample variance:
            // s^2 * n * (n - 1) <= floor(n / 2) * ceil(n / 2) * range_width^2
            let n = u128::from(self.sample_count);
            let half_lo = u128::from(self.sample_count / 2);
            let half_hi = u128::from(self.sample_count - self.sample_count / 2);
            let w = u128::from(range_width_scaled);
            let den = n.checked_mul(n - 1).ok_or_else(|| {
                RankingError::InvalidMeasurement("seed variance Popoviciu den overflow".into())
            })?;
            let half_prod = half_lo.checked_mul(half_hi).ok_or_else(|| {
                RankingError::InvalidMeasurement("seed variance Popoviciu half overflow".into())
            })?;
            let w_sq = w.checked_mul(w).ok_or_else(|| {
                RankingError::InvalidMeasurement("seed variance Popoviciu range^2 overflow".into())
            })?;
            let lhs = mul_u128_wide(u128::from(var), den);
            let rhs = mul_u128_wide(half_prod, w_sq);
            if u256_gt(lhs, rhs) {
                return Err(RankingError::InvalidMeasurement(format!(
                    "seed {} variance_scaled ({var}) exceeds Popoviciu bound for range_width={range_width_scaled}, n={}",
                    self.seed_id, self.sample_count
                )));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("seed_id", JsonValue::Uint(self.seed_id)),
            ("sample_count", JsonValue::Uint(self.sample_count)),
            ("mean_value", JsonValue::Uint(self.mean_value)),
            (
                "variance_scaled",
                self.variance_scaled
                    .map_or(JsonValue::Null, JsonValue::Uint),
            ),
            (
                "p99_value",
                self.p99_value.map_or(JsonValue::Null, JsonValue::Uint),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        check_allowed_object_keys(
            val,
            &[
                "seed_id",
                "sample_count",
                "mean_value",
                "variance_scaled",
                "p99_value",
            ],
            "seed_measurement",
        )?;
        Ok(Self {
            seed_id: val.req_u64("seed_id")?,
            sample_count: val.req_u64("sample_count")?,
            mean_value: val.req_u64("mean_value")?,
            variance_scaled: opt_u64_field(val, "variance_scaled")?,
            p99_value: opt_u64_field(val, "p99_value")?,
        })
    }
}

/// Multi-seed held-out (and optional search/dev) empirical evaluation bundle for one axis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeldOutEvaluationBundle {
    pub protocol_version: u32,
    pub axis: MetricAxis,
    pub unit: String,
    pub search_dataset_digest: Option<Digest>,
    pub held_out_dataset_digest: Digest,
    pub search_seed_samples: Vec<SeedMeasurement>,
    pub held_out_seed_samples: Vec<SeedMeasurement>,
    pub look_number: u32,
}

impl HeldOutEvaluationBundle {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "protocol_version",
                JsonValue::Uint(u64::from(self.protocol_version)),
            ),
            ("axis", JsonValue::from(self.axis.as_str())),
            ("unit", JsonValue::from(self.unit.as_str())),
            (
                "search_dataset_digest",
                self.search_dataset_digest
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            (
                "held_out_dataset_digest",
                JsonValue::Str(self.held_out_dataset_digest.to_hex()),
            ),
            (
                "search_seed_samples",
                JsonValue::Array(
                    self.search_seed_samples
                        .iter()
                        .map(SeedMeasurement::to_json)
                        .collect(),
                ),
            ),
            (
                "held_out_seed_samples",
                JsonValue::Array(
                    self.held_out_seed_samples
                        .iter()
                        .map(SeedMeasurement::to_json)
                        .collect(),
                ),
            ),
            ("look_number", JsonValue::Uint(u64::from(self.look_number))),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        check_allowed_object_keys(
            val,
            &[
                "protocol_version",
                "axis",
                "unit",
                "search_dataset_digest",
                "held_out_dataset_digest",
                "search_seed_samples",
                "held_out_seed_samples",
                "look_number",
            ],
            "held_out_evaluation_bundle",
        )?;
        let search_seed_samples = val
            .req_array("search_seed_samples")?
            .iter()
            .map(SeedMeasurement::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let held_out_seed_samples = val
            .req_array("held_out_seed_samples")?
            .iter()
            .map(SeedMeasurement::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            protocol_version: u32::try_from(val.req_u64("protocol_version")?)
                .map_err(|_| "protocol_version overflow".to_string())?,
            axis: MetricAxis::parse(val.req_str("axis")?)?,
            unit: val.req_str("unit")?.to_string(),
            search_dataset_digest: opt_digest_field(val, "search_dataset_digest")?,
            held_out_dataset_digest: req_digest_field(val, "held_out_dataset_digest")?,
            search_seed_samples,
            held_out_seed_samples,
            look_number: u32::try_from(val.req_u64("look_number")?)
                .map_err(|_| "look_number overflow".to_string())?,
        })
    }
}

/// Versioned, float-free statistical promotion protocol configuration.
///
/// ## Sequential look budget (`Contract F` versioned-threshold rule)
/// To prevent repeated peeking / p-hacking over a fixed held-out panel, every evaluation bundle
/// MUST declare a sequential `look_number` strictly within `1..=max_looks`. Any bundle with
/// `look_number == 0` or `look_number > max_looks` is rejected fail-closed with
/// [`StatisticalGateRejection::LookBudgetExceeded`]. Because `max_looks` is hashed directly into
/// [`Self::protocol_digest`], raising the look budget requires an explicit versioned protocol and
/// policy-epoch transition with a fresh sealed held-out panel.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StatisticalProtocolConfig {
    pub protocol_version: u32,
    pub confidence: ConfidenceLevel,
    pub min_held_out_samples: u64,
    pub min_distinct_held_out_seeds: u32,
    pub min_seed_win_rate_ppm: u64,
    pub max_single_seed_regression_bps: u64,
    pub min_effect_margin_bps: u64,
    /// Hard upper cap on sequential held-out panel looks (`look_number` MUST satisfy `1..=max_looks`).
    pub max_looks: u32,
    pub require_held_out_disjoint_from_search: bool,
    pub range_width_scaled: u64,
}

impl StatisticalProtocolConfig {
    pub const fn canonical_v1(range_width_scaled: u64) -> Self {
        Self {
            protocol_version: STATISTICAL_PROTOCOL_VERSION,
            confidence: ConfidenceLevel::Confidence95,
            min_held_out_samples: 100,
            min_distinct_held_out_seeds: 5,
            min_seed_win_rate_ppm: 750_000,
            max_single_seed_regression_bps: 500,
            min_effect_margin_bps: 200,
            max_looks: 4,
            require_held_out_disjoint_from_search: true,
            range_width_scaled,
        }
    }

    pub fn validate(&self) -> Result<(), RankingError> {
        if self.protocol_version != STATISTICAL_PROTOCOL_VERSION {
            return Err(RankingError::InvalidStatisticalConfig(format!(
                "unsupported statistical protocol_version {} (expected {STATISTICAL_PROTOCOL_VERSION})",
                self.protocol_version
            )));
        }
        if self.min_held_out_samples < 2 {
            return Err(RankingError::InvalidStatisticalConfig(
                "min_held_out_samples must be >= 2".into(),
            ));
        }
        if self.min_distinct_held_out_seeds < 2 {
            return Err(RankingError::InvalidStatisticalConfig(
                "min_distinct_held_out_seeds must be >= 2 to prevent single-seed overfitting"
                    .into(),
            ));
        }
        if self.min_seed_win_rate_ppm == 0 || self.min_seed_win_rate_ppm > STAT_SCALE_PPM {
            return Err(RankingError::InvalidStatisticalConfig(format!(
                "min_seed_win_rate_ppm ({}) must be in 1..={STAT_SCALE_PPM}",
                self.min_seed_win_rate_ppm
            )));
        }
        if self.max_looks == 0 {
            return Err(RankingError::InvalidStatisticalConfig(
                "max_looks must be >= 1".into(),
            ));
        }
        if self.range_width_scaled == 0 || self.range_width_scaled > MAX_METRIC_SCALED_VALUE {
            return Err(RankingError::InvalidStatisticalConfig(format!(
                "range_width_scaled ({}) must be in 1..={MAX_METRIC_SCALED_VALUE}",
                self.range_width_scaled
            )));
        }
        Ok(())
    }

    pub fn protocol_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(STATISTICAL_PROTOCOL_DOMAIN);
        h.update(&self.protocol_version.to_le_bytes());
        h.update(&self.confidence.alpha_ppm().to_le_bytes());
        h.update(&self.min_held_out_samples.to_le_bytes());
        h.update(&self.min_distinct_held_out_seeds.to_le_bytes());
        h.update(&self.min_seed_win_rate_ppm.to_le_bytes());
        h.update(&self.max_single_seed_regression_bps.to_le_bytes());
        h.update(&self.min_effect_margin_bps.to_le_bytes());
        h.update(&self.max_looks.to_le_bytes());
        h.update(&[u8::from(self.require_held_out_disjoint_from_search)]);
        h.update(&self.range_width_scaled.to_le_bytes());
        h.finalize()
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "protocol_version",
                JsonValue::Uint(u64::from(self.protocol_version)),
            ),
            (
                "protocol_digest",
                JsonValue::Str(self.protocol_digest().to_hex()),
            ),
            ("alpha_ppm", JsonValue::Uint(self.confidence.alpha_ppm())),
            (
                "min_held_out_samples",
                JsonValue::Uint(self.min_held_out_samples),
            ),
            (
                "min_distinct_held_out_seeds",
                JsonValue::Uint(u64::from(self.min_distinct_held_out_seeds)),
            ),
            (
                "min_seed_win_rate_ppm",
                JsonValue::Uint(self.min_seed_win_rate_ppm),
            ),
            (
                "max_single_seed_regression_bps",
                JsonValue::Uint(self.max_single_seed_regression_bps),
            ),
            (
                "min_effect_margin_bps",
                JsonValue::Uint(self.min_effect_margin_bps),
            ),
            ("max_looks", JsonValue::Uint(u64::from(self.max_looks))),
            (
                "require_held_out_disjoint_from_search",
                JsonValue::Bool(self.require_held_out_disjoint_from_search),
            ),
            (
                "range_width_scaled",
                JsonValue::Uint(self.range_width_scaled),
            ),
        ])
    }
}

/// Specific anti-Goodharting rejection reason returned by the held-out statistical gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatisticalGateRejection {
    ProtocolVersionMismatch {
        expected: u32,
        actual: u32,
    },
    AxisOrUnitMismatch {
        detail: String,
    },
    SearchHeldOutLeakage,
    HeldOutDatasetMismatch {
        candidate: Digest,
        incumbent: Digest,
    },
    LookBudgetExceeded {
        look_number: u32,
        max_looks: u32,
    },
    DuplicateSeedId {
        seed_id: u64,
    },
    InsufficientHeldOutSeeds {
        found: u32,
        required: u32,
    },
    UnpairedHeldOutSeeds {
        candidate_seeds: usize,
        incumbent_seeds: usize,
        common_seeds: usize,
    },
    UnpairedSeedSampleCounts {
        seed_id: u64,
        candidate_samples: u64,
        incumbent_samples: u64,
    },
    InsufficientHeldOutSamples {
        candidate_trials: u64,
        incumbent_trials: u64,
        required: u64,
    },
    LuckySeedOverfitting {
        winning_seeds: u32,
        total_seeds: u32,
        win_rate_ppm: u64,
        required_win_rate_ppm: u64,
        search_appeared_better: bool,
        detail: String,
    },
    SeedRegressionExceeded {
        seed_id: u64,
        regression_bps: u64,
        max_allowed_bps: u64,
    },
    OverlappingConfidenceIntervals {
        detail: String,
    },
    EffectMarginTooSmall {
        observed_gap: u128,
        required_min_gap: u128,
        min_effect_margin_bps: u64,
    },
}

impl StatisticalGateRejection {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::ProtocolVersionMismatch { .. } => "ProtocolVersionMismatch",
            Self::AxisOrUnitMismatch { .. } => "AxisOrUnitMismatch",
            Self::SearchHeldOutLeakage => "SearchHeldOutLeakage",
            Self::HeldOutDatasetMismatch { .. } => "HeldOutDatasetMismatch",
            Self::LookBudgetExceeded { .. } => "LookBudgetExceeded",
            Self::DuplicateSeedId { .. } => "DuplicateSeedId",
            Self::InsufficientHeldOutSeeds { .. } => "InsufficientHeldOutSeeds",
            Self::UnpairedHeldOutSeeds { .. } => "UnpairedHeldOutSeeds",
            Self::UnpairedSeedSampleCounts { .. } => "UnpairedSeedSampleCounts",
            Self::InsufficientHeldOutSamples { .. } => "InsufficientHeldOutSamples",
            Self::LuckySeedOverfitting { .. } => "LuckySeedOverfitting",
            Self::SeedRegressionExceeded { .. } => "SeedRegressionExceeded",
            Self::OverlappingConfidenceIntervals { .. } => "OverlappingConfidenceIntervals",
            Self::EffectMarginTooSmall { .. } => "EffectMarginTooSmall",
        }
    }
}

impl fmt::Display for StatisticalGateRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ProtocolVersionMismatch { expected, actual } => {
                write!(
                    f,
                    "statistical protocol version mismatch: expected {expected}, found {actual}"
                )
            }
            Self::AxisOrUnitMismatch { detail } => write!(f, "axis/unit mismatch: {detail}"),
            Self::SearchHeldOutLeakage => f.write_str(
                "search dataset digest equals held-out dataset digest (anti-Goodharting leakage)",
            ),
            Self::HeldOutDatasetMismatch {
                candidate,
                incumbent,
            } => {
                write!(
                    f,
                    "held-out dataset mismatch: candidate={candidate} vs incumbent={incumbent}"
                )
            }
            Self::LookBudgetExceeded {
                look_number,
                max_looks,
            } => {
                write!(
                    f,
                    "sequential look number {look_number} exceeds allowed range 1..={max_looks}"
                )
            }
            Self::DuplicateSeedId { seed_id } => {
                write!(f, "duplicate held-out seed_id {seed_id} rejected")
            }
            Self::InsufficientHeldOutSeeds { found, required } => {
                write!(
                    f,
                    "insufficient distinct held-out seeds: found {found}, required {required}"
                )
            }
            Self::UnpairedHeldOutSeeds {
                candidate_seeds,
                incumbent_seeds,
                common_seeds,
            } => write!(
                f,
                "held-out seeds are not cleanly paired (candidate={candidate_seeds}, incumbent={incumbent_seeds}, common={common_seeds})"
            ),
            Self::UnpairedSeedSampleCounts {
                seed_id,
                candidate_samples,
                incumbent_samples,
            } => write!(
                f,
                "held-out seed {seed_id} sample_count mismatch (candidate={candidate_samples} != incumbent={incumbent_samples}); rejecting Simpson's Paradox weighting skew"
            ),
            Self::InsufficientHeldOutSamples {
                candidate_trials,
                incumbent_trials,
                required,
            } => write!(
                f,
                "insufficient held-out samples: candidate={candidate_trials}, incumbent={incumbent_trials}, required={required}"
            ),
            Self::LuckySeedOverfitting {
                winning_seeds,
                total_seeds,
                win_rate_ppm,
                required_win_rate_ppm,
                search_appeared_better,
                detail,
            } => write!(
                f,
                "lucky-seed overfitting rejected: won {winning_seeds}/{total_seeds} held-out seeds ({win_rate_ppm} ppm < required {required_win_rate_ppm} ppm, search_appeared_better={search_appeared_better}): {detail}"
            ),
            Self::SeedRegressionExceeded {
                seed_id,
                regression_bps,
                max_allowed_bps,
            } => write!(
                f,
                "held-out seed {seed_id} regressed by {regression_bps} bps > max allowed {max_allowed_bps} bps"
            ),
            Self::OverlappingConfidenceIntervals { detail } => {
                write!(f, "held-out confidence intervals overlap: {detail}")
            }
            Self::EffectMarginTooSmall {
                observed_gap,
                required_min_gap,
                min_effect_margin_bps,
            } => write!(
                f,
                "held-out CI gap {observed_gap} below required minimum {required_min_gap} ({min_effect_margin_bps} bps)"
            ),
        }
    }
}

/// Auditable verdict produced by [`evaluate_statistical_promotion`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatisticalGateVerdict {
    pub protocol_version: u32,
    pub protocol_digest: Digest,
    pub axis: MetricAxis,
    pub accepted: bool,
    pub candidate_ci: Option<ScalarConfidenceInterval>,
    pub incumbent_ci: Option<ScalarConfidenceInterval>,
    pub paired_seed_count: u32,
    pub candidate_seed_wins: u32,
    pub seed_win_rate_ppm: u64,
    pub max_observed_regression_bps: u64,
    pub rejection: Option<StatisticalGateRejection>,
}

impl StatisticalGateVerdict {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "protocol_version",
                JsonValue::Uint(u64::from(self.protocol_version)),
            ),
            (
                "protocol_digest",
                JsonValue::Str(self.protocol_digest.to_hex()),
            ),
            ("axis", JsonValue::from(self.axis.as_str())),
            ("accepted", JsonValue::Bool(self.accepted)),
            (
                "candidate_ci",
                self.candidate_ci.map_or(JsonValue::Null, |ci| ci.to_json()),
            ),
            (
                "incumbent_ci",
                self.incumbent_ci.map_or(JsonValue::Null, |ci| ci.to_json()),
            ),
            (
                "paired_seed_count",
                JsonValue::Uint(u64::from(self.paired_seed_count)),
            ),
            (
                "candidate_seed_wins",
                JsonValue::Uint(u64::from(self.candidate_seed_wins)),
            ),
            ("seed_win_rate_ppm", JsonValue::Uint(self.seed_win_rate_ppm)),
            (
                "max_observed_regression_bps",
                JsonValue::Uint(self.max_observed_regression_bps),
            ),
            (
                "rejection_code",
                self.rejection
                    .as_ref()
                    .map_or(JsonValue::Null, |r| JsonValue::from(r.code())),
            ),
            (
                "rejection_detail",
                self.rejection
                    .as_ref()
                    .map_or(JsonValue::Null, |r| JsonValue::Str(r.to_string())),
            ),
        ])
    }
}

/// Computes exact `(total_samples, pooled_mean_u64)` for a held-out bundle without requiring
/// a protocol `range_width_scaled`, validating non-empty unique seeds, positive sample counts,
/// and exact checked arithmetic. Used by Stage-2 eligibility to verify scalar-to-bundle binding.
pub(crate) fn compute_held_out_pooled_mean(
    seeds: &[SeedMeasurement],
) -> Result<(u64, u64), RankingError> {
    if seeds.is_empty() || seeds.len() > MAX_STAT_SEEDS {
        return Err(RankingError::InvalidMeasurement(format!(
            "seed count {} outside valid range 1..={MAX_STAT_SEEDS}",
            seeds.len()
        )));
    }
    let mut seen_ids = BTreeSet::new();
    let mut total_n: u128 = 0;
    let mut weighted_sum: u128 = 0;
    for s in seeds {
        if !seen_ids.insert(s.seed_id) {
            return Err(RankingError::InvalidMeasurement(format!(
                "duplicate held-out seed_id {}",
                s.seed_id
            )));
        }
        if s.sample_count == 0 {
            return Err(RankingError::InvalidMeasurement(format!(
                "seed {} requires sample_count >= 1",
                s.seed_id
            )));
        }
        if s.mean_value > MAX_METRIC_SCALED_VALUE {
            return Err(RankingError::InvalidMeasurement(format!(
                "seed {} mean_value {} exceeds MAX_METRIC_SCALED_VALUE ({MAX_METRIC_SCALED_VALUE})",
                s.seed_id, s.mean_value
            )));
        }
        if s.variance_scaled.is_some() && s.sample_count < 2 {
            return Err(RankingError::InvalidMeasurement(format!(
                "seed {} with sample_variance requires sample_count >= 2",
                s.seed_id
            )));
        }
        let n = u128::from(s.sample_count);
        total_n = total_n.checked_add(n).ok_or_else(|| {
            RankingError::InvalidMeasurement("total sample_count overflowed u128".into())
        })?;
        let term = n.checked_mul(u128::from(s.mean_value)).ok_or_else(|| {
            RankingError::InvalidMeasurement("weighted sample term overflowed u128".into())
        })?;
        weighted_sum = weighted_sum.checked_add(term).ok_or_else(|| {
            RankingError::InvalidMeasurement("weighted sample sum overflowed u128".into())
        })?;
    }
    let total_n_u64 = u64::try_from(total_n).map_err(|_| {
        RankingError::InvalidMeasurement("total held-out sample count overflowed u64".into())
    })?;
    let pooled_mean_u128 = (weighted_sum + (total_n / 2)) / total_n;
    let pooled_mean_u64 = u64::try_from(pooled_mean_u128)
        .map_err(|_| RankingError::InvalidMeasurement("pooled mean overflowed u64".into()))?;
    Ok((total_n_u64, pooled_mean_u64))
}

/// Exact integer pooled summary `(total_samples, pooled_mean_i64, conservative_pooled_variance)`
/// using the law of total variance (`SSD_within + SSD_between`).
///
/// Fails closed with [`RankingError::InvalidMeasurement`] whenever seed means or pooled variance
/// violate `range_width_scaled` (NEVER silently falling back to an invalid narrow Hoeffding CI).
fn pool_seed_measurements(
    seeds: &[SeedMeasurement],
    range_width_scaled: u64,
) -> Result<(u64, i64, Option<u64>), RankingError> {
    if seeds.is_empty() || seeds.len() > MAX_STAT_SEEDS {
        return Err(RankingError::InvalidMeasurement(format!(
            "seed count {} outside valid range 1..={MAX_STAT_SEEDS}",
            seeds.len()
        )));
    }
    let mut total_n: u128 = 0;
    let mut weighted_sum: u128 = 0;
    let mut all_have_var = true;
    let mut min_mean = u64::MAX;
    let mut max_mean = 0u64;

    for s in seeds {
        s.validate(range_width_scaled)?;
        min_mean = min_mean.min(s.mean_value);
        max_mean = max_mean.max(s.mean_value);
        let n = u128::from(s.sample_count);
        total_n = total_n.checked_add(n).ok_or_else(|| {
            RankingError::InvalidMeasurement("total sample_count overflowed u128".into())
        })?;
        let term = n.checked_mul(u128::from(s.mean_value)).ok_or_else(|| {
            RankingError::InvalidMeasurement("weighted sample term overflowed u128".into())
        })?;
        weighted_sum = weighted_sum.checked_add(term).ok_or_else(|| {
            RankingError::InvalidMeasurement("weighted sample sum overflowed u128".into())
        })?;
        if s.variance_scaled.is_none() {
            all_have_var = false;
        }
    }

    let mean_spread = max_mean.saturating_sub(min_mean);
    if mean_spread > range_width_scaled {
        return Err(RankingError::InvalidMeasurement(format!(
            "seed mean spread ({max_mean} - {min_mean} = {mean_spread}) exceeds declared range_width_scaled ({range_width_scaled})"
        )));
    }

    let total_n_u64 = u64::try_from(total_n).map_err(|_| {
        RankingError::InvalidMeasurement("total held-out sample count overflowed u64".into())
    })?;
    let pooled_mean_u128 = (weighted_sum + (total_n / 2)) / total_n;
    let pooled_mean_i64 = i64::try_from(pooled_mean_u128)
        .map_err(|_| RankingError::InvalidMeasurement("pooled mean overflowed i64".into()))?;

    if total_n < 2 {
        return Ok((total_n_u64, pooled_mean_i64, None));
    }

    // Exact conservative law-of-total-variance bound with parallel-axis rounding correction:
    // SSD_total = sum_i (n_i - 1) * s_i^2 + sum_i n_i * (mu_i - pooled_mean)^2 - floor(r^2 / N)
    // where r = |weighted_sum - N * pooled_mean| <= N / 2.
    // Even when some seeds omit variance_scaled, using 0 for missing within-seed SSD provides a
    // strict lower bound on true pooled variance so range_width violations are caught fail-closed.
    let mut ssd_total: u128 = 0;
    for s in seeds {
        let n = u128::from(s.sample_count);
        let var = u128::from(s.variance_scaled.unwrap_or(0));
        let within = (n - 1).checked_mul(var).ok_or_else(|| {
            RankingError::InvalidMeasurement("within-seed SSD overflowed u128".into())
        })?;
        let diff = u128::from(s.mean_value).abs_diff(pooled_mean_u128);
        let between = n
            .checked_mul(diff)
            .and_then(|v| v.checked_mul(diff))
            .ok_or_else(|| {
                RankingError::InvalidMeasurement("between-seed SSD overflowed u128".into())
            })?;
        ssd_total = ssd_total
            .checked_add(within)
            .and_then(|v| v.checked_add(between))
            .ok_or_else(|| RankingError::InvalidMeasurement("pooled SSD overflowed u128".into()))?;
    }

    let rounded_sum = total_n.checked_mul(pooled_mean_u128).ok_or_else(|| {
        RankingError::InvalidMeasurement("rounded weighted sum overflowed u128".into())
    })?;
    let rem = weighted_sum.abs_diff(rounded_sum);
    let rounding_correction = rem
        .checked_mul(rem)
        .ok_or_else(|| RankingError::InvalidMeasurement("rounding correction overflow".into()))?
        / total_n;
    ssd_total = ssd_total.saturating_sub(rounding_correction);

    let pooled_var_u128 = ssd_total.div_ceil(total_n - 1);

    // Exact 256-bit Popoviciu upper bound check matching `SeedMeasurement::validate` and
    // `empirical_bernstein_interval`:
    //   pooled_var * N * (N - 1) <= floor(N / 2) * ceil(N / 2) * range_width^2
    // Clamp by at most 1 ONLY when integer ceiling rounding pushed a legal max-spread sample by +1;
    // any true Popoviciu violation MUST fail closed (never silently fall back to Hoeffding!).
    let half_lo = total_n / 2;
    let half_hi = total_n - half_lo;
    let w = u128::from(range_width_scaled);
    let den = total_n.checked_mul(total_n - 1).ok_or_else(|| {
        RankingError::InvalidMeasurement("pooled Popoviciu denominator overflow".into())
    })?;
    let half_prod = half_lo.checked_mul(half_hi).ok_or_else(|| {
        RankingError::InvalidMeasurement("pooled Popoviciu half product overflow".into())
    })?;
    let w_sq = w.checked_mul(w).ok_or_else(|| {
        RankingError::InvalidMeasurement("pooled Popoviciu range_width^2 overflow".into())
    })?;
    let rhs = mul_u128_wide(half_prod, w_sq);
    let lhs = mul_u128_wide(pooled_var_u128, den);

    let clamped_var_u128 = if !u256_gt(lhs, rhs) {
        pooled_var_u128
    } else if pooled_var_u128 > 0 && !u256_gt(mul_u128_wide(pooled_var_u128 - 1, den), rhs) {
        pooled_var_u128 - 1
    } else {
        return Err(RankingError::InvalidMeasurement(format!(
            "pooled variance ({pooled_var_u128}) exceeds Popoviciu upper bound for declared range_width_scaled ({range_width_scaled}) and total_n ({total_n_u64})"
        )));
    };

    if !all_have_var {
        return Ok((total_n_u64, pooled_mean_i64, None));
    }

    let pooled_var_u64 = u64::try_from(clamped_var_u128).map_err(|_| {
        RankingError::InvalidMeasurement(format!(
            "pooled variance ({clamped_var_u128}) exceeds u64::MAX"
        ))
    })?;

    Ok((total_n_u64, pooled_mean_i64, Some(pooled_var_u64)))
}

fn check_unique_seeds(
    seeds: &[SeedMeasurement],
) -> Result<BTreeMap<u64, SeedMeasurement>, StatisticalGateRejection> {
    let mut map = BTreeMap::new();
    for &s in seeds {
        if map.insert(s.seed_id, s).is_some() {
            return Err(StatisticalGateRejection::DuplicateSeedId { seed_id: s.seed_id });
        }
    }
    Ok(map)
}

#[allow(clippy::too_many_arguments)]
fn reject_verdict(
    config: &StatisticalProtocolConfig,
    axis: MetricAxis,
    candidate_ci: Option<ScalarConfidenceInterval>,
    incumbent_ci: Option<ScalarConfidenceInterval>,
    paired_seed_count: u32,
    candidate_seed_wins: u32,
    seed_win_rate_ppm: u64,
    max_observed_regression_bps: u64,
    rejection: StatisticalGateRejection,
) -> StatisticalGateVerdict {
    StatisticalGateVerdict {
        protocol_version: config.protocol_version,
        protocol_digest: config.protocol_digest(),
        axis,
        accepted: false,
        candidate_ci,
        incumbent_ci,
        paired_seed_count,
        candidate_seed_wins,
        seed_win_rate_ppm,
        max_observed_regression_bps,
        rejection: Some(rejection),
    }
}

/// Evaluates whether `candidate` achieves a statistically significant, multi-seed consistent,
/// anti-Goodharting improvement over `incumbent` on a minimization metric axis.
pub fn evaluate_statistical_promotion(
    candidate: &HeldOutEvaluationBundle,
    incumbent: &HeldOutEvaluationBundle,
    config: &StatisticalProtocolConfig,
) -> Result<StatisticalGateVerdict, RankingError> {
    config.validate()?;

    if candidate.protocol_version != config.protocol_version {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            None,
            None,
            0,
            0,
            0,
            0,
            StatisticalGateRejection::ProtocolVersionMismatch {
                expected: config.protocol_version,
                actual: candidate.protocol_version,
            },
        ));
    }
    if incumbent.protocol_version != config.protocol_version {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            None,
            None,
            0,
            0,
            0,
            0,
            StatisticalGateRejection::ProtocolVersionMismatch {
                expected: config.protocol_version,
                actual: incumbent.protocol_version,
            },
        ));
    }
    if candidate.axis != incumbent.axis || candidate.unit != incumbent.unit {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            None,
            None,
            0,
            0,
            0,
            0,
            StatisticalGateRejection::AxisOrUnitMismatch {
                detail: format!(
                    "candidate=({}, '{}') vs incumbent=({}, '{}')",
                    candidate.axis.as_str(),
                    candidate.unit,
                    incumbent.axis.as_str(),
                    incumbent.unit
                ),
            },
        ));
    }
    if config.require_held_out_disjoint_from_search {
        if (!candidate.search_seed_samples.is_empty() && candidate.search_dataset_digest.is_none())
            || (!incumbent.search_seed_samples.is_empty()
                && incumbent.search_dataset_digest.is_none())
        {
            return Ok(reject_verdict(
                config,
                candidate.axis,
                None,
                None,
                0,
                0,
                0,
                0,
                StatisticalGateRejection::SearchHeldOutLeakage,
            ));
        }
        if candidate.search_dataset_digest == Some(candidate.held_out_dataset_digest)
            || incumbent.search_dataset_digest == Some(incumbent.held_out_dataset_digest)
            || candidate.search_dataset_digest == Some(incumbent.held_out_dataset_digest)
            || incumbent.search_dataset_digest == Some(candidate.held_out_dataset_digest)
        {
            return Ok(reject_verdict(
                config,
                candidate.axis,
                None,
                None,
                0,
                0,
                0,
                0,
                StatisticalGateRejection::SearchHeldOutLeakage,
            ));
        }
    }
    if candidate.held_out_dataset_digest != incumbent.held_out_dataset_digest {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            None,
            None,
            0,
            0,
            0,
            0,
            StatisticalGateRejection::HeldOutDatasetMismatch {
                candidate: candidate.held_out_dataset_digest,
                incumbent: incumbent.held_out_dataset_digest,
            },
        ));
    }
    if candidate.look_number == 0 || candidate.look_number > config.max_looks {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            None,
            None,
            0,
            0,
            0,
            0,
            StatisticalGateRejection::LookBudgetExceeded {
                look_number: candidate.look_number,
                max_looks: config.max_looks,
            },
        ));
    }
    if incumbent.look_number == 0 || incumbent.look_number > config.max_looks {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            None,
            None,
            0,
            0,
            0,
            0,
            StatisticalGateRejection::LookBudgetExceeded {
                look_number: incumbent.look_number,
                max_looks: config.max_looks,
            },
        ));
    }

    let cand_seeds = match check_unique_seeds(&candidate.held_out_seed_samples) {
        Ok(m) => m,
        Err(rej) => {
            return Ok(reject_verdict(
                config,
                candidate.axis,
                None,
                None,
                0,
                0,
                0,
                0,
                rej,
            ));
        }
    };
    let inc_seeds = match check_unique_seeds(&incumbent.held_out_seed_samples) {
        Ok(m) => m,
        Err(rej) => {
            return Ok(reject_verdict(
                config,
                candidate.axis,
                None,
                None,
                0,
                0,
                0,
                0,
                rej,
            ));
        }
    };

    let common_seed_ids: BTreeSet<u64> = cand_seeds
        .keys()
        .filter(|sid| inc_seeds.contains_key(sid))
        .copied()
        .collect();
    if common_seed_ids.len() != cand_seeds.len() || common_seed_ids.len() != inc_seeds.len() {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            None,
            None,
            common_seed_ids.len() as u32,
            0,
            0,
            0,
            StatisticalGateRejection::UnpairedHeldOutSeeds {
                candidate_seeds: cand_seeds.len(),
                incumbent_seeds: inc_seeds.len(),
                common_seeds: common_seed_ids.len(),
            },
        ));
    }

    let paired_count = u32::try_from(common_seed_ids.len()).unwrap_or(u32::MAX);
    if paired_count < config.min_distinct_held_out_seeds {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            None,
            None,
            paired_count,
            0,
            0,
            0,
            StatisticalGateRejection::InsufficientHeldOutSeeds {
                found: paired_count,
                required: config.min_distinct_held_out_seeds,
            },
        ));
    }

    // Enforce exact per-seed sample_count pairing (and positive sample counts) to eliminate
    // Simpson's Paradox weighting skew across heterogeneous seeds.
    for sid in &common_seed_ids {
        let cs = cand_seeds[sid];
        let is = inc_seeds[sid];
        if cs.sample_count == 0 || is.sample_count == 0 {
            return Err(RankingError::InvalidMeasurement(format!(
                "paired held-out seed {sid} requires sample_count >= 1 (candidate={}, incumbent={})",
                cs.sample_count, is.sample_count
            )));
        }
        if cs.sample_count != is.sample_count {
            return Ok(reject_verdict(
                config,
                candidate.axis,
                None,
                None,
                paired_count,
                0,
                0,
                0,
                StatisticalGateRejection::UnpairedSeedSampleCounts {
                    seed_id: *sid,
                    candidate_samples: cs.sample_count,
                    incumbent_samples: is.sample_count,
                },
            ));
        }
    }

    let (cand_trials, cand_mean, cand_var) =
        pool_seed_measurements(&candidate.held_out_seed_samples, config.range_width_scaled)?;
    let (inc_trials, inc_mean, inc_var) =
        pool_seed_measurements(&incumbent.held_out_seed_samples, config.range_width_scaled)?;

    // Evaluate optional search/dev split once for lucky-seed overfitting diagnostics.
    let cand_train_mean = if !candidate.search_seed_samples.is_empty() {
        Some(pool_seed_measurements(&candidate.search_seed_samples, config.range_width_scaled)?.1)
    } else {
        None
    };
    let inc_train_mean = if !incumbent.search_seed_samples.is_empty() {
        Some(pool_seed_measurements(&incumbent.search_seed_samples, config.range_width_scaled)?.1)
    } else {
        None
    };
    let search_appeared_better =
        matches!((cand_train_mean, inc_train_mean), (Some(c_tr), Some(i_tr)) if c_tr < i_tr);

    let mut wins: u32 = 0;
    let mut max_reg_bps: u64 = 0;
    let mut worst_reg_seed: Option<u64> = None;
    for sid in &common_seed_ids {
        let cs = cand_seeds[sid];
        let is = inc_seeds[sid];
        if cs.mean_value < is.mean_value {
            wins += 1;
        } else if cs.mean_value > is.mean_value {
            let diff = u128::from(cs.mean_value - is.mean_value);
            let denom = u128::from(is.mean_value.max(1));
            let reg_bps_u128 = diff.saturating_mul(u128::from(BPS_SCALE)).div_ceil(denom);
            let reg_bps = u64::try_from(reg_bps_u128).unwrap_or(u64::MAX);
            if reg_bps > max_reg_bps {
                max_reg_bps = reg_bps;
                worst_reg_seed = Some(*sid);
            }
        }
    }
    let win_rate_ppm =
        u64::try_from((u128::from(wins) * u128::from(STAT_SCALE_PPM)) / u128::from(paired_count))
            .unwrap_or(0);

    let cand_sample = ScalarMetricSample {
        held_out_mean_scaled: cand_mean,
        held_out_variance_scaled: cand_var,
        held_out_trials: cand_trials,
        range_width_scaled: config.range_width_scaled,
        held_out_dataset_digest: Some(to_spec_digest(candidate.held_out_dataset_digest)),
        train_mean_scaled: cand_train_mean,
        train_dataset_digest: candidate.search_dataset_digest.map(to_spec_digest),
    };
    let inc_sample = ScalarMetricSample {
        held_out_mean_scaled: inc_mean,
        held_out_variance_scaled: inc_var,
        held_out_trials: inc_trials,
        range_width_scaled: config.range_width_scaled,
        held_out_dataset_digest: Some(to_spec_digest(incumbent.held_out_dataset_digest)),
        train_mean_scaled: inc_train_mean,
        train_dataset_digest: incumbent.search_dataset_digest.map(to_spec_digest),
    };

    let mut gate_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Minimize,
        config.confidence,
        config.min_held_out_samples,
    );
    gate_cfg.require_sprt = false;
    gate_cfg.min_effect_margin = 0;

    let decision = evaluate_metric_promotion(&cand_sample, &inc_sample, &gate_cfg)
        .map_err(|e| RankingError::InvalidMeasurement(e.to_string()))?;

    // Check held-out sample sufficiency first.
    if cand_trials < config.min_held_out_samples || inc_trials < config.min_held_out_samples {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            Some(decision.candidate_ci),
            Some(decision.baseline_ci),
            paired_count,
            wins,
            win_rate_ppm,
            max_reg_bps,
            StatisticalGateRejection::InsufficientHeldOutSamples {
                candidate_trials: cand_trials,
                incumbent_trials: inc_trials,
                required: config.min_held_out_samples,
            },
        ));
    }

    // Check multi-seed win-rate consistency (catches 1-seed lucky winners even if 1 seed had an extreme outlier!).
    if win_rate_ppm < config.min_seed_win_rate_ppm {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            Some(decision.candidate_ci),
            Some(decision.baseline_ci),
            paired_count,
            wins,
            win_rate_ppm,
            max_reg_bps,
            StatisticalGateRejection::LuckySeedOverfitting {
                winning_seeds: wins,
                total_seeds: paired_count,
                win_rate_ppm,
                required_win_rate_ppm: config.min_seed_win_rate_ppm,
                search_appeared_better,
                detail: format!(
                    "candidate beat incumbent on only {wins}/{paired_count} held-out seeds; candidate_ci=[{}, {}], incumbent_ci=[{}, {}]",
                    decision.candidate_ci.lower_scaled,
                    decision.candidate_ci.upper_scaled,
                    decision.baseline_ci.lower_scaled,
                    decision.baseline_ci.upper_scaled
                ),
            },
        ));
    }

    // Check single-seed catastrophic regression cap.
    if max_reg_bps > config.max_single_seed_regression_bps
        && let Some(sid) = worst_reg_seed
    {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            Some(decision.candidate_ci),
            Some(decision.baseline_ci),
            paired_count,
            wins,
            win_rate_ppm,
            max_reg_bps,
            StatisticalGateRejection::SeedRegressionExceeded {
                seed_id: sid,
                regression_bps: max_reg_bps,
                max_allowed_bps: config.max_single_seed_regression_bps,
            },
        ));
    }

    // Check disjoint held-out Empirical-Bernstein / Hoeffding CI gate.
    if !decision.accepted {
        let rej = match decision.rejection {
            Some(StatisticalRejectionReason::TrainOnlyGoodharting { detail }) => {
                StatisticalGateRejection::LuckySeedOverfitting {
                    winning_seeds: wins,
                    total_seeds: paired_count,
                    win_rate_ppm,
                    required_win_rate_ppm: config.min_seed_win_rate_ppm,
                    search_appeared_better: true,
                    detail,
                }
            }
            Some(StatisticalRejectionReason::OverlappingConfidenceIntervals { detail }) => {
                if search_appeared_better {
                    StatisticalGateRejection::LuckySeedOverfitting {
                        winning_seeds: wins,
                        total_seeds: paired_count,
                        win_rate_ppm,
                        required_win_rate_ppm: config.min_seed_win_rate_ppm,
                        search_appeared_better: true,
                        detail,
                    }
                } else {
                    StatisticalGateRejection::OverlappingConfidenceIntervals { detail }
                }
            }
            Some(other) => StatisticalGateRejection::OverlappingConfidenceIntervals {
                detail: format!("{other:?}"),
            },
            None => StatisticalGateRejection::OverlappingConfidenceIntervals {
                detail: "held-out CI gate rejected candidate".into(),
            },
        };
        return Ok(reject_verdict(
            config,
            candidate.axis,
            Some(decision.candidate_ci),
            Some(decision.baseline_ci),
            paired_count,
            wins,
            win_rate_ppm,
            max_reg_bps,
            rej,
        ));
    }

    // Exact relative minimum effect margin in integer basis points:
    // observed_gap * 10_000 >= incumbent_ci.lower_scaled.max(1) * min_effect_margin_bps
    let gap = u128::try_from(
        i128::from(decision.baseline_ci.lower_scaled)
            - i128::from(decision.candidate_ci.upper_scaled),
    )
    .unwrap_or(0);
    let base_ref = u128::try_from(decision.baseline_ci.lower_scaled.max(1)).unwrap_or(1);
    let req_gap = base_ref
        .saturating_mul(u128::from(config.min_effect_margin_bps))
        .div_ceil(u128::from(BPS_SCALE));
    if gap < req_gap {
        return Ok(reject_verdict(
            config,
            candidate.axis,
            Some(decision.candidate_ci),
            Some(decision.baseline_ci),
            paired_count,
            wins,
            win_rate_ppm,
            max_reg_bps,
            StatisticalGateRejection::EffectMarginTooSmall {
                observed_gap: gap,
                required_min_gap: req_gap,
                min_effect_margin_bps: config.min_effect_margin_bps,
            },
        ));
    }

    Ok(StatisticalGateVerdict {
        protocol_version: config.protocol_version,
        protocol_digest: config.protocol_digest(),
        axis: candidate.axis,
        accepted: true,
        candidate_ci: Some(decision.candidate_ci),
        incumbent_ci: Some(decision.baseline_ci),
        paired_seed_count: paired_count,
        candidate_seed_wins: wins,
        seed_win_rate_ppm: win_rate_ppm,
        max_observed_regression_bps: max_reg_bps,
        rejection: None,
    })
}
