//! Versioned compatibility-aware ranking policies, deterministic tie-breaking,
//! preference-switching epoch management, and strictly advisory recommendations
//! (`AU-O2`, Design Contract F).
//!
//! Hard invariants:
//! - Ranking NEVER writes `.cas/heads/` or authorizes live activation: every output carries
//!   [`RecommendationAuthority::AdvisoryRankingOnly`].
//! - Candidates from incompatible cost models / targets / plans are NEVER compared in the
//!   same Pareto frontier or scoring step.
//! - Preferences over latency, memory, and energy are ONLY honored where those axes are
//!   explicitly labeled `Proved` or `Measured` (refusing `Unavailable` axes fail-closed!).
//! - Preference switching (e.g. CPU/latency → memory) retains ALL admitted candidates and
//!   their immutable proof/evidence digests bit-for-bit, cleanly invalidates the prior
//!   selection recommendation, and re-ranks on fresh host measurements without re-proving.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use wrela_admit::cas::CompositionStyle;
use wrela_admit::evidence::{
    AdmissionRootId, EvidenceStore, GraphLimits, RealizationId, TrustedBasis,
};
use wrela_admit::json::JsonValue;
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};

use crate::ranking::eligibility::{
    CandidateInput, EligibilityReport, EligibleCandidate, ExperimentalCompatibilityIndex,
    HostEligibilityContext, IneligibilityReason, IneligibleCandidate, LookupMode, PrefilterStats,
    evaluate_eligibility_with_index,
};
use crate::ranking::niche::{
    AxisProvenance, CompatibilityMapElitesArchive, CompatibilityPartitionKey,
    ImmutableProofIdentity, MetricAxis, NicheCandidateEntry, PartitionFrontierReport,
};
use crate::ranking::stats::{
    BPS_SCALE, StatisticalGateVerdict, StatisticalProtocolConfig, evaluate_statistical_promotion,
};
use crate::ranking::{
    RANKING_POLICY_VERSION, RANKING_SCHEMA_KIND, RANKING_SCHEMA_VERSION, RankingError,
    RecommendationAuthority, TIE_BREAK_RULE_VERSION, validate_bounded_ranking_id,
};

pub const RANKING_POLICY_DOMAIN: &str = "wrela.ranking.policy.v1";
pub const RANKING_RECOMMENDATION_DOMAIN: &str = "wrela.ranking.recommendation.v1";
pub const RANKING_REPORT_DOMAIN: &str = "wrela.ranking.report.v1";

/// Versioned secondary tie-break preference applied strictly after primary objective and
/// protected axes tie.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TieBreakPreference {
    PreferSmallerCodeBytes,
    PreferIncumbentOnTie,
    LexicographicRootIdOnly,
}

impl TieBreakPreference {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PreferSmallerCodeBytes => "prefer_smaller_code_bytes",
            Self::PreferIncumbentOnTie => "prefer_incumbent_on_tie",
            Self::LexicographicRootIdOnly => "lexicographic_root_id_only",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "prefer_smaller_code_bytes" => Ok(Self::PreferSmallerCodeBytes),
            "prefer_incumbent_on_tie" => Ok(Self::PreferIncumbentOnTie),
            "lexicographic_root_id_only" => Ok(Self::LexicographicRootIdOnly),
            other => Err(format!("unknown tie_break_preference '{other}'")),
        }
    }
}

/// Explicitly versioned, total, deterministic tie-breaking rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TieBreakRule {
    pub version: u32,
    pub preference: TieBreakPreference,
}

impl TieBreakRule {
    pub const fn canonical_v1(preference: TieBreakPreference) -> Self {
        Self {
            version: TIE_BREAK_RULE_VERSION,
            preference,
        }
    }

    pub fn validate(&self) -> Result<(), RankingError> {
        if self.version != TIE_BREAK_RULE_VERSION {
            return Err(RankingError::InvalidPolicy(format!(
                "unsupported tie_break_rule version {} (expected {TIE_BREAK_RULE_VERSION})",
                self.version
            )));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("version", JsonValue::Uint(u64::from(self.version))),
            ("preference", JsonValue::from(self.preference.as_str())),
        ])
    }
}

/// Explicitly labeled ranking objective operating strictly on proved or measured axes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RankingObjective {
    /// Purely proved abstract step cost within a single compatible cost model.
    MinimizeProvedStepCost { eval_n: u64 },
    /// Minimize latency (requires `LatencyNs` to be `Proved` or fresh `Measured`).
    MinimizeLatency { require_proved: bool },
    /// Minimize peak memory (requires `PeakMemoryBytes` to be `Proved` or fresh `Measured`).
    MinimizePeakMemory { require_proved: bool },
    /// Minimize energy per operation (requires `EnergyMicroJoules` to be `Proved` or fresh `Measured`).
    MinimizeEnergy { require_proved: bool },
    /// Lexicographic priority over an explicit list of declared comparable axes within a niche.
    ParetoLexicographic {
        axis_priority: Vec<MetricAxis>,
        require_proved: BTreeMap<MetricAxis, bool>,
    },
    /// Exact integer basis-point weighted composite over explicitly scaled compatible axes
    /// (weights MUST sum to 10_000 bps; every weighted axis MUST supply an explicit positive
    /// `unit_scales` conversion denominator and be available with declared provenance).
    WeightedCompositeBps {
        weights_bps: BTreeMap<MetricAxis, u64>,
        unit_scales: BTreeMap<MetricAxis, u64>,
        require_proved: BTreeMap<MetricAxis, bool>,
    },
}

impl RankingObjective {
    pub const fn kind_str(&self) -> &'static str {
        match self {
            Self::MinimizeProvedStepCost { .. } => "minimize_proved_step_cost",
            Self::MinimizeLatency { .. } => "minimize_latency",
            Self::MinimizePeakMemory { .. } => "minimize_peak_memory",
            Self::MinimizeEnergy { .. } => "minimize_energy",
            Self::ParetoLexicographic { .. } => "pareto_lexicographic",
            Self::WeightedCompositeBps { .. } => "weighted_composite_bps",
        }
    }

    pub fn validate(&self) -> Result<(), RankingError> {
        match self {
            Self::MinimizeProvedStepCost { .. }
            | Self::MinimizeLatency { .. }
            | Self::MinimizePeakMemory { .. }
            | Self::MinimizeEnergy { .. } => Ok(()),
            Self::ParetoLexicographic { axis_priority, .. } => {
                if axis_priority.is_empty() {
                    return Err(RankingError::InvalidPolicy(
                        "ParetoLexicographic requires at least one axis".into(),
                    ));
                }
                let mut seen = BTreeSet::new();
                for &ax in axis_priority {
                    if !seen.insert(ax) {
                        return Err(RankingError::InvalidPolicy(format!(
                            "duplicate axis '{}' in ParetoLexicographic",
                            ax.as_str()
                        )));
                    }
                }
                Ok(())
            }
            Self::WeightedCompositeBps {
                weights_bps,
                unit_scales,
                ..
            } => {
                if weights_bps.is_empty() {
                    return Err(RankingError::InvalidPolicy(
                        "WeightedCompositeBps requires at least one weighted axis".into(),
                    ));
                }
                let mut sum: u64 = 0;
                for (&ax, &w) in weights_bps {
                    if w == 0 {
                        return Err(RankingError::InvalidPolicy(format!(
                            "weight for axis '{}' must be > 0",
                            ax.as_str()
                        )));
                    }
                    let scale = unit_scales.get(&ax).copied().unwrap_or(0);
                    if scale == 0 {
                        return Err(RankingError::InvalidPolicy(format!(
                            "WeightedCompositeBps requires explicit positive unit_scale for axis '{}' (no implicit cross-unit conversion)",
                            ax.as_str()
                        )));
                    }
                    sum = sum.checked_add(w).ok_or_else(|| {
                        RankingError::InvalidPolicy("weight_bps sum overflow".into())
                    })?;
                }
                if sum != BPS_SCALE {
                    return Err(RankingError::InvalidPolicy(format!(
                        "WeightedCompositeBps weights sum to {sum}, expected exactly {BPS_SCALE} bps"
                    )));
                }
                Ok(())
            }
        }
    }

    /// Returns the ordered list of axes involved in Pareto dominance & scoring for this objective.
    pub fn pareto_axes(&self) -> Vec<MetricAxis> {
        match self {
            Self::MinimizeProvedStepCost { .. } => {
                vec![MetricAxis::ProvedStepCost, MetricAxis::ProvedCodeBytes]
            }
            Self::MinimizeLatency { .. } => {
                vec![MetricAxis::LatencyNs, MetricAxis::ProvedCodeBytes]
            }
            Self::MinimizePeakMemory { .. } => {
                vec![MetricAxis::PeakMemoryBytes, MetricAxis::ProvedCodeBytes]
            }
            Self::MinimizeEnergy { .. } => {
                vec![MetricAxis::EnergyMicroJoules, MetricAxis::ProvedCodeBytes]
            }
            Self::ParetoLexicographic { axis_priority, .. } => axis_priority.clone(),
            Self::WeightedCompositeBps { weights_bps, .. } => weights_bps.keys().copied().collect(),
        }
    }

    /// Returns the primary axis used for held-out statistical promotion gating.
    pub fn primary_axis(&self) -> MetricAxis {
        match self {
            Self::MinimizeProvedStepCost { .. } => MetricAxis::ProvedStepCost,
            Self::MinimizeLatency { .. } => MetricAxis::LatencyNs,
            Self::MinimizePeakMemory { .. } => MetricAxis::PeakMemoryBytes,
            Self::MinimizeEnergy { .. } => MetricAxis::EnergyMicroJoules,
            Self::ParetoLexicographic { axis_priority, .. } => axis_priority[0],
            Self::WeightedCompositeBps { weights_bps, .. } => weights_bps
                .iter()
                .max_by_key(|(ax, w)| (**w, std::cmp::Reverse(**ax)))
                .map(|(ax, _)| *ax)
                .unwrap_or(MetricAxis::ProvedStepCost),
        }
    }

    /// Returns the per-axis `require_proved` constraints for this objective.
    pub fn require_proved_map(&self) -> BTreeMap<MetricAxis, bool> {
        match self {
            Self::MinimizeProvedStepCost { .. } => BTreeMap::from([
                (MetricAxis::ProvedStepCost, true),
                (MetricAxis::ProvedCodeBytes, true),
            ]),
            Self::MinimizeLatency { require_proved } => BTreeMap::from([
                (MetricAxis::LatencyNs, *require_proved),
                (MetricAxis::ProvedCodeBytes, true),
            ]),
            Self::MinimizePeakMemory { require_proved } => BTreeMap::from([
                (MetricAxis::PeakMemoryBytes, *require_proved),
                (MetricAxis::ProvedCodeBytes, true),
            ]),
            Self::MinimizeEnergy { require_proved } => BTreeMap::from([
                (MetricAxis::EnergyMicroJoules, *require_proved),
                (MetricAxis::ProvedCodeBytes, true),
            ]),
            Self::ParetoLexicographic { require_proved, .. }
            | Self::WeightedCompositeBps { require_proved, .. } => require_proved.clone(),
        }
    }

    /// Evaluates the exact float-free `u128` objective comparison tuple for one eligible candidate.
    pub fn score_candidate(&self, entry: &NicheCandidateEntry) -> Result<Vec<u128>, RankingError> {
        match self {
            Self::MinimizeProvedStepCost { eval_n } => {
                if *eval_n < entry.proved_cost.min_n || *eval_n > entry.proved_cost.max_n {
                    return Err(RankingError::AxisUnavailable {
                        candidate_root_id: entry.admission_root_id,
                        axis: MetricAxis::ProvedStepCost,
                        reason: format!(
                            "eval_n ({eval_n}) outside candidate proved domain [{}..={}]",
                            entry.proved_cost.min_n, entry.proved_cost.max_n
                        ),
                    });
                }
                let steps = entry
                    .proved_cost
                    .total_step_cost_u128(*eval_n)
                    .ok_or_else(|| RankingError::AxisUnavailable {
                        candidate_root_id: entry.admission_root_id,
                        axis: MetricAxis::ProvedStepCost,
                        reason: "candidate has no proved step cost axis".into(),
                    })?;
                Ok(vec![steps, u128::from(entry.executable_len)])
            }
            Self::MinimizeLatency { require_proved } => {
                let (lat, _) = entry.require_axis_u128(MetricAxis::LatencyNs, *require_proved)?;
                Ok(vec![lat, u128::from(entry.executable_len)])
            }
            Self::MinimizePeakMemory { require_proved } => {
                let (mem, _) =
                    entry.require_axis_u128(MetricAxis::PeakMemoryBytes, *require_proved)?;
                Ok(vec![mem, u128::from(entry.executable_len)])
            }
            Self::MinimizeEnergy { require_proved } => {
                let (e, _) =
                    entry.require_axis_u128(MetricAxis::EnergyMicroJoules, *require_proved)?;
                Ok(vec![e, u128::from(entry.executable_len)])
            }
            Self::ParetoLexicographic {
                axis_priority,
                require_proved,
            } => {
                let mut tuple = Vec::with_capacity(axis_priority.len());
                for &ax in axis_priority {
                    let req_p = require_proved.get(&ax).copied().unwrap_or(false);
                    let (v, _) = entry.require_axis_u128(ax, req_p)?;
                    tuple.push(v);
                }
                Ok(tuple)
            }
            Self::WeightedCompositeBps {
                weights_bps,
                unit_scales,
                require_proved,
            } => {
                let mut weighted_sum: u128 = 0;
                for (&ax, &w_bps) in weights_bps {
                    let req_p = require_proved.get(&ax).copied().unwrap_or(false);
                    let (v, _) = entry.require_axis_u128(ax, req_p)?;
                    let scale = u128::from(unit_scales.get(&ax).copied().ok_or_else(|| {
                        RankingError::InvalidPolicy(format!(
                            "missing explicit unit_scale for axis '{}'",
                            ax.as_str()
                        ))
                    })?);
                    if scale == 0 {
                        return Err(RankingError::InvalidPolicy(format!(
                            "zero unit_scale for axis '{}'",
                            ax.as_str()
                        )));
                    }
                    let num = v.checked_mul(u128::from(w_bps)).ok_or_else(|| {
                        RankingError::InvalidMeasurement(format!(
                            "weighted score overflow on axis '{}'",
                            ax.as_str()
                        ))
                    })?;
                    let term = num.div_ceil(scale);
                    weighted_sum = weighted_sum.checked_add(term).ok_or_else(|| {
                        RankingError::InvalidMeasurement("weighted score sum overflow".into())
                    })?;
                }
                Ok(vec![weighted_sum])
            }
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::MinimizeProvedStepCost { eval_n } => JsonValue::object(vec![
                ("kind", JsonValue::from(self.kind_str())),
                ("eval_n", JsonValue::Uint(*eval_n)),
            ]),
            Self::MinimizeLatency { require_proved }
            | Self::MinimizePeakMemory { require_proved }
            | Self::MinimizeEnergy { require_proved } => JsonValue::object(vec![
                ("kind", JsonValue::from(self.kind_str())),
                ("require_proved", JsonValue::Bool(*require_proved)),
            ]),
            Self::ParetoLexicographic {
                axis_priority,
                require_proved,
            } => JsonValue::object(vec![
                ("kind", JsonValue::from(self.kind_str())),
                (
                    "axis_priority",
                    JsonValue::Array(
                        axis_priority
                            .iter()
                            .map(|a| JsonValue::from(a.as_str()))
                            .collect(),
                    ),
                ),
                (
                    "require_proved",
                    JsonValue::Object(
                        require_proved
                            .iter()
                            .map(|(a, &p)| (a.as_str().to_string(), JsonValue::Bool(p)))
                            .collect(),
                    ),
                ),
            ]),
            Self::WeightedCompositeBps {
                weights_bps,
                unit_scales,
                require_proved,
            } => JsonValue::object(vec![
                ("kind", JsonValue::from(self.kind_str())),
                (
                    "weights_bps",
                    JsonValue::Object(
                        weights_bps
                            .iter()
                            .map(|(a, &w)| (a.as_str().to_string(), JsonValue::Uint(w)))
                            .collect(),
                    ),
                ),
                (
                    "unit_scales",
                    JsonValue::Object(
                        unit_scales
                            .iter()
                            .map(|(a, &s)| (a.as_str().to_string(), JsonValue::Uint(s)))
                            .collect(),
                    ),
                ),
                (
                    "require_proved",
                    JsonValue::Object(
                        require_proved
                            .iter()
                            .map(|(a, &p)| (a.as_str().to_string(), JsonValue::Bool(p)))
                            .collect(),
                    ),
                ),
            ]),
        }
    }
}

/// Versioned ranking policy governing preference objectives, statistical promotion thresholds,
/// structural constraints, tie-breaking rules, and policy epochs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RankingPolicy {
    pub policy_version: u32,
    pub policy_id: String,
    pub policy_epoch: u64,
    pub objective: RankingObjective,
    pub target_partition: Option<CompatibilityPartitionKey>,
    pub allowed_composition_styles: Option<BTreeSet<CompositionStyle>>,
    pub tie_break_rule: TieBreakRule,
    pub statistical_protocol: Option<StatisticalProtocolConfig>,
    pub require_fresh_measurements_for_epoch: bool,
}

impl RankingPolicy {
    pub fn new(
        policy_id: impl Into<String>,
        policy_epoch: u64,
        objective: RankingObjective,
    ) -> Self {
        Self {
            policy_version: RANKING_POLICY_VERSION,
            policy_id: policy_id.into(),
            policy_epoch,
            objective,
            target_partition: None,
            allowed_composition_styles: None,
            tie_break_rule: TieBreakRule::canonical_v1(TieBreakPreference::PreferSmallerCodeBytes),
            statistical_protocol: None,
            require_fresh_measurements_for_epoch: true,
        }
    }

    pub fn validate(&self) -> Result<(), RankingError> {
        if self.policy_version != RANKING_POLICY_VERSION {
            return Err(RankingError::InvalidPolicy(format!(
                "unsupported ranking policy_version {} (expected {RANKING_POLICY_VERSION})",
                self.policy_version
            )));
        }
        validate_bounded_ranking_id(&self.policy_id, "policy_id")
            .map_err(RankingError::InvalidPolicy)?;
        if self.policy_epoch == 0 {
            return Err(RankingError::InvalidPolicy(
                "policy_epoch must be >= 1".into(),
            ));
        }
        self.objective.validate()?;
        self.tie_break_rule.validate()?;
        if let Some(ref sp) = self.statistical_protocol {
            sp.validate()?;
        }
        if let Some(ref styles) = self.allowed_composition_styles
            && styles.is_empty()
        {
            return Err(RankingError::InvalidPolicy(
                "allowed_composition_styles cannot be an empty set".into(),
            ));
        }
        Ok(())
    }

    pub fn policy_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(RANKING_POLICY_DOMAIN);
        h.update(self.to_json().to_canonical_string().as_bytes());
        h.finalize()
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "policy_version",
                JsonValue::Uint(u64::from(self.policy_version)),
            ),
            ("policy_id", JsonValue::from(self.policy_id.as_str())),
            ("policy_epoch", JsonValue::Uint(self.policy_epoch)),
            ("objective", self.objective.to_json()),
            (
                "target_partition",
                self.target_partition
                    .as_ref()
                    .map_or(JsonValue::Null, CompatibilityPartitionKey::to_json),
            ),
            (
                "allowed_composition_styles",
                match &self.allowed_composition_styles {
                    Some(s) => {
                        JsonValue::Array(s.iter().map(|c| JsonValue::from(c.as_str())).collect())
                    }
                    None => JsonValue::Null,
                },
            ),
            ("tie_break_rule", self.tie_break_rule.to_json()),
            (
                "statistical_protocol",
                self.statistical_protocol
                    .as_ref()
                    .map_or(JsonValue::Null, StatisticalProtocolConfig::to_json),
            ),
            (
                "require_fresh_measurements_for_epoch",
                JsonValue::Bool(self.require_fresh_measurements_for_epoch),
            ),
        ])
    }
}

/// Strictly advisory promotion/ranking recommendation (ZERO activation authority).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RankingRecommendation {
    pub authority: RecommendationAuthority,
    pub policy_id: String,
    pub policy_epoch: u64,
    pub policy_digest: Digest,
    pub partition: CompatibilityPartitionKey,
    pub selected_root_id: AdmissionRootId,
    pub selected_realization_id: RealizationId,
    pub selected_executable_digest: Digest,
    pub selected_evidence_closure_digest: Digest,
    pub selected_composition_style: CompositionStyle,
    pub objective_score: Vec<u128>,
    pub primary_axis: MetricAxis,
    pub primary_axis_provenance: AxisProvenance,
    pub used_axes_provenance: BTreeMap<MetricAxis, AxisProvenance>,
    pub statistical_verdict: Option<StatisticalGateVerdict>,
    pub recommendation_digest: Digest,
}

impl RankingRecommendation {
    #[allow(clippy::too_many_arguments)]
    fn build(
        policy: &RankingPolicy,
        entry: &NicheCandidateEntry,
        objective_score: Vec<u128>,
        primary_axis: MetricAxis,
        primary_axis_provenance: AxisProvenance,
        statistical_verdict: Option<StatisticalGateVerdict>,
    ) -> Self {
        let mut used_axes_provenance = BTreeMap::new();
        for ax in policy.objective.pareto_axes() {
            let prov = entry
                .axis_value(ax)
                .map(|a| a.provenance.clone())
                .unwrap_or_else(|| AxisProvenance::Unavailable {
                    reason: "missing provenance".into(),
                });
            used_axes_provenance.insert(ax, prov);
        }
        let mut rec = Self {
            authority: RecommendationAuthority::AdvisoryRankingOnly,
            policy_id: policy.policy_id.clone(),
            policy_epoch: policy.policy_epoch,
            policy_digest: policy.policy_digest(),
            partition: entry.structural_niche.partition.clone(),
            selected_root_id: entry.admission_root_id,
            selected_realization_id: entry.realization_id,
            selected_executable_digest: entry.executable_digest,
            selected_evidence_closure_digest: entry.evidence_closure_digest,
            selected_composition_style: entry.structural_niche.niche.composition_style,
            objective_score,
            primary_axis,
            primary_axis_provenance,
            used_axes_provenance,
            statistical_verdict,
            recommendation_digest: Digest::from_bytes([0u8; 32]),
        };
        rec.recommendation_digest = rec.compute_digest();
        rec
    }

    fn compute_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(RANKING_RECOMMENDATION_DOMAIN);
        h.update_len_prefixed(self.authority.as_str().as_bytes());
        h.update_len_prefixed(self.policy_id.as_bytes());
        h.update(&self.policy_epoch.to_le_bytes());
        h.update(self.policy_digest.as_bytes());
        h.update(self.selected_root_id.as_bytes());
        h.update(self.selected_realization_id.as_bytes());
        h.update(self.selected_executable_digest.as_bytes());
        h.update(self.selected_evidence_closure_digest.as_bytes());
        h.update(&(self.objective_score.len() as u64).to_le_bytes());
        for s in &self.objective_score {
            h.update(&s.to_le_bytes());
        }
        h.finalize()
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("authority", JsonValue::from(self.authority.as_str())),
            (
                "activation_authorized",
                JsonValue::Bool(self.authority.activation_authorized()),
            ),
            ("cas_mutated", JsonValue::Bool(self.authority.cas_mutated())),
            (
                "recommendation_digest",
                JsonValue::Str(self.recommendation_digest.to_hex()),
            ),
            ("policy_id", JsonValue::from(self.policy_id.as_str())),
            ("policy_epoch", JsonValue::Uint(self.policy_epoch)),
            ("policy_digest", JsonValue::Str(self.policy_digest.to_hex())),
            ("partition", self.partition.to_json()),
            (
                "selected_root_id",
                JsonValue::Str(self.selected_root_id.to_hex()),
            ),
            (
                "selected_realization_id",
                JsonValue::Str(self.selected_realization_id.to_hex()),
            ),
            (
                "selected_executable_digest",
                JsonValue::Str(self.selected_executable_digest.to_hex()),
            ),
            (
                "selected_evidence_closure_digest",
                JsonValue::Str(self.selected_evidence_closure_digest.to_hex()),
            ),
            (
                "selected_composition_style",
                JsonValue::from(self.selected_composition_style.as_str()),
            ),
            (
                "objective_score",
                JsonValue::Array(
                    self.objective_score
                        .iter()
                        .map(|&v| match u64::try_from(v) {
                            Ok(u) => JsonValue::Uint(u),
                            Err(_) => JsonValue::Str(v.to_string()),
                        })
                        .collect(),
                ),
            ),
            ("primary_axis", JsonValue::from(self.primary_axis.as_str())),
            (
                "primary_axis_provenance",
                self.primary_axis_provenance.to_json(),
            ),
            (
                "used_axes_provenance",
                JsonValue::Object(
                    self.used_axes_provenance
                        .iter()
                        .map(|(ax, p)| (ax.as_str().to_string(), p.to_json()))
                        .collect(),
                ),
            ),
            (
                "statistical_verdict",
                self.statistical_verdict
                    .as_ref()
                    .map_or(JsonValue::Null, StatisticalGateVerdict::to_json),
            ),
        ])
    }
}

/// Top-level advisory outcome of ranking a candidate pool under one policy epoch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RankingOutcome {
    Recommended(Box<RankingRecommendation>),
    RetainIncumbent {
        authority: RecommendationAuthority,
        incumbent_root_id: AdmissionRootId,
        reason: String,
        challenger_verdicts: BTreeMap<AdmissionRootId, StatisticalGateVerdict>,
    },
    NoEligibleCandidate {
        authority: RecommendationAuthority,
        reason: String,
        evaluated_count: usize,
        rejected_count: usize,
    },
}

impl RankingOutcome {
    pub const fn authority(&self) -> RecommendationAuthority {
        match self {
            Self::Recommended(rec) => rec.authority,
            Self::RetainIncumbent { authority, .. }
            | Self::NoEligibleCandidate { authority, .. } => *authority,
        }
    }

    pub fn recommended_root_id(&self) -> Option<AdmissionRootId> {
        match self {
            Self::Recommended(rec) => Some(rec.selected_root_id),
            Self::RetainIncumbent { .. } | Self::NoEligibleCandidate { .. } => None,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Recommended(rec) => JsonValue::object(vec![
                ("kind", JsonValue::from("recommended")),
                ("recommendation", rec.to_json()),
            ]),
            Self::RetainIncumbent {
                authority,
                incumbent_root_id,
                reason,
                challenger_verdicts,
            } => JsonValue::object(vec![
                ("kind", JsonValue::from("retain_incumbent")),
                ("authority", JsonValue::from(authority.as_str())),
                (
                    "activation_authorized",
                    JsonValue::Bool(authority.activation_authorized()),
                ),
                (
                    "incumbent_root_id",
                    JsonValue::Str(incumbent_root_id.to_hex()),
                ),
                ("reason", JsonValue::from(reason.as_str())),
                (
                    "challenger_verdicts",
                    JsonValue::Object(
                        challenger_verdicts
                            .iter()
                            .map(|(rid, v)| (rid.to_hex(), v.to_json()))
                            .collect(),
                    ),
                ),
            ]),
            Self::NoEligibleCandidate {
                authority,
                reason,
                evaluated_count,
                rejected_count,
            } => JsonValue::object(vec![
                ("kind", JsonValue::from("no_eligible_candidate")),
                ("authority", JsonValue::from(authority.as_str())),
                (
                    "activation_authorized",
                    JsonValue::Bool(authority.activation_authorized()),
                ),
                ("reason", JsonValue::from(reason.as_str())),
                ("evaluated_count", JsonValue::from(*evaluated_count)),
                ("rejected_count", JsonValue::from(*rejected_count)),
            ]),
        }
    }
}

/// Complete, deterministically serializable ranking report for auditing and downstream review.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RankingReport {
    pub schema_version: u32,
    pub authority: RecommendationAuthority,
    pub policy_id: String,
    pub policy_epoch: u64,
    pub policy_digest: Digest,
    pub lookup_mode: LookupMode,
    pub prefilter_stats: PrefilterStats,
    pub eligible_candidates: Vec<NicheCandidateEntry>,
    pub rejected_candidates: Vec<IneligibleCandidate>,
    pub partitions: Vec<PartitionFrontierReport>,
    pub statistical_verdicts: BTreeMap<AdmissionRootId, StatisticalGateVerdict>,
    pub outcome: RankingOutcome,
}

impl RankingReport {
    pub fn report_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(RANKING_REPORT_DOMAIN);
        h.update(self.to_json().to_canonical_string().as_bytes());
        h.finalize()
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from(RANKING_SCHEMA_KIND)),
            (
                "schema_version",
                JsonValue::Uint(u64::from(self.schema_version)),
            ),
            ("authority", JsonValue::from(self.authority.as_str())),
            (
                "activation_authorized",
                JsonValue::Bool(self.authority.activation_authorized()),
            ),
            ("cas_mutated", JsonValue::Bool(self.authority.cas_mutated())),
            ("policy_id", JsonValue::from(self.policy_id.as_str())),
            ("policy_epoch", JsonValue::Uint(self.policy_epoch)),
            ("policy_digest", JsonValue::Str(self.policy_digest.to_hex())),
            ("lookup_mode", self.lookup_mode.to_json()),
            ("prefilter_stats", self.prefilter_stats.to_json()),
            (
                "eligible_candidates",
                JsonValue::Array(
                    self.eligible_candidates
                        .iter()
                        .map(NicheCandidateEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "rejected_candidates",
                JsonValue::Array(
                    self.rejected_candidates
                        .iter()
                        .map(IneligibleCandidate::to_json)
                        .collect(),
                ),
            ),
            (
                "partitions",
                JsonValue::Array(
                    self.partitions
                        .iter()
                        .map(PartitionFrontierReport::to_json)
                        .collect(),
                ),
            ),
            (
                "statistical_verdicts",
                JsonValue::Object(
                    self.statistical_verdicts
                        .iter()
                        .map(|(rid, v)| (rid.to_hex(), v.to_json()))
                        .collect(),
                ),
            ),
            ("outcome", self.outcome.to_json()),
        ])
    }
}

fn cmp_ranked_candidates(
    a: (&NicheCandidateEntry, &[u128]),
    b: (&NicheCandidateEntry, &[u128]),
    rule: TieBreakRule,
    incumbent_root_id: Option<AdmissionRootId>,
    common_step_n: Option<u64>,
) -> Ordering {
    let (ea, sa) = a;
    let (eb, sb) = b;
    match sa.cmp(sb) {
        Ordering::Equal => {}
        ord => return ord,
    }
    match rule.preference {
        TieBreakPreference::PreferSmallerCodeBytes => match common_step_n {
            Some(step_n) => (
                ea.executable_len,
                ea.proved_cost
                    .total_step_cost_u128(step_n)
                    .unwrap_or(u128::MAX),
                ea.admission_root_id,
            )
                .cmp(&(
                    eb.executable_len,
                    eb.proved_cost
                        .total_step_cost_u128(step_n)
                        .unwrap_or(u128::MAX),
                    eb.admission_root_id,
                )),
            None => (ea.executable_len, ea.admission_root_id)
                .cmp(&(eb.executable_len, eb.admission_root_id)),
        },
        TieBreakPreference::PreferIncumbentOnTie => {
            let a_inc = incumbent_root_id == Some(ea.admission_root_id);
            let b_inc = incumbent_root_id == Some(eb.admission_root_id);
            (!a_inc, ea.executable_len, ea.admission_root_id).cmp(&(
                !b_inc,
                eb.executable_len,
                eb.admission_root_id,
            ))
        }
        TieBreakPreference::LexicographicRootIdOnly => {
            ea.admission_root_id.cmp(&eb.admission_root_id)
        }
    }
}

/// Core ranking pipeline:
/// 1. Stage-1 prefilter + Stage-2 authoritative Tier 0A eligibility.
/// 2. Retain ALL eligible candidates in compatibility-scoped MAP-Elites archive.
/// 3. Enforce policy composition/axis provenance requirements (refusing `Unavailable` axes).
/// 4. Compute per-partition nondominated Pareto frontiers (never comparing incomparable cost models).
/// 5. Select deterministically with optional held-out statistical promotion gate vs incumbent.
#[allow(clippy::too_many_arguments)]
pub fn rank_candidates(
    store: &impl EvidenceStore,
    candidates: &[CandidateInput],
    ctx: &HostEligibilityContext,
    policy: &RankingPolicy,
    basis: &TrustedBasis,
    limits: &GraphLimits,
    index: Option<&ExperimentalCompatibilityIndex>,
    incumbent_root_id: Option<AdmissionRootId>,
    archive: &mut CompatibilityMapElitesArchive,
) -> Result<RankingReport, RankingError> {
    policy.validate()?;

    let elig: EligibilityReport =
        evaluate_eligibility_with_index(store, candidates, ctx, basis, limits, index)?;

    let mut rejected = elig.rejected;
    let mut eligible_by_id: BTreeMap<AdmissionRootId, EligibleCandidate> = BTreeMap::new();
    for ec in elig.eligible {
        archive.record_eligible(ec.entry.clone())?;
        eligible_by_id.insert(ec.entry.admission_root_id, ec);
    }

    let evaluated_count = elig.stats.total_candidates;
    if eligible_by_id.is_empty() {
        let rejected_count = rejected.len();
        return Ok(RankingReport {
            schema_version: RANKING_SCHEMA_VERSION,
            authority: RecommendationAuthority::AdvisoryRankingOnly,
            policy_id: policy.policy_id.clone(),
            policy_epoch: policy.policy_epoch,
            policy_digest: policy.policy_digest(),
            lookup_mode: elig.lookup_mode,
            prefilter_stats: elig.stats,
            eligible_candidates: Vec::new(),
            rejected_candidates: rejected,
            partitions: Vec::new(),
            statistical_verdicts: BTreeMap::new(),
            outcome: RankingOutcome::NoEligibleCandidate {
                authority: RecommendationAuthority::AdvisoryRankingOnly,
                reason: "zero candidates satisfied authoritative eligibility checks".into(),
                evaluated_count,
                rejected_count,
            },
        });
    }

    // Filter eligible candidates by policy constraints (composition style, target partition,
    // and required axis availability/provenance — refusing to rank on Unavailable axes).
    let pareto_axes = policy.objective.pareto_axes();
    let req_proved = policy.objective.require_proved_map();
    let mut rankable_ids: BTreeSet<AdmissionRootId> = BTreeSet::new();
    let mut rankable_partitions: BTreeMap<CompatibilityPartitionKey, BTreeSet<AdmissionRootId>> =
        BTreeMap::new();

    for (&rid, ec) in &eligible_by_id {
        if let Some(ref target_part) = policy.target_partition
            && ec.entry.structural_niche.partition != *target_part
        {
            continue;
        }
        if let Some(ref allowed_styles) = policy.allowed_composition_styles
            && !allowed_styles.contains(&ec.entry.structural_niche.niche.composition_style)
        {
            continue;
        }
        // Refuse to rank any candidate missing a policy-required axis, required Proved provenance,
        // or valid proved domain covering `eval_n`.
        let mut axis_ok = true;
        if let RankingObjective::MinimizeProvedStepCost { eval_n } = policy.objective
            && (eval_n < ec.entry.proved_cost.min_n || eval_n > ec.entry.proved_cost.max_n)
        {
            rejected.push(IneligibleCandidate {
                admission_root_id: rid,
                rejected_at_stage: "policy_axis_check",
                reason: IneligibilityReason::RequiredAxisUnavailable {
                    axis: MetricAxis::ProvedStepCost,
                    reason: format!(
                        "eval_n ({eval_n}) outside candidate proved domain [{}..={}]",
                        ec.entry.proved_cost.min_n, ec.entry.proved_cost.max_n
                    ),
                },
            });
            axis_ok = false;
        }
        if axis_ok {
            for &ax in &pareto_axes {
                let need_proved = req_proved.get(&ax).copied().unwrap_or(false);
                if let Err(RankingError::AxisUnavailable { reason, .. }) =
                    ec.entry.require_axis_u128(ax, need_proved)
                {
                    rejected.push(IneligibleCandidate {
                        admission_root_id: rid,
                        rejected_at_stage: "policy_axis_check",
                        reason: IneligibilityReason::RequiredAxisUnavailable { axis: ax, reason },
                    });
                    axis_ok = false;
                    break;
                }
            }
        }
        if !axis_ok {
            continue;
        }
        rankable_ids.insert(rid);
        rankable_partitions
            .entry(ec.entry.structural_niche.partition.clone())
            .or_default()
            .insert(rid);
    }

    rejected.sort_by_key(|r| r.admission_root_id);
    let eligible_entries: Vec<NicheCandidateEntry> =
        eligible_by_id.values().map(|ec| ec.entry.clone()).collect();

    if rankable_ids.is_empty() {
        let rejected_count = rejected.len();
        return Ok(RankingReport {
            schema_version: RANKING_SCHEMA_VERSION,
            authority: RecommendationAuthority::AdvisoryRankingOnly,
            policy_id: policy.policy_id.clone(),
            policy_epoch: policy.policy_epoch,
            policy_digest: policy.policy_digest(),
            lookup_mode: elig.lookup_mode,
            prefilter_stats: elig.stats,
            eligible_candidates: eligible_entries,
            rejected_candidates: rejected,
            partitions: Vec::new(),
            statistical_verdicts: BTreeMap::new(),
            outcome: RankingOutcome::NoEligibleCandidate {
                authority: RecommendationAuthority::AdvisoryRankingOnly,
                reason: "zero eligible candidates satisfied policy axes or structural filter"
                    .into(),
                evaluated_count,
                rejected_count,
            },
        });
    }

    // Refuse comparing incomparable cost models / compatibility partitions in one flat ranking!
    if rankable_partitions.len() > 1 {
        let labels: Vec<String> = rankable_partitions
            .keys()
            .map(CompatibilityPartitionKey::label)
            .collect();
        return Err(RankingError::IncompatibleComparison {
            left: labels[0].clone(),
            right: labels[1].clone(),
            reason: format!(
                "refusing cross-partition ranking across {} distinct compatibility partitions; set policy.target_partition or constrain host target/cost_model/plan",
                labels.len()
            ),
        });
    }

    let active_partition = rankable_partitions.keys().next().unwrap().clone();
    let active_ids = &rankable_partitions[&active_partition];
    let primary_axis = policy.objective.primary_axis();

    // Shared input size for deterministic step-cost tie-breaking (strict total order).
    let common_step_n = match policy.objective {
        RankingObjective::MinimizeProvedStepCost { eval_n } => Some(eval_n),
        _ => {
            let mut rep_iter = active_ids
                .iter()
                .filter_map(|rid| eligible_by_id.get(rid))
                .map(|ec| ec.entry.proved_cost.representative_n);
            rep_iter
                .next()
                .filter(|&first| rep_iter.all(|n| n == first))
        }
    };

    let compute_obj_frontier =
        |ids: &BTreeSet<AdmissionRootId>| -> Result<Vec<&NicheCandidateEntry>, RankingError> {
            match policy.objective {
                RankingObjective::MinimizeProvedStepCost { eval_n } => archive
                    .proved_step_cost_pareto_frontier_at_n(&active_partition, eval_n, Some(ids)),
                _ => archive.axis_pareto_frontier_for_partition(
                    &active_partition,
                    &pareto_axes,
                    &req_proved,
                    Some(ids),
                ),
            }
        };

    let mut statistical_verdicts: BTreeMap<AdmissionRootId, StatisticalGateVerdict> =
        BTreeMap::new();

    // If an eligible incumbent exists AND a statistical protocol is configured:
    // (a) Explicitly score incumbent and NEVER consider/promote any challenger unless it strictly
    //     beats incumbent under `cmp_ranked_candidates`.
    // (b) Evaluate held-out statistical promotion gates across ALL `active_ids` (covering every
    //     measured axis in `pareto_axes`) BEFORE allowing unvalidated challengers to Pareto-dominate
    //     incumbent or other challengers. Then compute the objective Pareto frontier and winner
    //     strictly over `{incumbent} U {statistically_accepted_challengers}`!
    let (objective_frontier_roots, outcome) = if let (Some(stat_cfg), Some(inc_id)) =
        (policy.statistical_protocol, incumbent_root_id)
        && let Some(inc_ec) = eligible_by_id.get(&inc_id)
        && active_ids.contains(&inc_id)
    {
        let inc_score = policy.objective.score_candidate(&inc_ec.entry)?;
        let mut measured_axes = Vec::new();
        for &ax in &pareto_axes {
            let is_measured = active_ids
                .iter()
                .filter_map(|rid| eligible_by_id.get(rid))
                .any(|ec| {
                    ec.entry
                        .axis_value(ax)
                        .is_some_and(|av| av.provenance.is_measured())
                });
            if is_measured && !measured_axes.contains(&ax) {
                measured_axes.push(ax);
            }
        }

        let mut accepted_challengers: BTreeMap<AdmissionRootId, Option<StatisticalGateVerdict>> =
            BTreeMap::new();

        for &cand_id in active_ids {
            if cand_id == inc_id {
                continue;
            }
            let Some(cand_ec) = eligible_by_id.get(&cand_id) else {
                continue;
            };
            let cand_score = policy.objective.score_candidate(&cand_ec.entry)?;

            // (a) Strictly require challenger to outperform incumbent under policy objective + tie-break.
            if cmp_ranked_candidates(
                (&cand_ec.entry, &cand_score),
                (&inc_ec.entry, &inc_score),
                policy.tie_break_rule,
                Some(inc_id),
                common_step_n,
            ) != Ordering::Less
            {
                continue;
            }

            // (b) Gate every measured objective axis where challenger claims improvement (or all
            //     measured objective axes if challenger tied on every measured axis).
            let mut axes_to_gate: Vec<MetricAxis> = Vec::new();
            for &ax in &measured_axes {
                let req_p = req_proved.get(&ax).copied().unwrap_or(false);
                let (cv, _) = cand_ec.entry.require_axis_u128(ax, req_p)?;
                let (iv, _) = inc_ec.entry.require_axis_u128(ax, req_p)?;
                if cv < iv {
                    axes_to_gate.push(ax);
                }
            }
            if axes_to_gate.is_empty() && !measured_axes.is_empty() {
                axes_to_gate = measured_axes.clone();
            }

            let mut all_axes_passed = true;
            let mut chosen_verdict: Option<StatisticalGateVerdict> = None;

            for &ax in &axes_to_gate {
                let Some(inc_b) = inc_ec.held_out_evals.get(&ax) else {
                    return Err(RankingError::InvalidMeasurement(format!(
                        "incumbent {inc_id} missing held-out evaluation bundle for axis '{}'",
                        ax.as_str()
                    )));
                };
                let Some(cand_b) = cand_ec.held_out_evals.get(&ax) else {
                    all_axes_passed = false;
                    break;
                };
                let verdict = evaluate_statistical_promotion(cand_b, inc_b, &stat_cfg)?;
                if !verdict.accepted {
                    statistical_verdicts.insert(cand_id, verdict);
                    all_axes_passed = false;
                    break;
                }
                if ax == primary_axis || chosen_verdict.is_none() {
                    chosen_verdict = Some(verdict);
                }
            }

            if all_axes_passed {
                if let Some(ref v) = chosen_verdict {
                    statistical_verdicts.insert(cand_id, v.clone());
                }
                accepted_challengers.insert(cand_id, chosen_verdict);
            }
        }

        let mut post_gate_ids = BTreeSet::from([inc_id]);
        post_gate_ids.extend(accepted_challengers.keys().copied());

        let post_gate_frontier = compute_obj_frontier(&post_gate_ids)?;
        let obj_roots: Vec<AdmissionRootId> = post_gate_frontier
            .iter()
            .map(|c| c.admission_root_id)
            .collect();

        let mut scored_post_gate: Vec<(&NicheCandidateEntry, Vec<u128>)> = Vec::new();
        for entry in post_gate_frontier {
            let score = policy.objective.score_candidate(entry)?;
            scored_post_gate.push((entry, score));
        }
        scored_post_gate.sort_by(|a, b| {
            cmp_ranked_candidates(
                (a.0, &a.1),
                (b.0, &b.1),
                policy.tie_break_rule,
                Some(inc_id),
                common_step_n,
            )
        });

        let selected = scored_post_gate.into_iter().find(|(entry, score)| {
            entry.admission_root_id != inc_id
                && accepted_challengers.contains_key(&entry.admission_root_id)
                && cmp_ranked_candidates(
                    (entry, score),
                    (&inc_ec.entry, &inc_score),
                    policy.tie_break_rule,
                    Some(inc_id),
                    common_step_n,
                ) == Ordering::Less
        });

        let outcome = if let Some((winner, score)) = selected {
            let verdict = accepted_challengers
                .get(&winner.admission_root_id)
                .cloned()
                .flatten();
            let prov = winner
                .axis_value(primary_axis)
                .map(|a| a.provenance.clone())
                .unwrap_or_else(|| AxisProvenance::Unavailable {
                    reason: "missing provenance".into(),
                });
            RankingOutcome::Recommended(Box::new(RankingRecommendation::build(
                policy,
                winner,
                score,
                primary_axis,
                prov,
                verdict,
            )))
        } else {
            let reason = if statistical_verdicts.is_empty() {
                "no challenger outperformed eligible incumbent".into()
            } else {
                let codes: Vec<String> = statistical_verdicts
                    .iter()
                    .filter_map(|(rid, v)| {
                        v.rejection
                            .as_ref()
                            .map(|r| format!("{}:{:?}", &rid.to_hex()[..12], r.code()))
                    })
                    .collect();
                format!(
                    "all challengers rejected by held-out statistical gate ({}); retaining incumbent",
                    codes.join(", ")
                )
            };
            RankingOutcome::RetainIncumbent {
                authority: RecommendationAuthority::AdvisoryRankingOnly,
                incumbent_root_id: inc_id,
                reason,
                challenger_verdicts: statistical_verdicts.clone(),
            }
        };
        (obj_roots, outcome)
    } else {
        let frontier_entries = compute_obj_frontier(active_ids)?;
        let obj_roots: Vec<AdmissionRootId> = frontier_entries
            .iter()
            .map(|c| c.admission_root_id)
            .collect();
        let mut scored_frontier: Vec<(&NicheCandidateEntry, Vec<u128>)> = Vec::new();
        for entry in frontier_entries {
            let score = policy.objective.score_candidate(entry)?;
            scored_frontier.push((entry, score));
        }
        scored_frontier.sort_by(|a, b| {
            cmp_ranked_candidates(
                (a.0, &a.1),
                (b.0, &b.1),
                policy.tie_break_rule,
                incumbent_root_id,
                common_step_n,
            )
        });
        let (winner, score) = &scored_frontier[0];
        let prov = winner
            .axis_value(primary_axis)
            .map(|a| a.provenance.clone())
            .unwrap_or_else(|| AxisProvenance::Unavailable {
                reason: "missing provenance".into(),
            });
        let outcome = RankingOutcome::Recommended(Box::new(RankingRecommendation::build(
            policy,
            winner,
            score.clone(),
            primary_axis,
            prov,
            None,
        )));
        (obj_roots, outcome)
    };

    // Build per-partition Pareto & MAP-Elites summary strictly within the active compatible partition.
    let proved_frontier = archive.proved_pareto_frontier_for_partition(&active_partition)?;
    let niche_cells_populated = archive
        .niche_cells()
        .keys()
        .filter(|k| k.partition == active_partition)
        .count();
    let composition_styles_present: BTreeSet<String> = active_ids
        .iter()
        .filter_map(|rid| eligible_by_id.get(rid))
        .map(|ec| {
            ec.entry
                .structural_niche
                .niche
                .composition_style
                .as_str()
                .to_string()
        })
        .collect();
    let partition_reports = vec![PartitionFrontierReport {
        partition: active_partition,
        total_candidates: active_ids.len(),
        niche_cells_populated,
        proved_pareto_roots: proved_frontier
            .iter()
            .map(|c| c.admission_root_id)
            .collect(),
        objective_pareto_roots: objective_frontier_roots,
        composition_styles_present,
    }];

    Ok(RankingReport {
        schema_version: RANKING_SCHEMA_VERSION,
        authority: RecommendationAuthority::AdvisoryRankingOnly,
        policy_id: policy.policy_id.clone(),
        policy_epoch: policy.policy_epoch,
        policy_digest: policy.policy_digest(),
        lookup_mode: elig.lookup_mode,
        prefilter_stats: elig.stats,
        eligible_candidates: eligible_entries,
        rejected_candidates: rejected,
        partitions: partition_reports,
        statistical_verdicts,
        outcome,
    })
}

/// Auditable record of one preference-switch epoch transition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpochTransitionRecord {
    pub from_epoch: u64,
    pub to_epoch: u64,
    pub from_policy_id: String,
    pub to_policy_id: String,
    pub from_policy_digest: Digest,
    pub to_policy_digest: Digest,
    pub invalidated_recommendation_digest: Option<Digest>,
    pub retained_candidate_count: usize,
    pub switched_at_unix_secs: u64,
}

/// Report returned by [`RankingSession::switch_preference`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreferenceSwitchReport {
    pub transition: EpochTransitionRecord,
    pub prior_selection_invalidated: bool,
    pub retained_proof_identities: BTreeMap<AdmissionRootId, ImmutableProofIdentity>,
    pub required_fresh_measurement_epoch: Option<u64>,
}

/// Stateful ranking session supporting clean preference switches (e.g., CPU/latency → memory)
/// across policy epochs without losing or re-proving any admitted candidate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RankingSession {
    behavior_id: BehaviorId,
    current_policy: RankingPolicy,
    archive: CompatibilityMapElitesArchive,
    active_recommendation: Option<RankingRecommendation>,
    epoch_history: Vec<EpochTransitionRecord>,
}

impl RankingSession {
    pub fn new(
        behavior_id: BehaviorId,
        initial_policy: RankingPolicy,
    ) -> Result<Self, RankingError> {
        initial_policy.validate()?;
        Ok(Self {
            behavior_id,
            current_policy: initial_policy,
            archive: CompatibilityMapElitesArchive::new(behavior_id),
            active_recommendation: None,
            epoch_history: Vec::new(),
        })
    }

    pub const fn behavior_id(&self) -> BehaviorId {
        self.behavior_id
    }

    pub fn current_policy(&self) -> &RankingPolicy {
        &self.current_policy
    }

    pub const fn current_epoch(&self) -> u64 {
        self.current_policy.policy_epoch
    }

    pub fn archive(&self) -> &CompatibilityMapElitesArchive {
        &self.archive
    }

    pub fn active_recommendation(&self) -> Option<&RankingRecommendation> {
        self.active_recommendation.as_ref()
    }

    pub fn epoch_history(&self) -> &[EpochTransitionRecord] {
        &self.epoch_history
    }

    /// Switches ranking preference to `new_policy`:
    /// 1. Requires strictly increasing `policy_epoch`.
    /// 2. Cleanly invalidates the prior epoch's selection recommendation.
    /// 3. Retains ALL admitted candidates and their immutable proof/evidence digests bit-for-bit.
    /// 4. Requires fresh host measurements for the new epoch whenever configured.
    pub fn switch_preference(
        &mut self,
        new_policy: RankingPolicy,
        now_unix_secs: u64,
    ) -> Result<PreferenceSwitchReport, RankingError> {
        new_policy.validate()?;
        if new_policy.policy_epoch <= self.current_policy.policy_epoch {
            return Err(RankingError::EpochTransitionError(format!(
                "new policy_epoch ({}) must strictly exceed current epoch ({})",
                new_policy.policy_epoch, self.current_policy.policy_epoch
            )));
        }

        let prev_rec = self.active_recommendation.take();
        let invalidated_digest = prev_rec.as_ref().map(|r| r.recommendation_digest);
        let retained_proof_identities = self.archive.retained_proof_identities();

        let transition = EpochTransitionRecord {
            from_epoch: self.current_policy.policy_epoch,
            to_epoch: new_policy.policy_epoch,
            from_policy_id: self.current_policy.policy_id.clone(),
            to_policy_id: new_policy.policy_id.clone(),
            from_policy_digest: self.current_policy.policy_digest(),
            to_policy_digest: new_policy.policy_digest(),
            invalidated_recommendation_digest: invalidated_digest,
            retained_candidate_count: retained_proof_identities.len(),
            switched_at_unix_secs: now_unix_secs,
        };

        let required_fresh_measurement_epoch = new_policy
            .require_fresh_measurements_for_epoch
            .then_some(new_policy.policy_epoch);
        self.current_policy = new_policy;
        self.epoch_history.push(transition.clone());

        Ok(PreferenceSwitchReport {
            transition,
            prior_selection_invalidated: true,
            retained_proof_identities,
            required_fresh_measurement_epoch,
        })
    }

    /// Evaluates eligibility and ranks candidates under `self.current_policy`, enforcing
    /// fresh measurement epoch bounds after preference switches while retaining ALL verified
    /// candidates and proof digests in `self.archive`.
    #[allow(clippy::too_many_arguments)]
    pub fn evaluate_and_rank(
        &mut self,
        store: &impl EvidenceStore,
        candidates: &[CandidateInput],
        base_ctx: &HostEligibilityContext,
        basis: &TrustedBasis,
        limits: &GraphLimits,
        index: Option<&ExperimentalCompatibilityIndex>,
        incumbent_root_id: Option<AdmissionRootId>,
    ) -> Result<RankingReport, RankingError> {
        let mut ctx = base_ctx.clone();
        if self.current_policy.require_fresh_measurements_for_epoch {
            let min_ep = ctx
                .min_measurement_epoch
                .map_or(self.current_policy.policy_epoch, |e| {
                    e.max(self.current_policy.policy_epoch)
                });
            ctx.min_measurement_epoch = Some(min_ep);
        }

        let report = rank_candidates(
            store,
            candidates,
            &ctx,
            &self.current_policy,
            basis,
            limits,
            index,
            incumbent_root_id,
            &mut self.archive,
        )?;

        match &report.outcome {
            RankingOutcome::Recommended(rec) => {
                self.active_recommendation = Some((**rec).clone());
            }
            RankingOutcome::RetainIncumbent { .. } | RankingOutcome::NoEligibleCandidate { .. } => {
                self.active_recommendation = None;
            }
        }

        Ok(report)
    }
}
