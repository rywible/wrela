//! Compatibility-scoped Pareto frontiers, structural MAP-Elites archive, and explicit
//! `Proved` / `Measured` / `Unavailable` axis provenance (`AU-O2`, Design Contract F).
//!
//! Hard invariants:
//! - Zero IEEE-754 floats: all cost-bound evaluation and Pareto comparisons use exact `u128`.
//! - Candidates in distinct [`CompatibilityPartitionKey`]s (different target ISA, cost model,
//!   memory mode, or plan kind) NEVER dominate or compare raw cost units against each other.
//! - Unavailable axes NEVER default to `0`; measured axes NEVER masquerade as proved.
//! - Structural diversity (e.g. `Modular` vs `Fused` realizations) is preserved cleanly in
//!   distinct MAP-Elites archive cells alongside the full verified candidate population.

use std::collections::{BTreeMap, BTreeSet};

use wrela_admit::cas::{DominanceVerdict, MemoryMode as CasMemoryMode, NicheKey, TargetId};
use wrela_admit::evidence::{
    AdmissionRootId, ClaimId, ContractId, CostAxisBound, EvidenceId,
    MemoryMode as EvidenceMemoryMode, PlanKind, RealizationId, ValidatedClosure,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};

use crate::policy::isqrt_floor_u128;
use crate::ranking::{RankingError, check_allowed_object_keys, req_digest_field};

pub const CLOSURE_DIGEST_DOMAIN: &str = "wrela.ranking.evidence_closure.v1";

/// Reserved axis names in `AdmissionRootRecord.cost_axes` representing proved physical bounds
/// rather than abstract ISA step counts.
pub const PROVED_LATENCY_AXIS_NAME: &str = "proved_latency_ns";
pub const PROVED_PEAK_MEM_AXIS_NAME: &str = "proved_peak_mem_bytes";
pub const PROVED_ENERGY_AXIS_NAME: &str = "proved_energy_uj";

/// Canonical string encoding for Tier 0A `evidence::MemoryMode`.
pub const fn evidence_memory_mode_as_str(mode: EvidenceMemoryMode) -> &'static str {
    match mode {
        EvidenceMemoryMode::Private => "private",
        EvidenceMemoryMode::SharedRegions => "shared_regions",
    }
}

pub fn evidence_memory_mode_parse(raw: &str) -> Result<EvidenceMemoryMode, String> {
    match raw.trim() {
        "private" => Ok(EvidenceMemoryMode::Private),
        "shared_regions" => Ok(EvidenceMemoryMode::SharedRegions),
        other => Err(format!("unsupported evidence memory_mode '{other}'")),
    }
}

pub const fn evidence_memory_mode_to_cas(mode: EvidenceMemoryMode) -> CasMemoryMode {
    match mode {
        EvidenceMemoryMode::Private => CasMemoryMode::Private,
        EvidenceMemoryMode::SharedRegions => CasMemoryMode::SharedRegions,
    }
}

pub const fn evidence_memory_mode_from_cas(mode: CasMemoryMode) -> EvidenceMemoryMode {
    match mode {
        CasMemoryMode::Private => EvidenceMemoryMode::Private,
        CasMemoryMode::SharedRegions => EvidenceMemoryMode::SharedRegions,
    }
}

/// Canonical string encoding for Tier 0A `evidence::PlanKind`.
pub const fn plan_kind_as_str(kind: PlanKind) -> &'static str {
    match kind {
        PlanKind::Serial => "serial",
        PlanKind::Independent => "independent",
        PlanKind::Partitioned => "partitioned",
        PlanKind::SplitJoin => "split_join",
        PlanKind::SharedRegions => "shared_regions",
    }
}

pub fn plan_kind_parse(raw: &str) -> Result<PlanKind, String> {
    match raw.trim() {
        "serial" => Ok(PlanKind::Serial),
        "independent" => Ok(PlanKind::Independent),
        "partitioned" => Ok(PlanKind::Partitioned),
        "split_join" => Ok(PlanKind::SplitJoin),
        "shared_regions" => Ok(PlanKind::SharedRegions),
        other => Err(format!("unsupported plan_kind '{other}'")),
    }
}

/// Declared comparison axis for Pareto frontiers and preference policies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MetricAxis {
    ProvedStepCost,
    ProvedCodeBytes,
    LatencyNs,
    PeakMemoryBytes,
    EnergyMicroJoules,
}

impl MetricAxis {
    pub const ALL: [Self; 5] = [
        Self::ProvedStepCost,
        Self::ProvedCodeBytes,
        Self::LatencyNs,
        Self::PeakMemoryBytes,
        Self::EnergyMicroJoules,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProvedStepCost => "proved_step_cost",
            Self::ProvedCodeBytes => "proved_code_bytes",
            Self::LatencyNs => "latency_ns",
            Self::PeakMemoryBytes => "peak_memory_bytes",
            Self::EnergyMicroJoules => "energy_uj",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "proved_step_cost" => Ok(Self::ProvedStepCost),
            "proved_code_bytes" => Ok(Self::ProvedCodeBytes),
            "latency_ns" => Ok(Self::LatencyNs),
            "peak_memory_bytes" => Ok(Self::PeakMemoryBytes),
            "energy_uj" => Ok(Self::EnergyMicroJoules),
            other => Err(format!("unknown metric axis '{other}'")),
        }
    }

    pub const fn canonical_physical_unit(self) -> Option<&'static str> {
        match self {
            Self::ProvedStepCost => None,
            Self::ProvedCodeBytes => Some("bytes"),
            Self::LatencyNs => Some("ns"),
            Self::PeakMemoryBytes => Some("bytes"),
            Self::EnergyMicroJoules => Some("uj"),
        }
    }

    pub const fn is_cost_model_dependent(self) -> bool {
        matches!(self, Self::ProvedStepCost)
    }
}

/// Explicit provenance tag for every ranked metric axis (`Proved` vs `Measured` vs `Unavailable`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AxisProvenance {
    Proved {
        evidence_id: EvidenceId,
        cost_model: String,
        unit: String,
    },
    Measured {
        measurement_digest: Digest,
        host_profile_digest: Digest,
        sample_count: u64,
        measured_at_unix_secs: u64,
        unit: String,
    },
    Unavailable {
        reason: String,
    },
}

impl AxisProvenance {
    pub const fn label(&self) -> &'static str {
        match self {
            Self::Proved { .. } => "proved",
            Self::Measured { .. } => "measured",
            Self::Unavailable { .. } => "unavailable",
        }
    }

    pub const fn is_proved(&self) -> bool {
        matches!(self, Self::Proved { .. })
    }

    pub const fn is_measured(&self) -> bool {
        matches!(self, Self::Measured { .. })
    }

    pub const fn is_available(&self) -> bool {
        !matches!(self, Self::Unavailable { .. })
    }

    pub fn unit(&self) -> Option<&str> {
        match self {
            Self::Proved { unit, .. } | Self::Measured { unit, .. } => Some(unit.as_str()),
            Self::Unavailable { .. } => None,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Proved {
                evidence_id,
                cost_model,
                unit,
            } => JsonValue::object(vec![
                ("status", JsonValue::from("proved")),
                ("evidence_id", JsonValue::Str(evidence_id.to_hex())),
                ("cost_model", JsonValue::from(cost_model.as_str())),
                ("unit", JsonValue::from(unit.as_str())),
            ]),
            Self::Measured {
                measurement_digest,
                host_profile_digest,
                sample_count,
                measured_at_unix_secs,
                unit,
            } => JsonValue::object(vec![
                ("status", JsonValue::from("measured")),
                (
                    "measurement_digest",
                    JsonValue::Str(measurement_digest.to_hex()),
                ),
                (
                    "host_profile_digest",
                    JsonValue::Str(host_profile_digest.to_hex()),
                ),
                ("sample_count", JsonValue::Uint(*sample_count)),
                (
                    "measured_at_unix_secs",
                    JsonValue::Uint(*measured_at_unix_secs),
                ),
                ("unit", JsonValue::from(unit.as_str())),
            ]),
            Self::Unavailable { reason } => JsonValue::object(vec![
                ("status", JsonValue::from("unavailable")),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        match val.req_str("status")? {
            "proved" => {
                check_allowed_object_keys(
                    val,
                    &["status", "evidence_id", "cost_model", "unit"],
                    "axis_provenance(proved)",
                )?;
                Ok(Self::Proved {
                    evidence_id: EvidenceId::new(req_digest_field(val, "evidence_id")?),
                    cost_model: val.req_str("cost_model")?.to_string(),
                    unit: val.req_str("unit")?.to_string(),
                })
            }
            "measured" => {
                check_allowed_object_keys(
                    val,
                    &[
                        "status",
                        "measurement_digest",
                        "host_profile_digest",
                        "sample_count",
                        "measured_at_unix_secs",
                        "unit",
                    ],
                    "axis_provenance(measured)",
                )?;
                Ok(Self::Measured {
                    measurement_digest: req_digest_field(val, "measurement_digest")?,
                    host_profile_digest: req_digest_field(val, "host_profile_digest")?,
                    sample_count: val.req_u64("sample_count")?,
                    measured_at_unix_secs: val.req_u64("measured_at_unix_secs")?,
                    unit: val.req_str("unit")?.to_string(),
                })
            }
            "unavailable" => {
                check_allowed_object_keys(
                    val,
                    &["status", "reason"],
                    "axis_provenance(unavailable)",
                )?;
                Ok(Self::Unavailable {
                    reason: val.req_str("reason")?.to_string(),
                })
            }
            other => Err(format!("unknown axis provenance status '{other}'")),
        }
    }
}

/// Exact integer value paired with its explicit provenance tag (`Proved` / `Measured` / `Unavailable`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxisValue {
    pub axis: MetricAxis,
    pub value: Option<u128>,
    pub provenance: AxisProvenance,
}

impl AxisValue {
    pub fn proved(
        axis: MetricAxis,
        value: u128,
        evidence_id: EvidenceId,
        cost_model: impl Into<String>,
        unit: impl Into<String>,
    ) -> Self {
        Self {
            axis,
            value: Some(value),
            provenance: AxisProvenance::Proved {
                evidence_id,
                cost_model: cost_model.into(),
                unit: unit.into(),
            },
        }
    }

    pub fn measured(
        axis: MetricAxis,
        value: u128,
        measurement_digest: Digest,
        host_profile_digest: Digest,
        sample_count: u64,
        measured_at_unix_secs: u64,
        unit: impl Into<String>,
    ) -> Self {
        Self {
            axis,
            value: Some(value),
            provenance: AxisProvenance::Measured {
                measurement_digest,
                host_profile_digest,
                sample_count,
                measured_at_unix_secs,
                unit: unit.into(),
            },
        }
    }

    pub fn unavailable(axis: MetricAxis, reason: impl Into<String>) -> Self {
        Self {
            axis,
            value: None,
            provenance: AxisProvenance::Unavailable {
                reason: reason.into(),
            },
        }
    }

    pub fn validate(&self) -> Result<(), RankingError> {
        match (&self.value, &self.provenance) {
            (Some(_), AxisProvenance::Proved { unit, .. })
            | (Some(_), AxisProvenance::Measured { unit, .. }) => {
                if unit.trim().is_empty() {
                    return Err(RankingError::InvalidMeasurement(format!(
                        "axis '{}' must have a non-empty unit",
                        self.axis.as_str()
                    )));
                }
                Ok(())
            }
            (None, AxisProvenance::Unavailable { .. }) => Ok(()),
            (Some(_), AxisProvenance::Unavailable { .. }) => {
                Err(RankingError::InvalidMeasurement(format!(
                    "axis '{}' marked unavailable cannot carry a numeric value",
                    self.axis.as_str()
                )))
            }
            (None, AxisProvenance::Proved { .. } | AxisProvenance::Measured { .. }) => {
                Err(RankingError::InvalidMeasurement(format!(
                    "axis '{}' marked {} must carry a numeric value",
                    self.axis.as_str(),
                    self.provenance.label()
                )))
            }
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("axis", JsonValue::from(self.axis.as_str())),
            (
                "value",
                match self.value {
                    Some(v) => match u64::try_from(v) {
                        Ok(u) => JsonValue::Uint(u),
                        Err(_) => JsonValue::Str(v.to_string()),
                    },
                    None => JsonValue::Null,
                },
            ),
            ("provenance", self.provenance.to_json()),
        ])
    }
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

/// Exact float-free `u128` evaluation of a Tier 0A [`CostAxisBound`] at input size `n`.
pub const fn eval_cost_axis_u128(ax: &CostAxisBound, n: u64) -> u128 {
    ceil_div_u128((ax.lin_num as u128) * (n as u128), ax.lin_den as u128)
        .saturating_add((ax.log_mul as u128).saturating_mul(nat_log2(n) as u128))
        .saturating_add((ax.quad_mul as u128).saturating_mul((n as u128).saturating_mul(n as u128)))
        .saturating_add(ax.const_val as u128)
}

fn normalize_axis_coeff(ax: &CostAxisBound) -> (u64, u64, u64, u64, u64) {
    if ax.lin_num == 0 {
        (0, 1, ax.log_mul, ax.quad_mul, ax.const_val)
    } else {
        let d = if ax.lin_den == 0 { 1 } else { ax.lin_den };
        let g = gcd_u128(ax.lin_num as u128, d as u128) as u64;
        (ax.lin_num / g, d / g, ax.log_mul, ax.quad_mul, ax.const_val)
    }
}

fn push_window(out: &mut BTreeSet<u64>, center: u64, radius: u64, lo: u64, hi: u64) {
    for n in center.saturating_sub(radius).max(lo)..=center.saturating_add(radius).min(hi) {
        out.insert(n);
    }
}

fn is_physical_proved_axis(name: &str) -> bool {
    matches!(
        name,
        PROVED_LATENCY_AXIS_NAME | PROVED_PEAK_MEM_AXIS_NAME | PROVED_ENERGY_AXIS_NAME
    )
}

/// Proved cost-bound summary extracted directly from a Tier 0A verified `AdmissionRootRecord`
/// and `RealizationRecord`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvedCostProfile {
    pub cost_model: String,
    pub cost_axes: Vec<CostAxisBound>,
    pub min_n: u64,
    pub max_n: u64,
    pub representative_n: u64,
    pub code_bytes: u64,
    pub cost_bound_evidence_id: EvidenceId,
}

impl ProvedCostProfile {
    pub fn new(
        cost_model: String,
        mut cost_axes: Vec<CostAxisBound>,
        min_n: u64,
        max_n: u64,
        representative_n: u64,
        code_bytes: u64,
        cost_bound_evidence_id: EvidenceId,
    ) -> Result<Self, RankingError> {
        if cost_model.trim().is_empty() {
            return Err(RankingError::InvalidCandidate(
                "proved cost profile requires non-empty cost_model".into(),
            ));
        }
        if min_n > max_n || representative_n < min_n || representative_n > max_n {
            return Err(RankingError::InvalidCandidate(format!(
                "invalid domain bounds min_n={min_n}, representative_n={representative_n}, max_n={max_n}"
            )));
        }
        if cost_axes.is_empty() {
            return Err(RankingError::InvalidCandidate(
                "proved cost profile requires at least one verified CostAxisBound".into(),
            ));
        }
        cost_axes.sort_by(|a, b| a.axis.cmp(&b.axis));
        for w in cost_axes.windows(2) {
            if w[0].axis == w[1].axis {
                return Err(RankingError::InvalidCandidate(format!(
                    "duplicate proved cost axis '{}'",
                    w[0].axis
                )));
            }
        }
        for ax in &cost_axes {
            if ax.lin_den == 0 {
                return Err(RankingError::InvalidCandidate(format!(
                    "proved cost axis '{}' has zero lin_den",
                    ax.axis
                )));
            }
        }
        Ok(Self {
            cost_model,
            cost_axes,
            min_n,
            max_n,
            representative_n,
            code_bytes,
            cost_bound_evidence_id,
        })
    }

    /// Evaluates the sum of proved abstract step/op cost axes at input size `n`.
    pub fn total_step_cost_u128(&self, n: u64) -> Option<u128> {
        let mut saw_step_axis = false;
        let mut total = 0u128;
        for ax in &self.cost_axes {
            if is_physical_proved_axis(&ax.axis) {
                continue;
            }
            saw_step_axis = true;
            total = total.saturating_add(eval_cost_axis_u128(ax, n));
        }
        saw_step_axis.then_some(total)
    }

    /// Evaluates a named proved physical axis (if explicitly proved in `cost_axes`).
    pub fn proved_named_axis_u128(&self, axis_name: &str, n: u64) -> Option<u128> {
        self.cost_axes
            .iter()
            .find(|ax| ax.axis == axis_name)
            .map(|ax| eval_cost_axis_u128(ax, n))
    }

    pub fn axis_names(&self) -> Vec<&str> {
        self.cost_axes.iter().map(|a| a.axis.as_str()).collect()
    }
}

/// Exact float-free full-range dominance comparison between two [`ProvedCostProfile`]s.
///
/// Refuses to compare candidates from distinct `cost_model`s or mismatched axis sets.
pub fn compare_proved_cost_profiles_over_range(
    new: &ProvedCostProfile,
    old: &ProvedCostProfile,
) -> Result<DominanceVerdict, RankingError> {
    if new.cost_model != old.cost_model {
        return Err(RankingError::IncompatibleComparison {
            left: new.cost_model.clone(),
            right: old.cost_model.clone(),
            reason: "cannot compare proved cost bounds across incompatible cost models".into(),
        });
    }
    if new.axis_names() != old.axis_names() {
        return Err(RankingError::IncompatibleComparison {
            left: format!("{:?}", new.axis_names()),
            right: format!("{:?}", old.axis_names()),
            reason: "cannot compare proved cost bounds with mismatched axis sets".into(),
        });
    }

    let min_n = new.min_n.min(old.min_n);
    let max_n = new.max_n.max(old.max_n);
    let rep_n = new
        .representative_n
        .max(old.representative_n)
        .clamp(min_n, max_n);

    let axes_le = |a: &[CostAxisBound], b: &[CostAxisBound], n: u64| -> bool {
        a.iter()
            .zip(b.iter())
            .all(|(aa, bb)| eval_cost_axis_u128(aa, n) <= eval_cost_axis_u128(bb, n))
    };
    let axes_strict = |a: &[CostAxisBound], b: &[CostAxisBound], n: u64| -> bool {
        axes_le(a, b, n)
            && a.iter()
                .zip(b.iter())
                .any(|(aa, bb)| eval_cost_axis_u128(aa, n) < eval_cost_axis_u128(bb, n))
    };

    let mut nl = new.code_bytes <= old.code_bytes;
    let mut ol = old.code_bytes <= new.code_bytes;

    if max_n - min_n <= 4096 {
        for n in min_n..=max_n {
            nl &= axes_le(&new.cost_axes, &old.cost_axes, n);
            ol &= axes_le(&old.cost_axes, &new.cost_axes, n);
            if !nl && !ol {
                return Ok(DominanceVerdict::Incomparable);
            }
        }
    } else {
        let mut pts = BTreeSet::new();
        push_window(&mut pts, min_n, 64, min_n, max_n);
        push_window(&mut pts, max_n, 64, min_n, max_n);
        push_window(&mut pts, rep_n, 8, min_n, max_n);
        for k in 0u32..64 {
            let p = 1u64 << k;
            if p >= min_n.saturating_sub(2) && p <= max_n.saturating_add(2) {
                push_window(&mut pts, p, 2, min_n, max_n);
            }
        }
        for (a, b) in new.cost_axes.iter().zip(old.cost_axes.iter()) {
            let (an, ad, alog, aq, _) = normalize_axis_coeff(a);
            let (bn, bd, blog, bq, _) = normalize_axis_coeff(b);
            let dq = aq.abs_diff(bq) as u128;
            let dlog = alog.abs_diff(blog) as u128;
            let den = (ad as u128).saturating_mul(bd as u128);
            let dl = ((an as u128) * (bd as u128)).abs_diff((bn as u128) * (ad as u128));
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
            nl &= axes_le(&new.cost_axes, &old.cost_axes, n);
            ol &= axes_le(&old.cost_axes, &new.cost_axes, n);
            if !nl && !ol {
                return Ok(DominanceVerdict::Incomparable);
            }
        }
        if nl
            && ol
            && !new
                .cost_axes
                .iter()
                .zip(old.cost_axes.iter())
                .all(|(a, b)| normalize_axis_coeff(a) == normalize_axis_coeff(b))
        {
            return Ok(DominanceVerdict::Incomparable);
        }
    }

    Ok(match (nl, ol) {
        (true, true) => DominanceVerdict::Equal,
        (true, false)
            if axes_strict(&new.cost_axes, &old.cost_axes, rep_n)
                || (axes_le(&new.cost_axes, &old.cost_axes, rep_n)
                    && new.code_bytes < old.code_bytes) =>
        {
            DominanceVerdict::Dominates
        }
        (false, true)
            if axes_strict(&old.cost_axes, &new.cost_axes, rep_n)
                || (axes_le(&old.cost_axes, &new.cost_axes, rep_n)
                    && old.code_bytes < new.code_bytes) =>
        {
            DominanceVerdict::Dominated
        }
        _ => DominanceVerdict::Incomparable,
    })
}

/// Strict compatibility partition key isolating Pareto and MAP-Elites comparisons.
///
/// Candidates in distinct partitions (e.g., RV64IM vs Wasm, private vs shared_regions,
/// serial vs split_join, different cost models) are NEVER compared against each other.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CompatibilityPartitionKey {
    pub behavior_id: BehaviorId,
    pub target_id: TargetId,
    pub cost_model: String,
    pub memory_mode: EvidenceMemoryMode,
    pub plan_kind: PlanKind,
}

impl CompatibilityPartitionKey {
    pub fn label(&self) -> String {
        format!(
            "target={}/cost_model={}/mem={}/plan={}",
            &self.target_id.to_hex()[..12],
            self.cost_model,
            evidence_memory_mode_as_str(self.memory_mode),
            plan_kind_as_str(self.plan_kind)
        )
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("cost_model", JsonValue::from(self.cost_model.as_str())),
            (
                "memory_mode",
                JsonValue::from(evidence_memory_mode_as_str(self.memory_mode)),
            ),
            (
                "plan_kind",
                JsonValue::from(plan_kind_as_str(self.plan_kind)),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        check_allowed_object_keys(
            val,
            &[
                "behavior_id",
                "target_id",
                "cost_model",
                "memory_mode",
                "plan_kind",
            ],
            "compatibility_partition_key",
        )?;
        Ok(Self {
            behavior_id: BehaviorId::new(req_digest_field(val, "behavior_id")?),
            target_id: TargetId::new(req_digest_field(val, "target_id")?),
            cost_model: val.req_str("cost_model")?.to_string(),
            memory_mode: evidence_memory_mode_parse(val.req_str("memory_mode")?)?,
            plan_kind: plan_kind_parse(val.req_str("plan_kind")?)?,
        })
    }
}

/// MAP-Elites structural niche key scoped strictly inside one [`CompatibilityPartitionKey`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralNicheKey {
    pub partition: CompatibilityPartitionKey,
    pub niche: NicheKey,
}

impl StructuralNicheKey {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("partition", self.partition.to_json()),
            ("niche", self.niche.to_json()),
        ])
    }
}

/// Computes an immutable canonical digest over a Tier 0A [`ValidatedClosure`].
///
/// Proves that preference switches or re-rankings NEVER alter or lose underlying verified
/// proof/evidence derivations.
pub fn compute_evidence_closure_digest(closure: &ValidatedClosure) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(CLOSURE_DIGEST_DOMAIN);
    match closure.root_id {
        Some(r) => {
            h.update(&[1]);
            h.update(r.as_bytes());
        }
        None => h.update(&[0]),
    }
    match closure.contract_id {
        Some(c) => {
            h.update(&[1]);
            h.update(c.as_bytes());
        }
        None => h.update(&[0]),
    }
    match closure.realization_id {
        Some(r) => {
            h.update(&[1]);
            h.update(r.as_bytes());
        }
        None => h.update(&[0]),
    }
    h.update(closure.core_kernel_id.0.as_bytes());
    h.update(&(closure.target_cone_ids.len() as u64).to_le_bytes());
    for cid in &closure.target_cone_ids {
        h.update(cid.0.as_bytes());
    }
    h.update(&(closure.topological_evidence_order.len() as u64).to_le_bytes());
    for eid in &closure.topological_evidence_order {
        h.update(eid.as_bytes());
    }
    h.update(&(closure.claim_ids.len() as u64).to_le_bytes());
    for cid in &closure.claim_ids {
        h.update(cid.as_bytes());
    }
    h.update(closure.pinned_snapshots_digest.as_bytes());
    h.finalize()
}

/// Immutable proof-identity snapshot for one admitted candidate retained in the archive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImmutableProofIdentity {
    pub admission_root_id: AdmissionRootId,
    pub contract_id: ContractId,
    pub realization_id: RealizationId,
    pub executable_digest: Digest,
    pub evidence_closure_digest: Digest,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_ids: BTreeSet<TargetConeId>,
    pub claim_ids: BTreeSet<ClaimId>,
}

/// Verified, eligible candidate entry stored in [`CompatibilityMapElitesArchive`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NicheCandidateEntry {
    pub admission_root_id: AdmissionRootId,
    pub contract_id: ContractId,
    pub realization_id: RealizationId,
    pub executable_digest: Digest,
    pub executable_len: u64,
    pub evidence_closure_digest: Digest,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_ids: BTreeSet<TargetConeId>,
    pub claim_ids: BTreeSet<ClaimId>,
    pub structural_niche: StructuralNicheKey,
    pub proved_cost: ProvedCostProfile,
    pub axes: BTreeMap<MetricAxis, AxisValue>,
}

impl NicheCandidateEntry {
    pub fn proof_identity(&self) -> ImmutableProofIdentity {
        ImmutableProofIdentity {
            admission_root_id: self.admission_root_id,
            contract_id: self.contract_id,
            realization_id: self.realization_id,
            executable_digest: self.executable_digest,
            evidence_closure_digest: self.evidence_closure_digest,
            core_kernel_id: self.core_kernel_id,
            target_cone_ids: self.target_cone_ids.clone(),
            claim_ids: self.claim_ids.clone(),
        }
    }

    pub fn axis_value(&self, axis: MetricAxis) -> Option<&AxisValue> {
        self.axes.get(&axis)
    }

    /// Reads an axis value strictly enforcing availability and optional `require_proved`.
    pub fn require_axis_u128(
        &self,
        axis: MetricAxis,
        require_proved: bool,
    ) -> Result<(u128, &AxisProvenance), RankingError> {
        let av = self
            .axes
            .get(&axis)
            .ok_or_else(|| RankingError::AxisUnavailable {
                candidate_root_id: self.admission_root_id,
                axis,
                reason: "axis absent from candidate observation table".into(),
            })?;
        av.validate()?;
        if require_proved && !av.provenance.is_proved() {
            return Err(RankingError::AxisUnavailable {
                candidate_root_id: self.admission_root_id,
                axis,
                reason: format!(
                    "policy requires proved '{}' axis, but candidate provenance is '{}'",
                    axis.as_str(),
                    av.provenance.label()
                ),
            });
        }
        match av.value {
            Some(v) => Ok((v, &av.provenance)),
            None => Err(RankingError::AxisUnavailable {
                candidate_root_id: self.admission_root_id,
                axis,
                reason: match &av.provenance {
                    AxisProvenance::Unavailable { reason } => reason.clone(),
                    _ => "missing axis numeric value".into(),
                },
            }),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let axes_json = self.axes.values().map(AxisValue::to_json).collect();
        JsonValue::object(vec![
            (
                "admission_root_id",
                JsonValue::Str(self.admission_root_id.to_hex()),
            ),
            ("contract_id", JsonValue::Str(self.contract_id.to_hex())),
            (
                "realization_id",
                JsonValue::Str(self.realization_id.to_hex()),
            ),
            (
                "executable_digest",
                JsonValue::Str(self.executable_digest.to_hex()),
            ),
            ("executable_len", JsonValue::Uint(self.executable_len)),
            (
                "evidence_closure_digest",
                JsonValue::Str(self.evidence_closure_digest.to_hex()),
            ),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            ("structural_niche", self.structural_niche.to_json()),
            ("axes", JsonValue::Array(axes_json)),
        ])
    }
}

/// Compares two eligible candidates across an explicit list of comparable [`MetricAxis`] values.
///
/// Hard fail-closed rules:
/// 1. Refuses candidates from distinct [`CompatibilityPartitionKey`]s.
/// 2. Refuses any `Unavailable` axis or any axis violating `require_proved`.
/// 3. Refuses unit mismatches across the same axis.
/// 4. Refuses mismatched `representative_n` whenever comparing any `Proved` `CostAxisBound`-derived axis.
/// 5. Uses exact `u128` componentwise dominance (lower is better on every minimization axis).
pub fn compare_axis_pareto(
    a: &NicheCandidateEntry,
    b: &NicheCandidateEntry,
    axes: &[MetricAxis],
    require_proved: &BTreeMap<MetricAxis, bool>,
) -> Result<DominanceVerdict, RankingError> {
    if a.structural_niche.partition != b.structural_niche.partition {
        return Err(RankingError::IncompatibleComparison {
            left: a.structural_niche.partition.label(),
            right: b.structural_niche.partition.label(),
            reason: "cannot compare Pareto dominance across distinct compatibility partitions"
                .into(),
        });
    }
    if axes.is_empty() {
        return Err(RankingError::InvalidPolicy(
            "Pareto comparison requires at least one declared axis".into(),
        ));
    }

    let mut a_le_b = true;
    let mut b_le_a = true;
    let mut a_lt_b = false;
    let mut b_lt_a = false;

    for &axis in axes {
        let req_p = require_proved.get(&axis).copied().unwrap_or(false);
        let (va, pa) = a.require_axis_u128(axis, req_p)?;
        let (vb, pb) = b.require_axis_u128(axis, req_p)?;
        if pa.unit() != pb.unit() {
            return Err(RankingError::IncompatibleComparison {
                left: format!("{}({:?})", axis.as_str(), pa.unit()),
                right: format!("{}({:?})", axis.as_str(), pb.unit()),
                reason: "cannot compare mismatched measurement/proof units".into(),
            });
        }
        // Any `Proved` axis other than `ProvedCodeBytes` (constant binary size) is derived from
        // `CostAxisBound` evaluated at `proved_cost.representative_n`: comparing mismatched
        // `representative_n` values is apples-to-oranges and MUST fail closed.
        if axis != MetricAxis::ProvedCodeBytes
            && (pa.is_proved() || pb.is_proved())
            && a.proved_cost.representative_n != b.proved_cost.representative_n
        {
            return Err(RankingError::IncompatibleComparison {
                left: format!(
                    "{}(representative_n={})",
                    axis.as_str(),
                    a.proved_cost.representative_n
                ),
                right: format!(
                    "{}(representative_n={})",
                    axis.as_str(),
                    b.proved_cost.representative_n
                ),
                reason: "cannot compare proved CostAxisBound-derived axis across mismatched representative_n values".into(),
            });
        }
        if va < vb {
            a_lt_b = true;
            b_le_a = false;
        } else if va > vb {
            b_lt_a = true;
            a_le_b = false;
        }
    }

    Ok(if a_le_b && b_le_a {
        DominanceVerdict::Equal
    } else if a_le_b && a_lt_b {
        DominanceVerdict::Dominates
    } else if b_le_a && b_lt_a {
        DominanceVerdict::Dominated
    } else {
        DominanceVerdict::Incomparable
    })
}

/// Outcome of inserting an eligible candidate into [`CompatibilityMapElitesArchive`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NicheRecordOutcome {
    InsertedNewNicheCell,
    ReplacedDominatedCellElite,
    ReplacedSmallerCodeElite,
    RetainedInPopulationKeptExistingElite,
}

/// Per-partition archive and nondominated Pareto frontier summary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartitionFrontierReport {
    pub partition: CompatibilityPartitionKey,
    pub total_candidates: usize,
    pub niche_cells_populated: usize,
    pub proved_pareto_roots: Vec<AdmissionRootId>,
    pub objective_pareto_roots: Vec<AdmissionRootId>,
    pub composition_styles_present: BTreeSet<String>,
}

impl PartitionFrontierReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("partition", self.partition.to_json()),
            ("total_candidates", JsonValue::from(self.total_candidates)),
            (
                "niche_cells_populated",
                JsonValue::from(self.niche_cells_populated),
            ),
            (
                "proved_pareto_roots",
                JsonValue::Array(
                    self.proved_pareto_roots
                        .iter()
                        .map(|r| JsonValue::Str(r.to_hex()))
                        .collect(),
                ),
            ),
            (
                "objective_pareto_roots",
                JsonValue::Array(
                    self.objective_pareto_roots
                        .iter()
                        .map(|r| JsonValue::Str(r.to_hex()))
                        .collect(),
                ),
            ),
            (
                "composition_styles_present",
                JsonValue::Array(
                    self.composition_styles_present
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
        ])
    }
}

/// Compatibility-scoped MAP-Elites and Pareto archive for one `BehaviorId`.
///
/// Retains ALL verified eligible candidates (and their immutable proof/evidence digests)
/// across preference switches while maintaining per-structural-niche elites (e.g., separate
/// cells for `Modular` and `Fused` realizations) and strictly partition-isolated Pareto
/// frontiers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompatibilityMapElitesArchive {
    behavior_id: BehaviorId,
    all_retained: BTreeMap<AdmissionRootId, NicheCandidateEntry>,
    cells: BTreeMap<StructuralNicheKey, AdmissionRootId>,
    partitions: BTreeMap<CompatibilityPartitionKey, BTreeSet<AdmissionRootId>>,
}

impl CompatibilityMapElitesArchive {
    pub fn new(behavior_id: BehaviorId) -> Self {
        Self {
            behavior_id,
            all_retained: BTreeMap::new(),
            cells: BTreeMap::new(),
            partitions: BTreeMap::new(),
        }
    }

    pub const fn behavior_id(&self) -> BehaviorId {
        self.behavior_id
    }

    pub fn retained_len(&self) -> usize {
        self.all_retained.len()
    }

    pub fn cell_count(&self) -> usize {
        self.cells.len()
    }

    pub fn get_retained(&self, root_id: AdmissionRootId) -> Option<&NicheCandidateEntry> {
        self.all_retained.get(&root_id)
    }

    pub fn retained_candidates(&self) -> &BTreeMap<AdmissionRootId, NicheCandidateEntry> {
        &self.all_retained
    }

    pub fn niche_cells(&self) -> &BTreeMap<StructuralNicheKey, AdmissionRootId> {
        &self.cells
    }

    pub fn partitions(&self) -> &BTreeMap<CompatibilityPartitionKey, BTreeSet<AdmissionRootId>> {
        &self.partitions
    }

    /// Snapshot of every retained candidate's immutable proof identity.
    pub fn retained_proof_identities(&self) -> BTreeMap<AdmissionRootId, ImmutableProofIdentity> {
        self.all_retained
            .iter()
            .map(|(&rid, entry)| (rid, entry.proof_identity()))
            .collect()
    }

    /// Inserts an authoritatively eligible verified candidate into the archive.
    ///
    /// Preserves all retained candidates across structural niches and updates the MAP-Elites
    /// cell elite strictly via exact proved-bound dominance within that cell's compatibility
    /// partition.
    pub fn record_eligible(
        &mut self,
        entry: NicheCandidateEntry,
    ) -> Result<NicheRecordOutcome, RankingError> {
        if entry.structural_niche.partition.behavior_id != self.behavior_id {
            return Err(RankingError::InvalidCandidate(format!(
                "archive behavior_id {} != candidate behavior_id {}",
                self.behavior_id, entry.structural_niche.partition.behavior_id
            )));
        }
        for av in entry.axes.values() {
            av.validate()?;
        }

        let root_id = entry.admission_root_id;
        let niche_key = entry.structural_niche.clone();
        let partition = entry.structural_niche.partition.clone();

        // If already retained, verify immutable proof identity has NEVER drifted.
        if let Some(existing) = self.all_retained.get(&root_id)
            && existing.proof_identity() != entry.proof_identity()
        {
            return Err(RankingError::InvalidCandidate(format!(
                "immutable proof identity drift detected for retained root {root_id}"
            )));
        }

        let cell_outcome = match self.cells.get(&niche_key).copied() {
            None => {
                self.cells.insert(niche_key, root_id);
                NicheRecordOutcome::InsertedNewNicheCell
            }
            Some(existing_elite_id) if existing_elite_id == root_id => {
                NicheRecordOutcome::RetainedInPopulationKeptExistingElite
            }
            Some(existing_elite_id) => {
                let existing_elite = &self.all_retained[&existing_elite_id];
                match compare_proved_cost_profiles_over_range(
                    &entry.proved_cost,
                    &existing_elite.proved_cost,
                )? {
                    DominanceVerdict::Dominates => {
                        self.cells.insert(niche_key, root_id);
                        NicheRecordOutcome::ReplacedDominatedCellElite
                    }
                    DominanceVerdict::Equal
                        if entry.executable_len < existing_elite.executable_len =>
                    {
                        self.cells.insert(niche_key, root_id);
                        NicheRecordOutcome::ReplacedSmallerCodeElite
                    }
                    _ => NicheRecordOutcome::RetainedInPopulationKeptExistingElite,
                }
            }
        };

        self.all_retained.insert(root_id, entry);
        self.partitions
            .entry(partition)
            .or_default()
            .insert(root_id);
        Ok(cell_outcome)
    }

    /// Updates ONLY empirical (`Measured` / `Unavailable`) axes on retained candidates
    /// (for example after a preference switch with fresh host measurements), guaranteeing
    /// ZERO mutation to verified proof/evidence digests or `Proved` axes.
    pub fn refresh_empirical_axes(
        &mut self,
        updates: &BTreeMap<AdmissionRootId, BTreeMap<MetricAxis, AxisValue>>,
    ) -> Result<(), RankingError> {
        for (&root_id, new_axes) in updates {
            let entry = self.all_retained.get_mut(&root_id).ok_or_else(|| {
                RankingError::InvalidCandidate(format!(
                    "cannot refresh measurements for unknown unretained root {root_id}"
                ))
            })?;
            for (&axis, av) in new_axes {
                av.validate()?;
                if matches!(
                    axis,
                    MetricAxis::ProvedStepCost | MetricAxis::ProvedCodeBytes
                ) {
                    return Err(RankingError::InvalidMeasurement(format!(
                        "refusing empirical overwrite of proved axis '{}'",
                        axis.as_str()
                    )));
                }
                if entry
                    .axes
                    .get(&axis)
                    .is_some_and(|existing| existing.provenance.is_proved())
                {
                    // Never downgrade an already-proved axis to measured or unavailable.
                    continue;
                }
                if av.provenance.is_proved() {
                    return Err(RankingError::InvalidMeasurement(format!(
                        "cannot inject proved provenance via empirical measurement refresh for axis '{}'",
                        axis.as_str()
                    )));
                }
                entry.axes.insert(axis, av.clone());
            }
        }
        Ok(())
    }

    /// Computes the nondominated proved-cost Pareto frontier strictly within one
    /// [`CompatibilityPartitionKey`].
    pub fn proved_pareto_frontier_for_partition(
        &self,
        partition: &CompatibilityPartitionKey,
    ) -> Result<Vec<&NicheCandidateEntry>, RankingError> {
        let Some(root_ids) = self.partitions.get(partition) else {
            return Ok(Vec::new());
        };
        let list: Vec<&NicheCandidateEntry> = root_ids
            .iter()
            .filter_map(|rid| self.all_retained.get(rid))
            .collect();
        let mut frontier = Vec::new();
        for (i, cand) in list.iter().enumerate() {
            let mut dominated = false;
            for (j, other) in list.iter().enumerate() {
                if i == j {
                    continue;
                }
                if compare_proved_cost_profiles_over_range(&other.proved_cost, &cand.proved_cost)?
                    == DominanceVerdict::Dominates
                {
                    dominated = true;
                    break;
                }
            }
            if !dominated {
                frontier.push(*cand);
            }
        }
        frontier.sort_by_key(|c| c.admission_root_id);
        Ok(frontier)
    }

    /// Computes the nondominated multi-axis Pareto frontier strictly within one
    /// [`CompatibilityPartitionKey`] over `axes` (refusing unavailable or mismatched-unit axes).
    pub fn axis_pareto_frontier_for_partition(
        &self,
        partition: &CompatibilityPartitionKey,
        axes: &[MetricAxis],
        require_proved: &BTreeMap<MetricAxis, bool>,
        subset: Option<&BTreeSet<AdmissionRootId>>,
    ) -> Result<Vec<&NicheCandidateEntry>, RankingError> {
        let Some(root_ids) = self.partitions.get(partition) else {
            return Ok(Vec::new());
        };
        let list: Vec<&NicheCandidateEntry> = root_ids
            .iter()
            .filter(|rid| subset.is_none_or(|s| s.contains(rid)))
            .filter_map(|rid| self.all_retained.get(rid))
            .collect();
        // Validate every candidate has required axes available before computing pairwise dominance.
        for cand in &list {
            for &axis in axes {
                let req_p = require_proved.get(&axis).copied().unwrap_or(false);
                let _ = cand.require_axis_u128(axis, req_p)?;
            }
        }
        let mut frontier = Vec::new();
        for (i, cand) in list.iter().enumerate() {
            let mut dominated = false;
            for (j, other) in list.iter().enumerate() {
                if i == j {
                    continue;
                }
                if compare_axis_pareto(other, cand, axes, require_proved)?
                    == DominanceVerdict::Dominates
                {
                    dominated = true;
                    break;
                }
            }
            if !dominated {
                frontier.push(*cand);
            }
        }
        frontier.sort_by_key(|c| c.admission_root_id);
        Ok(frontier)
    }

    /// Computes the nondominated proved step-cost + code-bytes Pareto frontier at a specific
    /// `eval_n` strictly within one [`CompatibilityPartitionKey`], verifying `min_n <= eval_n <= max_n`
    /// for every candidate in `subset` rather than using `representative_n`.
    pub fn proved_step_cost_pareto_frontier_at_n(
        &self,
        partition: &CompatibilityPartitionKey,
        eval_n: u64,
        subset: Option<&BTreeSet<AdmissionRootId>>,
    ) -> Result<Vec<&NicheCandidateEntry>, RankingError> {
        let Some(root_ids) = self.partitions.get(partition) else {
            return Ok(Vec::new());
        };
        let list: Vec<&NicheCandidateEntry> = root_ids
            .iter()
            .filter(|rid| subset.is_none_or(|s| s.contains(rid)))
            .filter_map(|rid| self.all_retained.get(rid))
            .collect();

        let mut evaluated: Vec<(&NicheCandidateEntry, u128, u128)> = Vec::with_capacity(list.len());
        for cand in list {
            if eval_n < cand.proved_cost.min_n || eval_n > cand.proved_cost.max_n {
                return Err(RankingError::AxisUnavailable {
                    candidate_root_id: cand.admission_root_id,
                    axis: MetricAxis::ProvedStepCost,
                    reason: format!(
                        "eval_n ({eval_n}) outside candidate proved domain [{}..={}]",
                        cand.proved_cost.min_n, cand.proved_cost.max_n
                    ),
                });
            }
            let steps = cand
                .proved_cost
                .total_step_cost_u128(eval_n)
                .ok_or_else(|| RankingError::AxisUnavailable {
                    candidate_root_id: cand.admission_root_id,
                    axis: MetricAxis::ProvedStepCost,
                    reason: "candidate has no proved step cost axis".into(),
                })?;
            evaluated.push((cand, steps, u128::from(cand.executable_len)));
        }

        let mut frontier = Vec::new();
        for (i, (cand, c_steps, c_code)) in evaluated.iter().enumerate() {
            let mut dominated = false;
            for (j, (_, o_steps, o_code)) in evaluated.iter().enumerate() {
                if i == j {
                    continue;
                }
                if o_steps <= c_steps && o_code <= c_code && (o_steps < c_steps || o_code < c_code)
                {
                    dominated = true;
                    break;
                }
            }
            if !dominated {
                frontier.push(*cand);
            }
        }
        frontier.sort_by_key(|c| c.admission_root_id);
        Ok(frontier)
    }
}
