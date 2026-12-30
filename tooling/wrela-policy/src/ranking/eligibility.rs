//! Strict 2-stage compatibility-aware eligibility filtering (`AU-O2`, Design Contract F).
//!
//! Architecture:
//! - **Stage 1 (Cheap prefilter — untrusted):** [`ExperimentalCompatibilityIndex`] accelerates
//!   lookup via inverted posting lists and an optional [`ReverseEvidenceIndex`] snapshot,
//!   persisted strictly outside `.cas/`. It NEVER grants eligibility.
//! - **Stage 2 (Authoritative eligibility — Tier 0A backed):** [`evaluate_single_candidate_authoritative`]
//!   invokes real Tier 0A [`wrela_admit::evidence::validate_admission_root`] forward closure
//!   verification plus target/ABI/cost-model/SIMD/plan/resource checks, fail-closed residual
//!   assumption policy verification, and host measurement binding/freshness checks.
//!
//! Deleting or maliciously corrupting [`ExperimentalCompatibilityIndex`] loses ZERO verified
//! candidates and triggers automatic exhaustive Stage-2 fallback yielding bit-for-bit identical
//! eligibility verdicts.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use wrela_admit::cas::{
    HostCapabilities, NicheKey, TargetDescriptor, TargetId, atomic_write,
    reject_path_overlapping_cas,
};
use wrela_admit::evidence::{
    AdmissionRootId, AdmissionRootRecord, ClaimKind, ContractId, ContractRecord, EdgeKind,
    EvidenceError, EvidenceId, EvidenceObject, EvidenceStore, GoalSlot, GraphLimits,
    MemoryMode as EvidenceMemoryMode, PlanKind, RealizationId, RealizationRecord, RecordKind,
    SubjectKind, SubjectRef, TrustedBasis, ValidatedClosure, decode_object,
    validate_admission_root, verify_and_decode_object,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, Digest, Hasher, ct_eq_digest, hmac_sha256};

use crate::evidence_index::{InvalidationTrigger, ReverseEvidenceIndex};
use crate::ranking::niche::{
    AxisProvenance, AxisValue, CompatibilityPartitionKey, MetricAxis, NicheCandidateEntry,
    PROVED_ENERGY_AXIS_NAME, PROVED_LATENCY_AXIS_NAME, PROVED_PEAK_MEM_AXIS_NAME,
    ProvedCostProfile, StructuralNicheKey, compute_evidence_closure_digest,
    evidence_memory_mode_as_str, evidence_memory_mode_parse, evidence_memory_mode_to_cas,
    plan_kind_as_str, plan_kind_parse,
};
use crate::ranking::stats::{HeldOutEvaluationBundle, compute_held_out_pooled_mean};
use crate::ranking::{
    EXPERIMENTAL_INDEX_DOMAIN, EXPERIMENTAL_INDEX_SCHEMA_KIND, EXPERIMENTAL_INDEX_SCHEMA_VERSION,
    RankingError, check_allowed_object_keys, opt_digest_field, req_digest_field,
    validate_bounded_ranking_id,
};

pub const MEASUREMENT_DIGEST_DOMAIN: &str = "wrela.ranking.host_measurement.v1";
pub const INDEX_ROOTS_DIGEST_DOMAIN: &str = "wrela.ranking.index_roots.v1";
pub const EXPERIMENTAL_INDEX_HMAC_DOMAIN: &str = "wrela.ranking.experimental_index.hmac.v1";
pub const EXPERIMENTAL_INDEX_REV_DOMAIN: &str = "wrela.ranking.experimental_index.rev.v1";
pub const INDEX_FILENAME: &str = "compatibility_index.json";
pub const MAX_EXPERIMENTAL_INDEX_BYTES: usize = 32 * 1024 * 1024;

/// Freshness-tracked empirical host measurement bound cryptographically to one verified
/// realization and one host profile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostMeasurementEvidence {
    pub admission_root_id: AdmissionRootId,
    pub realization_id: RealizationId,
    pub executable_digest: Digest,
    pub host_profile_digest: Digest,
    pub measured_at_unix_secs: u64,
    pub measurement_epoch: u64,
    pub sample_count: u64,
    pub latency_ns: Option<u64>,
    pub peak_memory_bytes: Option<u64>,
    pub energy_uj: Option<u64>,
    pub held_out_evals: BTreeMap<MetricAxis, HeldOutEvaluationBundle>,
}

impl HostMeasurementEvidence {
    pub fn measurement_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(MEASUREMENT_DIGEST_DOMAIN);
        h.update(self.admission_root_id.as_bytes());
        h.update(self.realization_id.as_bytes());
        h.update(self.executable_digest.as_bytes());
        h.update(self.host_profile_digest.as_bytes());
        h.update(&self.measured_at_unix_secs.to_le_bytes());
        h.update(&self.measurement_epoch.to_le_bytes());
        h.update(&self.sample_count.to_le_bytes());
        for opt in [self.latency_ns, self.peak_memory_bytes, self.energy_uj] {
            match opt {
                Some(v) => {
                    h.update(&[1]);
                    h.update(&v.to_le_bytes());
                }
                None => h.update(&[0]),
            }
        }
        h.update(&(self.held_out_evals.len() as u64).to_le_bytes());
        for (axis, bundle) in &self.held_out_evals {
            h.update_len_prefixed(axis.as_str().as_bytes());
            h.update_len_prefixed(bundle.to_json().to_canonical_string().as_bytes());
        }
        h.finalize()
    }
}

/// Input candidate referencing an admitted root in `EvidenceStore` together with its declared
/// target descriptor, structural niche classification, domain range, and optional empirical
/// host measurement evidence.
///
/// Trust invariant: NO trust-critical claim (validity, quorum, plan soundness, residuals,
/// cost model, behavior_id, executable bytes) is trusted from this struct; Stage 2 always
/// loads and verifies them via Tier 0A `validate_admission_root`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateInput {
    pub admission_root_id: AdmissionRootId,
    pub target_descriptor: TargetDescriptor,
    pub niche: NicheKey,
    pub min_n: u64,
    pub max_n: u64,
    pub representative_n: u64,
    pub host_measurement: Option<HostMeasurementEvidence>,
}

/// Approval status for a single residual assumption digest declared in `AdmissionRootRecord`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResidualStatus {
    Approved {
        policy_ref: String,
        expires_at_unix_secs: Option<u64>,
    },
    DischargedBySupplier {
        supplier_evidence_id: EvidenceId,
    },
    ExplicitlyDenied {
        reason: String,
    },
    Unknown,
}

/// Fail-closed residual assumption approval policy.
///
/// Any unresolved assumption absent from `statuses` or marked [`ResidualStatus::Unknown`]
/// is rejected fail-closed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidualApprovalPolicy {
    pub policy_version: u32,
    pub statuses: BTreeMap<Digest, ResidualStatus>,
    pub require_zero_unresolved: bool,
}

impl Default for ResidualApprovalPolicy {
    fn default() -> Self {
        Self {
            policy_version: 1,
            statuses: BTreeMap::new(),
            require_zero_unresolved: false,
        }
    }
}

impl ResidualApprovalPolicy {
    pub fn approve(
        &mut self,
        assumption_digest: Digest,
        policy_ref: impl Into<String>,
        expires_at_unix_secs: Option<u64>,
    ) {
        self.statuses.insert(
            assumption_digest,
            ResidualStatus::Approved {
                policy_ref: policy_ref.into(),
                expires_at_unix_secs,
            },
        );
    }

    pub fn mark_discharged(&mut self, assumption_digest: Digest, supplier_evidence_id: EvidenceId) {
        self.statuses.insert(
            assumption_digest,
            ResidualStatus::DischargedBySupplier {
                supplier_evidence_id,
            },
        );
    }

    pub fn deny(&mut self, assumption_digest: Digest, reason: impl Into<String>) {
        self.statuses.insert(
            assumption_digest,
            ResidualStatus::ExplicitlyDenied {
                reason: reason.into(),
            },
        );
    }

    pub fn mark_unknown(&mut self, assumption_digest: Digest) {
        self.statuses
            .insert(assumption_digest, ResidualStatus::Unknown);
    }

    /// Cheap prefilter check for Stage 1 (only rejects unconditionally denied/unknown/expired
    /// residuals; leaves supplier-discharged residuals for Stage-2 closure verification).
    pub fn prefilter_assumption(
        &self,
        assumption_digest: Digest,
        now_unix_secs: u64,
    ) -> Result<(), IneligibilityReason> {
        if self.require_zero_unresolved {
            return Err(IneligibilityReason::DeniedResidualAssumption {
                assumption_digest,
                reason: "policy requires zero unresolved assumptions".into(),
            });
        }
        match self.statuses.get(&assumption_digest) {
            None | Some(ResidualStatus::Unknown) => {
                Err(IneligibilityReason::UnknownResidualAssumption { assumption_digest })
            }
            Some(ResidualStatus::ExplicitlyDenied { reason }) => {
                Err(IneligibilityReason::DeniedResidualAssumption {
                    assumption_digest,
                    reason: reason.clone(),
                })
            }
            Some(ResidualStatus::Approved {
                expires_at_unix_secs: Some(exp),
                ..
            }) if now_unix_secs > *exp => Err(IneligibilityReason::ExpiredResidualApproval {
                assumption_digest,
                expired_at_unix_secs: *exp,
                now_unix_secs,
            }),
            Some(ResidualStatus::Approved { .. } | ResidualStatus::DischargedBySupplier { .. }) => {
                Ok(())
            }
        }
    }

    /// Authoritative Stage-2 check verifying every residual assumption against `closure`,
    /// `root.goal_slots`, `contract_id`, and decoded `EvidenceRecord` / `ClaimRecord` in `store`.
    ///
    /// For [`ResidualStatus::DischargedBySupplier`], verifies ALL of:
    /// 1. `supplier_evidence_id` is in `closure.topological_evidence_order`.
    /// 2. `supplier_evidence_id` is bound to `GoalSlot::SupplierDischarge` on `root` (directly or
    ///    reachable via `EdgeKind::SupplierDischarge` premises under `GoalSlot::SupplierDischarge`).
    /// 3. Decoding `supplier_evidence_id` and its `ClaimRecord` from `store` succeeds with exact
    ///    content digests and yields `claim.kind == ClaimKind::SupplierDischarge`.
    /// 4. `claim.subjects` binds `contract_id`.
    /// 5. `claim` discharges this specific `assumption_digest` (via `conclusion_digest` or a
    ///    `role == "discharged_assumption"` subject) without circularly assuming it in
    ///    `claim.assumption_digests`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_assumption_authoritative(
        &self,
        assumption_digest: Digest,
        root: &AdmissionRootRecord,
        contract_id: ContractId,
        closure: &ValidatedClosure,
        store: &impl EvidenceStore,
        limits: &GraphLimits,
        now_unix_secs: u64,
    ) -> Result<(), IneligibilityReason> {
        self.prefilter_assumption(assumption_digest, now_unix_secs)?;
        let Some(ResidualStatus::DischargedBySupplier {
            supplier_evidence_id,
        }) = self.statuses.get(&assumption_digest)
        else {
            return Ok(());
        };
        let sup_eid = *supplier_evidence_id;
        let unverified = || IneligibilityReason::UnverifiedSupplierDischarge {
            assumption_digest,
            supplier_evidence_id: sup_eid,
        };

        if !closure.topological_evidence_order.contains(&sup_eid) {
            return Err(unverified());
        }

        // Verify `sup_eid` is bound to `GoalSlot::SupplierDischarge` on `root` (directly or via
        // `EdgeKind::SupplierDischarge` premise chain rooted at `GoalSlot::SupplierDischarge`).
        let Some(goal_sup_eid) = root
            .goal_slots
            .iter()
            .find(|g| g.slot == GoalSlot::SupplierDischarge)
            .map(|g| g.evidence_id)
        else {
            return Err(unverified());
        };

        let mut under_supplier_goal = goal_sup_eid == sup_eid;
        if !under_supplier_goal {
            let mut visited = BTreeSet::from([goal_sup_eid]);
            let mut queue = VecDeque::from([goal_sup_eid]);
            while let Some(cur) = queue.pop_front() {
                if visited.len() > limits.max_nodes {
                    return Err(unverified());
                }
                let Ok(Some(raw)) = store.load_object(cur.0) else {
                    return Err(unverified());
                };
                let Ok(EvidenceObject::Evidence(ev)) =
                    verify_and_decode_object(cur.0, RecordKind::Evidence, &raw, limits)
                else {
                    return Err(unverified());
                };
                for prem in &ev.premises {
                    if prem.edge_kind != EdgeKind::SupplierDischarge
                        || prem.expected_claim_kind != ClaimKind::SupplierDischarge
                    {
                        continue;
                    }
                    if prem.evidence_id == sup_eid {
                        under_supplier_goal = true;
                        break;
                    }
                    if visited.insert(prem.evidence_id) {
                        queue.push_back(prem.evidence_id);
                    }
                }
                if under_supplier_goal {
                    break;
                }
            }
        }
        if !under_supplier_goal {
            return Err(unverified());
        }

        // Load and verify-decode the EvidenceRecord and its ClaimRecord directly from `store`.
        let raw_ev = store
            .load_object(sup_eid.0)
            .ok()
            .flatten()
            .ok_or_else(unverified)?;
        let EvidenceObject::Evidence(ev) =
            verify_and_decode_object(sup_eid.0, RecordKind::Evidence, &raw_ev, limits)
                .map_err(|_| unverified())?
        else {
            return Err(unverified());
        };

        let raw_claim = store
            .load_object(ev.claim_id.0)
            .ok()
            .flatten()
            .ok_or_else(unverified)?;
        let EvidenceObject::Claim(claim) =
            verify_and_decode_object(ev.claim_id.0, RecordKind::Claim, &raw_claim, limits)
                .map_err(|_| unverified())?
        else {
            return Err(unverified());
        };

        if claim.kind != ClaimKind::SupplierDischarge {
            return Err(unverified());
        }

        let contract_subj = SubjectRef {
            role: "contract".into(),
            kind: SubjectKind::Contract,
            digest: contract_id.0,
        };
        if claim.subjects.binary_search(&contract_subj).is_err() {
            return Err(unverified());
        }

        // Reject circular self-discharge (a claim assuming `assumption_digest` cannot discharge it).
        if claim.assumption_digests.contains(&assumption_digest) {
            return Err(unverified());
        }

        // Verify the SupplierDischarge claim binds THIS specific assumption_digest so a discharge
        // for assumption A can never silently discharge assumption B.
        let binds_assumption = claim.conclusion_digest == assumption_digest
            || claim
                .subjects
                .iter()
                .any(|s| s.role == "discharged_assumption" && s.digest == assumption_digest);
        if !binds_assumption {
            return Err(unverified());
        }

        Ok(())
    }
}

/// Complete host, deployment, residual, and measurement-freshness eligibility context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostEligibilityContext {
    pub behavior_id: BehaviorId,
    pub host_profile_digest: Digest,
    pub host_capabilities: HostCapabilities,
    pub allowed_target_ids: Option<BTreeSet<TargetId>>,
    pub required_cost_model: Option<String>,
    pub allowed_memory_modes: Option<BTreeSet<EvidenceMemoryMode>>,
    pub allowed_plan_kinds: Option<BTreeSet<PlanKind>>,
    pub max_code_bytes: Option<u64>,
    pub max_mem_bytes: Option<u64>,
    pub available_workers: u32,
    pub residual_policy: ResidualApprovalPolicy,
    pub now_unix_secs: u64,
    pub max_measurement_age_secs: u64,
    pub max_clock_skew_secs: u64,
    pub enforce_attached_measurement_freshness: bool,
    pub required_axes: BTreeSet<MetricAxis>,
    pub min_measurement_epoch: Option<u64>,
}

impl HostEligibilityContext {
    pub fn new(
        behavior_id: BehaviorId,
        host_profile_digest: Digest,
        host_capabilities: HostCapabilities,
        now_unix_secs: u64,
    ) -> Self {
        Self {
            behavior_id,
            host_profile_digest,
            host_capabilities,
            allowed_target_ids: None,
            required_cost_model: None,
            allowed_memory_modes: None,
            allowed_plan_kinds: None,
            max_code_bytes: None,
            max_mem_bytes: None,
            available_workers: 1,
            residual_policy: ResidualApprovalPolicy::default(),
            now_unix_secs,
            max_measurement_age_secs: 600,
            max_clock_skew_secs: 5,
            enforce_attached_measurement_freshness: true,
            required_axes: BTreeSet::new(),
            min_measurement_epoch: None,
        }
    }

    /// Clean bridge to `AU-O1` [`crate::search::EligibilityFilter`] for search-feed callers.
    pub fn to_search_eligibility_filter(
        &self,
        core_kernel_id: Option<CoreKernelId>,
    ) -> crate::search::EligibilityFilter {
        let target_id = self
            .allowed_target_ids
            .as_ref()
            .filter(|s| s.len() == 1)
            .and_then(|s| s.iter().next().copied());
        let memory_mode = self
            .allowed_memory_modes
            .as_ref()
            .filter(|s| s.len() == 1)
            .and_then(|s| s.iter().next().copied())
            .map(evidence_memory_mode_to_cas);
        let plan_kind = self
            .allowed_plan_kinds
            .as_ref()
            .filter(|s| s.len() == 1)
            .and_then(|s| s.iter().next().copied())
            .map(|k| plan_kind_as_str(k).to_string());
        crate::search::EligibilityFilter {
            target_id,
            memory_mode,
            plan_kind,
            cost_model: self.required_cost_model.clone(),
            required_core_kernel_id: core_kernel_id,
            max_code_bytes: self.max_code_bytes,
            host_supported_features: Some(self.host_capabilities.supported_features.clone()),
        }
    }
}

/// Structured, fail-closed reason why a candidate failed eligibility.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IneligibilityReason {
    EvidenceClosureInvalid {
        detail: String,
    },
    IncompletePlanClosure {
        detail: String,
    },
    RefutationRootNotExecutable,
    BehaviorMismatch {
        expected: BehaviorId,
        actual: BehaviorId,
    },
    UnrecognizedTarget {
        detail: String,
    },
    TargetDescriptorDigestMismatch {
        expected: Digest,
        actual: Digest,
    },
    IncompatibleTarget {
        target_id: TargetId,
        detail: String,
    },
    IncompatibleAbi {
        abi: String,
    },
    IncompatibleCostModel {
        expected: String,
        actual: String,
    },
    UnsupportedSimdFeature {
        feature: String,
        isa_profile: String,
    },
    MissingEngineFeature {
        feature: String,
        isa_profile: String,
    },
    IncompatibleMemoryMode {
        mode: String,
    },
    IncompatibleObsModel {
        obs_model: String,
    },
    IncompatiblePlanKind {
        plan_kind: String,
    },
    InsufficientWorkers {
        required: u32,
        available: u32,
    },
    ResourceLimitExceeded {
        resource: String,
        actual: u64,
        limit: u64,
    },
    UnknownResidualAssumption {
        assumption_digest: Digest,
    },
    DeniedResidualAssumption {
        assumption_digest: Digest,
        reason: String,
    },
    ExpiredResidualApproval {
        assumption_digest: Digest,
        expired_at_unix_secs: u64,
        now_unix_secs: u64,
    },
    UnverifiedSupplierDischarge {
        assumption_digest: Digest,
        supplier_evidence_id: EvidenceId,
    },
    StaleHostEvidence {
        measured_at_unix_secs: u64,
        now_unix_secs: u64,
        age_secs: u64,
        max_age_secs: u64,
    },
    FutureHostEvidence {
        measured_at_unix_secs: u64,
        now_unix_secs: u64,
        max_skew_secs: u64,
    },
    StaleMeasurementEpoch {
        measurement_epoch: u64,
        required_min_epoch: u64,
    },
    HostMeasurementBindingMismatch {
        field: String,
    },
    RequiredAxisUnavailable {
        axis: MetricAxis,
        reason: String,
    },
    InvalidCandidateMetadata {
        detail: String,
    },
}

impl IneligibilityReason {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::EvidenceClosureInvalid { .. } => "EvidenceClosureInvalid",
            Self::IncompletePlanClosure { .. } => "IncompletePlanClosure",
            Self::RefutationRootNotExecutable => "RefutationRootNotExecutable",
            Self::BehaviorMismatch { .. } => "BehaviorMismatch",
            Self::UnrecognizedTarget { .. } => "UnrecognizedTarget",
            Self::TargetDescriptorDigestMismatch { .. } => "TargetDescriptorDigestMismatch",
            Self::IncompatibleTarget { .. } => "IncompatibleTarget",
            Self::IncompatibleAbi { .. } => "IncompatibleAbi",
            Self::IncompatibleCostModel { .. } => "IncompatibleCostModel",
            Self::UnsupportedSimdFeature { .. } => "UnsupportedSimdFeature",
            Self::MissingEngineFeature { .. } => "MissingEngineFeature",
            Self::IncompatibleMemoryMode { .. } => "IncompatibleMemoryMode",
            Self::IncompatibleObsModel { .. } => "IncompatibleObsModel",
            Self::IncompatiblePlanKind { .. } => "IncompatiblePlanKind",
            Self::InsufficientWorkers { .. } => "InsufficientWorkers",
            Self::ResourceLimitExceeded { .. } => "ResourceLimitExceeded",
            Self::UnknownResidualAssumption { .. } => "UnknownResidualAssumption",
            Self::DeniedResidualAssumption { .. } => "DeniedResidualAssumption",
            Self::ExpiredResidualApproval { .. } => "ExpiredResidualApproval",
            Self::UnverifiedSupplierDischarge { .. } => "UnverifiedSupplierDischarge",
            Self::StaleHostEvidence { .. } => "StaleHostEvidence",
            Self::FutureHostEvidence { .. } => "FutureHostEvidence",
            Self::StaleMeasurementEpoch { .. } => "StaleMeasurementEpoch",
            Self::HostMeasurementBindingMismatch { .. } => "HostMeasurementBindingMismatch",
            Self::RequiredAxisUnavailable { .. } => "RequiredAxisUnavailable",
            Self::InvalidCandidateMetadata { .. } => "InvalidCandidateMetadata",
        }
    }

    pub const fn boundary(&self) -> &'static str {
        match self {
            Self::EvidenceClosureInvalid { .. } | Self::RefutationRootNotExecutable => {
                "evidence_closure"
            }
            Self::IncompletePlanClosure { .. } => "plan_closure",
            Self::BehaviorMismatch { .. } | Self::InvalidCandidateMetadata { .. } => {
                "contract_binding"
            }
            Self::UnrecognizedTarget { .. }
            | Self::TargetDescriptorDigestMismatch { .. }
            | Self::IncompatibleTarget { .. }
            | Self::IncompatibleAbi { .. }
            | Self::IncompatibleCostModel { .. }
            | Self::IncompatibleMemoryMode { .. }
            | Self::IncompatibleObsModel { .. }
            | Self::IncompatiblePlanKind { .. } => "target_compatibility",
            Self::UnsupportedSimdFeature { .. } | Self::MissingEngineFeature { .. } => {
                "simd_and_features"
            }
            Self::InsufficientWorkers { .. } | Self::ResourceLimitExceeded { .. } => {
                "resource_limits"
            }
            Self::UnknownResidualAssumption { .. }
            | Self::DeniedResidualAssumption { .. }
            | Self::ExpiredResidualApproval { .. }
            | Self::UnverifiedSupplierDischarge { .. } => "residual_policy",
            Self::StaleHostEvidence { .. }
            | Self::FutureHostEvidence { .. }
            | Self::StaleMeasurementEpoch { .. }
            | Self::HostMeasurementBindingMismatch { .. } => "host_evidence_freshness",
            Self::RequiredAxisUnavailable { .. } => "axis_availability",
        }
    }
}

impl fmt::Display for IneligibilityReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EvidenceClosureInvalid { detail } => {
                write!(f, "Tier 0A evidence closure invalid: {detail}")
            }
            Self::IncompletePlanClosure { detail } => {
                write!(f, "incomplete plan closure: {detail}")
            }
            Self::RefutationRootNotExecutable => {
                f.write_str("refutation admission root is not an executable candidate")
            }
            Self::BehaviorMismatch { expected, actual } => {
                write!(
                    f,
                    "behavior_id mismatch: expected {expected}, found {actual}"
                )
            }
            Self::UnrecognizedTarget { detail } => write!(f, "unrecognized target: {detail}"),
            Self::TargetDescriptorDigestMismatch { expected, actual } => {
                write!(
                    f,
                    "target_descriptor_digest mismatch: root={expected}, descriptor={actual}"
                )
            }
            Self::IncompatibleTarget { target_id, detail } => {
                write!(f, "incompatible target {target_id}: {detail}")
            }
            Self::IncompatibleAbi { abi } => {
                write!(f, "host does not support guest_abi '{abi}'")
            }
            Self::IncompatibleCostModel { expected, actual } => {
                write!(
                    f,
                    "incompatible cost_model: expected '{expected}', found '{actual}'"
                )
            }
            Self::UnsupportedSimdFeature {
                feature,
                isa_profile,
            } => write!(
                f,
                "unsupported mandatory SIMD feature '{feature}' for isa_profile '{isa_profile}'"
            ),
            Self::MissingEngineFeature {
                feature,
                isa_profile,
            } => write!(
                f,
                "host missing required engine feature '{feature}' for isa_profile '{isa_profile}'"
            ),
            Self::IncompatibleMemoryMode { mode } => {
                write!(f, "incompatible memory_mode '{mode}'")
            }
            Self::IncompatibleObsModel { obs_model } => {
                write!(f, "host does not support obs_model '{obs_model}'")
            }
            Self::IncompatiblePlanKind { plan_kind } => {
                write!(f, "incompatible plan_kind '{plan_kind}'")
            }
            Self::InsufficientWorkers {
                required,
                available,
            } => write!(
                f,
                "plan requires at least {required} worker(s), host has {available}"
            ),
            Self::ResourceLimitExceeded {
                resource,
                actual,
                limit,
            } => write!(f, "{resource} ({actual}) exceeds limit ({limit})"),
            Self::UnknownResidualAssumption { assumption_digest } => {
                write!(
                    f,
                    "unknown residual assumption {assumption_digest} rejected fail-closed"
                )
            }
            Self::DeniedResidualAssumption {
                assumption_digest,
                reason,
            } => write!(
                f,
                "residual assumption {assumption_digest} explicitly denied: {reason}"
            ),
            Self::ExpiredResidualApproval {
                assumption_digest,
                expired_at_unix_secs,
                now_unix_secs,
            } => write!(
                f,
                "residual approval for {assumption_digest} expired at {expired_at_unix_secs} (now={now_unix_secs})"
            ),
            Self::UnverifiedSupplierDischarge {
                assumption_digest,
                supplier_evidence_id,
            } => write!(
                f,
                "residual assumption {assumption_digest} claims supplier discharge {supplier_evidence_id} absent from validated closure"
            ),
            Self::StaleHostEvidence {
                measured_at_unix_secs,
                now_unix_secs,
                age_secs,
                max_age_secs,
            } => write!(
                f,
                "stale host measurement evidence: measured_at={measured_at_unix_secs}, now={now_unix_secs}, age={age_secs}s > max_age={max_age_secs}s"
            ),
            Self::FutureHostEvidence {
                measured_at_unix_secs,
                now_unix_secs,
                max_skew_secs,
            } => write!(
                f,
                "host measurement timestamp {measured_at_unix_secs} exceeds now={now_unix_secs} + max_skew={max_skew_secs}s"
            ),
            Self::StaleMeasurementEpoch {
                measurement_epoch,
                required_min_epoch,
            } => write!(
                f,
                "host measurement epoch {measurement_epoch} predates required policy epoch {required_min_epoch}"
            ),
            Self::HostMeasurementBindingMismatch { field } => {
                write!(
                    f,
                    "host measurement cryptographic binding mismatch on '{field}'"
                )
            }
            Self::RequiredAxisUnavailable { axis, reason } => {
                write!(f, "required axis '{}' unavailable: {reason}", axis.as_str())
            }
            Self::InvalidCandidateMetadata { detail } => {
                write!(f, "invalid candidate metadata: {detail}")
            }
        }
    }
}

/// Authoritatively rejected candidate with rejection stage and diagnostic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IneligibleCandidate {
    pub admission_root_id: AdmissionRootId,
    pub rejected_at_stage: &'static str,
    pub reason: IneligibilityReason,
}

impl IneligibleCandidate {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "admission_root_id",
                JsonValue::Str(self.admission_root_id.to_hex()),
            ),
            ("rejected_at_stage", JsonValue::from(self.rejected_at_stage)),
            ("boundary", JsonValue::from(self.reason.boundary())),
            ("code", JsonValue::from(self.reason.code())),
            ("detail", JsonValue::Str(self.reason.to_string())),
        ])
    }
}

/// Authoritatively eligible candidate verified by real Tier 0A closure validation and all host/policy checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EligibleCandidate {
    pub entry: NicheCandidateEntry,
    pub closure: ValidatedClosure,
    pub held_out_evals: BTreeMap<MetricAxis, HeldOutEvaluationBundle>,
    pub measurement_epoch: Option<u64>,
}

/// Mode actually executed during eligibility evaluation (explicitly audited; never hidden).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LookupMode {
    IndexedPrefilterVerified,
    ExhaustiveDirect,
    ExhaustiveFallbackNoIndex,
    ExhaustiveFallbackCorruptIndex { reason: String },
}

impl LookupMode {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::IndexedPrefilterVerified => "indexed_prefilter_verified",
            Self::ExhaustiveDirect => "exhaustive_direct",
            Self::ExhaustiveFallbackNoIndex => "exhaustive_fallback_no_index",
            Self::ExhaustiveFallbackCorruptIndex { .. } => "exhaustive_fallback_corrupt_index",
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::ExhaustiveFallbackCorruptIndex { reason } => JsonValue::object(vec![
                ("mode", JsonValue::from(self.as_str())),
                ("fallback_reason", JsonValue::from(reason.as_str())),
            ]),
            _ => JsonValue::object(vec![("mode", JsonValue::from(self.as_str()))]),
        }
    }
}

/// Telemetry counters proving strict 2-stage prefilter separation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct PrefilterStats {
    pub total_candidates: usize,
    pub prefilter_pruned_count: usize,
    pub prefilter_survivors: usize,
    pub stage2_tier0a_validations_run: usize,
    pub eligible_count: usize,
    pub stage2_rejected_count: usize,
}

impl PrefilterStats {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("total_candidates", JsonValue::from(self.total_candidates)),
            (
                "prefilter_pruned_count",
                JsonValue::from(self.prefilter_pruned_count),
            ),
            (
                "prefilter_survivors",
                JsonValue::from(self.prefilter_survivors),
            ),
            (
                "stage2_tier0a_validations_run",
                JsonValue::from(self.stage2_tier0a_validations_run),
            ),
            ("eligible_count", JsonValue::from(self.eligible_count)),
            (
                "stage2_rejected_count",
                JsonValue::from(self.stage2_rejected_count),
            ),
        ])
    }
}

/// Full eligibility report separating eligible candidates, structured rejections, lookup mode,
/// and 2-stage prefilter statistics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EligibilityReport {
    pub lookup_mode: LookupMode,
    pub stats: PrefilterStats,
    pub eligible: Vec<EligibleCandidate>,
    pub rejected: Vec<IneligibleCandidate>,
}

/// Result of verifying exact 1-to-1 parity between indexed lookup and exhaustive filtering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParityCheckReport {
    pub indexed_report: EligibilityReport,
    pub exhaustive_report: EligibilityReport,
    pub exact_eligible_parity: bool,
    pub prefilter_pruned_count: usize,
    pub tier0a_validations_saved: usize,
}

fn is_simd_feature(feat: &str) -> bool {
    matches!(feat, "simd128" | "rvv128")
}

fn classify_tier0a_error(err: &EvidenceError) -> IneligibilityReason {
    match err {
        EvidenceError::MissingGoalSlot(_, GoalSlot::PlanSoundness)
        | EvidenceError::MissingObject(_, RecordKind::Realization)
        | EvidenceError::MissingObject(_, RecordKind::Evidence)
        | EvidenceError::PremiseClaimKindMismatch(..)
        | EvidenceError::PremiseClaimIdMismatch(..)
        | EvidenceError::PremiseSubjectMismatch(..) => IneligibilityReason::IncompletePlanClosure {
            detail: err.to_string(),
        },
        other => IneligibilityReason::EvidenceClosureInvalid {
            detail: other.to_string(),
        },
    }
}

#[allow(clippy::too_many_arguments)]
fn check_target_and_plan_compatibility(
    target_desc: &TargetDescriptor,
    root_cost_model: &str,
    plan_kind: PlanKind,
    plan_memory_mode: EvidenceMemoryMode,
    worker_min: u32,
    executable_len: u64,
    shared_pages: Option<u32>,
    ctx: &HostEligibilityContext,
) -> Result<(), IneligibilityReason> {
    target_desc
        .validate_registered_target()
        .map_err(|detail| IneligibilityReason::UnrecognizedTarget { detail })?;

    let target_id = target_desc.target_id();
    if let Some(ref allowed) = ctx.allowed_target_ids
        && !allowed.contains(&target_id)
    {
        return Err(IneligibilityReason::IncompatibleTarget {
            target_id,
            detail: format!(
                "target '{}' ({target_id}) is not in allowed_target_ids",
                target_desc.isa_profile
            ),
        });
    }
    if !ctx
        .host_capabilities
        .supported_arches
        .contains(&target_desc.target_arch)
    {
        return Err(IneligibilityReason::IncompatibleTarget {
            target_id,
            detail: format!(
                "host does not support target_arch '{}'",
                target_desc.target_arch
            ),
        });
    }
    if !ctx
        .host_capabilities
        .supported_abis
        .contains(&target_desc.guest_abi)
    {
        return Err(IneligibilityReason::IncompatibleAbi {
            abi: target_desc.guest_abi.clone(),
        });
    }
    if root_cost_model != target_desc.cost_model {
        return Err(IneligibilityReason::IncompatibleCostModel {
            expected: target_desc.cost_model.clone(),
            actual: root_cost_model.to_string(),
        });
    }
    if let Some(ref req_cm) = ctx.required_cost_model
        && root_cost_model != req_cm
    {
        return Err(IneligibilityReason::IncompatibleCostModel {
            expected: req_cm.clone(),
            actual: root_cost_model.to_string(),
        });
    }
    // Check mandatory ISA / SIMD features BEFORE obs_model so unsupported SIMD reports
    // `UnsupportedSimdFeature` specifically rather than generic obs-model mismatch.
    for feat in &target_desc.required_engine_features {
        if !ctx.host_capabilities.supported_features.contains(feat) {
            if is_simd_feature(feat) {
                return Err(IneligibilityReason::UnsupportedSimdFeature {
                    feature: feat.clone(),
                    isa_profile: target_desc.isa_profile.clone(),
                });
            }
            return Err(IneligibilityReason::MissingEngineFeature {
                feature: feat.clone(),
                isa_profile: target_desc.isa_profile.clone(),
            });
        }
    }

    let expected_ev_mm = match target_desc.memory_mode {
        wrela_admit::cas::MemoryMode::Private => EvidenceMemoryMode::Private,
        wrela_admit::cas::MemoryMode::SharedRegions => EvidenceMemoryMode::SharedRegions,
    };
    if plan_memory_mode != expected_ev_mm {
        return Err(IneligibilityReason::IncompatibleMemoryMode {
            mode: format!(
                "plan memory_mode '{}' disagrees with target memory_mode '{}'",
                evidence_memory_mode_as_str(plan_memory_mode),
                target_desc.memory_mode.as_str()
            ),
        });
    }
    if !ctx
        .host_capabilities
        .supported_memory_modes
        .contains(evidence_memory_mode_as_str(plan_memory_mode))
    {
        return Err(IneligibilityReason::IncompatibleMemoryMode {
            mode: evidence_memory_mode_as_str(plan_memory_mode).to_string(),
        });
    }
    if let Some(ref allowed_mm) = ctx.allowed_memory_modes
        && !allowed_mm.contains(&plan_memory_mode)
    {
        return Err(IneligibilityReason::IncompatibleMemoryMode {
            mode: evidence_memory_mode_as_str(plan_memory_mode).to_string(),
        });
    }

    if !ctx
        .host_capabilities
        .supported_obs_models
        .contains(&target_desc.obs_model)
    {
        return Err(IneligibilityReason::IncompatibleObsModel {
            obs_model: target_desc.obs_model.clone(),
        });
    }

    let pk_str = plan_kind_as_str(plan_kind);
    target_desc
        .validate_requested_plan_kind(Some(pk_str))
        .map_err(|_| IneligibilityReason::IncompatiblePlanKind {
            plan_kind: pk_str.to_string(),
        })?;
    if let Some(ref allowed_pk) = ctx.allowed_plan_kinds
        && !allowed_pk.contains(&plan_kind)
    {
        return Err(IneligibilityReason::IncompatiblePlanKind {
            plan_kind: pk_str.to_string(),
        });
    }

    let eff_workers = match ctx.host_capabilities.max_workers {
        Some(hw) => ctx.available_workers.min(hw),
        None => ctx.available_workers,
    };
    if worker_min > eff_workers {
        return Err(IneligibilityReason::InsufficientWorkers {
            required: worker_min,
            available: eff_workers,
        });
    }

    if executable_len == 0 || executable_len > target_desc.max_code_bytes {
        return Err(IneligibilityReason::ResourceLimitExceeded {
            resource: "target_max_code_bytes".into(),
            actual: executable_len,
            limit: target_desc.max_code_bytes,
        });
    }
    if let Some(max_code) = ctx.max_code_bytes
        && executable_len > max_code
    {
        return Err(IneligibilityReason::ResourceLimitExceeded {
            resource: "host_max_code_bytes".into(),
            actual: executable_len,
            limit: max_code,
        });
    }

    let min_req_mem = if plan_memory_mode == EvidenceMemoryMode::SharedRegions {
        shared_pages
            .map(|p| u64::from(p).saturating_mul(65_536))
            .unwrap_or(target_desc.max_mem_bytes)
            .max(target_desc.max_mem_bytes)
    } else {
        target_desc
            .max_mem_bytes
            .saturating_mul(u64::from(worker_min.max(1)))
    };
    let eff_mem_limit = match (ctx.max_mem_bytes, ctx.host_capabilities.max_mem_bytes) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(a), None) | (None, Some(a)) => Some(a),
        (None, None) => None,
    };
    if let Some(limit) = eff_mem_limit
        && min_req_mem > limit
    {
        return Err(IneligibilityReason::ResourceLimitExceeded {
            resource: "max_mem_bytes".into(),
            actual: min_req_mem,
            limit,
        });
    }

    Ok(())
}

/// Authoritative Stage-2 eligibility check for a single candidate backed by real Tier 0A
/// [`validate_admission_root`].
pub fn evaluate_single_candidate_authoritative(
    store: &impl EvidenceStore,
    candidate: &CandidateInput,
    ctx: &HostEligibilityContext,
    basis: &TrustedBasis,
    limits: &GraphLimits,
) -> Result<EligibleCandidate, IneligibleCandidate> {
    let rid = candidate.admission_root_id;
    let fail = |reason: IneligibilityReason| IneligibleCandidate {
        admission_root_id: rid,
        rejected_at_stage: "stage2_authoritative",
        reason,
    };

    // 1. Real Tier 0A forward closure validation (6/6 sandboxed quorum, CoreKernelId,
    //    authenticated HMAC .olean TargetConeId, DAG acyclicity, plan soundness, premises).
    let closure = validate_admission_root(store, rid, limits, basis)
        .map_err(|e| fail(classify_tier0a_error(&e)))?;

    let Some(realization_id) = closure.realization_id else {
        return Err(fail(IneligibilityReason::RefutationRootNotExecutable));
    };
    let Some(contract_id) = closure.contract_id else {
        return Err(fail(IneligibilityReason::EvidenceClosureInvalid {
            detail: "validated closure missing contract_id".into(),
        }));
    };

    // 2. Decode verified AdmissionRootRecord, ContractRecord, and RealizationRecord from store.
    let load_obj = |id: Digest, kind: RecordKind| -> Result<EvidenceObject, IneligibleCandidate> {
        let raw = store
            .load_object(id)
            .map_err(|s| {
                fail(IneligibilityReason::EvidenceClosureInvalid {
                    detail: format!("store io error loading {id}: {s}"),
                })
            })?
            .ok_or_else(|| {
                fail(IneligibilityReason::EvidenceClosureInvalid {
                    detail: format!("missing {kind:?} object {id}"),
                })
            })?;
        decode_object(&raw, limits).map_err(|e| fail(classify_tier0a_error(&e)))
    };

    let EvidenceObject::AdmissionRoot(root) = load_obj(rid.0, RecordKind::AdmissionRoot)? else {
        return Err(fail(IneligibilityReason::EvidenceClosureInvalid {
            detail: "unexpected object kind for AdmissionRootId".into(),
        }));
    };
    let EvidenceObject::Contract(contract) = load_obj(contract_id.0, RecordKind::Contract)? else {
        return Err(fail(IneligibilityReason::EvidenceClosureInvalid {
            detail: "unexpected object kind for ContractId".into(),
        }));
    };
    let EvidenceObject::Realization(real) = load_obj(realization_id.0, RecordKind::Realization)?
    else {
        return Err(fail(IneligibilityReason::EvidenceClosureInvalid {
            detail: "unexpected object kind for RealizationId".into(),
        }));
    };

    // 3. Verify behavior binding.
    if contract.behavior_id != ctx.behavior_id {
        return Err(fail(IneligibilityReason::BehaviorMismatch {
            expected: ctx.behavior_id,
            actual: contract.behavior_id,
        }));
    }

    // 4. Verify TargetDescriptor digest binding against AdmissionRootRecord.
    let desc_digest = candidate.target_descriptor.target_id().digest();
    if root.target_descriptor_digest != desc_digest {
        return Err(fail(IneligibilityReason::TargetDescriptorDigestMismatch {
            expected: root.target_descriptor_digest,
            actual: desc_digest,
        }));
    }

    // 5. Verify target, ABI, cost model, mandatory SIMD/ISA features, memory mode, plan, resources.
    let shared_pages = real
        .structural_plan
        .region_contract
        .as_ref()
        .map(|rc| rc.shared_pages);
    check_target_and_plan_compatibility(
        &candidate.target_descriptor,
        &root.cost_model,
        real.structural_plan.kind,
        real.structural_plan.memory_mode,
        real.structural_plan.worker_min,
        real.executable_len,
        shared_pages,
        ctx,
    )
    .map_err(fail)?;

    // 6. Verify every unresolved residual assumption fail-closed against ResidualApprovalPolicy.
    for &assumption in &root.unresolved_assumptions {
        ctx.residual_policy
            .verify_assumption_authoritative(
                assumption,
                &root,
                contract_id,
                &closure,
                store,
                limits,
                ctx.now_unix_secs,
            )
            .map_err(fail)?;
    }

    // 7. Build ProvedCostProfile directly from verified AdmissionRootRecord + RealizationRecord.
    let cost_ev_id = root
        .goal_slots
        .iter()
        .find(|g| g.slot == GoalSlot::CostBound)
        .map(|g| g.evidence_id)
        .ok_or_else(|| {
            fail(IneligibilityReason::EvidenceClosureInvalid {
                detail: "AdmissionRoot missing CostBound goal slot".into(),
            })
        })?;
    let ref_ev_id = root
        .goal_slots
        .iter()
        .find(|g| g.slot == GoalSlot::Refinement)
        .map(|g| g.evidence_id)
        .ok_or_else(|| {
            fail(IneligibilityReason::EvidenceClosureInvalid {
                detail: "AdmissionRoot missing Refinement goal slot".into(),
            })
        })?;

    let proved_cost = ProvedCostProfile::new(
        root.cost_model.clone(),
        root.cost_axes.clone(),
        candidate.min_n,
        candidate.max_n,
        candidate.representative_n,
        real.executable_len,
        cost_ev_id,
    )
    .map_err(|e| {
        fail(IneligibilityReason::InvalidCandidateMetadata {
            detail: e.to_string(),
        })
    })?;

    // 8. Validate HostMeasurementEvidence (binding, freshness window, clock skew, epoch,
    //    and exact held-out bundle axis/unit/scalar consistency).
    let mut validated_measurement: Option<&HostMeasurementEvidence> = None;
    let mut held_out_pooled: BTreeMap<MetricAxis, (u64, u64)> = BTreeMap::new();
    if let Some(ref m) = candidate.host_measurement {
        if m.admission_root_id != rid {
            return Err(fail(IneligibilityReason::HostMeasurementBindingMismatch {
                field: "admission_root_id".into(),
            }));
        }
        if m.realization_id != realization_id {
            return Err(fail(IneligibilityReason::HostMeasurementBindingMismatch {
                field: "realization_id".into(),
            }));
        }
        if m.executable_digest != real.executable_digest {
            return Err(fail(IneligibilityReason::HostMeasurementBindingMismatch {
                field: "executable_digest".into(),
            }));
        }
        if m.host_profile_digest != ctx.host_profile_digest {
            return Err(fail(IneligibilityReason::HostMeasurementBindingMismatch {
                field: "host_profile_digest".into(),
            }));
        }
        if m.sample_count == 0 {
            return Err(fail(IneligibilityReason::InvalidCandidateMetadata {
                detail: "host measurement sample_count must be >= 1".into(),
            }));
        }
        if m.measured_at_unix_secs > ctx.now_unix_secs.saturating_add(ctx.max_clock_skew_secs) {
            return Err(fail(IneligibilityReason::FutureHostEvidence {
                measured_at_unix_secs: m.measured_at_unix_secs,
                now_unix_secs: ctx.now_unix_secs,
                max_skew_secs: ctx.max_clock_skew_secs,
            }));
        }
        let age_secs = ctx.now_unix_secs.saturating_sub(m.measured_at_unix_secs);
        if ctx.enforce_attached_measurement_freshness && age_secs > ctx.max_measurement_age_secs {
            return Err(fail(IneligibilityReason::StaleHostEvidence {
                measured_at_unix_secs: m.measured_at_unix_secs,
                now_unix_secs: ctx.now_unix_secs,
                age_secs,
                max_age_secs: ctx.max_measurement_age_secs,
            }));
        }
        if let Some(min_epoch) = ctx.min_measurement_epoch
            && m.measurement_epoch < min_epoch
        {
            return Err(fail(IneligibilityReason::StaleMeasurementEpoch {
                measurement_epoch: m.measurement_epoch,
                required_min_epoch: min_epoch,
            }));
        }
        for (&key_axis, bundle) in &m.held_out_evals {
            if !matches!(
                key_axis,
                MetricAxis::LatencyNs | MetricAxis::PeakMemoryBytes | MetricAxis::EnergyMicroJoules
            ) {
                return Err(fail(IneligibilityReason::HostMeasurementBindingMismatch {
                    field: format!(
                        "held_out_evals[{}] is not an empirical physical metric axis",
                        key_axis.as_str()
                    ),
                }));
            }
            if bundle.axis != key_axis {
                return Err(fail(IneligibilityReason::HostMeasurementBindingMismatch {
                    field: format!(
                        "held_out_evals[{}].axis mismatch (bundle declared '{}')",
                        key_axis.as_str(),
                        bundle.axis.as_str()
                    ),
                }));
            }
            if Some(bundle.unit.as_str()) != key_axis.canonical_physical_unit() {
                return Err(fail(IneligibilityReason::HostMeasurementBindingMismatch {
                    field: format!(
                        "held_out_evals[{}].unit mismatch (expected {:?}, found '{}')",
                        key_axis.as_str(),
                        key_axis.canonical_physical_unit(),
                        bundle.unit
                    ),
                }));
            }
            let (pooled_n, pooled_mean) =
                compute_held_out_pooled_mean(&bundle.held_out_seed_samples).map_err(|e| {
                    fail(IneligibilityReason::InvalidCandidateMetadata {
                        detail: format!(
                            "invalid held_out_evals[{}] bundle: {e}",
                            key_axis.as_str()
                        ),
                    })
                })?;
            let supplied_scalar = match key_axis {
                MetricAxis::LatencyNs => m.latency_ns,
                MetricAxis::PeakMemoryBytes => m.peak_memory_bytes,
                MetricAxis::EnergyMicroJoules => m.energy_uj,
                MetricAxis::ProvedStepCost | MetricAxis::ProvedCodeBytes => None,
            };
            if let Some(scalar_v) = supplied_scalar
                && scalar_v != pooled_mean
            {
                return Err(fail(IneligibilityReason::HostMeasurementBindingMismatch {
                    field: format!(
                        "{} scalar point estimate ({scalar_v}) conflicts with held_out_evals pooled mean ({pooled_mean})",
                        key_axis.as_str()
                    ),
                }));
            }
            held_out_pooled.insert(key_axis, (pooled_n, pooled_mean));
        }
        validated_measurement = Some(m);
    }

    // 9. Populate explicit Proved / Measured / Unavailable axis map (NEVER fabricating 0 for Unavailable).
    let rep_n = proved_cost.representative_n;
    let mut axes = BTreeMap::new();

    if let Some(step_cost) = proved_cost.total_step_cost_u128(rep_n) {
        axes.insert(
            MetricAxis::ProvedStepCost,
            AxisValue::proved(
                MetricAxis::ProvedStepCost,
                step_cost,
                cost_ev_id,
                &root.cost_model,
                &root.cost_model,
            ),
        );
    } else {
        axes.insert(
            MetricAxis::ProvedStepCost,
            AxisValue::unavailable(
                MetricAxis::ProvedStepCost,
                "no step cost axis present in CostBound",
            ),
        );
    }

    axes.insert(
        MetricAxis::ProvedCodeBytes,
        AxisValue::proved(
            MetricAxis::ProvedCodeBytes,
            u128::from(real.executable_len),
            ref_ev_id,
            &root.cost_model,
            "bytes",
        ),
    );

    let m_digest = validated_measurement.map(HostMeasurementEvidence::measurement_digest);
    let populate_physical_axis =
        |axis: MetricAxis,
         proved_name: &str,
         measured_val: Option<u64>,
         unit: &str,
         out: &mut BTreeMap<MetricAxis, AxisValue>| {
            if let Some(pv) = proved_cost.proved_named_axis_u128(proved_name, rep_n) {
                out.insert(
                    axis,
                    AxisValue::proved(axis, pv, cost_ev_id, &root.cost_model, unit),
                );
            } else if let (Some(m), Some(md)) = (validated_measurement, m_digest) {
                let resolved = if let Some(&(pooled_n, pooled_mean)) = held_out_pooled.get(&axis) {
                    Some((pooled_mean, pooled_n))
                } else {
                    measured_val.map(|mv| (mv, m.sample_count))
                };
                if let Some((mv, samples)) = resolved {
                    out.insert(
                        axis,
                        AxisValue::measured(
                            axis,
                            u128::from(mv),
                            md,
                            m.host_profile_digest,
                            samples,
                            m.measured_at_unix_secs,
                            unit,
                        ),
                    );
                } else {
                    out.insert(
                        axis,
                        AxisValue::unavailable(
                            axis,
                            format!(
                                "axis '{}' is neither proved in CostBound nor measured on this host",
                                axis.as_str()
                            ),
                        ),
                    );
                }
            } else {
                out.insert(
                    axis,
                    AxisValue::unavailable(
                        axis,
                        format!(
                            "axis '{}' is neither proved in CostBound nor measured on this host",
                            axis.as_str()
                        ),
                    ),
                );
            }
        };

    populate_physical_axis(
        MetricAxis::LatencyNs,
        PROVED_LATENCY_AXIS_NAME,
        validated_measurement.and_then(|m| m.latency_ns),
        "ns",
        &mut axes,
    );
    populate_physical_axis(
        MetricAxis::PeakMemoryBytes,
        PROVED_PEAK_MEM_AXIS_NAME,
        validated_measurement.and_then(|m| m.peak_memory_bytes),
        "bytes",
        &mut axes,
    );
    populate_physical_axis(
        MetricAxis::EnergyMicroJoules,
        PROVED_ENERGY_AXIS_NAME,
        validated_measurement.and_then(|m| m.energy_uj),
        "uj",
        &mut axes,
    );

    // 10. Refuse if any axis required by HostEligibilityContext is Unavailable.
    for &req_axis in &ctx.required_axes {
        let av = axes.get(&req_axis);
        if av.is_none_or(|a| !a.provenance.is_available()) {
            let reason = av
                .and_then(|a| match &a.provenance {
                    AxisProvenance::Unavailable { reason } => Some(reason.clone()),
                    _ => None,
                })
                .unwrap_or_else(|| "axis unavailable".into());
            return Err(fail(IneligibilityReason::RequiredAxisUnavailable {
                axis: req_axis,
                reason,
            }));
        }
    }

    let partition = CompatibilityPartitionKey {
        behavior_id: contract.behavior_id,
        target_id: candidate.target_descriptor.target_id(),
        cost_model: root.cost_model.clone(),
        memory_mode: real.structural_plan.memory_mode,
        plan_kind: real.structural_plan.kind,
    };
    let structural_niche = StructuralNicheKey {
        partition,
        niche: candidate.niche,
    };
    let evidence_closure_digest = compute_evidence_closure_digest(&closure);

    let entry = NicheCandidateEntry {
        admission_root_id: rid,
        contract_id,
        realization_id,
        executable_digest: real.executable_digest,
        executable_len: real.executable_len,
        evidence_closure_digest,
        core_kernel_id: closure.core_kernel_id,
        target_cone_ids: closure.target_cone_ids.clone(),
        claim_ids: closure.claim_ids.clone(),
        structural_niche,
        proved_cost,
        axes,
    };

    Ok(EligibleCandidate {
        entry,
        closure,
        held_out_evals: validated_measurement
            .map(|m| m.held_out_evals.clone())
            .unwrap_or_default(),
        measurement_epoch: validated_measurement.map(|m| m.measurement_epoch),
    })
}

/// Canonical digest of the candidate root set so integrity checks immediately detect any
/// missing or dropped candidate in an untrusted experimental index.
pub fn compute_candidate_universe_digest(candidates: &[CandidateInput]) -> Digest {
    let mut ids: Vec<AdmissionRootId> = candidates.iter().map(|c| c.admission_root_id).collect();
    ids.sort();
    ids.dedup();
    let mut h = Hasher::new();
    h.update_domain(INDEX_ROOTS_DIGEST_DOMAIN);
    h.update(&(ids.len() as u64).to_le_bytes());
    for id in ids {
        h.update(id.as_bytes());
    }
    h.finalize()
}

/// Untrusted prefilter summary cached per candidate inside [`ExperimentalCompatibilityIndex`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexedCandidateHint {
    pub admission_root_id: AdmissionRootId,
    pub behavior_id: BehaviorId,
    pub target_id: TargetId,
    pub target_arch: String,
    pub isa_profile: String,
    pub guest_abi: String,
    pub obs_model: String,
    pub cost_model: String,
    pub target_cost_model: String,
    pub memory_mode: EvidenceMemoryMode,
    pub target_memory_mode: EvidenceMemoryMode,
    pub plan_kind: PlanKind,
    pub required_engine_features: Vec<String>,
    pub worker_min: u32,
    pub executable_len: u64,
    pub target_max_code_bytes: u64,
    pub min_required_mem_bytes: u64,
    pub unresolved_assumptions: Vec<Digest>,
    pub has_plan_soundness_slot: bool,
    pub is_refutation: bool,
    pub root_target_descriptor_digest: Digest,
    pub target_registered: bool,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_modules: Vec<String>,
    pub target_cone_id: TargetConeId,
}

impl IndexedCandidateHint {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "admission_root_id",
                JsonValue::Str(self.admission_root_id.to_hex()),
            ),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("target_arch", JsonValue::from(self.target_arch.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("guest_abi", JsonValue::from(self.guest_abi.as_str())),
            ("obs_model", JsonValue::from(self.obs_model.as_str())),
            ("cost_model", JsonValue::from(self.cost_model.as_str())),
            (
                "target_cost_model",
                JsonValue::from(self.target_cost_model.as_str()),
            ),
            (
                "memory_mode",
                JsonValue::from(evidence_memory_mode_as_str(self.memory_mode)),
            ),
            (
                "target_memory_mode",
                JsonValue::from(evidence_memory_mode_as_str(self.target_memory_mode)),
            ),
            (
                "plan_kind",
                JsonValue::from(plan_kind_as_str(self.plan_kind)),
            ),
            (
                "required_engine_features",
                JsonValue::Array(
                    self.required_engine_features
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
            ("worker_min", JsonValue::Uint(u64::from(self.worker_min))),
            ("executable_len", JsonValue::Uint(self.executable_len)),
            (
                "target_max_code_bytes",
                JsonValue::Uint(self.target_max_code_bytes),
            ),
            (
                "min_required_mem_bytes",
                JsonValue::Uint(self.min_required_mem_bytes),
            ),
            (
                "unresolved_assumptions",
                JsonValue::Array(
                    self.unresolved_assumptions
                        .iter()
                        .map(|d| JsonValue::Str(d.to_hex()))
                        .collect(),
                ),
            ),
            (
                "has_plan_soundness_slot",
                JsonValue::Bool(self.has_plan_soundness_slot),
            ),
            ("is_refutation", JsonValue::Bool(self.is_refutation)),
            (
                "root_target_descriptor_digest",
                JsonValue::Str(self.root_target_descriptor_digest.to_hex()),
            ),
            ("target_registered", JsonValue::Bool(self.target_registered)),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_modules",
                JsonValue::Array(
                    self.target_cone_modules
                        .iter()
                        .map(|m| JsonValue::Str(m.clone()))
                        .collect(),
                ),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        check_allowed_object_keys(
            val,
            &[
                "admission_root_id",
                "behavior_id",
                "target_id",
                "target_arch",
                "isa_profile",
                "guest_abi",
                "obs_model",
                "cost_model",
                "target_cost_model",
                "memory_mode",
                "target_memory_mode",
                "plan_kind",
                "required_engine_features",
                "worker_min",
                "executable_len",
                "target_max_code_bytes",
                "min_required_mem_bytes",
                "unresolved_assumptions",
                "has_plan_soundness_slot",
                "is_refutation",
                "root_target_descriptor_digest",
                "target_registered",
                "core_kernel_id",
                "target_cone_modules",
                "target_cone_id",
            ],
            "indexed_candidate_hint",
        )?;
        let req_feats = val
            .req_array("required_engine_features")?
            .iter()
            .map(|v| {
                v.as_str()
                    .map(String::from)
                    .ok_or_else(|| "required_engine_features item must be string".to_string())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let unresolved = val
            .req_array("unresolved_assumptions")?
            .iter()
            .map(|v| {
                let s = v
                    .as_str()
                    .ok_or_else(|| "unresolved_assumptions item must be hex string".to_string())?;
                Digest::from_hex(s).map_err(|e| e.to_string())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let cone_mods = val
            .req_array("target_cone_modules")?
            .iter()
            .map(|v| {
                v.as_str()
                    .map(String::from)
                    .ok_or_else(|| "target_cone_modules item must be string".to_string())
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            admission_root_id: AdmissionRootId::new(req_digest_field(val, "admission_root_id")?),
            behavior_id: BehaviorId::new(req_digest_field(val, "behavior_id")?),
            target_id: TargetId::new(req_digest_field(val, "target_id")?),
            target_arch: val.req_str("target_arch")?.to_string(),
            isa_profile: val.req_str("isa_profile")?.to_string(),
            guest_abi: val.req_str("guest_abi")?.to_string(),
            obs_model: val.req_str("obs_model")?.to_string(),
            cost_model: val.req_str("cost_model")?.to_string(),
            target_cost_model: val.req_str("target_cost_model")?.to_string(),
            memory_mode: evidence_memory_mode_parse(val.req_str("memory_mode")?)?,
            target_memory_mode: evidence_memory_mode_parse(val.req_str("target_memory_mode")?)?,
            plan_kind: plan_kind_parse(val.req_str("plan_kind")?)?,
            required_engine_features: req_feats,
            worker_min: u32::try_from(val.req_u64("worker_min")?)
                .map_err(|_| "worker_min overflow".to_string())?,
            executable_len: val.req_u64("executable_len")?,
            target_max_code_bytes: val.req_u64("target_max_code_bytes")?,
            min_required_mem_bytes: val.req_u64("min_required_mem_bytes")?,
            unresolved_assumptions: unresolved,
            has_plan_soundness_slot: val.req_bool("has_plan_soundness_slot")?,
            is_refutation: val.req_bool("is_refutation")?,
            root_target_descriptor_digest: req_digest_field(val, "root_target_descriptor_digest")?,
            target_registered: val.req_bool("target_registered")?,
            core_kernel_id: CoreKernelId::new(req_digest_field(val, "core_kernel_id")?),
            target_cone_modules: cone_mods,
            target_cone_id: TargetConeId::new(req_digest_field(val, "target_cone_id")?),
        })
    }
}

/// Output of Stage-1 cheap prefiltering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrefilterResult {
    pub survivors: Vec<AdmissionRootId>,
    pub pruned: Vec<IneligibleCandidate>,
}

fn compute_reverse_index_digest(rev: &ReverseEvidenceIndex) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(EXPERIMENTAL_INDEX_REV_DOMAIN);

    h.update(&(rev.indexed_roots.len() as u64).to_le_bytes());
    for r in &rev.indexed_roots {
        h.update(r.as_bytes());
    }

    h.update(&(rev.root_core_kernel.len() as u64).to_le_bytes());
    for (r, ck) in &rev.root_core_kernel {
        h.update(r.as_bytes());
        h.update(ck.0.as_bytes());
    }

    h.update(&(rev.root_target_cones.len() as u64).to_le_bytes());
    for (r, (mods, cid)) in &rev.root_target_cones {
        h.update(r.as_bytes());
        h.update(&(mods.len() as u64).to_le_bytes());
        for m in mods {
            h.update_len_prefixed(m.as_bytes());
        }
        h.update(cid.0.as_bytes());
    }

    h.update(&(rev.evidence_core_kernel.len() as u64).to_le_bytes());
    for (e, ck) in &rev.evidence_core_kernel {
        h.update(e.as_bytes());
        h.update(ck.0.as_bytes());
    }

    h.update(&(rev.evidence_target_cones.len() as u64).to_le_bytes());
    for (e, (mods, cid)) in &rev.evidence_target_cones {
        h.update(e.as_bytes());
        h.update(&(mods.len() as u64).to_le_bytes());
        for m in mods {
            h.update_len_prefixed(m.as_bytes());
        }
        h.update(cid.0.as_bytes());
    }

    h.update(&(rev.evidence_dependents.len() as u64).to_le_bytes());
    for (child, parents) in &rev.evidence_dependents {
        h.update(child.as_bytes());
        h.update(&(parents.len() as u64).to_le_bytes());
        for p in parents {
            h.update(p.as_bytes());
        }
    }

    h.update(&(rev.root_dependents.len() as u64).to_le_bytes());
    for (ev, roots) in &rev.root_dependents {
        h.update(ev.as_bytes());
        h.update(&(roots.len() as u64).to_le_bytes());
        for r in roots {
            h.update(r.as_bytes());
        }
    }

    h.update(&(rev.evidence_by_target_module.len() as u64).to_le_bytes());
    for (m, evs) in &rev.evidence_by_target_module {
        h.update_len_prefixed(m.as_bytes());
        h.update(&(evs.len() as u64).to_le_bytes());
        for e in evs {
            h.update(e.as_bytes());
        }
    }

    h.update(&(rev.roots_by_target_module.len() as u64).to_le_bytes());
    for (m, roots) in &rev.roots_by_target_module {
        h.update_len_prefixed(m.as_bytes());
        h.update(&(roots.len() as u64).to_le_bytes());
        for r in roots {
            h.update(r.as_bytes());
        }
    }

    h.update(&(rev.evidence_by_target_cone.len() as u64).to_le_bytes());
    for (mods, evs) in &rev.evidence_by_target_cone {
        h.update(&(mods.len() as u64).to_le_bytes());
        for m in mods {
            h.update_len_prefixed(m.as_bytes());
        }
        h.update(&(evs.len() as u64).to_le_bytes());
        for e in evs {
            h.update(e.as_bytes());
        }
    }

    h.update(&(rev.roots_by_target_cone.len() as u64).to_le_bytes());
    for (mods, roots) in &rev.roots_by_target_cone {
        h.update(&(mods.len() as u64).to_le_bytes());
        for m in mods {
            h.update_len_prefixed(m.as_bytes());
        }
        h.update(&(roots.len() as u64).to_le_bytes());
        for r in roots {
            h.update(r.as_bytes());
        }
    }

    h.update(&(rev.by_prooflib.len() as u64).to_le_bytes());
    for (m, items) in &rev.by_prooflib {
        h.update_len_prefixed(m.as_bytes());
        h.update(&(items.len() as u64).to_le_bytes());
        for (dig, consumer, dep) in items {
            h.update(dig.as_bytes());
            h.update(consumer.as_bytes());
            h.update(dep.as_bytes());
        }
    }

    h.update(&(rev.by_tool_artifact.len() as u64).to_le_bytes());
    for (dig, items) in &rev.by_tool_artifact {
        h.update(dig.as_bytes());
        h.update(&(items.len() as u64).to_le_bytes());
        for (consumer, tool_ev) in items {
            h.update(consumer.as_bytes());
            h.update(tool_ev.as_bytes());
        }
    }

    h.finalize()
}

fn validate_reverse_index_against_entries(
    rev: &ReverseEvidenceIndex,
    entries: &BTreeMap<AdmissionRootId, IndexedCandidateHint>,
    expected_root_count: usize,
) -> Result<(), String> {
    if rev.indexed_roots.len() != expected_root_count {
        return Err(format!(
            "reverse_evidence_index indexed_roots len {} != expected {}",
            rev.indexed_roots.len(),
            expected_root_count
        ));
    }
    if rev.root_core_kernel.len() != rev.indexed_roots.len()
        || rev.root_target_cones.len() != rev.indexed_roots.len()
    {
        return Err(
            "reverse_evidence_index root metadata map size disagrees with indexed_roots".into(),
        );
    }
    for &rid in &rev.indexed_roots {
        let Some(hint) = entries.get(&rid) else {
            return Err(format!(
                "reverse_evidence_index references root {rid} absent from index entries"
            ));
        };
        if rev.root_core_kernel.get(&rid) != Some(&hint.core_kernel_id) {
            return Err(format!(
                "reverse_evidence_index core_kernel_id mismatch for root {rid}"
            ));
        }
        if rev.root_target_cones.get(&rid)
            != Some(&(hint.target_cone_modules.clone(), hint.target_cone_id))
        {
            return Err(format!(
                "reverse_evidence_index target_cone mismatch for root {rid}"
            ));
        }
        if !rev
            .roots_by_target_cone
            .get(&hint.target_cone_modules)
            .is_some_and(|s| s.contains(&rid))
        {
            return Err(format!(
                "reverse_evidence_index roots_by_target_cone missing root {rid}"
            ));
        }
        for m in &hint.target_cone_modules {
            if !rev
                .roots_by_target_module
                .get(m)
                .is_some_and(|s| s.contains(&rid))
            {
                return Err(format!(
                    "reverse_evidence_index roots_by_target_module missing ({m}, {rid})"
                ));
            }
        }
    }
    for (mods, roots) in &rev.roots_by_target_cone {
        for &rid in roots {
            let Some(hint) = entries.get(&rid) else {
                return Err(format!(
                    "reverse_evidence_index roots_by_target_cone contains unknown root {rid}"
                ));
            };
            if !rev.indexed_roots.contains(&rid) || hint.target_cone_modules != *mods {
                return Err(format!(
                    "reverse_evidence_index roots_by_target_cone inconsistency for root {rid}"
                ));
            }
        }
    }
    for (m, roots) in &rev.roots_by_target_module {
        for &rid in roots {
            let Some(hint) = entries.get(&rid) else {
                return Err(format!(
                    "reverse_evidence_index roots_by_target_module contains unknown root {rid}"
                ));
            };
            if !rev.indexed_roots.contains(&rid) || !hint.target_cone_modules.contains(m) {
                return Err(format!(
                    "reverse_evidence_index roots_by_target_module inconsistency for ({m}, {rid})"
                ));
            }
        }
    }
    for roots in rev.root_dependents.values() {
        for &rid in roots {
            if !rev.indexed_roots.contains(&rid) {
                return Err(format!(
                    "reverse_evidence_index root_dependents references unindexed root {rid}"
                ));
            }
        }
    }
    Ok(())
}

fn validate_index_paths(index_dir: &Path, cas_root: &Path) -> Result<PathBuf, RankingError> {
    reject_path_overlapping_cas(index_dir, "experimental ranking index dir", cas_root, true)
        .map_err(RankingError::CasPathOverlap)?;
    if let Ok(meta) = fs::symlink_metadata(index_dir)
        && meta.file_type().is_symlink()
    {
        return Err(RankingError::CasPathOverlap(format!(
            "refusing symlinked experimental index dir '{}'",
            index_dir.display()
        )));
    }
    let path = index_dir.join(INDEX_FILENAME);
    if let Ok(meta) = fs::symlink_metadata(&path)
        && meta.file_type().is_symlink()
    {
        return Err(RankingError::CasPathOverlap(format!(
            "refusing symlinked experimental index file '{}'",
            path.display()
        )));
    }
    reject_path_overlapping_cas(&path, "experimental ranking index file", cas_root, false)
        .map_err(RankingError::CasPathOverlap)?;
    Ok(path)
}

/// Untrusted Tier 2A experimental compatibility index persisted strictly outside `.cas/`.
///
/// Accelerates Stage-1 candidate prefiltering using inverted posting lists and an optional
/// [`ReverseEvidenceIndex`] snapshot, authenticated with HMAC-SHA256 keyed by
/// [`TrustedBasis::hmac_key`]. Deleting or corrupting this index NEVER loses any verified
/// candidate and NEVER alters authoritative Stage-2 eligibility verdicts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExperimentalCompatibilityIndex {
    pub schema_version: u32,
    pub indexed_roots_digest: Digest,
    pub unindexed_malformed_roots: BTreeSet<AdmissionRootId>,
    pub entries: BTreeMap<AdmissionRootId, IndexedCandidateHint>,
    pub by_behavior: BTreeMap<BehaviorId, BTreeSet<AdmissionRootId>>,
    pub by_target: BTreeMap<TargetId, BTreeSet<AdmissionRootId>>,
    pub by_cost_model: BTreeMap<String, BTreeSet<AdmissionRootId>>,
    pub by_memory_mode: BTreeMap<EvidenceMemoryMode, BTreeSet<AdmissionRootId>>,
    pub by_plan_kind: BTreeMap<PlanKind, BTreeSet<AdmissionRootId>>,
    pub reverse_evidence_index: Option<ReverseEvidenceIndex>,
    pub reverse_evidence_index_root_count: usize,
    pub reverse_evidence_index_digest: Option<Digest>,
    pub integrity_sha256: Digest,
    pub hmac_sha256: Digest,
}

impl ExperimentalCompatibilityIndex {
    /// Builds a fresh untrusted experimental compatibility index from `store` and `candidates`,
    /// authenticated with HMAC-SHA256 keyed by `basis.hmac_key`.
    ///
    /// Note: Malformed or undecodable roots are recorded in `unindexed_malformed_roots` so they
    /// are ALWAYS forwarded to Stage 2 (never silently dropped) while valid/decodable roots
    /// populate the inverted posting lists and [`ReverseEvidenceIndex`].
    pub fn build(
        store: &impl EvidenceStore,
        candidates: &[CandidateInput],
        basis: &TrustedBasis,
        limits: &GraphLimits,
    ) -> Result<Self, RankingError> {
        limits.validate()?;
        if basis.hmac_key.is_empty() {
            return Err(RankingError::CorruptExperimentalIndex(
                "cannot authenticate experimental index with empty TrustedBasis hmac_key".into(),
            ));
        }
        let indexed_roots_digest = compute_candidate_universe_digest(candidates);
        let mut entries = BTreeMap::new();
        let mut unindexed_malformed_roots = BTreeSet::new();
        let mut by_behavior: BTreeMap<BehaviorId, BTreeSet<AdmissionRootId>> = BTreeMap::new();
        let mut by_target: BTreeMap<TargetId, BTreeSet<AdmissionRootId>> = BTreeMap::new();
        let mut by_cost_model: BTreeMap<String, BTreeSet<AdmissionRootId>> = BTreeMap::new();
        let mut by_memory_mode: BTreeMap<EvidenceMemoryMode, BTreeSet<AdmissionRootId>> =
            BTreeMap::new();
        let mut by_plan_kind: BTreeMap<PlanKind, BTreeSet<AdmissionRootId>> = BTreeMap::new();
        let mut rev_buildable_roots = Vec::new();

        for cand in candidates {
            let rid = cand.admission_root_id;
            let decoded =
                (|| -> Option<(AdmissionRootRecord, ContractRecord, RealizationRecord)> {
                    let raw_root = store.load_object(rid.0).ok()??;
                    let EvidenceObject::AdmissionRoot(root) =
                        decode_object(&raw_root, limits).ok()?
                    else {
                        return None;
                    };
                    let raw_c = store.load_object(root.contract_id.0).ok()??;
                    let EvidenceObject::Contract(contract) = decode_object(&raw_c, limits).ok()?
                    else {
                        return None;
                    };
                    let raw_r = store.load_object(root.realization_id.0).ok()??;
                    let EvidenceObject::Realization(real) = decode_object(&raw_r, limits).ok()?
                    else {
                        return None;
                    };
                    Some((root, contract, real))
                })();

            let Some((root, contract, real)) = decoded else {
                unindexed_malformed_roots.insert(rid);
                continue;
            };

            let target_id = cand.target_descriptor.target_id();
            let target_mm = match cand.target_descriptor.memory_mode {
                wrela_admit::cas::MemoryMode::Private => EvidenceMemoryMode::Private,
                wrela_admit::cas::MemoryMode::SharedRegions => EvidenceMemoryMode::SharedRegions,
            };
            let shared_pages = real
                .structural_plan
                .region_contract
                .as_ref()
                .map(|rc| rc.shared_pages);
            let min_required_mem_bytes =
                if real.structural_plan.memory_mode == EvidenceMemoryMode::SharedRegions {
                    shared_pages
                        .map(|p| u64::from(p).saturating_mul(65_536))
                        .unwrap_or(cand.target_descriptor.max_mem_bytes)
                        .max(cand.target_descriptor.max_mem_bytes)
                } else {
                    cand.target_descriptor
                        .max_mem_bytes
                        .saturating_mul(u64::from(real.structural_plan.worker_min.max(1)))
                };
            let has_plan_soundness_slot = root
                .goal_slots
                .iter()
                .any(|g| g.slot == GoalSlot::PlanSoundness);
            let is_refutation = root
                .goal_slots
                .iter()
                .any(|g| g.slot == GoalSlot::Refutation);

            let hint = IndexedCandidateHint {
                admission_root_id: rid,
                behavior_id: contract.behavior_id,
                target_id,
                target_arch: cand.target_descriptor.target_arch.clone(),
                isa_profile: cand.target_descriptor.isa_profile.clone(),
                guest_abi: cand.target_descriptor.guest_abi.clone(),
                obs_model: cand.target_descriptor.obs_model.clone(),
                cost_model: root.cost_model.clone(),
                target_cost_model: cand.target_descriptor.cost_model.clone(),
                memory_mode: real.structural_plan.memory_mode,
                target_memory_mode: target_mm,
                plan_kind: real.structural_plan.kind,
                required_engine_features: cand.target_descriptor.required_engine_features.clone(),
                worker_min: real.structural_plan.worker_min,
                executable_len: real.executable_len,
                target_max_code_bytes: cand.target_descriptor.max_code_bytes,
                min_required_mem_bytes,
                unresolved_assumptions: root.unresolved_assumptions.clone(),
                has_plan_soundness_slot,
                is_refutation,
                root_target_descriptor_digest: root.target_descriptor_digest,
                target_registered: cand.target_descriptor.validate_registered_target().is_ok(),
                core_kernel_id: root.core_kernel_id,
                target_cone_modules: root.target_cone_modules.clone(),
                target_cone_id: root.target_cone_id,
            };

            by_behavior.entry(hint.behavior_id).or_default().insert(rid);
            by_target.entry(hint.target_id).or_default().insert(rid);
            by_cost_model
                .entry(hint.cost_model.clone())
                .or_default()
                .insert(rid);
            by_memory_mode
                .entry(hint.memory_mode)
                .or_default()
                .insert(rid);
            by_plan_kind.entry(hint.plan_kind).or_default().insert(rid);
            entries.insert(rid, hint);

            // Only include roots whose reachable evidence objects exist in the store in
            // ReverseEvidenceIndex::build (missing premise nodes are still handled cleanly).
            if ReverseEvidenceIndex::build(store, &[rid], limits).is_ok() {
                rev_buildable_roots.push(rid);
            }
        }

        let reverse_evidence_index = if rev_buildable_roots.is_empty() {
            None
        } else {
            ReverseEvidenceIndex::build(store, &rev_buildable_roots, limits).ok()
        };

        let reverse_evidence_index_root_count = reverse_evidence_index
            .as_ref()
            .map_or(0, |r| r.indexed_roots.len());
        let reverse_evidence_index_digest = reverse_evidence_index
            .as_ref()
            .map(compute_reverse_index_digest);

        let mut idx = Self {
            schema_version: EXPERIMENTAL_INDEX_SCHEMA_VERSION,
            indexed_roots_digest,
            unindexed_malformed_roots,
            entries,
            by_behavior,
            by_target,
            by_cost_model,
            by_memory_mode,
            by_plan_kind,
            reverse_evidence_index,
            reverse_evidence_index_root_count,
            reverse_evidence_index_digest,
            integrity_sha256: Digest::from_bytes([0u8; 32]),
            hmac_sha256: Digest::from_bytes([0u8; 32]),
        };
        idx.integrity_sha256 = idx.compute_integrity_digest();
        idx.hmac_sha256 = idx.compute_hmac(&basis.hmac_key);
        Ok(idx)
    }

    pub fn compute_integrity_digest(&self) -> Digest {
        let body = self.body_json().to_canonical_string();
        let mut h = Hasher::new();
        h.update_domain(EXPERIMENTAL_INDEX_DOMAIN);
        h.update(body.as_bytes());
        h.finalize()
    }

    /// Computes keyed HMAC-SHA256 authenticating version, metadata, `entries`, and
    /// `reverse_evidence_index` (always hashing the live in-memory `reverse_evidence_index`
    /// contents whenever present).
    pub fn compute_hmac(&self, key: &[u8]) -> Digest {
        let live_rev_digest = match &self.reverse_evidence_index {
            Some(rev) => Some(compute_reverse_index_digest(rev)),
            None => self.reverse_evidence_index_digest,
        };
        let mut h = Hasher::new();
        h.update_domain(EXPERIMENTAL_INDEX_HMAC_DOMAIN);
        h.update(self.compute_integrity_digest().as_bytes());
        match live_rev_digest {
            Some(d) => {
                h.update(&[1]);
                h.update(d.as_bytes());
            }
            None => h.update(&[0]),
        }
        let preimage = h.finalize();
        hmac_sha256(key, preimage.as_bytes())
    }

    fn body_json(&self) -> JsonValue {
        let unindexed: Vec<JsonValue> = self
            .unindexed_malformed_roots
            .iter()
            .map(|r| JsonValue::Str(r.to_hex()))
            .collect();
        let entries: Vec<JsonValue> = self
            .entries
            .values()
            .map(IndexedCandidateHint::to_json)
            .collect();
        let rev_root_count = self.reverse_evidence_index_root_count;
        JsonValue::object(vec![
            (
                "record_type",
                JsonValue::from(EXPERIMENTAL_INDEX_SCHEMA_KIND),
            ),
            (
                "schema_version",
                JsonValue::Uint(u64::from(self.schema_version)),
            ),
            (
                "indexed_roots_digest",
                JsonValue::Str(self.indexed_roots_digest.to_hex()),
            ),
            ("unindexed_malformed_roots", JsonValue::Array(unindexed)),
            ("entries", JsonValue::Array(entries)),
            (
                "reverse_evidence_index_root_count",
                JsonValue::from(rev_root_count),
            ),
            (
                "reverse_evidence_index_digest",
                self.reverse_evidence_index_digest
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
        ])
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "record_type",
                JsonValue::from(EXPERIMENTAL_INDEX_SCHEMA_KIND),
            ),
            (
                "schema_version",
                JsonValue::Uint(u64::from(self.schema_version)),
            ),
            (
                "indexed_roots_digest",
                JsonValue::Str(self.indexed_roots_digest.to_hex()),
            ),
            (
                "unindexed_malformed_roots",
                JsonValue::Array(
                    self.unindexed_malformed_roots
                        .iter()
                        .map(|r| JsonValue::Str(r.to_hex()))
                        .collect(),
                ),
            ),
            (
                "entries",
                JsonValue::Array(
                    self.entries
                        .values()
                        .map(IndexedCandidateHint::to_json)
                        .collect(),
                ),
            ),
            (
                "reverse_evidence_index_root_count",
                JsonValue::from(self.reverse_evidence_index_root_count),
            ),
            (
                "reverse_evidence_index_digest",
                self.reverse_evidence_index_digest
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            (
                "integrity_sha256",
                JsonValue::Str(self.integrity_sha256.to_hex()),
            ),
            ("hmac_sha256", JsonValue::Str(self.hmac_sha256.to_hex())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, RankingError> {
        check_allowed_object_keys(
            val,
            &[
                "record_type",
                "schema_version",
                "indexed_roots_digest",
                "unindexed_malformed_roots",
                "entries",
                "reverse_evidence_index_root_count",
                "reverse_evidence_index_digest",
                "integrity_sha256",
                "hmac_sha256",
            ],
            "experimental_compatibility_index",
        )
        .map_err(RankingError::CorruptExperimentalIndex)?;

        let rtype = val
            .req_str("record_type")
            .map_err(RankingError::CorruptExperimentalIndex)?;
        if rtype != EXPERIMENTAL_INDEX_SCHEMA_KIND {
            return Err(RankingError::CorruptExperimentalIndex(format!(
                "unexpected record_type '{rtype}' (expected '{EXPERIMENTAL_INDEX_SCHEMA_KIND}')"
            )));
        }
        let schema_version = u32::try_from(
            val.req_u64("schema_version")
                .map_err(RankingError::CorruptExperimentalIndex)?,
        )
        .map_err(|_| RankingError::CorruptExperimentalIndex("schema_version overflow".into()))?;
        if schema_version != EXPERIMENTAL_INDEX_SCHEMA_VERSION {
            return Err(RankingError::CorruptExperimentalIndex(format!(
                "unsupported experimental index schema_version {schema_version}"
            )));
        }
        let indexed_roots_digest = req_digest_field(val, "indexed_roots_digest")
            .map_err(RankingError::CorruptExperimentalIndex)?;
        let claimed_integrity = req_digest_field(val, "integrity_sha256")
            .map_err(RankingError::CorruptExperimentalIndex)?;
        let claimed_hmac =
            req_digest_field(val, "hmac_sha256").map_err(RankingError::CorruptExperimentalIndex)?;
        let reverse_evidence_index_digest = opt_digest_field(val, "reverse_evidence_index_digest")
            .map_err(RankingError::CorruptExperimentalIndex)?;

        let mut unindexed_malformed_roots = BTreeSet::new();
        for item in val
            .req_array("unindexed_malformed_roots")
            .map_err(RankingError::CorruptExperimentalIndex)?
        {
            let s = item.as_str().ok_or_else(|| {
                RankingError::CorruptExperimentalIndex("malformed root id must be hex".into())
            })?;
            let d = Digest::from_hex(s)
                .map_err(|e| RankingError::CorruptExperimentalIndex(e.to_string()))?;
            unindexed_malformed_roots.insert(AdmissionRootId::new(d));
        }

        let mut entries = BTreeMap::new();
        let mut by_behavior: BTreeMap<BehaviorId, BTreeSet<AdmissionRootId>> = BTreeMap::new();
        let mut by_target: BTreeMap<TargetId, BTreeSet<AdmissionRootId>> = BTreeMap::new();
        let mut by_cost_model: BTreeMap<String, BTreeSet<AdmissionRootId>> = BTreeMap::new();
        let mut by_memory_mode: BTreeMap<EvidenceMemoryMode, BTreeSet<AdmissionRootId>> =
            BTreeMap::new();
        let mut by_plan_kind: BTreeMap<PlanKind, BTreeSet<AdmissionRootId>> = BTreeMap::new();

        for item in val
            .req_array("entries")
            .map_err(RankingError::CorruptExperimentalIndex)?
        {
            let hint = IndexedCandidateHint::from_json(item)
                .map_err(RankingError::CorruptExperimentalIndex)?;
            let rid = hint.admission_root_id;
            by_behavior.entry(hint.behavior_id).or_default().insert(rid);
            by_target.entry(hint.target_id).or_default().insert(rid);
            by_cost_model
                .entry(hint.cost_model.clone())
                .or_default()
                .insert(rid);
            by_memory_mode
                .entry(hint.memory_mode)
                .or_default()
                .insert(rid);
            by_plan_kind.entry(hint.plan_kind).or_default().insert(rid);
            if entries.insert(rid, hint).is_some() {
                return Err(RankingError::CorruptExperimentalIndex(format!(
                    "duplicate indexed entry for root {rid}"
                )));
            }
        }

        let expected_rev_count = usize::try_from(
            val.req_u64("reverse_evidence_index_root_count")
                .map_err(RankingError::CorruptExperimentalIndex)?,
        )
        .map_err(|_| {
            RankingError::CorruptExperimentalIndex(
                "reverse_evidence_index_root_count overflow".into(),
            )
        })?;
        let idx = Self {
            schema_version,
            indexed_roots_digest,
            unindexed_malformed_roots,
            entries,
            by_behavior,
            by_target,
            by_cost_model,
            by_memory_mode,
            by_plan_kind,
            reverse_evidence_index: None,
            reverse_evidence_index_root_count: expected_rev_count,
            reverse_evidence_index_digest,
            integrity_sha256: claimed_integrity,
            hmac_sha256: claimed_hmac,
        };
        let actual_integrity = idx.compute_integrity_digest();
        if actual_integrity != claimed_integrity {
            return Err(RankingError::CorruptExperimentalIndex(format!(
                "experimental index integrity_sha256 mismatch: expected {actual_integrity}, found {claimed_integrity}"
            )));
        }
        Ok(idx)
    }

    /// Persists the untrusted experimental index strictly outside `cas_root`, refusing
    /// symlinks or CAS overlaps on BOTH `index_dir` AND `index_dir/compatibility_index.json`.
    pub fn save_to_dir(&self, index_dir: &Path, cas_root: &Path) -> Result<PathBuf, RankingError> {
        let _ = validate_index_paths(index_dir, cas_root)?;
        fs::create_dir_all(index_dir).map_err(|e| {
            RankingError::StorageIo(format!(
                "failed to create experimental index dir '{}': {e}",
                index_dir.display()
            ))
        })?;
        let path = validate_index_paths(index_dir, cas_root)?;
        let bytes = self.to_json().to_canonical_string().into_bytes();
        atomic_write(&path, &bytes).map_err(|e| RankingError::StorageIo(e.to_string()))?;
        Ok(path)
    }

    /// Loads the untrusted experimental index from `index_dir`, returning `Ok(None)` if
    /// deleted/missing, `Err(CasPathOverlap)` on symlink/CAS overlap, and
    /// `Err(CorruptExperimentalIndex)` on tampering or corruption.
    pub fn load_from_dir(index_dir: &Path, cas_root: &Path) -> Result<Option<Self>, RankingError> {
        let path = validate_index_paths(index_dir, cas_root)?;
        match fs::symlink_metadata(&path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                return Err(RankingError::StorageIo(format!(
                    "failed statting experimental index '{}': {e}",
                    path.display()
                )));
            }
            Ok(meta) if meta.file_type().is_symlink() => {
                return Err(RankingError::CasPathOverlap(format!(
                    "refusing symlinked experimental index file '{}'",
                    path.display()
                )));
            }
            Ok(meta) if !meta.file_type().is_file() => {
                return Err(RankingError::CorruptExperimentalIndex(format!(
                    "experimental index path '{}' is not a regular file",
                    path.display()
                )));
            }
            Ok(_) => {}
        }
        let raw = fs::read(&path).map_err(|e| {
            RankingError::StorageIo(format!(
                "failed reading experimental index '{}': {e}",
                path.display()
            ))
        })?;
        if raw.len() > MAX_EXPERIMENTAL_INDEX_BYTES {
            return Err(RankingError::CorruptExperimentalIndex(format!(
                "experimental index size {} exceeds limit {MAX_EXPERIMENTAL_INDEX_BYTES}",
                raw.len()
            )));
        }
        let text = std::str::from_utf8(&raw).map_err(|e| {
            RankingError::CorruptExperimentalIndex(format!("non-UTF8 experimental index: {e}"))
        })?;
        let val = parse_json(text).map_err(|e| {
            RankingError::CorruptExperimentalIndex(format!(
                "malformed experimental index JSON: {e}"
            ))
        })?;
        Self::from_json(&val).map(Some)
    }

    /// Verifies index HMAC-SHA256 authentication, completeness, `reverse_evidence_index`
    /// consistency, and structural posting-list consistency against `candidates` and `basis`.
    /// Any MAC mismatch, missing root, corrupted reverse/posting list, or digest mismatch
    /// triggers automatic exhaustive Stage-2 fallback.
    pub fn verify_integrity_against(
        &self,
        candidates: &[CandidateInput],
        basis: &TrustedBasis,
    ) -> Result<(), String> {
        if basis.hmac_key.is_empty() {
            return Err("empty TrustedBasis hmac_key".into());
        }
        if self.schema_version != EXPERIMENTAL_INDEX_SCHEMA_VERSION {
            return Err(format!(
                "unsupported experimental index schema_version {}",
                self.schema_version
            ));
        }
        let expected_universe = compute_candidate_universe_digest(candidates);
        if self.indexed_roots_digest != expected_universe {
            return Err(format!(
                "indexed_roots_digest mismatch: index={} vs universe={expected_universe}",
                self.indexed_roots_digest
            ));
        }
        let expected_integrity = self.compute_integrity_digest();
        if self.integrity_sha256 != expected_integrity {
            return Err(format!(
                "integrity_sha256 mismatch: expected {expected_integrity}, found {}",
                self.integrity_sha256
            ));
        }
        if let Some(ref rev) = self.reverse_evidence_index {
            let live_rev_digest = compute_reverse_index_digest(rev);
            if self.reverse_evidence_index_digest != Some(live_rev_digest) {
                return Err(format!(
                    "reverse_evidence_index_digest mismatch: expected {:?}, live={live_rev_digest}",
                    self.reverse_evidence_index_digest
                ));
            }
            validate_reverse_index_against_entries(
                rev,
                &self.entries,
                self.reverse_evidence_index_root_count,
            )?;
        }
        let expected_hmac = self.compute_hmac(&basis.hmac_key);
        if !ct_eq_digest(expected_hmac, self.hmac_sha256) {
            return Err("experimental index HMAC-SHA256 authentication failed".into());
        }
        // Ensure EVERY candidate in `candidates` is accounted for in either `entries` or
        // `unindexed_malformed_roots`, AND its posting-list membership is consistent!
        for cand in candidates {
            let rid = cand.admission_root_id;
            if self.unindexed_malformed_roots.contains(&rid) {
                continue;
            }
            let Some(hint) = self.entries.get(&rid) else {
                return Err(format!(
                    "experimental index missing verified candidate root {rid}"
                ));
            };
            let beh_ok = self
                .by_behavior
                .get(&hint.behavior_id)
                .is_some_and(|s| s.contains(&rid));
            let tgt_ok = self
                .by_target
                .get(&hint.target_id)
                .is_some_and(|s| s.contains(&rid));
            let cm_ok = self
                .by_cost_model
                .get(&hint.cost_model)
                .is_some_and(|s| s.contains(&rid));
            let mm_ok = self
                .by_memory_mode
                .get(&hint.memory_mode)
                .is_some_and(|s| s.contains(&rid));
            let pk_ok = self
                .by_plan_kind
                .get(&hint.plan_kind)
                .is_some_and(|s| s.contains(&rid));
            if !(beh_ok && tgt_ok && cm_ok && mm_ok && pk_ok) {
                return Err(format!(
                    "experimental index posting-list corruption detected for root {rid}"
                ));
            }
            // Verify target descriptor wasn't swapped or tampered relative to indexed hint.
            if hint.target_id != cand.target_descriptor.target_id()
                || hint.target_arch != cand.target_descriptor.target_arch
                || hint.guest_abi != cand.target_descriptor.guest_abi
                || hint.obs_model != cand.target_descriptor.obs_model
                || hint.target_cost_model != cand.target_descriptor.cost_model
                || hint.target_max_code_bytes != cand.target_descriptor.max_code_bytes
                || hint.required_engine_features != cand.target_descriptor.required_engine_features
            {
                return Err(format!(
                    "experimental index target hint drift detected for root {rid}"
                ));
            }
        }
        Ok(())
    }

    /// Cheap Stage-1 prefiltering using inverted posting lists and optional [`ReverseEvidenceIndex`]
    /// invalidation hints.
    ///
    /// Soundness property: ONLY prunes candidates provably guaranteed to fail Stage 2; NEVER
    /// grants eligibility without Stage 2.
    pub fn prefilter(
        &self,
        candidates: &[CandidateInput],
        ctx: &HostEligibilityContext,
        basis: &TrustedBasis,
    ) -> PrefilterResult {
        // Compute roots provably invalidated under `basis` via ReverseEvidenceIndex if present.
        let mut rev_invalidated: BTreeSet<AdmissionRootId> = BTreeSet::new();
        if let Some(ref rev) = self.reverse_evidence_index {
            let ck_impact = rev.invalidated_by(&InvalidationTrigger::CoreKernelChanged {
                new_core_kernel_id: basis.core_kernel_id,
            });
            rev_invalidated.extend(ck_impact.invalidated_roots);
            for (mods, manifest) in &basis.target_cones {
                let cone_impact = rev.invalidated_by(&InvalidationTrigger::TargetConeChanged {
                    target_cone_modules: mods.clone(),
                    new_target_cone_id: manifest.target_cone_id,
                });
                rev_invalidated.extend(cone_impact.invalidated_roots);
            }
        }

        // Fast posting-list narrowing on behavior_id, allowed_target_ids, required_cost_model,
        // allowed_memory_modes, and allowed_plan_kinds.
        let mut narrow_set: BTreeSet<AdmissionRootId> = self
            .by_behavior
            .get(&ctx.behavior_id)
            .cloned()
            .unwrap_or_default();
        if let Some(ref allowed_targets) = ctx.allowed_target_ids {
            let mut union = BTreeSet::new();
            for tid in allowed_targets {
                if let Some(set) = self.by_target.get(tid) {
                    union.extend(set.iter().copied());
                }
            }
            narrow_set = narrow_set.intersection(&union).copied().collect();
        }
        if let Some(ref req_cm) = ctx.required_cost_model {
            let cm_set = self.by_cost_model.get(req_cm).cloned().unwrap_or_default();
            narrow_set = narrow_set.intersection(&cm_set).copied().collect();
        }
        if let Some(ref allowed_mm) = ctx.allowed_memory_modes {
            let mut union = BTreeSet::new();
            for mm in allowed_mm {
                if let Some(set) = self.by_memory_mode.get(mm) {
                    union.extend(set.iter().copied());
                }
            }
            narrow_set = narrow_set.intersection(&union).copied().collect();
        }
        if let Some(ref allowed_pk) = ctx.allowed_plan_kinds {
            let mut union = BTreeSet::new();
            for pk in allowed_pk {
                if let Some(set) = self.by_plan_kind.get(pk) {
                    union.extend(set.iter().copied());
                }
            }
            narrow_set = narrow_set.intersection(&union).copied().collect();
        }

        let mut survivors = Vec::new();
        let mut pruned = Vec::new();
        let mut seen = BTreeSet::new();

        for cand in candidates {
            let rid = cand.admission_root_id;
            if !seen.insert(rid) {
                continue;
            }
            if self.unindexed_malformed_roots.contains(&rid) {
                survivors.push(rid);
                continue;
            }
            let Some(hint) = self.entries.get(&rid) else {
                survivors.push(rid);
                continue;
            };

            let prune = |reason: IneligibilityReason, pruned: &mut Vec<IneligibleCandidate>| {
                pruned.push(IneligibleCandidate {
                    admission_root_id: rid,
                    rejected_at_stage: "stage1_prefilter",
                    reason,
                });
            };

            // 1. Trust-basis invalidation via ReverseEvidenceIndex or root header mismatch.
            if rev_invalidated.contains(&rid) || hint.core_kernel_id != basis.core_kernel_id {
                prune(
                    IneligibilityReason::EvidenceClosureInvalid {
                        detail: "prefilter detected invalidated core_kernel_id or target_cone_id"
                            .into(),
                    },
                    &mut pruned,
                );
                continue;
            }
            if let Some(man) = basis.target_cones.get(&hint.target_cone_modules) {
                if man.target_cone_id != hint.target_cone_id {
                    prune(
                        IneligibilityReason::EvidenceClosureInvalid {
                            detail: "prefilter detected stale target_cone_id".into(),
                        },
                        &mut pruned,
                    );
                    continue;
                }
            } else {
                prune(
                    IneligibilityReason::EvidenceClosureInvalid {
                        detail: "prefilter detected unknown target_cone_modules".into(),
                    },
                    &mut pruned,
                );
                continue;
            }

            // 2. Refutation / incomplete non-serial plan closure prefilter.
            if hint.is_refutation {
                prune(
                    IneligibilityReason::RefutationRootNotExecutable,
                    &mut pruned,
                );
                continue;
            }
            if hint.plan_kind != PlanKind::Serial && !hint.has_plan_soundness_slot {
                prune(
                    IneligibilityReason::IncompletePlanClosure {
                        detail: format!(
                            "non-serial plan '{}' missing GoalSlot::PlanSoundness",
                            plan_kind_as_str(hint.plan_kind)
                        ),
                    },
                    &mut pruned,
                );
                continue;
            }

            // 3. Posting-list compatibility & exact target/ABI/cost-model/SIMD/plan/resource checks.
            if hint.behavior_id != ctx.behavior_id {
                prune(
                    IneligibilityReason::BehaviorMismatch {
                        expected: ctx.behavior_id,
                        actual: hint.behavior_id,
                    },
                    &mut pruned,
                );
                continue;
            }
            if hint.root_target_descriptor_digest != hint.target_id.digest() {
                prune(
                    IneligibilityReason::TargetDescriptorDigestMismatch {
                        expected: hint.root_target_descriptor_digest,
                        actual: hint.target_id.digest(),
                    },
                    &mut pruned,
                );
                continue;
            }
            if !hint.target_registered {
                prune(
                    IneligibilityReason::UnrecognizedTarget {
                        detail: format!(
                            "target '{}' is not a registered application target",
                            hint.isa_profile
                        ),
                    },
                    &mut pruned,
                );
                continue;
            }
            if !narrow_set.contains(&rid) {
                // Classify exact mismatch reason for crisp diagnostics.
                if let Some(ref allowed) = ctx.allowed_target_ids
                    && !allowed.contains(&hint.target_id)
                {
                    prune(
                        IneligibilityReason::IncompatibleTarget {
                            target_id: hint.target_id,
                            detail: format!(
                                "target '{}' not in allowed_target_ids",
                                hint.isa_profile
                            ),
                        },
                        &mut pruned,
                    );
                    continue;
                }
                if let Some(ref req_cm) = ctx.required_cost_model
                    && hint.cost_model != *req_cm
                {
                    prune(
                        IneligibilityReason::IncompatibleCostModel {
                            expected: req_cm.clone(),
                            actual: hint.cost_model.clone(),
                        },
                        &mut pruned,
                    );
                    continue;
                }
                if let Some(ref allowed_mm) = ctx.allowed_memory_modes
                    && !allowed_mm.contains(&hint.memory_mode)
                {
                    prune(
                        IneligibilityReason::IncompatibleMemoryMode {
                            mode: evidence_memory_mode_as_str(hint.memory_mode).to_string(),
                        },
                        &mut pruned,
                    );
                    continue;
                }
                if let Some(ref allowed_pk) = ctx.allowed_plan_kinds
                    && !allowed_pk.contains(&hint.plan_kind)
                {
                    prune(
                        IneligibilityReason::IncompatiblePlanKind {
                            plan_kind: plan_kind_as_str(hint.plan_kind).to_string(),
                        },
                        &mut pruned,
                    );
                    continue;
                }
            }

            if !ctx
                .host_capabilities
                .supported_arches
                .contains(&hint.target_arch)
            {
                prune(
                    IneligibilityReason::IncompatibleTarget {
                        target_id: hint.target_id,
                        detail: format!("host does not support target_arch '{}'", hint.target_arch),
                    },
                    &mut pruned,
                );
                continue;
            }
            if !ctx
                .host_capabilities
                .supported_abis
                .contains(&hint.guest_abi)
            {
                prune(
                    IneligibilityReason::IncompatibleAbi {
                        abi: hint.guest_abi.clone(),
                    },
                    &mut pruned,
                );
                continue;
            }
            if hint.cost_model != hint.target_cost_model {
                prune(
                    IneligibilityReason::IncompatibleCostModel {
                        expected: hint.target_cost_model.clone(),
                        actual: hint.cost_model.clone(),
                    },
                    &mut pruned,
                );
                continue;
            }
            let mut missing_feat_err = None;
            for feat in &hint.required_engine_features {
                if !ctx.host_capabilities.supported_features.contains(feat) {
                    missing_feat_err = Some(if is_simd_feature(feat) {
                        IneligibilityReason::UnsupportedSimdFeature {
                            feature: feat.clone(),
                            isa_profile: hint.isa_profile.clone(),
                        }
                    } else {
                        IneligibilityReason::MissingEngineFeature {
                            feature: feat.clone(),
                            isa_profile: hint.isa_profile.clone(),
                        }
                    });
                    break;
                }
            }
            if let Some(err) = missing_feat_err {
                prune(err, &mut pruned);
                continue;
            }
            if hint.memory_mode != hint.target_memory_mode
                || !ctx
                    .host_capabilities
                    .supported_memory_modes
                    .contains(evidence_memory_mode_as_str(hint.memory_mode))
            {
                prune(
                    IneligibilityReason::IncompatibleMemoryMode {
                        mode: evidence_memory_mode_as_str(hint.memory_mode).to_string(),
                    },
                    &mut pruned,
                );
                continue;
            }
            if !ctx
                .host_capabilities
                .supported_obs_models
                .contains(&hint.obs_model)
            {
                prune(
                    IneligibilityReason::IncompatibleObsModel {
                        obs_model: hint.obs_model.clone(),
                    },
                    &mut pruned,
                );
                continue;
            }

            let eff_workers = match ctx.host_capabilities.max_workers {
                Some(hw) => ctx.available_workers.min(hw),
                None => ctx.available_workers,
            };
            if hint.worker_min > eff_workers {
                prune(
                    IneligibilityReason::InsufficientWorkers {
                        required: hint.worker_min,
                        available: eff_workers,
                    },
                    &mut pruned,
                );
                continue;
            }
            if hint.executable_len == 0 || hint.executable_len > hint.target_max_code_bytes {
                prune(
                    IneligibilityReason::ResourceLimitExceeded {
                        resource: "target_max_code_bytes".into(),
                        actual: hint.executable_len,
                        limit: hint.target_max_code_bytes,
                    },
                    &mut pruned,
                );
                continue;
            }
            if let Some(max_code) = ctx.max_code_bytes
                && hint.executable_len > max_code
            {
                prune(
                    IneligibilityReason::ResourceLimitExceeded {
                        resource: "host_max_code_bytes".into(),
                        actual: hint.executable_len,
                        limit: max_code,
                    },
                    &mut pruned,
                );
                continue;
            }
            let eff_mem_limit = match (ctx.max_mem_bytes, ctx.host_capabilities.max_mem_bytes) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            };
            if let Some(limit) = eff_mem_limit
                && hint.min_required_mem_bytes > limit
            {
                prune(
                    IneligibilityReason::ResourceLimitExceeded {
                        resource: "max_mem_bytes".into(),
                        actual: hint.min_required_mem_bytes,
                        limit,
                    },
                    &mut pruned,
                );
                continue;
            }

            // 4. Fail-closed residual assumption prefilter.
            let mut residual_err = None;
            for &assumption in &hint.unresolved_assumptions {
                if let Err(e) = ctx
                    .residual_policy
                    .prefilter_assumption(assumption, ctx.now_unix_secs)
                {
                    residual_err = Some(e);
                    break;
                }
            }
            if let Some(err) = residual_err {
                prune(err, &mut pruned);
                continue;
            }

            survivors.push(rid);
        }

        survivors.sort();
        pruned.sort_by_key(|p| p.admission_root_id);
        PrefilterResult { survivors, pruned }
    }

    /// Adversarial test helper: wipe all posting lists and entries.
    pub fn corrupt_clear(&mut self) {
        self.entries.clear();
        self.unindexed_malformed_roots.clear();
        self.by_behavior.clear();
        self.by_target.clear();
        self.by_cost_model.clear();
        self.by_memory_mode.clear();
        self.by_plan_kind.clear();
        if let Some(ref mut rev) = self.reverse_evidence_index {
            rev.corrupt_clear();
        }
    }

    /// Adversarial test helper: drop one verified candidate from the untrusted index.
    pub fn corrupt_drop_candidate(&mut self, root_id: AdmissionRootId) {
        self.entries.remove(&root_id);
        for set in self.by_behavior.values_mut() {
            set.remove(&root_id);
        }
        for set in self.by_target.values_mut() {
            set.remove(&root_id);
        }
        for set in self.by_cost_model.values_mut() {
            set.remove(&root_id);
        }
        for set in self.by_memory_mode.values_mut() {
            set.remove(&root_id);
        }
        for set in self.by_plan_kind.values_mut() {
            set.remove(&root_id);
        }
    }

    /// Adversarial test helper: strip mandatory SIMD feature from an indexed candidate hint.
    pub fn corrupt_strip_simd_requirement(&mut self, root_id: AdmissionRootId) {
        if let Some(hint) = self.entries.get_mut(&root_id) {
            hint.required_engine_features
                .retain(|f| !is_simd_feature(f));
        }
    }

    /// Adversarial test helper: corrupt the embedded `ReverseEvidenceIndex` by hiding a module.
    pub fn corrupt_hide_target_module(&mut self, module_name: &str) {
        if let Some(ref mut rev) = self.reverse_evidence_index {
            rev.corrupt_hide_target_module(module_name);
        }
    }
}

fn canonicalize_candidates(
    candidates: &[CandidateInput],
) -> Result<BTreeMap<AdmissionRootId, &CandidateInput>, RankingError> {
    let mut map = BTreeMap::new();
    for cand in candidates {
        if let Some(prev) = map.insert(cand.admission_root_id, cand)
            && *prev != *cand
        {
            return Err(RankingError::InvalidCandidate(format!(
                "conflicting duplicate CandidateInput for root {}",
                cand.admission_root_id
            )));
        }
    }
    Ok(map)
}

/// Exhaustive authoritative eligibility evaluation across every candidate (bypassing any index).
pub fn evaluate_eligibility_exhaustive(
    store: &impl EvidenceStore,
    candidates: &[CandidateInput],
    ctx: &HostEligibilityContext,
    basis: &TrustedBasis,
    limits: &GraphLimits,
) -> Result<EligibilityReport, RankingError> {
    limits.validate()?;
    let by_id = canonicalize_candidates(candidates)?;
    let mut eligible = Vec::new();
    let mut rejected = Vec::new();

    for cand in by_id.values() {
        match evaluate_single_candidate_authoritative(store, cand, ctx, basis, limits) {
            Ok(ec) => eligible.push(ec),
            Err(ic) => rejected.push(ic),
        }
    }

    eligible.sort_by_key(|e| e.entry.admission_root_id);
    rejected.sort_by_key(|r| r.admission_root_id);
    let total = by_id.len();
    let stats = PrefilterStats {
        total_candidates: total,
        prefilter_pruned_count: 0,
        prefilter_survivors: total,
        stage2_tier0a_validations_run: total,
        eligible_count: eligible.len(),
        stage2_rejected_count: rejected.len(),
    };

    Ok(EligibilityReport {
        lookup_mode: LookupMode::ExhaustiveDirect,
        stats,
        eligible,
        rejected,
    })
}

/// Two-stage compatibility-aware eligibility evaluation with automatic fail-safe fallback.
///
/// - When `index` is `Some(idx)` and passes integrity checks: runs Stage-1 cheap prefilter,
///   then Stage-2 authoritative Tier 0A validation on every survivor.
/// - When `index` is `None` (deleted/absent) or fails integrity checks (corrupted/stale):
///   automatically falls back to exhaustive Stage-2 authoritative evaluation across ALL verified
///   candidates so ZERO verified candidates are ever lost.
pub fn evaluate_eligibility_with_index(
    store: &impl EvidenceStore,
    candidates: &[CandidateInput],
    ctx: &HostEligibilityContext,
    basis: &TrustedBasis,
    limits: &GraphLimits,
    index: Option<&ExperimentalCompatibilityIndex>,
) -> Result<EligibilityReport, RankingError> {
    limits.validate()?;
    let by_id = canonicalize_candidates(candidates)?;

    let Some(idx) = index else {
        let mut rep = evaluate_eligibility_exhaustive(store, candidates, ctx, basis, limits)?;
        rep.lookup_mode = LookupMode::ExhaustiveFallbackNoIndex;
        return Ok(rep);
    };

    if let Err(reason) = idx.verify_integrity_against(candidates, basis) {
        let mut rep = evaluate_eligibility_exhaustive(store, candidates, ctx, basis, limits)?;
        rep.lookup_mode = LookupMode::ExhaustiveFallbackCorruptIndex { reason };
        return Ok(rep);
    }

    // Stage 1: cheap untrusted prefilter.
    let pre = idx.prefilter(candidates, ctx, basis);
    let prefilter_pruned_count = pre.pruned.len();
    let prefilter_survivors = pre.survivors.len();

    // Stage 2: authoritative Tier 0A validation on EVERY prefilter survivor.
    let mut eligible = Vec::new();
    let mut rejected = pre.pruned;
    let mut stage2_rejected_count = 0usize;

    for rid in &pre.survivors {
        if let Some(cand) = by_id.get(rid) {
            match evaluate_single_candidate_authoritative(store, cand, ctx, basis, limits) {
                Ok(ec) => eligible.push(ec),
                Err(ic) => {
                    stage2_rejected_count += 1;
                    rejected.push(ic);
                }
            }
        }
    }

    eligible.sort_by_key(|e| e.entry.admission_root_id);
    rejected.sort_by_key(|r| r.admission_root_id);

    Ok(EligibilityReport {
        lookup_mode: LookupMode::IndexedPrefilterVerified,
        stats: PrefilterStats {
            total_candidates: by_id.len(),
            prefilter_pruned_count,
            prefilter_survivors,
            stage2_tier0a_validations_run: prefilter_survivors,
            eligible_count: eligible.len(),
            stage2_rejected_count,
        },
        eligible,
        rejected,
    })
}

/// Live parity check proving indexed Stage-1 + Stage-2 lookup produces exact 1-to-1 parity
/// with exhaustive Stage-2 filtering across all candidates.
pub fn verify_index_exhaustive_parity(
    store: &impl EvidenceStore,
    candidates: &[CandidateInput],
    ctx: &HostEligibilityContext,
    basis: &TrustedBasis,
    limits: &GraphLimits,
    index: &ExperimentalCompatibilityIndex,
) -> Result<ParityCheckReport, RankingError> {
    let indexed_report =
        evaluate_eligibility_with_index(store, candidates, ctx, basis, limits, Some(index))?;
    let exhaustive_report = evaluate_eligibility_exhaustive(store, candidates, ctx, basis, limits)?;

    if indexed_report.eligible != exhaustive_report.eligible {
        let idx_ids: BTreeSet<AdmissionRootId> = indexed_report
            .eligible
            .iter()
            .map(|e| e.entry.admission_root_id)
            .collect();
        let exh_ids: BTreeSet<AdmissionRootId> = exhaustive_report
            .eligible
            .iter()
            .map(|e| e.entry.admission_root_id)
            .collect();
        return Err(RankingError::ParityMismatch(format!(
            "indexed eligible {:?} != exhaustive eligible {:?}",
            idx_ids, exh_ids
        )));
    }

    let idx_rej_ids: BTreeSet<AdmissionRootId> = indexed_report
        .rejected
        .iter()
        .map(|r| r.admission_root_id)
        .collect();
    let exh_rej_ids: BTreeSet<AdmissionRootId> = exhaustive_report
        .rejected
        .iter()
        .map(|r| r.admission_root_id)
        .collect();
    if idx_rej_ids != exh_rej_ids {
        return Err(RankingError::ParityMismatch(format!(
            "indexed rejected {:?} != exhaustive rejected {:?}",
            idx_rej_ids, exh_rej_ids
        )));
    }

    let tier0a_validations_saved = exhaustive_report
        .stats
        .stage2_tier0a_validations_run
        .saturating_sub(indexed_report.stats.stage2_tier0a_validations_run);
    let prefilter_pruned_count = indexed_report.stats.prefilter_pruned_count;

    Ok(ParityCheckReport {
        indexed_report,
        exhaustive_report,
        exact_eligible_parity: true,
        prefilter_pruned_count,
        tier0a_validations_saved,
    })
}

/// Validates a bounded ASCII identifier for ranking policy references.
pub fn validate_policy_ref(policy_ref: &str) -> Result<(), RankingError> {
    validate_bounded_ranking_id(policy_ref, "policy_ref").map_err(RankingError::InvalidPolicy)
}
