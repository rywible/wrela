//! Fail-closed tool-generation lineage DAG validator and admission lineage
//! reconstructor (`AU-L1` / Design Contract H).
//!
//! Given an `AdmissionLineageRecord` and a `LineageValidationContext`, `validate_lineage`
//! reconstructs the complete topologically sorted tool lineage rooted in the protected
//! basis and rejects fail-closed:
//!   1. Cycles (self-cycles and multi-hop cycles across parent, dependency, or certifying edges)
//!   2. Missing parent generations (or non-seed generations without a parent)
//!   3. Stale objective or evaluator epochs (active mismatch or parent->child regression)
//!   4. Unbound or mismatched executable/model digests (and fabricated external model digests)
//!   5. Self-certified seeds or checkers certifying themselves (directly or mutually)
//!   6. Proof-only switch policies supplied with empirical switch evidence

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, Hasher};

use super::inventory::{
    InventoryError, ToolContract, ToolRoleClass, ToolchainContractInventory, TrustTier,
    VerificationMode,
};
use super::records::{
    ModelArtifactRole, RecordError, ReproducibilityMode, SwitchDecision, SwitchEvidenceKind,
    SwitchEvidenceRecord, SwitchPolicyError, SwitchPolicyMode, ToolGenerationRecord,
    ToolImpactRecord, evaluate_switch_policy,
};

pub const ADMISSION_LINEAGE_SCHEMA_VERSION: &str = "wrela.au.admission_lineage.v1";
pub const LINEAGE_BUNDLE_SCHEMA_VERSION: &str = "wrela.au.lineage_bundle.v1";
const AUDITED_LINEAGE_HASH_DOMAIN: &str = "wrela.au.audited_admission_lineage.v1";

/// Maximum reachable generations permitted in one bounded lineage closure.
pub const MAX_LINEAGE_CLOSURE_NODES: usize = 512;

/// Admission record pinning the verified `.cas/` receipt and invoked tool generations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmissionLineageRecord {
    pub schema_version: String,
    pub admission_receipt_id: Digest,
    pub behavior_id: Digest,
    pub deploy_id: Digest,
    pub artifact_sha256: Digest,
    pub target_name: String,
    pub core_kernel_id: Digest,
    pub target_cone_id: Digest,
    pub target_cone_modules: Vec<String>,
    pub kernels_ok: u8,
    pub kernels_total: u8,
    pub sandboxed: bool,
    pub invoked_generation_ids: Vec<Digest>,
    pub active_objective_epoch: u64,
    pub active_evaluator_epoch: u64,
}

impl AdmissionLineageRecord {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            (
                "admission_receipt_id",
                JsonValue::from(self.admission_receipt_id.to_hex()),
            ),
            ("behavior_id", JsonValue::from(self.behavior_id.to_hex())),
            ("deploy_id", JsonValue::from(self.deploy_id.to_hex())),
            (
                "artifact_sha256",
                JsonValue::from(self.artifact_sha256.to_hex()),
            ),
            ("target_name", JsonValue::from(self.target_name.as_str())),
            (
                "core_kernel_id",
                JsonValue::from(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::from(self.target_cone_id.to_hex()),
            ),
            (
                "target_cone_modules",
                JsonValue::Array(
                    self.target_cone_modules
                        .iter()
                        .map(|m| JsonValue::from(m.as_str()))
                        .collect(),
                ),
            ),
            ("kernels_ok", JsonValue::from(u64::from(self.kernels_ok))),
            (
                "kernels_total",
                JsonValue::from(u64::from(self.kernels_total)),
            ),
            ("sandboxed", JsonValue::from(self.sandboxed)),
            (
                "invoked_generation_ids",
                JsonValue::Array(
                    self.invoked_generation_ids
                        .iter()
                        .map(|d| JsonValue::from(d.to_hex()))
                        .collect(),
                ),
            ),
            (
                "active_objective_epoch",
                JsonValue::from(self.active_objective_epoch),
            ),
            (
                "active_evaluator_epoch",
                JsonValue::from(self.active_evaluator_epoch),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, LineageError> {
        let schema_version = req_nonempty_str(v, "schema_version")?;
        if schema_version != ADMISSION_LINEAGE_SCHEMA_VERSION {
            return Err(LineageError::InvalidAdmission {
                detail: format!(
                    "expected schema_version '{ADMISSION_LINEAGE_SCHEMA_VERSION}', found '{schema_version}'"
                ),
            });
        }
        let kernels_ok = u8::try_from(req_u64(v, "kernels_ok")?).map_err(|_| {
            LineageError::InvalidAdmission {
                detail: "kernels_ok out of u8 range".to_string(),
            }
        })?;
        let kernels_total = u8::try_from(req_u64(v, "kernels_total")?).map_err(|_| {
            LineageError::InvalidAdmission {
                detail: "kernels_total out of u8 range".to_string(),
            }
        })?;
        let raw_mods = req_array(v, "target_cone_modules")?;
        let mut target_cone_modules = Vec::with_capacity(raw_mods.len());
        for m in raw_mods {
            let s = m.as_str().ok_or_else(|| LineageError::InvalidAdmission {
                detail: "target_cone_modules entries must be strings".to_string(),
            })?;
            target_cone_modules.push(s.to_string());
        }
        let raw_invoked = req_array(v, "invoked_generation_ids")?;
        let mut invoked_generation_ids = Vec::with_capacity(raw_invoked.len());
        for d in raw_invoked {
            let s = d.as_str().ok_or_else(|| LineageError::InvalidAdmission {
                detail: "invoked_generation_ids entries must be 64-hex strings".to_string(),
            })?;
            invoked_generation_ids.push(Digest::from_hex(s).map_err(|e| {
                LineageError::InvalidAdmission {
                    detail: format!("invalid invoked_generation_id: {e}"),
                }
            })?);
        }

        Ok(Self {
            schema_version,
            admission_receipt_id: req_digest(v, "admission_receipt_id")?,
            behavior_id: req_digest(v, "behavior_id")?,
            deploy_id: req_digest(v, "deploy_id")?,
            artifact_sha256: req_digest(v, "artifact_sha256")?,
            target_name: req_nonempty_str(v, "target_name")?,
            core_kernel_id: req_digest(v, "core_kernel_id")?,
            target_cone_id: req_digest(v, "target_cone_id")?,
            target_cone_modules,
            kernels_ok,
            kernels_total,
            sandboxed: req_bool(v, "sandboxed")?,
            invoked_generation_ids,
            active_objective_epoch: req_u64(v, "active_objective_epoch")?,
            active_evaluator_epoch: req_u64(v, "active_evaluator_epoch")?,
        })
    }
}

/// Complete validation context supplied to `validate_lineage`.
#[derive(Debug, Clone)]
pub struct LineageValidationContext<'a> {
    pub inventory: &'a ToolchainContractInventory,
    pub generations: BTreeMap<Digest, ToolGenerationRecord>,
    pub switch_evidence: Vec<SwitchEvidenceRecord>,
    pub impact_records: Vec<ToolImpactRecord>,
    pub active_objective_epoch: u64,
    pub active_evaluator_epoch: u64,
    pub switch_policy: SwitchPolicyMode,
    pub min_empirical_gain_bps: i64,
    pub require_switch_evidence_for_non_seed: bool,
    pub known_basis_receipts: BTreeSet<Digest>,
    /// Fail-closed verified local SHA-256 digests keyed by `artifact_id` or
    /// `<contract_id>:<artifact_id>` (for local model/artifact bindings) and
    /// `exec:<contract_id>`, `exec:<contract_id>:<generation_id>`, or
    /// `exec:<generation_id>` (for non-pinned local executables).
    pub verified_local_digests: BTreeMap<String, Digest>,
}

/// Serializable disk fixture bundle combining an admission record with its generation DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LineageBundle {
    pub schema_version: String,
    pub description: String,
    pub admission: AdmissionLineageRecord,
    pub generations: Vec<ToolGenerationRecord>,
    pub switch_evidence: Vec<SwitchEvidenceRecord>,
    pub impact_records: Vec<ToolImpactRecord>,
    pub known_basis_receipts: Vec<Digest>,
    pub verified_local_digests: BTreeMap<String, Digest>,
}

impl LineageBundle {
    pub fn load_from_path(path: &Path) -> Result<Self, LineageError> {
        let raw = std::fs::read_to_string(path).map_err(|e| LineageError::IoError {
            detail: format!("{}: {e}", path.display()),
        })?;
        let val = parse_json(&raw).map_err(|e| LineageError::JsonParse {
            detail: e.to_string(),
        })?;
        Self::from_json(&val)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, LineageError> {
        let schema_version = req_nonempty_str(v, "schema_version")?;
        if schema_version != LINEAGE_BUNDLE_SCHEMA_VERSION {
            return Err(LineageError::InvalidAdmission {
                detail: format!(
                    "expected bundle schema_version '{LINEAGE_BUNDLE_SCHEMA_VERSION}', found '{schema_version}'"
                ),
            });
        }
        let description = req_nonempty_str(v, "description")?;
        let admission = AdmissionLineageRecord::from_json(req_object(v, "admission")?)?;

        let raw_gens = req_array(v, "generations")?;
        let mut generations = Vec::with_capacity(raw_gens.len());
        for g in raw_gens {
            generations
                .push(ToolGenerationRecord::from_json(g).map_err(LineageError::RecordError)?);
        }

        let raw_switches = req_array(v, "switch_evidence")?;
        let mut switch_evidence = Vec::with_capacity(raw_switches.len());
        for s in raw_switches {
            switch_evidence
                .push(SwitchEvidenceRecord::from_json(s).map_err(LineageError::RecordError)?);
        }

        let raw_impacts = req_array(v, "impact_records")?;
        let mut impact_records = Vec::with_capacity(raw_impacts.len());
        for imp in raw_impacts {
            impact_records
                .push(ToolImpactRecord::from_json(imp).map_err(LineageError::RecordError)?);
        }

        let raw_basis = req_array(v, "known_basis_receipts")?;
        let mut known_basis_receipts = Vec::with_capacity(raw_basis.len());
        for b in raw_basis {
            let s = b.as_str().ok_or_else(|| LineageError::InvalidAdmission {
                detail: "known_basis_receipts must be 64-hex strings".to_string(),
            })?;
            known_basis_receipts.push(Digest::from_hex(s).map_err(|e| {
                LineageError::InvalidAdmission {
                    detail: format!("invalid basis receipt digest: {e}"),
                }
            })?);
        }

        let digest_obj = req_object(v, "verified_local_digests")?
            .as_object()
            .ok_or_else(|| LineageError::InvalidAdmission {
                detail: "verified_local_digests must be an object".to_string(),
            })?;
        let mut verified_local_digests = BTreeMap::new();
        for (k, dv) in digest_obj {
            let hex = dv.as_str().ok_or_else(|| LineageError::InvalidAdmission {
                detail: format!("verified_local_digests.{k} must be 64-hex string"),
            })?;
            let d = Digest::from_hex(hex).map_err(|e| LineageError::InvalidAdmission {
                detail: format!("invalid digest for verified_local_digests.{k}: {e}"),
            })?;
            verified_local_digests.insert(k.clone(), d);
        }

        Ok(Self {
            schema_version,
            description,
            admission,
            generations,
            switch_evidence,
            impact_records,
            known_basis_receipts,
            verified_local_digests,
        })
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            ("description", JsonValue::from(self.description.as_str())),
            ("admission", self.admission.to_json()),
            (
                "generations",
                JsonValue::Array(
                    self.generations
                        .iter()
                        .map(ToolGenerationRecord::to_json)
                        .collect(),
                ),
            ),
            (
                "switch_evidence",
                JsonValue::Array(
                    self.switch_evidence
                        .iter()
                        .map(SwitchEvidenceRecord::to_json)
                        .collect(),
                ),
            ),
            (
                "impact_records",
                JsonValue::Array(
                    self.impact_records
                        .iter()
                        .map(ToolImpactRecord::to_json)
                        .collect(),
                ),
            ),
            (
                "known_basis_receipts",
                JsonValue::Array(
                    self.known_basis_receipts
                        .iter()
                        .map(|d| JsonValue::from(d.to_hex()))
                        .collect(),
                ),
            ),
            (
                "verified_local_digests",
                JsonValue::Object(
                    self.verified_local_digests
                        .iter()
                        .map(|(k, d)| (k.clone(), JsonValue::from(d.to_hex())))
                        .collect(),
                ),
            ),
        ])
    }

    /// Builds a `LineageValidationContext` referencing this bundle and `inventory`.
    pub fn to_context<'a>(
        &self,
        inventory: &'a ToolchainContractInventory,
        switch_policy: SwitchPolicyMode,
        min_empirical_gain_bps: i64,
        require_switch_evidence_for_non_seed: bool,
    ) -> LineageValidationContext<'a> {
        let generations = self
            .generations
            .iter()
            .map(|g| (g.generation_id, g.clone()))
            .collect();
        let known_basis_receipts = self.known_basis_receipts.iter().copied().collect();
        LineageValidationContext {
            inventory,
            generations,
            switch_evidence: self.switch_evidence.clone(),
            impact_records: self.impact_records.clone(),
            active_objective_epoch: self.admission.active_objective_epoch,
            active_evaluator_epoch: self.admission.active_evaluator_epoch,
            switch_policy,
            min_empirical_gain_bps,
            require_switch_evidence_for_non_seed,
            known_basis_receipts,
            verified_local_digests: self.verified_local_digests.clone(),
        }
    }
}

/// Summary of one verified node inside the reconstructed lineage DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuditedGenerationNode {
    pub generation_id: Digest,
    pub parent_generation_id: Option<Digest>,
    pub tool_contract_id: String,
    pub role: ToolRoleClass,
    pub executable_digest: Digest,
    pub objective_epoch: u64,
    pub evaluator_epoch: u64,
    pub recovery_point_digest: Digest,
    pub reproducibility_mode: ReproducibilityMode,
}

/// Complete reconstructed and audited tool lineage for a verified admission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuditedAdmissionLineage {
    pub admission_receipt_id: Digest,
    pub behavior_id: Digest,
    pub deploy_id: Digest,
    pub artifact_sha256: Digest,
    pub target_name: String,
    pub core_kernel_id: Digest,
    pub target_cone_id: Digest,
    pub target_cone_modules: Vec<String>,
    pub ordered_generations: Vec<AuditedGenerationNode>,
    pub protected_basis_contracts: BTreeSet<String>,
    pub admitted_replaceable_contracts: BTreeSet<String>,
    pub isolated_proposer_contracts: BTreeSet<String>,
    pub validated_switches: Vec<SwitchDecision>,
    pub reproducibility_modes: BTreeSet<ReproducibilityMode>,
    pub recovery_points: BTreeMap<Digest, Digest>,
    pub edge_count: usize,
    pub lineage_digest: Digest,
}

/// Fail-closed validation errors emitted by `validate_lineage`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LineageError {
    IoError {
        detail: String,
    },
    JsonParse {
        detail: String,
    },
    InventoryError(InventoryError),
    RecordError(RecordError),
    InvalidAdmission {
        detail: String,
    },
    ClosureLimitExceeded {
        nodes: usize,
        max: usize,
    },
    MapKeyDigestMismatch {
        key: Digest,
        record_id: Digest,
    },
    UnknownToolContract {
        generation_id: Digest,
        contract_id: String,
    },
    CycleDetected {
        cycle_path: Vec<Digest>,
    },
    MissingInvokedGeneration {
        missing_generation_id: Digest,
    },
    MissingParentGeneration {
        generation_id: Digest,
        missing_parent_id: Option<Digest>,
    },
    MissingDependencyGeneration {
        generation_id: Digest,
        missing_dependency_id: Digest,
    },
    MissingCertifyingGeneration {
        generation_id: Digest,
        missing_certifier_id: Digest,
    },
    ParentContractMismatch {
        generation_id: Digest,
        tool_contract_id: String,
        parent_id: Digest,
        parent_contract_id: String,
    },
    ImpactContractMismatch {
        impact_id: Digest,
        generation_id: Digest,
        impact_contract_id: String,
        generation_contract_id: String,
    },
    StaleObjectiveEpoch {
        generation_id: Digest,
        generation_epoch: u64,
        active_epoch: u64,
    },
    StaleEvaluatorEpoch {
        generation_id: Digest,
        generation_epoch: u64,
        active_epoch: u64,
    },
    FutureObjectiveEpoch {
        generation_id: Digest,
        generation_epoch: u64,
        active_epoch: u64,
    },
    FutureEvaluatorEpoch {
        generation_id: Digest,
        generation_epoch: u64,
        active_epoch: u64,
    },
    EpochRegression {
        child_id: Digest,
        parent_id: Digest,
        axis: &'static str,
        child_epoch: u64,
        parent_epoch: u64,
    },
    UnboundArtifactDigest {
        generation_id: Digest,
        artifact_id: String,
        detail: String,
    },
    FabricatedExternalModelDigest {
        generation_id: Digest,
        artifact_id: String,
    },
    SelfCertifiedSeed {
        generation_id: Digest,
        detail: String,
    },
    SelfCertifiedGeneration {
        generation_id: Digest,
        detail: String,
    },
    ProtectedBasisAutonomousSwitchForbidden {
        generation_id: Digest,
        contract_id: String,
    },
    MissingSwitchEvidence {
        from_generation_id: Digest,
        to_generation_id: Digest,
    },
    SwitchPolicyRejected(SwitchPolicyError),
    PrivacyOrIsolationViolation {
        generation_id: Digest,
        detail: String,
    },
    GenerationIdMismatch {
        claimed: Digest,
        computed: Digest,
    },
}

impl LineageError {
    /// Deterministic rejection boundary label for audit logs and negative fixture checks.
    pub const fn rejection_boundary(&self) -> &'static str {
        match self {
            Self::IoError { .. } | Self::JsonParse { .. } => "lineage_parse",
            Self::InventoryError(_) => "toolchain_inventory",
            Self::RecordError(_) => "lineage_record_schema",
            Self::InvalidAdmission { .. } => "admission_binding",
            Self::ClosureLimitExceeded { .. } => "lineage_closure_bound",
            Self::MapKeyDigestMismatch { .. } | Self::GenerationIdMismatch { .. } => {
                "lineage_digest_integrity"
            }
            Self::UnknownToolContract { .. } | Self::ImpactContractMismatch { .. } => {
                "toolchain_contract_lookup"
            }
            Self::CycleDetected { .. } => "lineage_acyclic_dag",
            Self::MissingInvokedGeneration { .. }
            | Self::MissingParentGeneration { .. }
            | Self::MissingDependencyGeneration { .. }
            | Self::MissingCertifyingGeneration { .. }
            | Self::ParentContractMismatch { .. } => "lineage_parent_closure",
            Self::StaleObjectiveEpoch { .. }
            | Self::StaleEvaluatorEpoch { .. }
            | Self::FutureObjectiveEpoch { .. }
            | Self::FutureEvaluatorEpoch { .. }
            | Self::EpochRegression { .. } => "lineage_epoch_freshness",
            Self::UnboundArtifactDigest { .. } | Self::FabricatedExternalModelDigest { .. } => {
                "lineage_artifact_digest_binding"
            }
            Self::SelfCertifiedSeed { .. } | Self::SelfCertifiedGeneration { .. } => {
                "lineage_independent_certification"
            }
            Self::ProtectedBasisAutonomousSwitchForbidden { .. } => "protected_basis_boundary",
            Self::MissingSwitchEvidence { .. } | Self::SwitchPolicyRejected(_) => {
                "switch_evidence_policy"
            }
            Self::PrivacyOrIsolationViolation { .. } => "lineage_privacy_isolation",
        }
    }
}

impl fmt::Display for LineageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IoError { detail } => write!(f, "lineage I/O error: {detail}"),
            Self::JsonParse { detail } => write!(f, "lineage JSON parse error: {detail}"),
            Self::InventoryError(e) => write!(f, "inventory validation failed: {e}"),
            Self::RecordError(e) => write!(f, "record schema error: {e}"),
            Self::InvalidAdmission { detail } => write!(f, "invalid admission record: {detail}"),
            Self::ClosureLimitExceeded { nodes, max } => {
                write!(f, "lineage closure size {nodes} exceeds limit {max}")
            }
            Self::MapKeyDigestMismatch { key, record_id } => write!(
                f,
                "generation map key {key} does not match record generation_id {record_id}"
            ),
            Self::UnknownToolContract {
                generation_id,
                contract_id,
            } => write!(
                f,
                "generation {generation_id} references unknown tool contract '{contract_id}'"
            ),
            Self::CycleDetected { cycle_path } => {
                let path_str: Vec<String> = cycle_path.iter().map(Digest::to_hex).collect();
                write!(
                    f,
                    "cycle detected in tool lineage DAG: {}",
                    path_str.join(" -> ")
                )
            }
            Self::MissingInvokedGeneration {
                missing_generation_id,
            } => write!(
                f,
                "invoked generation {missing_generation_id} missing from lineage graph"
            ),
            Self::MissingParentGeneration {
                generation_id,
                missing_parent_id,
            } => match missing_parent_id {
                Some(pid) => write!(
                    f,
                    "generation {generation_id} references missing parent generation {pid}"
                ),
                None => write!(
                    f,
                    "non-seed generation {generation_id} is missing required parent_generation_id"
                ),
            },
            Self::MissingDependencyGeneration {
                generation_id,
                missing_dependency_id,
            } => write!(
                f,
                "generation {generation_id} references missing dependency generation {missing_dependency_id}"
            ),
            Self::MissingCertifyingGeneration {
                generation_id,
                missing_certifier_id,
            } => write!(
                f,
                "generation {generation_id} references missing certifying generation {missing_certifier_id}"
            ),
            Self::ParentContractMismatch {
                generation_id,
                tool_contract_id,
                parent_id,
                parent_contract_id,
            } => write!(
                f,
                "cross-contract parent forbidden: generation {generation_id} ('{tool_contract_id}') cannot have parent {parent_id} ('{parent_contract_id}')"
            ),
            Self::ImpactContractMismatch {
                impact_id,
                generation_id,
                impact_contract_id,
                generation_contract_id,
            } => write!(
                f,
                "impact record {impact_id} claims tool_contract_id '{impact_contract_id}' for generation {generation_id}, but generation belongs to '{generation_contract_id}'"
            ),
            Self::StaleObjectiveEpoch {
                generation_id,
                generation_epoch,
                active_epoch,
            } => write!(
                f,
                "stale objective epoch on generation {generation_id}: generation={generation_epoch}, active={active_epoch}"
            ),
            Self::StaleEvaluatorEpoch {
                generation_id,
                generation_epoch,
                active_epoch,
            } => write!(
                f,
                "stale evaluator epoch on generation {generation_id}: generation={generation_epoch}, active={active_epoch}"
            ),
            Self::FutureObjectiveEpoch {
                generation_id,
                generation_epoch,
                active_epoch,
            } => write!(
                f,
                "future objective epoch on generation {generation_id}: generation={generation_epoch} > active={active_epoch}"
            ),
            Self::FutureEvaluatorEpoch {
                generation_id,
                generation_epoch,
                active_epoch,
            } => write!(
                f,
                "future evaluator epoch on generation {generation_id}: generation={generation_epoch} > active={active_epoch}"
            ),
            Self::EpochRegression {
                child_id,
                parent_id,
                axis,
                child_epoch,
                parent_epoch,
            } => write!(
                f,
                "{axis} regression: child {child_id} ({child_epoch}) < parent {parent_id} ({parent_epoch})"
            ),
            Self::UnboundArtifactDigest {
                generation_id,
                artifact_id,
                detail,
            } => write!(
                f,
                "unbound artifact digest on generation {generation_id} ('{artifact_id}'): {detail}"
            ),
            Self::FabricatedExternalModelDigest {
                generation_id,
                artifact_id,
            } => write!(
                f,
                "external provider model '{artifact_id}' on generation {generation_id} must not invent a local_digest"
            ),
            Self::SelfCertifiedSeed {
                generation_id,
                detail,
            } => write!(
                f,
                "self-certified or unanchored seed {generation_id}: {detail}"
            ),
            Self::SelfCertifiedGeneration {
                generation_id,
                detail,
            } => write!(f, "self-certified generation {generation_id}: {detail}"),
            Self::ProtectedBasisAutonomousSwitchForbidden {
                generation_id,
                contract_id,
            } => write!(
                f,
                "ProtectedBasis contract '{contract_id}' (generation {generation_id}) cannot undergo autonomous parent->child switch; offline repo review and clean bootstrap required"
            ),
            Self::MissingSwitchEvidence {
                from_generation_id,
                to_generation_id,
            } => write!(
                f,
                "missing SwitchEvidenceRecord for transition {from_generation_id} -> {to_generation_id}"
            ),
            Self::SwitchPolicyRejected(e) => write!(f, "switch policy rejected: {e}"),
            Self::PrivacyOrIsolationViolation {
                generation_id,
                detail,
            } => write!(
                f,
                "privacy or evaluator isolation violation on generation {generation_id}: {detail}"
            ),
            Self::GenerationIdMismatch { claimed, computed } => write!(
                f,
                "generation_id digest mismatch: claimed {claimed}, computed {computed}"
            ),
        }
    }
}

impl std::error::Error for LineageError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VisitColor {
    Gray,
    Black,
}

/// Validates and reconstructs the complete audited tool lineage DAG for an admission.
pub fn validate_lineage(
    admission: &AdmissionLineageRecord,
    ctx: &LineageValidationContext<'_>,
) -> Result<AuditedAdmissionLineage, LineageError> {
    // 1. Validate installed toolchain inventory (enforces zero implicit privileged plugin class).
    ctx.inventory
        .validate()
        .map_err(LineageError::InventoryError)?;

    // 2. Validate admission record integrity & 6/6 sandboxed quorum.
    validate_admission_header(admission, ctx)?;

    // 3. Validate map key integrity in ctx.generations.
    let zero = Digest::from_bytes([0u8; 32]);
    for (&k, rec) in &ctx.generations {
        if k == zero || k != rec.generation_id {
            return Err(LineageError::MapKeyDigestMismatch {
                key: k,
                record_id: rec.generation_id,
            });
        }
    }

    // 3b. Index all switch evidence by (from, to) fail-closed before DFS so duplicates
    //     cannot silently overwrite earlier entries and evaluator edges participate in DFS.
    let mut switch_by_edge: BTreeMap<(Digest, Digest), &SwitchEvidenceRecord> = BTreeMap::new();
    for sw in &ctx.switch_evidence {
        if sw.from_generation_id == zero {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::InvalidZeroDigest {
                    field: "from_generation_id",
                },
            ));
        }
        if sw.to_generation_id == zero {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::InvalidZeroDigest {
                    field: "to_generation_id",
                },
            ));
        }
        if sw.from_generation_id == sw.to_generation_id {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::SelfTransition {
                    generation_id: sw.to_generation_id,
                },
            ));
        }
        if switch_by_edge
            .insert((sw.from_generation_id, sw.to_generation_id), sw)
            .is_some()
        {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::DuplicateSwitchEvidence {
                    from_generation_id: sw.from_generation_id,
                    to_generation_id: sw.to_generation_id,
                },
            ));
        }
    }

    // 4. Verify all directly invoked generations exist.
    for &gid in &admission.invoked_generation_ids {
        if !ctx.generations.contains_key(&gid) {
            return Err(LineageError::MissingInvokedGeneration {
                missing_generation_id: gid,
            });
        }
    }

    // 5. Traverse reachable closure with explicit self-certification, missing-parent,
    //    empirical-evaluator traversal, and 3-color DFS cycle detection producing
    //    deterministic topological order (ancestors/dependencies/certifiers/evaluators
    //    BEFORE dependents).
    let mut colors: BTreeMap<Digest, VisitColor> = BTreeMap::new();
    let mut stack: Vec<Digest> = Vec::new();
    let mut topo_order: Vec<Digest> = Vec::new();
    let mut edge_count = 0usize;

    for &root in &admission.invoked_generation_ids {
        dfs_validate_topology(
            root,
            ctx,
            &switch_by_edge,
            &mut colors,
            &mut stack,
            &mut topo_order,
            &mut edge_count,
        )?;
    }

    // 5b. Compute active dependency closure (following dependency edges from invoked roots,
    //     not historical parent edges) and active certifying/evaluator nodes so stale-epoch
    //     checks cover active IsolatedProposer dependencies and active certifiers/evaluators
    //     while allowing <= active_epoch reuse for historical parents and immutable snapshots.
    let invoked_set: BTreeSet<Digest> = admission.invoked_generation_ids.iter().copied().collect();
    let (active_dep_closure, active_cert_and_eval_set) =
        compute_active_epoch_sets(&invoked_set, &switch_by_edge, ctx);

    // 6. Validate every reachable generation's contract, seed/checker certification,
    //    epochs, digest bindings, provenance isolation, and content-addressed ID integrity.
    let mut protected_basis_contracts = BTreeSet::new();
    let mut admitted_replaceable_contracts = BTreeSet::new();
    let mut isolated_proposer_contracts = BTreeSet::new();
    let mut reproducibility_modes = BTreeSet::new();
    let mut recovery_points = BTreeMap::new();
    let mut ordered_nodes = Vec::with_capacity(topo_order.len());
    let mut validated_switches = Vec::new();
    let mut validated_switch_edges: BTreeSet<(Digest, Digest)> = BTreeSet::new();

    for &gid in &topo_order {
        let g = &ctx.generations[&gid];
        let contract = ctx.inventory.get(&g.tool_contract_id).ok_or_else(|| {
            LineageError::UnknownToolContract {
                generation_id: g.generation_id,
                contract_id: g.tool_contract_id.clone(),
            }
        })?;

        // 6a. Self-certification, role eligibility, and ProtectedBasis seed anchoring checks.
        validate_independent_certification(admission, g, contract, ctx)?;

        // 6b. ProtectedBasis cannot have autonomous parent->child switch edges.
        if contract.role == ToolRoleClass::ProtectedBasis && !g.is_seed_generation {
            return Err(LineageError::ProtectedBasisAutonomousSwitchForbidden {
                generation_id: g.generation_id,
                contract_id: g.tool_contract_id.clone(),
            });
        }

        // 6c. Same-contract parent, parent->child monotonicity, future-epoch rejection,
        //     and active-epoch freshness.
        if let Some(pid) = g.parent_generation_id {
            let parent = &ctx.generations[&pid];
            if parent.tool_contract_id != g.tool_contract_id {
                return Err(LineageError::ParentContractMismatch {
                    generation_id: g.generation_id,
                    tool_contract_id: g.tool_contract_id.clone(),
                    parent_id: pid,
                    parent_contract_id: parent.tool_contract_id.clone(),
                });
            }
            if g.objective_epoch < parent.objective_epoch {
                return Err(LineageError::EpochRegression {
                    child_id: g.generation_id,
                    parent_id: pid,
                    axis: "objective_epoch",
                    child_epoch: g.objective_epoch,
                    parent_epoch: parent.objective_epoch,
                });
            }
            if g.evaluator_epoch < parent.evaluator_epoch {
                return Err(LineageError::EpochRegression {
                    child_id: g.generation_id,
                    parent_id: pid,
                    axis: "evaluator_epoch",
                    child_epoch: g.evaluator_epoch,
                    parent_epoch: parent.evaluator_epoch,
                });
            }
        }
        if g.objective_epoch > ctx.active_objective_epoch {
            return Err(LineageError::FutureObjectiveEpoch {
                generation_id: g.generation_id,
                generation_epoch: g.objective_epoch,
                active_epoch: ctx.active_objective_epoch,
            });
        }
        if g.evaluator_epoch > ctx.active_evaluator_epoch {
            return Err(LineageError::FutureEvaluatorEpoch {
                generation_id: g.generation_id,
                generation_epoch: g.evaluator_epoch,
                active_epoch: ctx.active_evaluator_epoch,
            });
        }
        let requires_active_epoch = contract.role != ToolRoleClass::ProtectedBasis
            && (invoked_set.contains(&gid)
                || (active_dep_closure.contains(&gid)
                    && contract.role == ToolRoleClass::IsolatedProposer)
                || active_cert_and_eval_set.contains(&gid));
        if requires_active_epoch {
            if g.objective_epoch != ctx.active_objective_epoch {
                return Err(LineageError::StaleObjectiveEpoch {
                    generation_id: g.generation_id,
                    generation_epoch: g.objective_epoch,
                    active_epoch: ctx.active_objective_epoch,
                });
            }
            if g.evaluator_epoch != ctx.active_evaluator_epoch {
                return Err(LineageError::StaleEvaluatorEpoch {
                    generation_id: g.generation_id,
                    generation_epoch: g.evaluator_epoch,
                    active_epoch: ctx.active_evaluator_epoch,
                });
            }
        }

        // 6d. Fail-closed executable, model/weight, prooflib, ledger, and recovery digest bindings.
        validate_artifact_digest_bindings(g, contract, ctx)?;

        // 6e. Data provenance privacy & evaluator isolation checks.
        if !g.data_provenance.public_only {
            return Err(LineageError::PrivacyOrIsolationViolation {
                generation_id: g.generation_id,
                detail: "data_provenance.public_only must be true".to_string(),
            });
        }
        if !g.data_provenance.sealed_panel_excluded {
            return Err(LineageError::PrivacyOrIsolationViolation {
                generation_id: g.generation_id,
                detail: "data_provenance.sealed_panel_excluded must be true".to_string(),
            });
        }

        // 6f. Switch evidence evaluation for parent->child transitions.
        if let Some(pid) = g.parent_generation_id {
            if let Some(sw) = switch_by_edge.get(&(pid, g.generation_id)) {
                let decision = validate_switch_evidence_in_context(
                    sw,
                    g.objective_epoch,
                    g.evaluator_epoch,
                    ctx,
                )?;
                validated_switch_edges.insert((pid, g.generation_id));
                validated_switches.push(decision);
            } else if ctx.require_switch_evidence_for_non_seed {
                return Err(LineageError::MissingSwitchEvidence {
                    from_generation_id: pid,
                    to_generation_id: g.generation_id,
                });
            }
        }

        match contract.role {
            ToolRoleClass::ProtectedBasis => {
                protected_basis_contracts.insert(g.tool_contract_id.clone());
            }
            ToolRoleClass::AdmittedReplaceableImpl => {
                admitted_replaceable_contracts.insert(g.tool_contract_id.clone());
            }
            ToolRoleClass::IsolatedProposer => {
                isolated_proposer_contracts.insert(g.tool_contract_id.clone());
            }
        }
        reproducibility_modes.insert(g.reproducibility_mode);
        recovery_points.insert(g.generation_id, g.recovery_point_digest);
        ordered_nodes.push(AuditedGenerationNode {
            generation_id: g.generation_id,
            parent_generation_id: g.parent_generation_id,
            tool_contract_id: g.tool_contract_id.clone(),
            role: contract.role,
            executable_digest: g.executable_digest,
            objective_epoch: g.objective_epoch,
            evaluator_epoch: g.evaluator_epoch,
            recovery_point_digest: g.recovery_point_digest,
            reproducibility_mode: g.reproducibility_mode,
        });
    }

    // 6g. Content-addressed generation_id integrity check across all reachable nodes.
    for &gid in &topo_order {
        let g = &ctx.generations[&gid];
        let computed_id = g.compute_generation_id();
        if g.generation_id != computed_id {
            return Err(LineageError::GenerationIdMismatch {
                claimed: g.generation_id,
                computed: computed_id,
            });
        }
    }

    // 6h. Validate EVERY remaining SwitchEvidenceRecord in ctx.switch_evidence fail-closed
    //     so unreferenced, tampered, or evaluator-compromised switch records never bypass checks.
    for sw in &ctx.switch_evidence {
        if validated_switch_edges.contains(&(sw.from_generation_id, sw.to_generation_id)) {
            continue;
        }
        let Some(from_gen) = ctx.generations.get(&sw.from_generation_id) else {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::InvalidSwitchEndpoints {
                    from_generation_id: sw.from_generation_id,
                    to_generation_id: sw.to_generation_id,
                    detail: "from_generation_id is absent from lineage graph".to_string(),
                },
            ));
        };
        let Some(to_gen) = ctx.generations.get(&sw.to_generation_id) else {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::InvalidSwitchEndpoints {
                    from_generation_id: sw.from_generation_id,
                    to_generation_id: sw.to_generation_id,
                    detail: "to_generation_id is absent from lineage graph".to_string(),
                },
            ));
        };
        if from_gen.tool_contract_id != to_gen.tool_contract_id {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::InvalidSwitchEndpoints {
                    from_generation_id: sw.from_generation_id,
                    to_generation_id: sw.to_generation_id,
                    detail: format!(
                        "cross-contract switch evidence forbidden ('{}' -> '{}')",
                        from_gen.tool_contract_id, to_gen.tool_contract_id
                    ),
                },
            ));
        }
        validate_switch_evidence_in_context(
            sw,
            to_gen.objective_epoch,
            to_gen.evaluator_epoch,
            ctx,
        )?;
        if let SwitchEvidenceKind::EmpiricalSwitch(emp) = &sw.kind {
            let mut tmp_colors = BTreeMap::new();
            let mut tmp_stack = vec![sw.to_generation_id];
            let mut tmp_topo = Vec::new();
            let mut tmp_edges = 0usize;
            tmp_colors.insert(sw.to_generation_id, VisitColor::Gray);
            dfs_validate_topology(
                emp.independent_evaluator_generation_id,
                ctx,
                &switch_by_edge,
                &mut tmp_colors,
                &mut tmp_stack,
                &mut tmp_topo,
                &mut tmp_edges,
            )?;
        }
    }

    // 7. Validate every supplied impact record, verifying contract existence and exact
    //    generation->contract parity whenever the referenced generation exists.
    for imp in &ctx.impact_records {
        imp.validate().map_err(LineageError::RecordError)?;
        if ctx.inventory.get(&imp.tool_contract_id).is_none() {
            return Err(LineageError::UnknownToolContract {
                generation_id: imp.generation_id,
                contract_id: imp.tool_contract_id.clone(),
            });
        }
        if let Some(gen_rec) = ctx.generations.get(&imp.generation_id)
            && imp.tool_contract_id != gen_rec.tool_contract_id
        {
            return Err(LineageError::ImpactContractMismatch {
                impact_id: imp.impact_id,
                generation_id: imp.generation_id,
                impact_contract_id: imp.tool_contract_id.clone(),
                generation_contract_id: gen_rec.tool_contract_id.clone(),
            });
        }
    }

    // 8. Compute canonical domain-separated digest of the reconstructed audited lineage.
    let lineage_digest = compute_audited_lineage_digest(admission, &ordered_nodes, edge_count);

    Ok(AuditedAdmissionLineage {
        admission_receipt_id: admission.admission_receipt_id,
        behavior_id: admission.behavior_id,
        deploy_id: admission.deploy_id,
        artifact_sha256: admission.artifact_sha256,
        target_name: admission.target_name.clone(),
        core_kernel_id: admission.core_kernel_id,
        target_cone_id: admission.target_cone_id,
        target_cone_modules: admission.target_cone_modules.clone(),
        ordered_generations: ordered_nodes,
        protected_basis_contracts,
        admitted_replaceable_contracts,
        isolated_proposer_contracts,
        validated_switches,
        reproducibility_modes,
        recovery_points,
        edge_count,
        lineage_digest,
    })
}

fn validate_admission_header(
    admission: &AdmissionLineageRecord,
    ctx: &LineageValidationContext<'_>,
) -> Result<(), LineageError> {
    if admission.schema_version != ADMISSION_LINEAGE_SCHEMA_VERSION {
        return Err(LineageError::InvalidAdmission {
            detail: format!(
                "unsupported admission schema_version '{}'",
                admission.schema_version
            ),
        });
    }
    let zero = Digest::from_bytes([0u8; 32]);
    if admission.admission_receipt_id == zero
        || admission.behavior_id == zero
        || admission.deploy_id == zero
        || admission.artifact_sha256 == zero
        || admission.core_kernel_id == zero
        || admission.target_cone_id == zero
    {
        return Err(LineageError::InvalidAdmission {
            detail: "admission digests must all be non-zero".to_string(),
        });
    }
    if admission.core_kernel_id != ctx.inventory.core_kernel_id {
        return Err(LineageError::InvalidAdmission {
            detail: format!(
                "admission core_kernel_id {} does not match inventory core_kernel_id {}",
                admission.core_kernel_id, ctx.inventory.core_kernel_id
            ),
        });
    }
    if !admission.sandboxed || admission.kernels_ok != 6 || admission.kernels_total != 6 {
        return Err(LineageError::InvalidAdmission {
            detail: format!(
                "admission requires sandboxed 6/6 kernel quorum, found sandboxed={} {}/{}",
                admission.sandboxed, admission.kernels_ok, admission.kernels_total
            ),
        });
    }
    if admission.invoked_generation_ids.is_empty() {
        return Err(LineageError::InvalidAdmission {
            detail: "invoked_generation_ids must be non-empty".to_string(),
        });
    }
    if admission.active_objective_epoch != ctx.active_objective_epoch {
        return Err(LineageError::InvalidAdmission {
            detail: format!(
                "admission active_objective_epoch ({}) != context active_objective_epoch ({})",
                admission.active_objective_epoch, ctx.active_objective_epoch
            ),
        });
    }
    if admission.active_evaluator_epoch != ctx.active_evaluator_epoch {
        return Err(LineageError::InvalidAdmission {
            detail: format!(
                "admission active_evaluator_epoch ({}) != context active_evaluator_epoch ({})",
                admission.active_evaluator_epoch, ctx.active_evaluator_epoch
            ),
        });
    }
    if ctx.known_basis_receipts.contains(&zero) {
        return Err(LineageError::InvalidAdmission {
            detail: "known_basis_receipts must not contain an all-zero digest".to_string(),
        });
    }
    Ok(())
}

fn compute_active_epoch_sets(
    invoked_set: &BTreeSet<Digest>,
    switch_by_edge: &BTreeMap<(Digest, Digest), &SwitchEvidenceRecord>,
    ctx: &LineageValidationContext<'_>,
) -> (BTreeSet<Digest>, BTreeSet<Digest>) {
    let mut active_dep_closure: BTreeSet<Digest> = BTreeSet::new();
    let mut worklist: Vec<Digest> = invoked_set.iter().copied().collect();
    while let Some(gid) = worklist.pop() {
        if !active_dep_closure.insert(gid) {
            continue;
        }
        if let Some(g) = ctx.generations.get(&gid) {
            for &dep in &g.dependency_generation_ids {
                if !active_dep_closure.contains(&dep) {
                    worklist.push(dep);
                }
            }
        }
    }

    let mut active_cert_and_eval_set: BTreeSet<Digest> = BTreeSet::new();
    for &gid in &active_dep_closure {
        let Some(g) = ctx.generations.get(&gid) else {
            continue;
        };
        let is_active_subject = invoked_set.contains(&gid)
            || ctx
                .inventory
                .get(&g.tool_contract_id)
                .is_some_and(|c| c.role == ToolRoleClass::IsolatedProposer);
        if !is_active_subject {
            continue;
        }
        if let Some(cid) = g.certifying_generation_id {
            active_cert_and_eval_set.insert(cid);
        }
        if let Some(pid) = g.parent_generation_id
            && let Some(sw) = switch_by_edge.get(&(pid, gid))
            && let SwitchEvidenceKind::EmpiricalSwitch(emp) = &sw.kind
        {
            active_cert_and_eval_set.insert(emp.independent_evaluator_generation_id);
        }
    }

    (active_dep_closure, active_cert_and_eval_set)
}

fn validate_switch_evidence_in_context(
    sw: &SwitchEvidenceRecord,
    expected_objective_epoch: u64,
    expected_evaluator_epoch: u64,
    ctx: &LineageValidationContext<'_>,
) -> Result<SwitchDecision, LineageError> {
    let decision = evaluate_switch_policy(
        ctx.switch_policy,
        ctx.min_empirical_gain_bps,
        expected_objective_epoch,
        expected_evaluator_epoch,
        sw,
    )
    .map_err(LineageError::SwitchPolicyRejected)?;

    let zero = Digest::from_bytes([0u8; 32]);
    match &sw.kind {
        SwitchEvidenceKind::ProvedSwitch(p) => {
            if p.core_kernel_id != ctx.inventory.core_kernel_id {
                return Err(LineageError::SwitchPolicyRejected(
                    SwitchPolicyError::ProvedCoreKernelMismatch {
                        expected: ctx.inventory.core_kernel_id,
                        actual: p.core_kernel_id,
                    },
                ));
            }
            if p.incumbent_basis_receipt_id == zero
                || !ctx
                    .known_basis_receipts
                    .contains(&p.incumbent_basis_receipt_id)
            {
                return Err(LineageError::SwitchPolicyRejected(
                    SwitchPolicyError::ProvedUnknownBasisReceipt {
                        receipt_id: p.incumbent_basis_receipt_id,
                    },
                ));
            }
        }
        SwitchEvidenceKind::EmpiricalSwitch(e) => {
            let eval_id = e.independent_evaluator_generation_id;
            let Some(eval_gen) = ctx.generations.get(&eval_id) else {
                return Err(LineageError::SwitchPolicyRejected(
                    SwitchPolicyError::MissingEvaluatorGeneration {
                        evaluator_generation_id: eval_id,
                    },
                ));
            };
            let eval_contract = ctx
                .inventory
                .get(&eval_gen.tool_contract_id)
                .ok_or_else(|| LineageError::UnknownToolContract {
                    generation_id: eval_gen.generation_id,
                    contract_id: eval_gen.tool_contract_id.clone(),
                })?;
            if eval_contract.role == ToolRoleClass::IsolatedProposer {
                return Err(LineageError::SwitchPolicyRejected(
                    SwitchPolicyError::UntrustedEvaluatorRole {
                        evaluator_generation_id: eval_id,
                        contract_id: eval_gen.tool_contract_id.clone(),
                    },
                ));
            }
            if eval_gen.evaluator_epoch != sw.evaluator_epoch {
                return Err(LineageError::SwitchPolicyRejected(
                    SwitchPolicyError::EvaluatorEpochMismatch {
                        evaluator_generation_id: eval_id,
                        evaluator_generation_epoch: eval_gen.evaluator_epoch,
                        evidence_epoch: sw.evaluator_epoch,
                    },
                ));
            }
        }
    }

    Ok(decision)
}

fn dfs_validate_topology(
    gid: Digest,
    ctx: &LineageValidationContext<'_>,
    switch_by_edge: &BTreeMap<(Digest, Digest), &SwitchEvidenceRecord>,
    colors: &mut BTreeMap<Digest, VisitColor>,
    stack: &mut Vec<Digest>,
    topo_order: &mut Vec<Digest>,
    edge_count: &mut usize,
) -> Result<(), LineageError> {
    if let Some(&color) = colors.get(&gid) {
        return match color {
            VisitColor::Black => Ok(()),
            VisitColor::Gray => {
                let start = stack.iter().position(|&d| d == gid).unwrap_or(0);
                let mut cycle = stack[start..].to_vec();
                cycle.push(gid);
                Err(LineageError::CycleDetected { cycle_path: cycle })
            }
        };
    }

    if colors.len() >= MAX_LINEAGE_CLOSURE_NODES {
        return Err(LineageError::ClosureLimitExceeded {
            nodes: colors.len() + 1,
            max: MAX_LINEAGE_CLOSURE_NODES,
        });
    }

    let g = &ctx.generations[&gid];

    // Check explicit direct self-certification before generic cycle detection so the
    // exact security violation is reported clearly.
    if g.certifying_generation_id == Some(gid) {
        return if g.is_seed_generation {
            Err(LineageError::SelfCertifiedSeed {
                generation_id: gid,
                detail: "seed generation cannot list itself as certifying_generation_id"
                    .to_string(),
            })
        } else {
            Err(LineageError::SelfCertifiedGeneration {
                generation_id: gid,
                detail: "generation cannot list itself as certifying_generation_id".to_string(),
            })
        };
    }

    // Check missing parent on non-seed generation.
    if !g.is_seed_generation && g.parent_generation_id.is_none() {
        return Err(LineageError::MissingParentGeneration {
            generation_id: gid,
            missing_parent_id: None,
        });
    }

    colors.insert(gid, VisitColor::Gray);
    stack.push(gid);

    // 1. Parent edge
    if let Some(pid) = g.parent_generation_id {
        *edge_count += 1;
        if pid == gid {
            return Err(LineageError::CycleDetected {
                cycle_path: vec![gid, pid],
            });
        }
        if !ctx.generations.contains_key(&pid) {
            return Err(LineageError::MissingParentGeneration {
                generation_id: gid,
                missing_parent_id: Some(pid),
            });
        }
        dfs_validate_topology(
            pid,
            ctx,
            switch_by_edge,
            colors,
            stack,
            topo_order,
            edge_count,
        )?;
    }

    // 2. Dependency edges
    for &dep in &g.dependency_generation_ids {
        *edge_count += 1;
        if dep == gid {
            return Err(LineageError::CycleDetected {
                cycle_path: vec![gid, dep],
            });
        }
        if !ctx.generations.contains_key(&dep) {
            return Err(LineageError::MissingDependencyGeneration {
                generation_id: gid,
                missing_dependency_id: dep,
            });
        }
        dfs_validate_topology(
            dep,
            ctx,
            switch_by_edge,
            colors,
            stack,
            topo_order,
            edge_count,
        )?;
    }

    // 3. Certifying generation edge (must be acyclic; a cycle through certifying_generation_id
    //    is a mutual self-certification attack!).
    if let Some(cid) = g.certifying_generation_id {
        *edge_count += 1;
        if !ctx.generations.contains_key(&cid) {
            return Err(LineageError::MissingCertifyingGeneration {
                generation_id: gid,
                missing_certifier_id: cid,
            });
        }
        if colors.get(&cid) == Some(&VisitColor::Gray) {
            return Err(LineageError::SelfCertifiedGeneration {
                generation_id: gid,
                detail: format!(
                    "mutual self-certification cycle detected through certifying_generation_id {cid}"
                ),
            });
        }
        dfs_validate_topology(
            cid,
            ctx,
            switch_by_edge,
            colors,
            stack,
            topo_order,
            edge_count,
        )?;
    }

    // 4. Independent evaluator edge for EmpiricalSwitch evidence (rejects missing
    //    evaluators, direct self/incumbent evaluation, and indirect evaluator cycles).
    if let Some(pid) = g.parent_generation_id
        && let Some(sw) = switch_by_edge.get(&(pid, gid))
        && let SwitchEvidenceKind::EmpiricalSwitch(emp) = &sw.kind
    {
        let eval_id = emp.independent_evaluator_generation_id;
        let zero = Digest::from_bytes([0u8; 32]);
        if eval_id == zero {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::InvalidZeroDigest {
                    field: "independent_evaluator_generation_id",
                },
            ));
        }
        if eval_id == gid {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::SelfEvaluatedCandidate { generation_id: gid },
            ));
        }
        if eval_id == pid {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::IncumbentSelfEvaluated { generation_id: pid },
            ));
        }
        if !ctx.generations.contains_key(&eval_id) {
            return Err(LineageError::SwitchPolicyRejected(
                SwitchPolicyError::MissingEvaluatorGeneration {
                    evaluator_generation_id: eval_id,
                },
            ));
        }
        *edge_count += 1;
        dfs_validate_topology(
            eval_id,
            ctx,
            switch_by_edge,
            colors,
            stack,
            topo_order,
            edge_count,
        )?;
    }

    stack.pop();
    colors.insert(gid, VisitColor::Black);
    topo_order.push(gid);
    Ok(())
}

fn validate_protected_basis_seed_anchor(
    admission: &AdmissionLineageRecord,
    g: &ToolGenerationRecord,
    contract: &ToolContract,
    ctx: &LineageValidationContext<'_>,
) -> Result<(), LineageError> {
    match contract.tier {
        TrustTier::Tier0A => {
            let expected = contract
                .current_realization_ref
                .pinned_digest
                .unwrap_or(ctx.inventory.core_kernel_id);
            if g.executable_digest != expected {
                return Err(LineageError::SelfCertifiedSeed {
                    generation_id: g.generation_id,
                    detail: format!(
                        "Tier 0A ProtectedBasis seed '{}' executable_digest {} does not match pinned basis anchor {expected}",
                        g.tool_contract_id, g.executable_digest
                    ),
                });
            }
        }
        TrustTier::Tier0B => {
            if admission.target_cone_modules.is_empty() {
                return Err(LineageError::SelfCertifiedSeed {
                    generation_id: g.generation_id,
                    detail: format!(
                        "Tier 0B ProtectedBasis seed '{}' cannot be anchored when admission.target_cone_modules is empty",
                        g.tool_contract_id
                    ),
                });
            }
            if g.executable_digest != admission.target_cone_id {
                return Err(LineageError::SelfCertifiedSeed {
                    generation_id: g.generation_id,
                    detail: format!(
                        "Tier 0B ProtectedBasis seed '{}' executable_digest {} does not match admission.target_cone_id {}",
                        g.tool_contract_id, g.executable_digest, admission.target_cone_id
                    ),
                });
            }
            if let Some(pinned) = contract.current_realization_ref.pinned_digest {
                let exec_hex = g.executable_digest.to_hex();
                let listed_in_trusted_cones = contract.trusted_inputs.iter().any(|ti| {
                    ti.starts_with("target_cone_id:")
                        && ti.rsplit(':').next() == Some(exec_hex.as_str())
                });
                if g.executable_digest != pinned && !listed_in_trusted_cones {
                    return Err(LineageError::SelfCertifiedSeed {
                        generation_id: g.generation_id,
                        detail: format!(
                            "Tier 0B ProtectedBasis seed '{}' executable_digest {} does not match pinned_digest {pinned} or any pinned target_cone_id in trusted_inputs",
                            g.tool_contract_id, g.executable_digest
                        ),
                    });
                }
            }
        }
        TrustTier::Tier1 => {
            if g.executable_digest != ctx.inventory.runtime_id {
                return Err(LineageError::SelfCertifiedSeed {
                    generation_id: g.generation_id,
                    detail: format!(
                        "Tier 1 ProtectedBasis seed '{}' executable_digest {} does not match inventory runtime_id {}",
                        g.tool_contract_id, g.executable_digest, ctx.inventory.runtime_id
                    ),
                });
            }
            if let Some(pinned) = contract.current_realization_ref.pinned_digest
                && g.executable_digest != pinned
            {
                return Err(LineageError::SelfCertifiedSeed {
                    generation_id: g.generation_id,
                    detail: format!(
                        "Tier 1 ProtectedBasis seed '{}' executable_digest {} does not match pinned_digest {pinned}",
                        g.tool_contract_id, g.executable_digest
                    ),
                });
            }
        }
        _ => {
            let Some(pinned) = contract.current_realization_ref.pinned_digest else {
                return Err(LineageError::SelfCertifiedSeed {
                    generation_id: g.generation_id,
                    detail: format!(
                        "ProtectedBasis seed '{}' has no pinned_digest anchor",
                        g.tool_contract_id
                    ),
                });
            };
            if g.executable_digest != pinned {
                return Err(LineageError::SelfCertifiedSeed {
                    generation_id: g.generation_id,
                    detail: format!(
                        "ProtectedBasis seed '{}' executable_digest {} does not match pinned_digest {pinned}",
                        g.tool_contract_id, g.executable_digest
                    ),
                });
            }
        }
    }
    Ok(())
}

fn certification_error(g: &ToolGenerationRecord, detail: String) -> LineageError {
    if g.is_seed_generation {
        LineageError::SelfCertifiedSeed {
            generation_id: g.generation_id,
            detail,
        }
    } else {
        LineageError::SelfCertifiedGeneration {
            generation_id: g.generation_id,
            detail,
        }
    }
}

fn validate_independent_certification(
    admission: &AdmissionLineageRecord,
    g: &ToolGenerationRecord,
    contract: &ToolContract,
    ctx: &LineageValidationContext<'_>,
) -> Result<(), LineageError> {
    let zero = Digest::from_bytes([0u8; 32]);
    if g.certifying_generation_id == Some(g.generation_id) {
        return Err(certification_error(
            g,
            "generation cannot certify itself".to_string(),
        ));
    }

    // Fail closed whenever certifying_basis_receipt_id is present but unknown or self-referential,
    // even if certifying_generation_id is also populated.
    let mut has_known_basis_receipt = false;
    if let Some(rid) = g.certifying_basis_receipt_id {
        if rid == zero || rid == g.generation_id || rid == g.executable_digest {
            return Err(certification_error(
                g,
                "certifying_basis_receipt_id cannot be zero or equal generation_id/executable_digest"
                    .to_string(),
            ));
        }
        if !ctx.known_basis_receipts.contains(&rid) {
            return Err(certification_error(
                g,
                format!("certifying_basis_receipt_id {rid} is not in known_basis_receipts"),
            ));
        }
        has_known_basis_receipt = true;
    }

    // Validate certifying_generation_id whenever present:
    // - NEVER allow an IsolatedProposer to certify ANY generation (including another IsolatedProposer).
    // - For VerificationMode::SixKernelSandboxedQuorum, require a ProtectedBasis certifier.
    let mut has_independent_gen = false;
    let mut has_basis_cert_gen = false;
    if let Some(cid) = g.certifying_generation_id {
        let Some(cert_gen) = ctx.generations.get(&cid) else {
            return Err(LineageError::MissingCertifyingGeneration {
                generation_id: g.generation_id,
                missing_certifier_id: cid,
            });
        };
        let cert_contract = ctx
            .inventory
            .get(&cert_gen.tool_contract_id)
            .ok_or_else(|| LineageError::UnknownToolContract {
                generation_id: cert_gen.generation_id,
                contract_id: cert_gen.tool_contract_id.clone(),
            })?;
        if cert_contract.role == ToolRoleClass::IsolatedProposer {
            return Err(certification_error(
                g,
                format!(
                    "IsolatedProposer '{}' ({cid}) cannot certify any generation ('{}')",
                    cert_gen.tool_contract_id, g.tool_contract_id
                ),
            ));
        }
        if contract.verification_mode == VerificationMode::SixKernelSandboxedQuorum
            && cert_contract.role != ToolRoleClass::ProtectedBasis
        {
            return Err(certification_error(
                g,
                format!(
                    "SixKernelSandboxedQuorum contract '{}' requires a ProtectedBasis certifier or known basis receipt, not '{}' ({:?})",
                    g.tool_contract_id, cert_gen.tool_contract_id, cert_contract.role
                ),
            ));
        }
        has_independent_gen = true;
        if cert_contract.role == ToolRoleClass::ProtectedBasis {
            has_basis_cert_gen = true;
        }
    }

    if g.is_seed_generation {
        if g.parent_generation_id.is_some() {
            return Err(LineageError::SelfCertifiedSeed {
                generation_id: g.generation_id,
                detail: "seed generation must have parent_generation_id = null".to_string(),
            });
        }
        match contract.role {
            ToolRoleClass::ProtectedBasis => {
                validate_protected_basis_seed_anchor(admission, g, contract, ctx)?;
                Ok(())
            }
            ToolRoleClass::AdmittedReplaceableImpl | ToolRoleClass::IsolatedProposer => {
                if contract.verification_mode == VerificationMode::SixKernelSandboxedQuorum {
                    if !has_basis_cert_gen && !has_known_basis_receipt {
                        return Err(LineageError::SelfCertifiedSeed {
                            generation_id: g.generation_id,
                            detail: "SixKernelSandboxedQuorum seed must be certified by a ProtectedBasis generation or a known Tier 0A basis receipt"
                                .to_string(),
                        });
                    }
                } else if !has_independent_gen && !has_known_basis_receipt {
                    return Err(LineageError::SelfCertifiedSeed {
                        generation_id: g.generation_id,
                        detail: "non-basis seed generation must be certified by an independent earlier generation or a known Tier 0A basis receipt"
                            .to_string(),
                    });
                }
                Ok(())
            }
        }
    } else if contract.role == ToolRoleClass::AdmittedReplaceableImpl {
        if contract.verification_mode == VerificationMode::SixKernelSandboxedQuorum {
            if !has_basis_cert_gen && !has_known_basis_receipt {
                return Err(LineageError::SelfCertifiedGeneration {
                    generation_id: g.generation_id,
                    detail: "SixKernelSandboxedQuorum generation requires a ProtectedBasis certifying generation or known basis receipt"
                        .to_string(),
                });
            }
        } else if !has_independent_gen && !has_known_basis_receipt {
            return Err(LineageError::SelfCertifiedGeneration {
                generation_id: g.generation_id,
                detail: "AdmittedReplaceableImpl generation requires an independent certifying generation or known basis receipt"
                    .to_string(),
            });
        }
        Ok(())
    } else {
        Ok(())
    }
}

fn validate_artifact_digest_bindings(
    g: &ToolGenerationRecord,
    contract: &ToolContract,
    ctx: &LineageValidationContext<'_>,
) -> Result<(), LineageError> {
    let zero = Digest::from_bytes([0u8; 32]);
    if g.executable_digest == zero {
        return Err(LineageError::UnboundArtifactDigest {
            generation_id: g.generation_id,
            artifact_id: "executable_digest".to_string(),
            detail: "executable_digest is all-zero (unbound)".to_string(),
        });
    }
    if g.prooflib_snapshot_digest == zero {
        return Err(LineageError::UnboundArtifactDigest {
            generation_id: g.generation_id,
            artifact_id: "prooflib_snapshot_digest".to_string(),
            detail: "prooflib_snapshot_digest is all-zero (unbound)".to_string(),
        });
    }
    if g.ledger_digest == zero {
        return Err(LineageError::UnboundArtifactDigest {
            generation_id: g.generation_id,
            artifact_id: "ledger_digest".to_string(),
            detail: "ledger_digest is all-zero (unbound)".to_string(),
        });
    }
    if g.recovery_point_digest == zero {
        return Err(LineageError::UnboundArtifactDigest {
            generation_id: g.generation_id,
            artifact_id: "recovery_point_digest".to_string(),
            detail: "recovery_point_digest is all-zero (unbound)".to_string(),
        });
    }

    // Check every model/weight/executable binding fail-closed.
    let mut verified_exec_by_binding = false;
    for binding in &g.model_bindings {
        if binding.artifact_id.trim().is_empty() {
            return Err(LineageError::UnboundArtifactDigest {
                generation_id: g.generation_id,
                artifact_id: "<empty>".to_string(),
                detail: "model binding artifact_id must be non-empty".to_string(),
            });
        }
        if binding.is_external_provider
            != (binding.role == ModelArtifactRole::ExternalInferenceAdapter)
        {
            return Err(LineageError::UnboundArtifactDigest {
                generation_id: g.generation_id,
                artifact_id: binding.artifact_id.clone(),
                detail: format!(
                    "is_external_provider ({}) must match role '{}' (external_inference_adapter iff is_external_provider == true)",
                    binding.is_external_provider,
                    binding.role.as_str()
                ),
            });
        }
        if binding.is_external_provider {
            if binding.local_digest.is_some() {
                return Err(LineageError::FabricatedExternalModelDigest {
                    generation_id: g.generation_id,
                    artifact_id: binding.artifact_id.clone(),
                });
            }
            if binding
                .provider_revision
                .as_deref()
                .is_none_or(|s| s.trim().is_empty())
                || binding
                    .unavailable_internals_note
                    .as_deref()
                    .is_none_or(|s| s.trim().is_empty())
            {
                return Err(LineageError::UnboundArtifactDigest {
                    generation_id: g.generation_id,
                    artifact_id: binding.artifact_id.clone(),
                    detail: "external provider binding must record provider_revision and unavailable_internals_note"
                        .to_string(),
                });
            }
        } else {
            let Some(local_d) = binding.local_digest else {
                return Err(LineageError::UnboundArtifactDigest {
                    generation_id: g.generation_id,
                    artifact_id: binding.artifact_id.clone(),
                    detail: "local model/artifact binding is missing immutable local_digest"
                        .to_string(),
                });
            };
            if local_d == zero {
                return Err(LineageError::UnboundArtifactDigest {
                    generation_id: g.generation_id,
                    artifact_id: binding.artifact_id.clone(),
                    detail: "local model/artifact binding has all-zero digest".to_string(),
                });
            }
            let scoped_key = format!("{}:{}", g.tool_contract_id, binding.artifact_id);
            let scoped_val = ctx.verified_local_digests.get(&scoped_key).copied();
            let unscoped_val = ctx
                .verified_local_digests
                .get(&binding.artifact_id)
                .copied();
            if let (Some(a), Some(b)) = (scoped_val, unscoped_val)
                && a != b
            {
                return Err(LineageError::UnboundArtifactDigest {
                    generation_id: g.generation_id,
                    artifact_id: binding.artifact_id.clone(),
                    detail: format!(
                        "conflicting verified_local_digests entries for '{scoped_key}' ({a}) and '{}' ({b})",
                        binding.artifact_id
                    ),
                });
            }
            let Some(verified_d) = scoped_val.or(unscoped_val) else {
                return Err(LineageError::UnboundArtifactDigest {
                    generation_id: g.generation_id,
                    artifact_id: binding.artifact_id.clone(),
                    detail: "local model/artifact binding is absent from verified_local_digests (fail-closed)"
                        .to_string(),
                });
            };
            if verified_d != local_d {
                return Err(LineageError::UnboundArtifactDigest {
                    generation_id: g.generation_id,
                    artifact_id: binding.artifact_id.clone(),
                    detail: format!(
                        "bound local_digest {local_d} does not match verified local digest {verified_d}"
                    ),
                });
            }
            if binding.role == ModelArtifactRole::Executable && local_d == g.executable_digest {
                verified_exec_by_binding = true;
            }
        }
    }

    // Fail-closed executable_digest verification against contract pinned_digest (for
    // ProtectedBasis / pinned seeds) or verified_local_digests (not skippable by mutating
    // generation_id).
    let mut exec_verified = false;
    if contract.role == ToolRoleClass::ProtectedBasis {
        exec_verified = true;
    }
    if g.is_seed_generation
        && let Some(pinned) = contract.current_realization_ref.pinned_digest
    {
        if contract.role != ToolRoleClass::ProtectedBasis && g.executable_digest != pinned {
            return Err(LineageError::UnboundArtifactDigest {
                generation_id: g.generation_id,
                artifact_id: g.tool_contract_id.clone(),
                detail: format!(
                    "seed executable_digest {} does not match contract current_realization_ref.pinned_digest {pinned}",
                    g.executable_digest
                ),
            });
        }
        exec_verified = true;
    }

    let contract_gen_key = format!("exec:{}:{}", g.tool_contract_id, g.generation_id.to_hex());
    let gen_exec_key = format!("exec:{}", g.generation_id.to_hex());
    let contract_exec_key = format!("exec:{}", g.tool_contract_id);
    let mut specific_exec_pin = false;

    if let Some(&expected_exec) = ctx.verified_local_digests.get(&contract_gen_key) {
        if expected_exec != g.executable_digest {
            return Err(LineageError::UnboundArtifactDigest {
                generation_id: g.generation_id,
                artifact_id: contract_gen_key,
                detail: format!(
                    "executable_digest {} does not match verified local digest {expected_exec}",
                    g.executable_digest
                ),
            });
        }
        specific_exec_pin = true;
        exec_verified = true;
    }
    if let Some(&expected_exec) = ctx.verified_local_digests.get(&gen_exec_key) {
        if expected_exec != g.executable_digest {
            return Err(LineageError::UnboundArtifactDigest {
                generation_id: g.generation_id,
                artifact_id: gen_exec_key,
                detail: format!(
                    "executable_digest {} does not match verified local digest {expected_exec}",
                    g.executable_digest
                ),
            });
        }
        specific_exec_pin = true;
        exec_verified = true;
    }
    if let Some(&expected_exec) = ctx.verified_local_digests.get(&contract_exec_key)
        && (g.is_seed_generation || !specific_exec_pin)
    {
        if expected_exec != g.executable_digest {
            return Err(LineageError::UnboundArtifactDigest {
                generation_id: g.generation_id,
                artifact_id: contract_exec_key,
                detail: format!(
                    "executable_digest {} does not match verified local digest {expected_exec}",
                    g.executable_digest
                ),
            });
        }
        exec_verified = true;
    }
    if verified_exec_by_binding {
        exec_verified = true;
    }

    if !exec_verified {
        return Err(LineageError::UnboundArtifactDigest {
            generation_id: g.generation_id,
            artifact_id: contract_exec_key,
            detail: format!(
                "executable_digest {} for '{}' is neither contract-pinned nor registered in verified_local_digests (fail-closed)",
                g.executable_digest, g.tool_contract_id
            ),
        });
    }
    Ok(())
}

fn compute_audited_lineage_digest(
    admission: &AdmissionLineageRecord,
    ordered_nodes: &[AuditedGenerationNode],
    edge_count: usize,
) -> Digest {
    let nodes_json = JsonValue::Array(
        ordered_nodes
            .iter()
            .map(|n| {
                JsonValue::object(vec![
                    ("generation_id", JsonValue::from(n.generation_id.to_hex())),
                    (
                        "tool_contract_id",
                        JsonValue::from(n.tool_contract_id.as_str()),
                    ),
                    ("role", JsonValue::from(n.role.as_str())),
                    (
                        "executable_digest",
                        JsonValue::from(n.executable_digest.to_hex()),
                    ),
                    (
                        "recovery_point_digest",
                        JsonValue::from(n.recovery_point_digest.to_hex()),
                    ),
                    (
                        "reproducibility_mode",
                        JsonValue::from(n.reproducibility_mode.as_str()),
                    ),
                ])
            })
            .collect(),
    );
    let summary = JsonValue::object(vec![
        (
            "admission_receipt_id",
            JsonValue::from(admission.admission_receipt_id.to_hex()),
        ),
        (
            "behavior_id",
            JsonValue::from(admission.behavior_id.to_hex()),
        ),
        ("deploy_id", JsonValue::from(admission.deploy_id.to_hex())),
        (
            "artifact_sha256",
            JsonValue::from(admission.artifact_sha256.to_hex()),
        ),
        (
            "core_kernel_id",
            JsonValue::from(admission.core_kernel_id.to_hex()),
        ),
        (
            "target_cone_id",
            JsonValue::from(admission.target_cone_id.to_hex()),
        ),
        ("edge_count", JsonValue::from(edge_count)),
        ("ordered_generations", nodes_json),
    ])
    .to_canonical_string();

    let mut h = Hasher::new();
    h.update_domain(AUDITED_LINEAGE_HASH_DOMAIN);
    h.update_len_prefixed(summary.as_bytes());
    h.finalize()
}

fn req_nonempty_str(v: &JsonValue, field: &str) -> Result<String, LineageError> {
    let s = v
        .req_str(field)
        .map_err(|e| LineageError::InvalidAdmission {
            detail: format!("{field}: {e}"),
        })?;
    if s.trim().is_empty() {
        return Err(LineageError::InvalidAdmission {
            detail: format!("{field} must be non-empty"),
        });
    }
    Ok(s.to_string())
}

fn req_u64(v: &JsonValue, field: &str) -> Result<u64, LineageError> {
    v.req_u64(field)
        .map_err(|e| LineageError::InvalidAdmission {
            detail: format!("{field}: {e}"),
        })
}

fn req_bool(v: &JsonValue, field: &str) -> Result<bool, LineageError> {
    v.req_bool(field)
        .map_err(|e| LineageError::InvalidAdmission {
            detail: format!("{field}: {e}"),
        })
}

fn req_array<'a>(v: &'a JsonValue, field: &str) -> Result<&'a [JsonValue], LineageError> {
    v.req_array(field)
        .map_err(|e| LineageError::InvalidAdmission {
            detail: format!("{field}: {e}"),
        })
}

fn req_object<'a>(v: &'a JsonValue, field: &str) -> Result<&'a JsonValue, LineageError> {
    v.req_object(field)
        .map_err(|e| LineageError::InvalidAdmission {
            detail: format!("{field}: {e}"),
        })
}

fn req_digest(v: &JsonValue, field: &str) -> Result<Digest, LineageError> {
    let hex = req_nonempty_str(v, field)?;
    Digest::from_hex(&hex).map_err(|e| LineageError::InvalidAdmission {
        detail: format!("{field}: {e}"),
    })
}
