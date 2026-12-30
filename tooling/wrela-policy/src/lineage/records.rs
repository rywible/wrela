//! Versioned tool generation, proposal, switch-evidence, and impact schemas
//! (`AU-L1` / Design Contract H).
//!
//! Every record uses float-free canonical JSON serialization and domain-separated
//! SHA-256 content addressing. `SwitchEvidenceRecord` strictly separates
//! `ProvedSwitch` from `EmpiricalSwitch` so a `ProofOnly` switch policy can never
//! silently fall back to empirical measurements. `ToolImpactRecord` indexes
//! improvement *opportunities* by `(operations, contract_families, targets, constraints)`
//! rather than only historical imports.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use wrela_admit::json::JsonValue;
use wrela_admit::sha256::{Digest, Hasher};

pub use super::search_program::{
    HostBudgetEnvelope, LearnedWeightTable, OperatorKind, ProoflibSnapshotRef,
    SEARCH_PROGRAM_SCHEMA_VERSION, SearchAlgorithmFamily, SearchNode, SearchProgramData,
    SearchProgramEdit, SearchProgramError, WeightedBranch,
};

pub const TOOL_GENERATION_SCHEMA_VERSION: &str = "wrela.au.tool_generation.v1";
pub const TOOL_PROPOSAL_SCHEMA_VERSION: &str = "wrela.au.tool_proposal.v1";
pub const SWITCH_EVIDENCE_SCHEMA_VERSION: &str = "wrela.au.switch_evidence.v1";
pub const TOOL_IMPACT_SCHEMA_VERSION: &str = "wrela.au.tool_impact.v1";

const GENERATION_HASH_DOMAIN: &str = "wrela.au.tool_generation.v1";
const PROPOSAL_HASH_DOMAIN: &str = "wrela.au.tool_proposal.v1";
const SWITCH_EVIDENCE_HASH_DOMAIN: &str = "wrela.au.switch_evidence.v1";
const IMPACT_HASH_DOMAIN: &str = "wrela.au.tool_impact.v1";

/// Maximum allowed family-wise false-promotion error rate in basis points (5.00% = 500 bps).
pub const MAX_FAMILY_WISE_ALPHA_BPS: u64 = 500;

/// Four distinct reproducibility claims required by Design Contract H.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReproducibilityMode {
    DeterministicDiscovery,
    RecordedProposalReplay,
    ByteRebuild,
    EvidenceRecheck,
}

impl ReproducibilityMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DeterministicDiscovery => "deterministic_discovery",
            Self::RecordedProposalReplay => "recorded_proposal_replay",
            Self::ByteRebuild => "byte_rebuild",
            Self::EvidenceRecheck => "evidence_recheck",
        }
    }

    pub fn parse(s: &str) -> Result<Self, RecordError> {
        match s {
            "deterministic_discovery" => Ok(Self::DeterministicDiscovery),
            "recorded_proposal_replay" => Ok(Self::RecordedProposalReplay),
            "byte_rebuild" => Ok(Self::ByteRebuild),
            "evidence_recheck" => Ok(Self::EvidenceRecheck),
            other => Err(RecordError::InvalidField {
                field: "reproducibility_mode".to_string(),
                detail: format!("unknown reproducibility_mode '{other}'"),
            }),
        }
    }
}

/// Role of a bound model/weight/executable artifact in a `ToolGenerationRecord`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ModelArtifactRole {
    Executable,
    ModelWeights,
    ExternalInferenceAdapter,
    ProoflibSnapshot,
}

impl ModelArtifactRole {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Executable => "executable",
            Self::ModelWeights => "model_weights",
            Self::ExternalInferenceAdapter => "external_inference_adapter",
            Self::ProoflibSnapshot => "prooflib_snapshot",
        }
    }

    pub fn parse(s: &str) -> Result<Self, RecordError> {
        match s {
            "executable" => Ok(Self::Executable),
            "model_weights" => Ok(Self::ModelWeights),
            "external_inference_adapter" => Ok(Self::ExternalInferenceAdapter),
            "prooflib_snapshot" => Ok(Self::ProoflibSnapshot),
            other => Err(RecordError::InvalidField {
                field: "model_bindings.role".to_string(),
                detail: format!("unknown role '{other}'"),
            }),
        }
    }
}

/// Binding for local model weights/executables or honest external inference metadata.
///
/// Per Design Contract H:
/// - Local artifacts (`is_external_provider == false`) MUST pin an immutable non-zero `local_digest`.
/// - External providers (`is_external_provider == true`) MUST record exposed `provider_revision`
///   and `unavailable_internals_note` and MUST NEVER invent a fake `local_digest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelArtifactBinding {
    pub artifact_id: String,
    pub role: ModelArtifactRole,
    pub local_digest: Option<Digest>,
    pub is_external_provider: bool,
    pub provider_revision: Option<String>,
    pub sampling_settings: Option<String>,
    pub unavailable_internals_note: Option<String>,
}

impl ModelArtifactBinding {
    pub fn local(artifact_id: impl Into<String>, role: ModelArtifactRole, digest: Digest) -> Self {
        Self {
            artifact_id: artifact_id.into(),
            role,
            local_digest: Some(digest),
            is_external_provider: false,
            provider_revision: None,
            sampling_settings: None,
            unavailable_internals_note: None,
        }
    }

    pub fn external_provider(
        artifact_id: impl Into<String>,
        provider_revision: impl Into<String>,
        sampling_settings: impl Into<String>,
        unavailable_internals_note: impl Into<String>,
    ) -> Self {
        Self {
            artifact_id: artifact_id.into(),
            role: ModelArtifactRole::ExternalInferenceAdapter,
            local_digest: None,
            is_external_provider: true,
            provider_revision: Some(provider_revision.into()),
            sampling_settings: Some(sampling_settings.into()),
            unavailable_internals_note: Some(unavailable_internals_note.into()),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("artifact_id", JsonValue::from(self.artifact_id.as_str())),
            ("role", JsonValue::from(self.role.as_str())),
            (
                "local_digest",
                match self.local_digest {
                    Some(d) => JsonValue::from(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "is_external_provider",
                JsonValue::from(self.is_external_provider),
            ),
            (
                "provider_revision",
                opt_str_to_json(self.provider_revision.as_deref()),
            ),
            (
                "sampling_settings",
                opt_str_to_json(self.sampling_settings.as_deref()),
            ),
            (
                "unavailable_internals_note",
                opt_str_to_json(self.unavailable_internals_note.as_deref()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        let artifact_id = req_nonempty_str(v, "artifact_id")?;
        let role = ModelArtifactRole::parse(req_str(v, "role")?)?;
        let local_digest = match v.get("local_digest") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) => {
                if s.trim().is_empty() {
                    return Err(RecordError::InvalidField {
                        field: "local_digest".to_string(),
                        detail: "must be 64-hex string or null (empty string is forbidden)"
                            .to_string(),
                    });
                }
                Some(Digest::from_hex(s).map_err(|e| RecordError::InvalidField {
                    field: "local_digest".to_string(),
                    detail: e.to_string(),
                })?)
            }
            Some(_) => {
                return Err(RecordError::InvalidField {
                    field: "local_digest".to_string(),
                    detail: "must be 64-hex string or null".to_string(),
                });
            }
        };
        let is_external_provider = req_bool(v, "is_external_provider")?;
        if is_external_provider != (role == ModelArtifactRole::ExternalInferenceAdapter) {
            return Err(RecordError::InvalidField {
                field: "is_external_provider".to_string(),
                detail: format!(
                    "is_external_provider ({is_external_provider}) must match role '{}' (external_inference_adapter iff is_external_provider == true)",
                    role.as_str()
                ),
            });
        }
        let provider_revision = opt_str_from_json(v, "provider_revision")?;
        let sampling_settings = opt_str_from_json(v, "sampling_settings")?;
        let unavailable_internals_note = opt_str_from_json(v, "unavailable_internals_note")?;
        Ok(Self {
            artifact_id,
            role,
            local_digest,
            is_external_provider,
            provider_revision,
            sampling_settings,
            unavailable_internals_note,
        })
    }
}

/// Privacy & dataset provenance pinned on each tool generation and proposal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataProvenance {
    pub profile_window_id: String,
    pub profile_revision: u64,
    pub public_only: bool,
    pub sealed_panel_excluded: bool,
    pub source_dataset_digests: Vec<Digest>,
    pub retention_policy: String,
}

impl DataProvenance {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "profile_window_id",
                JsonValue::from(self.profile_window_id.as_str()),
            ),
            ("profile_revision", JsonValue::from(self.profile_revision)),
            ("public_only", JsonValue::from(self.public_only)),
            (
                "sealed_panel_excluded",
                JsonValue::from(self.sealed_panel_excluded),
            ),
            (
                "source_dataset_digests",
                JsonValue::Array(
                    self.source_dataset_digests
                        .iter()
                        .map(|d| JsonValue::from(d.to_hex()))
                        .collect(),
                ),
            ),
            (
                "retention_policy",
                JsonValue::from(self.retention_policy.as_str()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        let profile_window_id = req_nonempty_str(v, "profile_window_id")?;
        let profile_revision = req_u64(v, "profile_revision")?;
        let public_only = req_bool(v, "public_only")?;
        let sealed_panel_excluded = req_bool(v, "sealed_panel_excluded")?;
        let source_dataset_digests = req_digest_vec(v, "source_dataset_digests")?;
        let retention_policy = req_nonempty_str(v, "retention_policy")?;
        Ok(Self {
            profile_window_id,
            profile_revision,
            public_only,
            sealed_panel_excluded,
            source_dataset_digests,
            retention_policy,
        })
    }
}

/// Versioned generation record — the unit of toolchain self-improvement (Design Contract H).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolGenerationRecord {
    pub schema_version: String,
    pub generation_id: Digest,
    pub parent_generation_id: Option<Digest>,
    pub is_seed_generation: bool,
    pub tool_contract_id: String,
    pub executable_digest: Digest,
    pub model_bindings: Vec<ModelArtifactBinding>,
    pub dependency_generation_ids: Vec<Digest>,
    pub certifying_generation_id: Option<Digest>,
    pub certifying_basis_receipt_id: Option<Digest>,
    pub search_space_version: String,
    pub search_program_digest: Option<Digest>,
    pub prooflib_snapshot_digest: Digest,
    pub evaluator_epoch: u64,
    pub objective_epoch: u64,
    pub data_provenance: DataProvenance,
    pub ledger_digest: Digest,
    pub state_schema_version: u64,
    pub recovery_point_digest: Digest,
    pub reproducibility_mode: ReproducibilityMode,
}

impl ToolGenerationRecord {
    /// Computes the canonical domain-separated SHA-256 `generation_id` over all
    /// fields except `generation_id` itself.
    pub fn compute_generation_id(&self) -> Digest {
        let body = JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            (
                "parent_generation_id",
                opt_digest_to_json(self.parent_generation_id),
            ),
            (
                "is_seed_generation",
                JsonValue::from(self.is_seed_generation),
            ),
            (
                "tool_contract_id",
                JsonValue::from(self.tool_contract_id.as_str()),
            ),
            (
                "executable_digest",
                JsonValue::from(self.executable_digest.to_hex()),
            ),
            (
                "model_bindings",
                JsonValue::Array(
                    self.model_bindings
                        .iter()
                        .map(ModelArtifactBinding::to_json)
                        .collect(),
                ),
            ),
            (
                "dependency_generation_ids",
                digest_vec_to_json(&self.dependency_generation_ids),
            ),
            (
                "certifying_generation_id",
                opt_digest_to_json(self.certifying_generation_id),
            ),
            (
                "certifying_basis_receipt_id",
                opt_digest_to_json(self.certifying_basis_receipt_id),
            ),
            (
                "search_space_version",
                JsonValue::from(self.search_space_version.as_str()),
            ),
            (
                "search_program_digest",
                opt_digest_to_json(self.search_program_digest),
            ),
            (
                "prooflib_snapshot_digest",
                JsonValue::from(self.prooflib_snapshot_digest.to_hex()),
            ),
            ("evaluator_epoch", JsonValue::from(self.evaluator_epoch)),
            ("objective_epoch", JsonValue::from(self.objective_epoch)),
            ("data_provenance", self.data_provenance.to_json()),
            (
                "ledger_digest",
                JsonValue::from(self.ledger_digest.to_hex()),
            ),
            (
                "state_schema_version",
                JsonValue::from(self.state_schema_version),
            ),
            (
                "recovery_point_digest",
                JsonValue::from(self.recovery_point_digest.to_hex()),
            ),
            (
                "reproducibility_mode",
                JsonValue::from(self.reproducibility_mode.as_str()),
            ),
        ])
        .to_canonical_string();

        let mut h = Hasher::new();
        h.update_domain(GENERATION_HASH_DOMAIN);
        h.update_len_prefixed(body.as_bytes());
        h.finalize()
    }

    /// Recomputes and pins `generation_id` on this record.
    pub fn with_computed_id(mut self) -> Self {
        self.schema_version = TOOL_GENERATION_SCHEMA_VERSION.to_string();
        self.generation_id = self.compute_generation_id();
        self
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            (
                "generation_id",
                JsonValue::from(self.generation_id.to_hex()),
            ),
            (
                "parent_generation_id",
                opt_digest_to_json(self.parent_generation_id),
            ),
            (
                "is_seed_generation",
                JsonValue::from(self.is_seed_generation),
            ),
            (
                "tool_contract_id",
                JsonValue::from(self.tool_contract_id.as_str()),
            ),
            (
                "executable_digest",
                JsonValue::from(self.executable_digest.to_hex()),
            ),
            (
                "model_bindings",
                JsonValue::Array(
                    self.model_bindings
                        .iter()
                        .map(ModelArtifactBinding::to_json)
                        .collect(),
                ),
            ),
            (
                "dependency_generation_ids",
                digest_vec_to_json(&self.dependency_generation_ids),
            ),
            (
                "certifying_generation_id",
                opt_digest_to_json(self.certifying_generation_id),
            ),
            (
                "certifying_basis_receipt_id",
                opt_digest_to_json(self.certifying_basis_receipt_id),
            ),
            (
                "search_space_version",
                JsonValue::from(self.search_space_version.as_str()),
            ),
            (
                "search_program_digest",
                opt_digest_to_json(self.search_program_digest),
            ),
            (
                "prooflib_snapshot_digest",
                JsonValue::from(self.prooflib_snapshot_digest.to_hex()),
            ),
            ("evaluator_epoch", JsonValue::from(self.evaluator_epoch)),
            ("objective_epoch", JsonValue::from(self.objective_epoch)),
            ("data_provenance", self.data_provenance.to_json()),
            (
                "ledger_digest",
                JsonValue::from(self.ledger_digest.to_hex()),
            ),
            (
                "state_schema_version",
                JsonValue::from(self.state_schema_version),
            ),
            (
                "recovery_point_digest",
                JsonValue::from(self.recovery_point_digest.to_hex()),
            ),
            (
                "reproducibility_mode",
                JsonValue::from(self.reproducibility_mode.as_str()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        let schema_version = req_nonempty_str(v, "schema_version")?;
        if schema_version != TOOL_GENERATION_SCHEMA_VERSION {
            return Err(RecordError::UnsupportedSchemaVersion {
                expected: TOOL_GENERATION_SCHEMA_VERSION.to_string(),
                found: schema_version,
            });
        }
        let generation_id = req_digest_raw(v, "generation_id")?;
        let parent_generation_id = opt_digest_from_json(v, "parent_generation_id")?;
        let is_seed_generation = req_bool(v, "is_seed_generation")?;
        let tool_contract_id = req_nonempty_str(v, "tool_contract_id")?;
        let executable_digest = req_digest_raw(v, "executable_digest")?;
        let raw_models = req_array(v, "model_bindings")?;
        let mut model_bindings = Vec::with_capacity(raw_models.len());
        for m in raw_models {
            model_bindings.push(ModelArtifactBinding::from_json(m)?);
        }
        let dependency_generation_ids = req_digest_vec(v, "dependency_generation_ids")?;
        let certifying_generation_id = opt_digest_from_json(v, "certifying_generation_id")?;
        let certifying_basis_receipt_id = opt_digest_from_json(v, "certifying_basis_receipt_id")?;
        let search_space_version = req_nonempty_str(v, "search_space_version")?;
        let search_program_digest = opt_digest_from_json(v, "search_program_digest")?;
        let prooflib_snapshot_digest = req_digest_raw(v, "prooflib_snapshot_digest")?;
        let evaluator_epoch = req_u64(v, "evaluator_epoch")?;
        let objective_epoch = req_u64(v, "objective_epoch")?;
        let data_provenance = DataProvenance::from_json(req_object(v, "data_provenance")?)?;
        let ledger_digest = req_digest_raw(v, "ledger_digest")?;
        let state_schema_version = req_u64(v, "state_schema_version")?;
        let recovery_point_digest = req_digest_raw(v, "recovery_point_digest")?;
        let reproducibility_mode = ReproducibilityMode::parse(req_str(v, "reproducibility_mode")?)?;

        Ok(Self {
            schema_version,
            generation_id,
            parent_generation_id,
            is_seed_generation,
            tool_contract_id,
            executable_digest,
            model_bindings,
            dependency_generation_ids,
            certifying_generation_id,
            certifying_basis_receipt_id,
            search_space_version,
            search_program_digest,
            prooflib_snapshot_digest,
            evaluator_epoch,
            objective_epoch,
            data_provenance,
            ledger_digest,
            state_schema_version,
            recovery_point_digest,
            reproducibility_mode,
        })
    }
}

// ---------------------------------------------------------------------------
// Ordinary Proposal Interface (applications, tools, AND self-edits to SearchProgramData)
// ---------------------------------------------------------------------------

/// Payload submitted through the uniform `ToolProposalRecord` interface.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProposalPayload {
    ApplicationRealization {
        behavior_id: Digest,
        deploy_id: Digest,
        target_name: String,
        artifact_sha256: Digest,
        proof_ref: String,
    },
    ToolRealization {
        artifact_sha256: Digest,
        proof_ref: String,
        dependency_generation_ids: Vec<Digest>,
    },
    SearchProgramEditProposal {
        base_program_digest: Digest,
        edit: SearchProgramEdit,
        resulting_program: Box<SearchProgramData>,
    },
}

impl ProposalPayload {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::ApplicationRealization {
                behavior_id,
                deploy_id,
                target_name,
                artifact_sha256,
                proof_ref,
            } => JsonValue::object(vec![
                ("payload_kind", JsonValue::from("application_realization")),
                ("behavior_id", JsonValue::from(behavior_id.to_hex())),
                ("deploy_id", JsonValue::from(deploy_id.to_hex())),
                ("target_name", JsonValue::from(target_name.as_str())),
                ("artifact_sha256", JsonValue::from(artifact_sha256.to_hex())),
                ("proof_ref", JsonValue::from(proof_ref.as_str())),
            ]),
            Self::ToolRealization {
                artifact_sha256,
                proof_ref,
                dependency_generation_ids,
            } => JsonValue::object(vec![
                ("payload_kind", JsonValue::from("tool_realization")),
                ("artifact_sha256", JsonValue::from(artifact_sha256.to_hex())),
                ("proof_ref", JsonValue::from(proof_ref.as_str())),
                (
                    "dependency_generation_ids",
                    digest_vec_to_json(dependency_generation_ids),
                ),
            ]),
            Self::SearchProgramEditProposal {
                base_program_digest,
                edit,
                resulting_program,
            } => JsonValue::object(vec![
                (
                    "payload_kind",
                    JsonValue::from("search_program_edit_proposal"),
                ),
                (
                    "base_program_digest",
                    JsonValue::from(base_program_digest.to_hex()),
                ),
                ("edit", edit.to_json()),
                ("resulting_program", resulting_program.to_json()),
            ]),
        }
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        match req_str(v, "payload_kind")? {
            "application_realization" => Ok(Self::ApplicationRealization {
                behavior_id: req_nonzero_digest(v, "behavior_id")?,
                deploy_id: req_nonzero_digest(v, "deploy_id")?,
                target_name: req_nonempty_str(v, "target_name")?,
                artifact_sha256: req_nonzero_digest(v, "artifact_sha256")?,
                proof_ref: req_nonempty_str(v, "proof_ref")?,
            }),
            "tool_realization" => Ok(Self::ToolRealization {
                artifact_sha256: req_nonzero_digest(v, "artifact_sha256")?,
                proof_ref: req_nonempty_str(v, "proof_ref")?,
                dependency_generation_ids: req_digest_vec(v, "dependency_generation_ids")?,
            }),
            "search_program_edit_proposal" => Ok(Self::SearchProgramEditProposal {
                base_program_digest: req_nonzero_digest(v, "base_program_digest")?,
                edit: SearchProgramEdit::from_json(req_object(v, "edit")?)
                    .map_err(RecordError::SearchProgram)?,
                resulting_program: Box::new(
                    SearchProgramData::from_json(req_object(v, "resulting_program")?)
                        .map_err(RecordError::SearchProgram)?,
                ),
            }),
            other => Err(RecordError::InvalidField {
                field: "payload.payload_kind".to_string(),
                detail: format!("unknown payload_kind '{other}'"),
            }),
        }
    }
}

/// Uniform content-addressed proposal submitted by any producer or meta-miner.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolProposalRecord {
    pub schema_version: String,
    pub proposal_id: Digest,
    pub proposer_generation_id: Digest,
    pub target_contract_id: String,
    pub parent_generation_id: Digest,
    pub objective_epoch: u64,
    pub evaluator_epoch: u64,
    pub payload: ProposalPayload,
    pub recovery_point_digest: Digest,
    pub reproducibility_mode: ReproducibilityMode,
    pub data_provenance: DataProvenance,
}

/// Parameters for materializing a child `ToolGenerationRecord` from a `ToolProposalRecord`.
#[derive(Debug, Clone, Copy)]
pub struct MaterializeChildRequest<'a> {
    pub parent: &'a ToolGenerationRecord,
    pub base_program: &'a SearchProgramData,
    pub supervisor_ceiling: &'a HostBudgetEnvelope,
    pub child_executable_digest: Digest,
    pub new_ledger_digest: Digest,
    pub certifying_generation_id: Option<Digest>,
    pub certifying_basis_receipt_id: Option<Digest>,
}

impl ToolProposalRecord {
    pub fn compute_proposal_id(&self) -> Digest {
        let body = JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            (
                "proposer_generation_id",
                JsonValue::from(self.proposer_generation_id.to_hex()),
            ),
            (
                "target_contract_id",
                JsonValue::from(self.target_contract_id.as_str()),
            ),
            (
                "parent_generation_id",
                JsonValue::from(self.parent_generation_id.to_hex()),
            ),
            ("objective_epoch", JsonValue::from(self.objective_epoch)),
            ("evaluator_epoch", JsonValue::from(self.evaluator_epoch)),
            ("payload", self.payload.to_json()),
            (
                "recovery_point_digest",
                JsonValue::from(self.recovery_point_digest.to_hex()),
            ),
            (
                "reproducibility_mode",
                JsonValue::from(self.reproducibility_mode.as_str()),
            ),
            ("data_provenance", self.data_provenance.to_json()),
        ])
        .to_canonical_string();

        let mut h = Hasher::new();
        h.update_domain(PROPOSAL_HASH_DOMAIN);
        h.update_len_prefixed(body.as_bytes());
        h.finalize()
    }

    pub fn with_computed_id(mut self) -> Self {
        self.schema_version = TOOL_PROPOSAL_SCHEMA_VERSION.to_string();
        self.proposal_id = self.compute_proposal_id();
        self
    }

    /// Materializes a child `ToolGenerationRecord` from a `SearchProgramEditProposal`,
    /// preserving the parent seed's recovery point and enforcing budget ceilings.
    pub fn materialize_search_program_child(
        &self,
        req: &MaterializeChildRequest<'_>,
    ) -> Result<ToolGenerationRecord, RecordError> {
        let parent = req.parent;
        let base_program = req.base_program;
        let supervisor_ceiling = req.supervisor_ceiling;
        let child_executable_digest = req.child_executable_digest;
        let new_ledger_digest = req.new_ledger_digest;
        let certifying_generation_id = req.certifying_generation_id;
        let certifying_basis_receipt_id = req.certifying_basis_receipt_id;
        let expected_pid = self.compute_proposal_id();
        if self.proposal_id != expected_pid {
            return Err(RecordError::DigestMismatch {
                field: "proposal_id".to_string(),
                expected: expected_pid,
                actual: self.proposal_id,
            });
        }
        if self.parent_generation_id != parent.generation_id {
            return Err(RecordError::InvalidField {
                field: "parent_generation_id".to_string(),
                detail: format!(
                    "proposal parent {} does not match parent generation {}",
                    self.parent_generation_id, parent.generation_id
                ),
            });
        }
        if self.target_contract_id != parent.tool_contract_id {
            return Err(RecordError::InvalidField {
                field: "target_contract_id".to_string(),
                detail: format!(
                    "proposal target contract '{}' does not match parent contract '{}'",
                    self.target_contract_id, parent.tool_contract_id
                ),
            });
        }
        if self.recovery_point_digest != parent.recovery_point_digest {
            return Err(RecordError::InvalidField {
                field: "recovery_point_digest".to_string(),
                detail: "child proposal must preserve the parent's reproducible recovery point"
                    .to_string(),
            });
        }
        if self.objective_epoch < parent.objective_epoch {
            return Err(RecordError::InvalidField {
                field: "objective_epoch".to_string(),
                detail: "proposal cannot regress objective_epoch below parent".to_string(),
            });
        }
        if self.evaluator_epoch < parent.evaluator_epoch {
            return Err(RecordError::InvalidField {
                field: "evaluator_epoch".to_string(),
                detail: "proposal cannot regress evaluator_epoch below parent".to_string(),
            });
        }
        if !self.data_provenance.public_only || !self.data_provenance.sealed_panel_excluded {
            return Err(RecordError::InvalidField {
                field: "data_provenance".to_string(),
                detail:
                    "proposal data provenance must enforce public_only and sealed_panel_excluded"
                        .to_string(),
            });
        }
        let zero = Digest::from_bytes([0u8; 32]);
        if child_executable_digest == zero || new_ledger_digest == zero {
            return Err(RecordError::InvalidField {
                field: "child_executable_digest/new_ledger_digest".to_string(),
                detail: "must be non-zero digests".to_string(),
            });
        }

        let (base_digest, edit, resulting_program) = match &self.payload {
            ProposalPayload::SearchProgramEditProposal {
                base_program_digest,
                edit,
                resulting_program,
            } => (*base_program_digest, edit, resulting_program.as_ref()),
            _ => {
                return Err(RecordError::InvalidField {
                    field: "payload".to_string(),
                    detail: "expected search_program_edit_proposal payload".to_string(),
                });
            }
        };

        if parent.search_program_digest != Some(base_digest)
            || base_program.program_id != base_digest
        {
            return Err(RecordError::InvalidField {
                field: "base_program_digest".to_string(),
                detail: "proposal base_program_digest must match parent's pinned SearchProgramData"
                    .to_string(),
            });
        }

        // Re-apply edit deterministically and verify exact match against supplied resulting_program.
        let recomputed = base_program
            .apply_edit(edit, supervisor_ceiling)
            .map_err(RecordError::SearchProgram)?;
        resulting_program
            .validate(Some(supervisor_ceiling))
            .map_err(RecordError::SearchProgram)?;
        if recomputed.program_id != resulting_program.program_id {
            return Err(RecordError::DigestMismatch {
                field: "resulting_program.program_id".to_string(),
                expected: recomputed.program_id,
                actual: resulting_program.program_id,
            });
        }

        // Preserve non-weight bindings (e.g. external inference adapters, executables,
        // prooflib snapshots) from parent and bind the child's learned weight tables.
        let mut model_bindings: Vec<ModelArtifactBinding> = parent
            .model_bindings
            .iter()
            .filter(|b| b.role != ModelArtifactRole::ModelWeights)
            .cloned()
            .collect();
        for wt in &resulting_program.learned_weights {
            model_bindings.push(ModelArtifactBinding::local(
                wt.table_id.clone(),
                ModelArtifactRole::ModelWeights,
                wt.weights_digest,
            ));
        }

        // If the edit updated proof libraries (including clearing all refs to empty),
        // derive the new snapshot digest deterministically from the resulting refs.
        let prooflib_snapshot_digest =
            if resulting_program.prooflib_refs == base_program.prooflib_refs {
                parent.prooflib_snapshot_digest
            } else {
                let refs_json = JsonValue::Array(
                    resulting_program
                        .prooflib_refs
                        .iter()
                        .map(ProoflibSnapshotRef::to_json)
                        .collect(),
                )
                .to_canonical_string();
                let mut h = Hasher::new();
                h.update_domain("wrela.au.prooflib_snapshot.v1");
                h.update_len_prefixed(refs_json.as_bytes());
                h.finalize()
            };

        let mut deps = parent.dependency_generation_ids.clone();
        if self.proposer_generation_id != parent.generation_id
            && !deps.contains(&self.proposer_generation_id)
        {
            deps.push(self.proposer_generation_id);
        }

        let child = ToolGenerationRecord {
            schema_version: TOOL_GENERATION_SCHEMA_VERSION.to_string(),
            generation_id: zero,
            parent_generation_id: Some(parent.generation_id),
            is_seed_generation: false,
            tool_contract_id: parent.tool_contract_id.clone(),
            executable_digest: child_executable_digest,
            model_bindings,
            dependency_generation_ids: deps,
            certifying_generation_id,
            certifying_basis_receipt_id,
            search_space_version: resulting_program.search_space_version.clone(),
            search_program_digest: Some(resulting_program.program_id),
            prooflib_snapshot_digest,
            evaluator_epoch: self.evaluator_epoch,
            objective_epoch: self.objective_epoch,
            data_provenance: self.data_provenance.clone(),
            ledger_digest: new_ledger_digest,
            state_schema_version: parent.state_schema_version,
            recovery_point_digest: parent.recovery_point_digest,
            reproducibility_mode: self.reproducibility_mode,
        }
        .with_computed_id();

        Ok(child)
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            ("proposal_id", JsonValue::from(self.proposal_id.to_hex())),
            (
                "proposer_generation_id",
                JsonValue::from(self.proposer_generation_id.to_hex()),
            ),
            (
                "target_contract_id",
                JsonValue::from(self.target_contract_id.as_str()),
            ),
            (
                "parent_generation_id",
                JsonValue::from(self.parent_generation_id.to_hex()),
            ),
            ("objective_epoch", JsonValue::from(self.objective_epoch)),
            ("evaluator_epoch", JsonValue::from(self.evaluator_epoch)),
            ("payload", self.payload.to_json()),
            (
                "recovery_point_digest",
                JsonValue::from(self.recovery_point_digest.to_hex()),
            ),
            (
                "reproducibility_mode",
                JsonValue::from(self.reproducibility_mode.as_str()),
            ),
            ("data_provenance", self.data_provenance.to_json()),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        let schema_version = req_nonempty_str(v, "schema_version")?;
        if schema_version != TOOL_PROPOSAL_SCHEMA_VERSION {
            return Err(RecordError::UnsupportedSchemaVersion {
                expected: TOOL_PROPOSAL_SCHEMA_VERSION.to_string(),
                found: schema_version,
            });
        }
        Ok(Self {
            schema_version,
            proposal_id: req_nonzero_digest(v, "proposal_id")?,
            proposer_generation_id: req_nonzero_digest(v, "proposer_generation_id")?,
            target_contract_id: req_nonempty_str(v, "target_contract_id")?,
            parent_generation_id: req_nonzero_digest(v, "parent_generation_id")?,
            objective_epoch: req_u64(v, "objective_epoch")?,
            evaluator_epoch: req_u64(v, "evaluator_epoch")?,
            payload: ProposalPayload::from_json(req_object(v, "payload")?)?,
            recovery_point_digest: req_nonzero_digest(v, "recovery_point_digest")?,
            reproducibility_mode: ReproducibilityMode::parse(req_str(v, "reproducibility_mode")?)?,
            data_provenance: DataProvenance::from_json(req_object(v, "data_provenance")?)?,
        })
    }
}

// ---------------------------------------------------------------------------
// Switch Evidence: strictly typed ProvedSwitch vs EmpiricalSwitch
// ---------------------------------------------------------------------------

/// Policy governing what evidence class is required to qualify a tool-generation switch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SwitchPolicyMode {
    /// Strictly requires a `ProvedSwitch` under the incumbent basis; NEVER silently
    /// falls back to `EmpiricalSwitch`.
    ProofOnly,
    /// Accepts either a valid `ProvedSwitch` or a valid `EmpiricalSwitch` meeting
    /// signed deployment policy thresholds.
    EmpiricalAllowed,
}

/// Formal switch proof evidence under a frozen finite task/transition model (AU-L2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvedSwitchEvidence {
    pub theorem_name: String,
    pub model_id: String,
    pub incumbent_basis_receipt_id: Digest,
    pub core_kernel_id: Digest,
    pub target_cone_id: Digest,
    pub remaining_horizon: u64,
    pub switch_utility_num: i64,
    pub switch_utility_den: u64,
    pub continue_incumbent_utility_num: i64,
    pub continue_incumbent_utility_den: u64,
    pub charged_search_and_check_cost: u64,
    pub transfer_cost: u64,
    pub live_precondition_digest: Digest,
    pub preconditions_satisfied_at_activation: bool,
}

impl ProvedSwitchEvidence {
    /// Exact float-free rational check: `U(switch) > U(continue incumbent)`.
    pub fn strictly_beats_incumbent_continuation(&self) -> bool {
        if self.switch_utility_den == 0 || self.continue_incumbent_utility_den == 0 {
            return false;
        }
        let lhs =
            i128::from(self.switch_utility_num) * i128::from(self.continue_incumbent_utility_den);
        let rhs =
            i128::from(self.continue_incumbent_utility_num) * i128::from(self.switch_utility_den);
        lhs > rhs
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("evidence_kind", JsonValue::from("proved_switch")),
            ("theorem_name", JsonValue::from(self.theorem_name.as_str())),
            ("model_id", JsonValue::from(self.model_id.as_str())),
            (
                "incumbent_basis_receipt_id",
                JsonValue::from(self.incumbent_basis_receipt_id.to_hex()),
            ),
            (
                "core_kernel_id",
                JsonValue::from(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::from(self.target_cone_id.to_hex()),
            ),
            ("remaining_horizon", JsonValue::from(self.remaining_horizon)),
            (
                "switch_utility_num",
                JsonValue::from(self.switch_utility_num),
            ),
            (
                "switch_utility_den",
                JsonValue::from(self.switch_utility_den),
            ),
            (
                "continue_incumbent_utility_num",
                JsonValue::from(self.continue_incumbent_utility_num),
            ),
            (
                "continue_incumbent_utility_den",
                JsonValue::from(self.continue_incumbent_utility_den),
            ),
            (
                "charged_search_and_check_cost",
                JsonValue::from(self.charged_search_and_check_cost),
            ),
            ("transfer_cost", JsonValue::from(self.transfer_cost)),
            (
                "live_precondition_digest",
                JsonValue::from(self.live_precondition_digest.to_hex()),
            ),
            (
                "preconditions_satisfied_at_activation",
                JsonValue::from(self.preconditions_satisfied_at_activation),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        Ok(Self {
            theorem_name: req_nonempty_str(v, "theorem_name")?,
            model_id: req_nonempty_str(v, "model_id")?,
            incumbent_basis_receipt_id: req_nonzero_digest(v, "incumbent_basis_receipt_id")?,
            core_kernel_id: req_nonzero_digest(v, "core_kernel_id")?,
            target_cone_id: req_nonzero_digest(v, "target_cone_id")?,
            remaining_horizon: req_u64(v, "remaining_horizon")?,
            switch_utility_num: req_i64(v, "switch_utility_num")?,
            switch_utility_den: req_u64(v, "switch_utility_den")?,
            continue_incumbent_utility_num: req_i64(v, "continue_incumbent_utility_num")?,
            continue_incumbent_utility_den: req_u64(v, "continue_incumbent_utility_den")?,
            charged_search_and_check_cost: req_u64(v, "charged_search_and_check_cost")?,
            transfer_cost: req_u64(v, "transfer_cost")?,
            live_precondition_digest: req_nonzero_digest(v, "live_precondition_digest")?,
            preconditions_satisfied_at_activation: req_bool(
                v,
                "preconditions_satisfied_at_activation",
            )?,
        })
    }
}

/// Independently measured empirical switch evidence under a signed deployment policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmpiricalSwitchEvidence {
    pub deployment_policy_id: Digest,
    pub independent_evaluator_generation_id: Digest,
    pub matched_compute_budget_units: u64,
    pub fresh_task_panel_digest: Digest,
    pub stopping_rule_id: String,
    pub family_wise_alpha_bps: u64,
    pub net_improvement_bps: i64,
    pub ci_lower_bound_bps: i64,
    pub failed_attempts_charged: u64,
    pub training_and_eval_cost_charged: u64,
    pub role_checks_passed: bool,
}

impl EmpiricalSwitchEvidence {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("evidence_kind", JsonValue::from("empirical_switch")),
            (
                "deployment_policy_id",
                JsonValue::from(self.deployment_policy_id.to_hex()),
            ),
            (
                "independent_evaluator_generation_id",
                JsonValue::from(self.independent_evaluator_generation_id.to_hex()),
            ),
            (
                "matched_compute_budget_units",
                JsonValue::from(self.matched_compute_budget_units),
            ),
            (
                "fresh_task_panel_digest",
                JsonValue::from(self.fresh_task_panel_digest.to_hex()),
            ),
            (
                "stopping_rule_id",
                JsonValue::from(self.stopping_rule_id.as_str()),
            ),
            (
                "family_wise_alpha_bps",
                JsonValue::from(self.family_wise_alpha_bps),
            ),
            (
                "net_improvement_bps",
                JsonValue::from(self.net_improvement_bps),
            ),
            (
                "ci_lower_bound_bps",
                JsonValue::from(self.ci_lower_bound_bps),
            ),
            (
                "failed_attempts_charged",
                JsonValue::from(self.failed_attempts_charged),
            ),
            (
                "training_and_eval_cost_charged",
                JsonValue::from(self.training_and_eval_cost_charged),
            ),
            (
                "role_checks_passed",
                JsonValue::from(self.role_checks_passed),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        Ok(Self {
            deployment_policy_id: req_nonzero_digest(v, "deployment_policy_id")?,
            independent_evaluator_generation_id: req_nonzero_digest(
                v,
                "independent_evaluator_generation_id",
            )?,
            matched_compute_budget_units: req_u64(v, "matched_compute_budget_units")?,
            fresh_task_panel_digest: req_nonzero_digest(v, "fresh_task_panel_digest")?,
            stopping_rule_id: req_nonempty_str(v, "stopping_rule_id")?,
            family_wise_alpha_bps: req_u64(v, "family_wise_alpha_bps")?,
            net_improvement_bps: req_i64(v, "net_improvement_bps")?,
            ci_lower_bound_bps: req_i64(v, "ci_lower_bound_bps")?,
            failed_attempts_charged: req_u64(v, "failed_attempts_charged")?,
            training_and_eval_cost_charged: req_u64(v, "training_and_eval_cost_charged")?,
            role_checks_passed: req_bool(v, "role_checks_passed")?,
        })
    }
}

/// Strictly tagged sum type separating proved vs empirical switch evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwitchEvidenceKind {
    ProvedSwitch(ProvedSwitchEvidence),
    EmpiricalSwitch(EmpiricalSwitchEvidence),
}

/// Versioned switch-evidence record linking a parent generation to a candidate successor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwitchEvidenceRecord {
    pub schema_version: String,
    pub evidence_id: Digest,
    pub from_generation_id: Digest,
    pub to_generation_id: Digest,
    pub objective_epoch: u64,
    pub evaluator_epoch: u64,
    pub kind: SwitchEvidenceKind,
}

impl SwitchEvidenceRecord {
    pub fn compute_evidence_id(&self) -> Digest {
        let kind_json = match &self.kind {
            SwitchEvidenceKind::ProvedSwitch(p) => p.to_json(),
            SwitchEvidenceKind::EmpiricalSwitch(e) => e.to_json(),
        };
        let body = JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            (
                "from_generation_id",
                JsonValue::from(self.from_generation_id.to_hex()),
            ),
            (
                "to_generation_id",
                JsonValue::from(self.to_generation_id.to_hex()),
            ),
            ("objective_epoch", JsonValue::from(self.objective_epoch)),
            ("evaluator_epoch", JsonValue::from(self.evaluator_epoch)),
            ("evidence", kind_json),
        ])
        .to_canonical_string();

        let mut h = Hasher::new();
        h.update_domain(SWITCH_EVIDENCE_HASH_DOMAIN);
        h.update_len_prefixed(body.as_bytes());
        h.finalize()
    }

    pub fn with_computed_id(mut self) -> Self {
        self.schema_version = SWITCH_EVIDENCE_SCHEMA_VERSION.to_string();
        self.evidence_id = self.compute_evidence_id();
        self
    }

    pub fn to_json(&self) -> JsonValue {
        let kind_json = match &self.kind {
            SwitchEvidenceKind::ProvedSwitch(p) => p.to_json(),
            SwitchEvidenceKind::EmpiricalSwitch(e) => e.to_json(),
        };
        JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            ("evidence_id", JsonValue::from(self.evidence_id.to_hex())),
            (
                "from_generation_id",
                JsonValue::from(self.from_generation_id.to_hex()),
            ),
            (
                "to_generation_id",
                JsonValue::from(self.to_generation_id.to_hex()),
            ),
            ("objective_epoch", JsonValue::from(self.objective_epoch)),
            ("evaluator_epoch", JsonValue::from(self.evaluator_epoch)),
            ("evidence", kind_json),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        let schema_version = req_nonempty_str(v, "schema_version")?;
        if schema_version != SWITCH_EVIDENCE_SCHEMA_VERSION {
            return Err(RecordError::UnsupportedSchemaVersion {
                expected: SWITCH_EVIDENCE_SCHEMA_VERSION.to_string(),
                found: schema_version,
            });
        }
        let ev = req_object(v, "evidence")?;
        let kind = match req_str(ev, "evidence_kind")? {
            "proved_switch" => {
                SwitchEvidenceKind::ProvedSwitch(ProvedSwitchEvidence::from_json(ev)?)
            }
            "empirical_switch" => {
                SwitchEvidenceKind::EmpiricalSwitch(EmpiricalSwitchEvidence::from_json(ev)?)
            }
            other => {
                return Err(RecordError::InvalidField {
                    field: "evidence.evidence_kind".to_string(),
                    detail: format!("unknown switch evidence_kind '{other}'"),
                });
            }
        };
        Ok(Self {
            schema_version,
            evidence_id: req_nonzero_digest(v, "evidence_id")?,
            from_generation_id: req_nonzero_digest(v, "from_generation_id")?,
            to_generation_id: req_nonzero_digest(v, "to_generation_id")?,
            objective_epoch: req_u64(v, "objective_epoch")?,
            evaluator_epoch: req_u64(v, "evaluator_epoch")?,
            kind,
        })
    }
}

/// Qualified switch recommendation handed to an independent activation owner.
///
/// Evidence alone never activates a generation (Design Contract H).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwitchDecision {
    pub evidence_id: Digest,
    pub from_generation_id: Digest,
    pub to_generation_id: Digest,
    pub evidence_label: &'static str,
    pub requires_independent_activation_owner: bool,
}

/// Fail-closed rejections when evaluating a `SwitchEvidenceRecord` against policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwitchPolicyError {
    ProofOnlyPolicyRefusedEmpiricalEvidence {
        evidence_id: Digest,
        to_generation_id: Digest,
    },
    DigestMismatch {
        expected: Digest,
        actual: Digest,
    },
    StaleObjectiveEpoch {
        evidence_epoch: u64,
        active_epoch: u64,
    },
    StaleEvaluatorEpoch {
        evidence_epoch: u64,
        active_epoch: u64,
    },
    DuplicateSwitchEvidence {
        from_generation_id: Digest,
        to_generation_id: Digest,
    },
    SelfTransition {
        generation_id: Digest,
    },
    InvalidZeroDigest {
        field: &'static str,
    },
    InvalidSwitchEndpoints {
        from_generation_id: Digest,
        to_generation_id: Digest,
        detail: String,
    },
    SelfEvaluatedCandidate {
        generation_id: Digest,
    },
    IncumbentSelfEvaluated {
        generation_id: Digest,
    },
    MissingEvaluatorGeneration {
        evaluator_generation_id: Digest,
    },
    UntrustedEvaluatorRole {
        evaluator_generation_id: Digest,
        contract_id: String,
    },
    EvaluatorEpochMismatch {
        evaluator_generation_id: Digest,
        evaluator_generation_epoch: u64,
        evidence_epoch: u64,
    },
    ProvedCoreKernelMismatch {
        expected: Digest,
        actual: Digest,
    },
    ProvedUnknownBasisReceipt {
        receipt_id: Digest,
    },
    ProvedHorizonExhausted,
    ProvedPreconditionsNotSatisfied,
    ProvedUtilityNotStrictlyGreater,
    EmpiricalRoleChecksFailed,
    EmpiricalAlphaExceeded {
        alpha_bps: u64,
        max_bps: u64,
    },
    EmpiricalInsufficientGain {
        ci_lower_bound_bps: i64,
        min_required_bps: i64,
    },
    EmpiricalInconsistentBounds {
        net_improvement_bps: i64,
        ci_lower_bound_bps: i64,
    },
    EmpiricalZeroComputeBudget,
}

impl fmt::Display for SwitchPolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ProofOnlyPolicyRefusedEmpiricalEvidence {
                evidence_id,
                to_generation_id,
            } => write!(
                f,
                "proof-only switch policy refused EmpiricalSwitch evidence {evidence_id} for candidate {to_generation_id} (silent fallback forbidden)"
            ),
            Self::DigestMismatch { expected, actual } => write!(
                f,
                "switch evidence digest mismatch: expected {expected}, found {actual}"
            ),
            Self::StaleObjectiveEpoch {
                evidence_epoch,
                active_epoch,
            } => write!(
                f,
                "stale objective epoch in switch evidence: evidence={evidence_epoch}, active={active_epoch}"
            ),
            Self::StaleEvaluatorEpoch {
                evidence_epoch,
                active_epoch,
            } => write!(
                f,
                "stale evaluator epoch in switch evidence: evidence={evidence_epoch}, active={active_epoch}"
            ),
            Self::DuplicateSwitchEvidence {
                from_generation_id,
                to_generation_id,
            } => write!(
                f,
                "duplicate SwitchEvidenceRecord for transition {from_generation_id} -> {to_generation_id}"
            ),
            Self::SelfTransition { generation_id } => write!(
                f,
                "switch evidence cannot transition a generation {generation_id} to itself"
            ),
            Self::InvalidZeroDigest { field } => {
                write!(f, "switch evidence field '{field}' cannot be all-zero")
            }
            Self::InvalidSwitchEndpoints {
                from_generation_id,
                to_generation_id,
                detail,
            } => write!(
                f,
                "invalid switch evidence endpoints {from_generation_id} -> {to_generation_id}: {detail}"
            ),
            Self::SelfEvaluatedCandidate { generation_id } => write!(
                f,
                "evaluator independence violated: candidate generation {generation_id} evaluated itself"
            ),
            Self::IncumbentSelfEvaluated { generation_id } => write!(
                f,
                "evaluator independence violated: incumbent generation {generation_id} evaluated its own replacement"
            ),
            Self::MissingEvaluatorGeneration {
                evaluator_generation_id,
            } => write!(
                f,
                "empirical switch references missing independent evaluator generation {evaluator_generation_id}"
            ),
            Self::UntrustedEvaluatorRole {
                evaluator_generation_id,
                contract_id,
            } => write!(
                f,
                "empirical switch evaluator {evaluator_generation_id} ('{contract_id}') cannot have role IsolatedProposer"
            ),
            Self::EvaluatorEpochMismatch {
                evaluator_generation_id,
                evaluator_generation_epoch,
                evidence_epoch,
            } => write!(
                f,
                "empirical switch evaluator {evaluator_generation_id} epoch ({evaluator_generation_epoch}) != evidence evaluator_epoch ({evidence_epoch})"
            ),
            Self::ProvedCoreKernelMismatch { expected, actual } => write!(
                f,
                "proved switch refused: core_kernel_id {actual} does not match inventory core_kernel_id {expected}"
            ),
            Self::ProvedUnknownBasisReceipt { receipt_id } => write!(
                f,
                "proved switch refused: incumbent_basis_receipt_id {receipt_id} is not in known_basis_receipts"
            ),
            Self::ProvedHorizonExhausted => {
                f.write_str("proved switch refused: remaining_horizon is 0")
            }
            Self::ProvedPreconditionsNotSatisfied => {
                f.write_str("proved switch refused: live activation preconditions are not satisfied")
            }
            Self::ProvedUtilityNotStrictlyGreater => f.write_str(
                "proved switch refused: U(switch) is not strictly greater than U(continue incumbent)",
            ),
            Self::EmpiricalRoleChecksFailed => {
                f.write_str("empirical switch refused: required role checks did not pass")
            }
            Self::EmpiricalAlphaExceeded { alpha_bps, max_bps } => write!(
                f,
                "empirical switch refused: family_wise_alpha_bps ({alpha_bps}) exceeds cap ({max_bps})"
            ),
            Self::EmpiricalInsufficientGain {
                ci_lower_bound_bps,
                min_required_bps,
            } => write!(
                f,
                "empirical switch refused: ci_lower_bound_bps ({ci_lower_bound_bps}) < required minimum ({min_required_bps})"
            ),
            Self::EmpiricalInconsistentBounds {
                net_improvement_bps,
                ci_lower_bound_bps,
            } => write!(
                f,
                "empirical switch refused: net_improvement_bps ({net_improvement_bps}) < ci_lower_bound_bps ({ci_lower_bound_bps})"
            ),
            Self::EmpiricalZeroComputeBudget => {
                f.write_str("empirical switch refused: matched_compute_budget_units must be > 0")
            }
        }
    }
}

impl std::error::Error for SwitchPolicyError {}

/// Strictly evaluates a `SwitchEvidenceRecord` under `SwitchPolicyMode`.
///
/// A `SwitchPolicyMode::ProofOnly` policy NEVER accepts `SwitchEvidenceKind::EmpiricalSwitch`.
pub fn evaluate_switch_policy(
    policy: SwitchPolicyMode,
    min_empirical_gain_bps: i64,
    active_objective_epoch: u64,
    active_evaluator_epoch: u64,
    evidence: &SwitchEvidenceRecord,
) -> Result<SwitchDecision, SwitchPolicyError> {
    let zero = Digest::from_bytes([0u8; 32]);
    if evidence.from_generation_id == zero {
        return Err(SwitchPolicyError::InvalidZeroDigest {
            field: "from_generation_id",
        });
    }
    if evidence.to_generation_id == zero {
        return Err(SwitchPolicyError::InvalidZeroDigest {
            field: "to_generation_id",
        });
    }
    if evidence.from_generation_id == evidence.to_generation_id {
        return Err(SwitchPolicyError::SelfTransition {
            generation_id: evidence.to_generation_id,
        });
    }
    let expected = evidence.compute_evidence_id();
    if evidence.evidence_id != expected {
        return Err(SwitchPolicyError::DigestMismatch {
            expected,
            actual: evidence.evidence_id,
        });
    }
    if evidence.objective_epoch != active_objective_epoch {
        return Err(SwitchPolicyError::StaleObjectiveEpoch {
            evidence_epoch: evidence.objective_epoch,
            active_epoch: active_objective_epoch,
        });
    }
    if evidence.evaluator_epoch != active_evaluator_epoch {
        return Err(SwitchPolicyError::StaleEvaluatorEpoch {
            evidence_epoch: evidence.evaluator_epoch,
            active_epoch: active_evaluator_epoch,
        });
    }

    match &evidence.kind {
        SwitchEvidenceKind::ProvedSwitch(p) => {
            if p.incumbent_basis_receipt_id == zero {
                return Err(SwitchPolicyError::InvalidZeroDigest {
                    field: "incumbent_basis_receipt_id",
                });
            }
            if p.core_kernel_id == zero {
                return Err(SwitchPolicyError::InvalidZeroDigest {
                    field: "core_kernel_id",
                });
            }
            if p.target_cone_id == zero {
                return Err(SwitchPolicyError::InvalidZeroDigest {
                    field: "target_cone_id",
                });
            }
            if p.live_precondition_digest == zero {
                return Err(SwitchPolicyError::InvalidZeroDigest {
                    field: "live_precondition_digest",
                });
            }
            if p.remaining_horizon == 0 {
                return Err(SwitchPolicyError::ProvedHorizonExhausted);
            }
            if !p.preconditions_satisfied_at_activation {
                return Err(SwitchPolicyError::ProvedPreconditionsNotSatisfied);
            }
            if !p.strictly_beats_incumbent_continuation() {
                return Err(SwitchPolicyError::ProvedUtilityNotStrictlyGreater);
            }
            Ok(SwitchDecision {
                evidence_id: evidence.evidence_id,
                from_generation_id: evidence.from_generation_id,
                to_generation_id: evidence.to_generation_id,
                evidence_label: "proved_under_finite_model",
                requires_independent_activation_owner: true,
            })
        }
        SwitchEvidenceKind::EmpiricalSwitch(e) => {
            if policy == SwitchPolicyMode::ProofOnly {
                return Err(SwitchPolicyError::ProofOnlyPolicyRefusedEmpiricalEvidence {
                    evidence_id: evidence.evidence_id,
                    to_generation_id: evidence.to_generation_id,
                });
            }
            if e.deployment_policy_id == zero {
                return Err(SwitchPolicyError::InvalidZeroDigest {
                    field: "deployment_policy_id",
                });
            }
            if e.independent_evaluator_generation_id == zero {
                return Err(SwitchPolicyError::InvalidZeroDigest {
                    field: "independent_evaluator_generation_id",
                });
            }
            if e.fresh_task_panel_digest == zero {
                return Err(SwitchPolicyError::InvalidZeroDigest {
                    field: "fresh_task_panel_digest",
                });
            }
            if !e.role_checks_passed {
                return Err(SwitchPolicyError::EmpiricalRoleChecksFailed);
            }
            if e.independent_evaluator_generation_id == evidence.to_generation_id {
                return Err(SwitchPolicyError::SelfEvaluatedCandidate {
                    generation_id: evidence.to_generation_id,
                });
            }
            if e.independent_evaluator_generation_id == evidence.from_generation_id {
                return Err(SwitchPolicyError::IncumbentSelfEvaluated {
                    generation_id: evidence.from_generation_id,
                });
            }
            if e.matched_compute_budget_units == 0 {
                return Err(SwitchPolicyError::EmpiricalZeroComputeBudget);
            }
            if e.family_wise_alpha_bps > MAX_FAMILY_WISE_ALPHA_BPS {
                return Err(SwitchPolicyError::EmpiricalAlphaExceeded {
                    alpha_bps: e.family_wise_alpha_bps,
                    max_bps: MAX_FAMILY_WISE_ALPHA_BPS,
                });
            }
            let floor = min_empirical_gain_bps.max(1);
            if e.ci_lower_bound_bps < floor {
                return Err(SwitchPolicyError::EmpiricalInsufficientGain {
                    ci_lower_bound_bps: e.ci_lower_bound_bps,
                    min_required_bps: floor,
                });
            }
            if e.net_improvement_bps < e.ci_lower_bound_bps {
                return Err(SwitchPolicyError::EmpiricalInconsistentBounds {
                    net_improvement_bps: e.net_improvement_bps,
                    ci_lower_bound_bps: e.ci_lower_bound_bps,
                });
            }
            Ok(SwitchDecision {
                evidence_id: evidence.evidence_id,
                from_generation_id: evidence.from_generation_id,
                to_generation_id: evidence.to_generation_id,
                evidence_label: "empirical_under_signed_policy",
                requires_independent_activation_owner: true,
            })
        }
    }
}

// ---------------------------------------------------------------------------
// ToolImpactRecord — indexes improvement opportunities, not just historical imports
// ---------------------------------------------------------------------------

/// Four layers where a discovery can help (Design Contract H Bitter Lesson taxonomy).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ImprovementLayer {
    Execution,
    Search,
    Representation,
    Knowledge,
}

impl ImprovementLayer {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Execution => "execution",
            Self::Search => "search",
            Self::Representation => "representation",
            Self::Knowledge => "knowledge",
        }
    }

    pub fn parse(s: &str) -> Result<Self, RecordError> {
        match s {
            "execution" => Ok(Self::Execution),
            "search" => Ok(Self::Search),
            "representation" => Ok(Self::Representation),
            "knowledge" => Ok(Self::Knowledge),
            other => Err(RecordError::InvalidField {
                field: "improvement_layers".to_string(),
                detail: format!("unknown improvement layer '{other}'"),
            }),
        }
    }
}

/// Typed eligibility constraint carried by a `ToolImpactRecord`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ImpactConstraint {
    pub key: String,
    pub value: String,
}

impl ImpactConstraint {
    pub fn new(key: impl Into<String>, value: impl Into<String>) -> Self {
        Self {
            key: key.into(),
            value: value.into(),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("key", JsonValue::from(self.key.as_str())),
            ("value", JsonValue::from(self.value.as_str())),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        Ok(Self {
            key: req_nonempty_str(v, "key")?,
            value: req_nonempty_str(v, "value")?,
        })
    }
}

/// Typed impact record emitted by every accepted tool generation.
///
/// Indexes improvement *opportunities* over `(operations, contract_families, targets, constraints)`
/// so a new algorithm can reach pinned behaviors that never imported the old tool,
/// without invalidating prior proofs or altering `BehaviorId`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolImpactRecord {
    pub schema_version: String,
    pub impact_id: Digest,
    pub generation_id: Digest,
    pub tool_contract_id: String,
    pub improvement_layers: Vec<ImprovementLayer>,
    pub operations: Vec<String>,
    pub contract_families: Vec<String>,
    pub targets: Vec<String>,
    pub constraints: Vec<ImpactConstraint>,
    pub exploratory_sweep_budget_units: u64,
    pub invalidates_prior_proofs: bool,
    pub changes_behavior_id: bool,
}

impl ToolImpactRecord {
    pub fn compute_impact_id(&self) -> Digest {
        let body = JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            (
                "generation_id",
                JsonValue::from(self.generation_id.to_hex()),
            ),
            (
                "tool_contract_id",
                JsonValue::from(self.tool_contract_id.as_str()),
            ),
            (
                "improvement_layers",
                JsonValue::Array(
                    self.improvement_layers
                        .iter()
                        .map(|l| JsonValue::from(l.as_str()))
                        .collect(),
                ),
            ),
            ("operations", str_vec_to_json(&self.operations)),
            (
                "contract_families",
                str_vec_to_json(&self.contract_families),
            ),
            ("targets", str_vec_to_json(&self.targets)),
            (
                "constraints",
                JsonValue::Array(
                    self.constraints
                        .iter()
                        .map(ImpactConstraint::to_json)
                        .collect(),
                ),
            ),
            (
                "exploratory_sweep_budget_units",
                JsonValue::from(self.exploratory_sweep_budget_units),
            ),
            (
                "invalidates_prior_proofs",
                JsonValue::from(self.invalidates_prior_proofs),
            ),
            (
                "changes_behavior_id",
                JsonValue::from(self.changes_behavior_id),
            ),
        ])
        .to_canonical_string();

        let mut h = Hasher::new();
        h.update_domain(IMPACT_HASH_DOMAIN);
        h.update_len_prefixed(body.as_bytes());
        h.finalize()
    }

    pub fn with_computed_id(mut self) -> Self {
        self.schema_version = TOOL_IMPACT_SCHEMA_VERSION.to_string();
        self.impact_id = self.compute_impact_id();
        self
    }

    pub fn validate(&self) -> Result<(), RecordError> {
        if self.schema_version != TOOL_IMPACT_SCHEMA_VERSION {
            return Err(RecordError::UnsupportedSchemaVersion {
                expected: TOOL_IMPACT_SCHEMA_VERSION.to_string(),
                found: self.schema_version.clone(),
            });
        }
        let expected = self.compute_impact_id();
        if self.impact_id != expected {
            return Err(RecordError::DigestMismatch {
                field: "impact_id".to_string(),
                expected,
                actual: self.impact_id,
            });
        }
        if self.invalidates_prior_proofs {
            return Err(RecordError::InvalidField {
                field: "invalidates_prior_proofs".to_string(),
                detail: "tool improvements must never invalidate prior verified proofs".to_string(),
            });
        }
        if self.changes_behavior_id {
            return Err(RecordError::InvalidField {
                field: "changes_behavior_id".to_string(),
                detail: "tool improvements must never change BehaviorId".to_string(),
            });
        }
        if self.improvement_layers.is_empty()
            || self.operations.is_empty()
            || self.contract_families.is_empty()
            || self.targets.is_empty()
        {
            return Err(RecordError::InvalidField {
                field: "tool_impact".to_string(),
                detail:
                    "improvement_layers, operations, contract_families, and targets must be non-empty"
                        .to_string(),
            });
        }
        Ok(())
    }

    /// Evaluates improvement opportunities across a consumer behavior catalog.
    ///
    /// Crucially matches behaviors by `(operations, contract_families, targets, constraints)`
    /// even when `behavior.historical_tool_generations` has zero overlap with this tool.
    pub fn match_opportunities(
        &self,
        catalog: &[BehaviorOpportunityProfile],
    ) -> Vec<OpportunityMatch> {
        let op_set: BTreeSet<&str> = self.operations.iter().map(String::as_str).collect();
        let fam_set: BTreeSet<&str> = self.contract_families.iter().map(String::as_str).collect();
        let tgt_set: BTreeSet<&str> = self.targets.iter().map(String::as_str).collect();

        let mut matches = Vec::with_capacity(catalog.len());
        for behavior in catalog {
            let had_prior_dependency = behavior
                .historical_tool_contracts
                .iter()
                .any(|c| c == &self.tool_contract_id);

            let matched_targets: Vec<String> = behavior
                .targets
                .iter()
                .filter(|t| tgt_set.contains(t.as_str()))
                .cloned()
                .collect();
            if matched_targets.is_empty() {
                matches.push(OpportunityMatch {
                    behavior_id: behavior.behavior_id,
                    had_prior_dependency,
                    matched_operations: Vec::new(),
                    matched_families: Vec::new(),
                    matched_targets,
                    disposition: ConsumerDisposition::IncompatibleTarget,
                });
                continue;
            }

            let constraints_ok = self
                .constraints
                .iter()
                .all(|c| behavior.properties.get(&c.key) == Some(&c.value));
            if !constraints_ok {
                matches.push(OpportunityMatch {
                    behavior_id: behavior.behavior_id,
                    had_prior_dependency,
                    matched_operations: Vec::new(),
                    matched_families: Vec::new(),
                    matched_targets,
                    disposition: ConsumerDisposition::IncompatibleConstraint,
                });
                continue;
            }

            let matched_operations: Vec<String> = behavior
                .operations
                .iter()
                .filter(|o| op_set.contains(o.as_str()))
                .cloned()
                .collect();
            let matched_families: Vec<String> = behavior
                .contract_families
                .iter()
                .filter(|f| fam_set.contains(f.as_str()))
                .cloned()
                .collect();

            if matched_operations.is_empty() && matched_families.is_empty() {
                matches.push(OpportunityMatch {
                    behavior_id: behavior.behavior_id,
                    had_prior_dependency,
                    matched_operations,
                    matched_families,
                    matched_targets,
                    disposition: ConsumerDisposition::NoMatchingOpportunity,
                });
                continue;
            }

            let disposition = if behavior.pinned_no_auto_rollout {
                ConsumerDisposition::PinnedBackgroundEvalOnly
            } else {
                ConsumerDisposition::EligibleForReEvaluation
            };

            matches.push(OpportunityMatch {
                behavior_id: behavior.behavior_id,
                had_prior_dependency,
                matched_operations,
                matched_families,
                matched_targets,
                disposition,
            });
        }
        matches
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            ("impact_id", JsonValue::from(self.impact_id.to_hex())),
            (
                "generation_id",
                JsonValue::from(self.generation_id.to_hex()),
            ),
            (
                "tool_contract_id",
                JsonValue::from(self.tool_contract_id.as_str()),
            ),
            (
                "improvement_layers",
                JsonValue::Array(
                    self.improvement_layers
                        .iter()
                        .map(|l| JsonValue::from(l.as_str()))
                        .collect(),
                ),
            ),
            ("operations", str_vec_to_json(&self.operations)),
            (
                "contract_families",
                str_vec_to_json(&self.contract_families),
            ),
            ("targets", str_vec_to_json(&self.targets)),
            (
                "constraints",
                JsonValue::Array(
                    self.constraints
                        .iter()
                        .map(ImpactConstraint::to_json)
                        .collect(),
                ),
            ),
            (
                "exploratory_sweep_budget_units",
                JsonValue::from(self.exploratory_sweep_budget_units),
            ),
            (
                "invalidates_prior_proofs",
                JsonValue::from(self.invalidates_prior_proofs),
            ),
            (
                "changes_behavior_id",
                JsonValue::from(self.changes_behavior_id),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, RecordError> {
        let schema_version = req_nonempty_str(v, "schema_version")?;
        if schema_version != TOOL_IMPACT_SCHEMA_VERSION {
            return Err(RecordError::UnsupportedSchemaVersion {
                expected: TOOL_IMPACT_SCHEMA_VERSION.to_string(),
                found: schema_version,
            });
        }
        let raw_layers = req_array(v, "improvement_layers")?;
        let mut improvement_layers = Vec::with_capacity(raw_layers.len());
        for (i, item) in raw_layers.iter().enumerate() {
            let s = item.as_str().ok_or_else(|| RecordError::InvalidField {
                field: format!("improvement_layers[{i}]"),
                detail: "must be string".to_string(),
            })?;
            improvement_layers.push(ImprovementLayer::parse(s)?);
        }
        let raw_constraints = req_array(v, "constraints")?;
        let mut constraints = Vec::with_capacity(raw_constraints.len());
        for c in raw_constraints {
            constraints.push(ImpactConstraint::from_json(c)?);
        }
        let rec = Self {
            schema_version,
            impact_id: req_nonzero_digest(v, "impact_id")?,
            generation_id: req_nonzero_digest(v, "generation_id")?,
            tool_contract_id: req_nonempty_str(v, "tool_contract_id")?,
            improvement_layers,
            operations: req_str_vec(v, "operations")?,
            contract_families: req_str_vec(v, "contract_families")?,
            targets: req_str_vec(v, "targets")?,
            constraints,
            exploratory_sweep_budget_units: req_u64(v, "exploratory_sweep_budget_units")?,
            invalidates_prior_proofs: req_bool(v, "invalidates_prior_proofs")?,
            changes_behavior_id: req_bool(v, "changes_behavior_id")?,
        };
        rec.validate()?;
        Ok(rec)
    }
}

/// Enrolled behavior profile for opportunity matching against a `ToolImpactRecord`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BehaviorOpportunityProfile {
    pub behavior_id: Digest,
    pub operations: Vec<String>,
    pub contract_families: Vec<String>,
    pub targets: Vec<String>,
    pub properties: BTreeMap<String, String>,
    pub historical_tool_contracts: Vec<String>,
    pub pinned_no_auto_rollout: bool,
}

/// Opportunity match disposition per enrolled consumer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConsumerDisposition {
    EligibleForReEvaluation,
    PinnedBackgroundEvalOnly,
    IncompatibleTarget,
    IncompatibleConstraint,
    NoMatchingOpportunity,
}

/// Result of evaluating a `ToolImpactRecord` against one enrolled consumer behavior.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpportunityMatch {
    pub behavior_id: Digest,
    pub had_prior_dependency: bool,
    pub matched_operations: Vec<String>,
    pub matched_families: Vec<String>,
    pub matched_targets: Vec<String>,
    pub disposition: ConsumerDisposition,
}

/// Errors parsing or validating lineage records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordError {
    UnsupportedSchemaVersion {
        expected: String,
        found: String,
    },
    InvalidField {
        field: String,
        detail: String,
    },
    DigestMismatch {
        field: String,
        expected: Digest,
        actual: Digest,
    },
    SearchProgram(SearchProgramError),
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedSchemaVersion { expected, found } => write!(
                f,
                "unsupported record schema_version: expected '{expected}', found '{found}'"
            ),
            Self::InvalidField { field, detail } => {
                write!(f, "invalid record field '{field}': {detail}")
            }
            Self::DigestMismatch {
                field,
                expected,
                actual,
            } => write!(
                f,
                "record digest mismatch on '{field}': expected {expected}, found {actual}"
            ),
            Self::SearchProgram(e) => write!(f, "search program error: {e}"),
        }
    }
}

impl std::error::Error for RecordError {}

fn opt_str_to_json(s: Option<&str>) -> JsonValue {
    match s {
        Some(v) => JsonValue::from(v),
        None => JsonValue::Null,
    }
}

fn opt_digest_to_json(d: Option<Digest>) -> JsonValue {
    match d {
        Some(v) => JsonValue::from(v.to_hex()),
        None => JsonValue::Null,
    }
}

fn digest_vec_to_json(ds: &[Digest]) -> JsonValue {
    JsonValue::Array(ds.iter().map(|d| JsonValue::from(d.to_hex())).collect())
}

fn str_vec_to_json(xs: &[String]) -> JsonValue {
    JsonValue::Array(xs.iter().map(|s| JsonValue::from(s.as_str())).collect())
}

fn req_str<'a>(v: &'a JsonValue, field: &str) -> Result<&'a str, RecordError> {
    v.req_str(field).map_err(|e| RecordError::InvalidField {
        field: field.to_string(),
        detail: e,
    })
}

fn req_nonempty_str(v: &JsonValue, field: &str) -> Result<String, RecordError> {
    let s = req_str(v, field)?;
    if s.trim().is_empty() {
        return Err(RecordError::InvalidField {
            field: field.to_string(),
            detail: "must be non-empty".to_string(),
        });
    }
    Ok(s.to_string())
}

fn opt_str_from_json(v: &JsonValue, field: &str) -> Result<Option<String>, RecordError> {
    match v.get(field) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(RecordError::InvalidField {
            field: field.to_string(),
            detail: "must be string or null".to_string(),
        }),
    }
}

fn req_u64(v: &JsonValue, field: &str) -> Result<u64, RecordError> {
    v.req_u64(field).map_err(|e| RecordError::InvalidField {
        field: field.to_string(),
        detail: e,
    })
}

fn req_i64(v: &JsonValue, field: &str) -> Result<i64, RecordError> {
    v.get(field)
        .and_then(JsonValue::as_i64)
        .ok_or_else(|| RecordError::InvalidField {
            field: field.to_string(),
            detail: format!("missing or non-i64 field '{field}'"),
        })
}

fn req_bool(v: &JsonValue, field: &str) -> Result<bool, RecordError> {
    v.req_bool(field).map_err(|e| RecordError::InvalidField {
        field: field.to_string(),
        detail: e,
    })
}

fn req_array<'a>(v: &'a JsonValue, field: &str) -> Result<&'a [JsonValue], RecordError> {
    v.req_array(field).map_err(|e| RecordError::InvalidField {
        field: field.to_string(),
        detail: e,
    })
}

fn req_object<'a>(v: &'a JsonValue, field: &str) -> Result<&'a JsonValue, RecordError> {
    v.req_object(field).map_err(|e| RecordError::InvalidField {
        field: field.to_string(),
        detail: e,
    })
}

fn req_digest_raw(v: &JsonValue, field: &str) -> Result<Digest, RecordError> {
    let hex = req_str(v, field)?;
    Digest::from_hex(hex).map_err(|e| RecordError::InvalidField {
        field: field.to_string(),
        detail: e.to_string(),
    })
}

fn req_nonzero_digest(v: &JsonValue, field: &str) -> Result<Digest, RecordError> {
    let d = req_digest_raw(v, field)?;
    if d == Digest::from_bytes([0u8; 32]) {
        return Err(RecordError::InvalidField {
            field: field.to_string(),
            detail: "all-zero digest is forbidden".to_string(),
        });
    }
    Ok(d)
}

fn opt_digest_from_json(v: &JsonValue, field: &str) -> Result<Option<Digest>, RecordError> {
    match v.get(field) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => {
            Digest::from_hex(s)
                .map(Some)
                .map_err(|e| RecordError::InvalidField {
                    field: field.to_string(),
                    detail: e.to_string(),
                })
        }
        Some(_) => Err(RecordError::InvalidField {
            field: field.to_string(),
            detail: "must be 64-hex string or null".to_string(),
        }),
    }
}

fn req_digest_vec(v: &JsonValue, field: &str) -> Result<Vec<Digest>, RecordError> {
    let arr = req_array(v, field)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let s = item.as_str().ok_or_else(|| RecordError::InvalidField {
            field: format!("{field}[{i}]"),
            detail: "must be 64-hex string".to_string(),
        })?;
        out.push(Digest::from_hex(s).map_err(|e| RecordError::InvalidField {
            field: format!("{field}[{i}]"),
            detail: e.to_string(),
        })?);
    }
    Ok(out)
}

fn req_str_vec(v: &JsonValue, field: &str) -> Result<Vec<String>, RecordError> {
    let arr = req_array(v, field)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let s = item.as_str().ok_or_else(|| RecordError::InvalidField {
            field: format!("{field}[{i}]"),
            detail: "must be non-empty string".to_string(),
        })?;
        if s.trim().is_empty() {
            return Err(RecordError::InvalidField {
                field: format!("{field}[{i}]"),
                detail: "must be non-empty".to_string(),
            });
        }
        out.push(s.to_string());
    }
    Ok(out)
}
