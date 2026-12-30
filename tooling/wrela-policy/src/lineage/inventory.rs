//! Installed Wrela toolchain contract inventory (`AU-L1` / Design Contract H).
//!
//! Maps every installed component of the Wrela toolchain—from Tier 0A/0B/1 protected
//! bases through Tier 2A public product tooling and Tier 3 compilers, proof generators,
//! meta-miners, and evaluators—into an explicit, versioned, fail-closed contract schema
//! with exactly three role classes (`AdmittedReplaceableImpl`, `IsolatedProposer`,
//! `ProtectedBasis`) and ZERO implicit privileged plugin class.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, Hasher};

pub const TOOLCHAIN_CONTRACTS_SCHEMA_VERSION: &str = "wrela.au.toolchain_contracts.v1";
const INVENTORY_HASH_DOMAIN: &str = "wrela.au.toolchain_contracts.v1";

/// Trust tier matching `AGENTS.md` and `scripts/tcb_manifest.json`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TrustTier {
    Tier0A,
    Tier0B,
    Tier1,
    Tier2A,
    Tier2B,
    Tier3,
}

impl TrustTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tier0A => "tier_0a",
            Self::Tier0B => "tier_0b",
            Self::Tier1 => "tier_1",
            Self::Tier2A => "tier_2a",
            Self::Tier2B => "tier_2b",
            Self::Tier3 => "tier_3",
        }
    }

    pub fn parse(s: &str) -> Result<Self, InventoryError> {
        match s {
            "tier_0a" => Ok(Self::Tier0A),
            "tier_0b" => Ok(Self::Tier0B),
            "tier_1" => Ok(Self::Tier1),
            "tier_2a" => Ok(Self::Tier2A),
            "tier_2b" => Ok(Self::Tier2B),
            "tier_3" => Ok(Self::Tier3),
            other => Err(InventoryError::InvalidField {
                field: "tier".to_string(),
                detail: format!("unknown trust tier '{other}'"),
            }),
        }
    }

    pub const fn is_protected_tcb_tier(self) -> bool {
        matches!(self, Self::Tier0A | Self::Tier0B | Self::Tier1)
    }
}

/// Closed three-role classification from Design Contract H / AU-L1.
///
/// There is intentionally NO fourth "privileged plugin" variant: every component
/// is either a checked replaceable implementation, an isolated untrusted proposer,
/// or part of the offline-only protected basis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ToolRoleClass {
    AdmittedReplaceableImpl,
    IsolatedProposer,
    ProtectedBasis,
}

impl ToolRoleClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AdmittedReplaceableImpl => "admitted_replaceable_impl",
            Self::IsolatedProposer => "isolated_proposer",
            Self::ProtectedBasis => "protected_basis",
        }
    }

    pub fn parse(s: &str) -> Result<Self, InventoryError> {
        match s {
            "admitted_replaceable_impl" => Ok(Self::AdmittedReplaceableImpl),
            "isolated_proposer" => Ok(Self::IsolatedProposer),
            "protected_basis" => Ok(Self::ProtectedBasis),
            other => Err(InventoryError::ForbiddenOrUnknownRole {
                role: other.to_string(),
            }),
        }
    }
}

/// Subject taxonomy from Design Contract H ("What can change and what judges the change?").
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SubjectCategory {
    ProgramsAndRepresentations,
    SearchItself,
    CompilerAndProofMachinery,
    EvaluationAndOperations,
    TrustedBasis,
}

impl SubjectCategory {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProgramsAndRepresentations => "programs_and_representations",
            Self::SearchItself => "search_itself",
            Self::CompilerAndProofMachinery => "compiler_and_proof_machinery",
            Self::EvaluationAndOperations => "evaluation_and_operations",
            Self::TrustedBasis => "trusted_basis",
        }
    }

    pub fn parse(s: &str) -> Result<Self, InventoryError> {
        match s {
            "programs_and_representations" => Ok(Self::ProgramsAndRepresentations),
            "search_itself" => Ok(Self::SearchItself),
            "compiler_and_proof_machinery" => Ok(Self::CompilerAndProofMachinery),
            "evaluation_and_operations" => Ok(Self::EvaluationAndOperations),
            "trusted_basis" => Ok(Self::TrustedBasis),
            other => Err(InventoryError::InvalidField {
                field: "subject_category".to_string(),
                detail: format!("unknown subject_category '{other}'"),
            }),
        }
    }
}

/// How component state transitions across generations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StateTransferMode {
    StatelessRebind,
    JobBoundaryFencedDrain,
    F4LiveReplacementCut,
    OfflineCleanBootstrap,
    AppendOnlyImmutableSnapshot,
}

impl StateTransferMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StatelessRebind => "stateless_rebind",
            Self::JobBoundaryFencedDrain => "job_boundary_fenced_drain",
            Self::F4LiveReplacementCut => "f4_live_replacement_cut",
            Self::OfflineCleanBootstrap => "offline_clean_bootstrap",
            Self::AppendOnlyImmutableSnapshot => "append_only_immutable_snapshot",
        }
    }

    pub fn parse(s: &str) -> Result<Self, InventoryError> {
        match s {
            "stateless_rebind" => Ok(Self::StatelessRebind),
            "job_boundary_fenced_drain" => Ok(Self::JobBoundaryFencedDrain),
            "f4_live_replacement_cut" => Ok(Self::F4LiveReplacementCut),
            "offline_clean_bootstrap" => Ok(Self::OfflineCleanBootstrap),
            "append_only_immutable_snapshot" => Ok(Self::AppendOnlyImmutableSnapshot),
            other => Err(InventoryError::InvalidField {
                field: "state_transfer_mode".to_string(),
                detail: format!("unknown state_transfer_mode '{other}'"),
            }),
        }
    }
}

/// Required acceptance verification boundary for replacing a component.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VerificationMode {
    SixKernelSandboxedQuorum,
    IsolatedQuotaAndLineageAudit,
    ReferenceEquivalenceAndDifferentialCheck,
    OfflineRepoReviewAndCleanBootstrap,
}

impl VerificationMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SixKernelSandboxedQuorum => "six_kernel_sandboxed_quorum",
            Self::IsolatedQuotaAndLineageAudit => "isolated_quota_and_lineage_audit",
            Self::ReferenceEquivalenceAndDifferentialCheck => {
                "reference_equivalence_and_differential_check"
            }
            Self::OfflineRepoReviewAndCleanBootstrap => "offline_repo_review_and_clean_bootstrap",
        }
    }

    pub fn parse(s: &str) -> Result<Self, InventoryError> {
        match s {
            "six_kernel_sandboxed_quorum" => Ok(Self::SixKernelSandboxedQuorum),
            "isolated_quota_and_lineage_audit" => Ok(Self::IsolatedQuotaAndLineageAudit),
            "reference_equivalence_and_differential_check" => {
                Ok(Self::ReferenceEquivalenceAndDifferentialCheck)
            }
            "offline_repo_review_and_clean_bootstrap" => {
                Ok(Self::OfflineRepoReviewAndCleanBootstrap)
            }
            other => Err(InventoryError::InvalidField {
                field: "verification_mode".to_string(),
                detail: format!("unknown verification_mode '{other}'"),
            }),
        }
    }
}

/// Authority required to replace or activate a successor realization of a component.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReplacementAuthority {
    IndependentActivationOwner,
    FixedSupervisorEmpiricalGate,
    OfflineOperatorAdoptionOnly,
}

impl ReplacementAuthority {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::IndependentActivationOwner => "independent_activation_owner",
            Self::FixedSupervisorEmpiricalGate => "fixed_supervisor_empirical_gate",
            Self::OfflineOperatorAdoptionOnly => "offline_operator_adoption_only",
        }
    }

    pub fn parse(s: &str) -> Result<Self, InventoryError> {
        match s {
            "independent_activation_owner" => Ok(Self::IndependentActivationOwner),
            "fixed_supervisor_empirical_gate" => Ok(Self::FixedSupervisorEmpiricalGate),
            "offline_operator_adoption_only" => Ok(Self::OfflineOperatorAdoptionOnly),
            other => Err(InventoryError::InvalidField {
                field: "replacement_authority".to_string(),
                detail: format!("unknown replacement_authority '{other}'"),
            }),
        }
    }
}

/// Artifact kind for `RealizationRef`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RealizationKind {
    RustBinary,
    RustLibrary,
    LeanLibrary,
    LeanTargetCone,
    PythonTool,
    WrelaContract,
    CasArtifact,
}

impl RealizationKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RustBinary => "rust_binary",
            Self::RustLibrary => "rust_library",
            Self::LeanLibrary => "lean_library",
            Self::LeanTargetCone => "lean_target_cone",
            Self::PythonTool => "python_tool",
            Self::WrelaContract => "wrela_contract",
            Self::CasArtifact => "cas_artifact",
        }
    }

    pub fn parse(s: &str) -> Result<Self, InventoryError> {
        match s {
            "rust_binary" => Ok(Self::RustBinary),
            "rust_library" => Ok(Self::RustLibrary),
            "lean_library" => Ok(Self::LeanLibrary),
            "lean_target_cone" => Ok(Self::LeanTargetCone),
            "python_tool" => Ok(Self::PythonTool),
            "wrela_contract" => Ok(Self::WrelaContract),
            "cas_artifact" => Ok(Self::CasArtifact),
            other => Err(InventoryError::InvalidField {
                field: "current_realization_ref.kind".to_string(),
                detail: format!("unknown realization kind '{other}'"),
            }),
        }
    }
}

/// Reference to the currently installed realization of a toolchain contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RealizationRef {
    pub path: String,
    pub kind: RealizationKind,
    pub entry_point: String,
    pub pinned_digest: Option<Digest>,
}

impl RealizationRef {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("path", JsonValue::from(self.path.as_str())),
            ("kind", JsonValue::from(self.kind.as_str())),
            ("entry_point", JsonValue::from(self.entry_point.as_str())),
            (
                "pinned_digest",
                match self.pinned_digest {
                    Some(d) => JsonValue::from(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, InventoryError> {
        let path = req_nonempty_str(v, "path")?;
        let kind = RealizationKind::parse(req_str(v, "kind")?)?;
        let entry_point = req_nonempty_str(v, "entry_point")?;
        let pinned_digest = match v.get("pinned_digest") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(hex)) => Some(parse_nonzero_digest(hex, "pinned_digest")?),
            Some(_) => {
                return Err(InventoryError::InvalidField {
                    field: "pinned_digest".to_string(),
                    detail: "must be 64-hex string or null".to_string(),
                });
            }
        };
        Ok(Self {
            path,
            kind,
            entry_point,
            pinned_digest,
        })
    }
}

/// Replaceable contract entry for a single installed Wrela toolchain component.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolContract {
    pub contract_id: String,
    pub component_name: String,
    pub tier: TrustTier,
    pub subject_category: SubjectCategory,
    pub role: ToolRoleClass,
    pub observable_effects: Vec<String>,
    pub invariants: Vec<String>,
    pub state_transfer_mode: StateTransferMode,
    pub current_realization_ref: RealizationRef,
    pub verification_mode: VerificationMode,
    pub replacement_authority: ReplacementAuthority,
    pub trusted_inputs: Vec<String>,
    pub notes: String,
}

impl ToolContract {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("contract_id", JsonValue::from(self.contract_id.as_str())),
            (
                "component_name",
                JsonValue::from(self.component_name.as_str()),
            ),
            ("tier", JsonValue::from(self.tier.as_str())),
            (
                "subject_category",
                JsonValue::from(self.subject_category.as_str()),
            ),
            ("role", JsonValue::from(self.role.as_str())),
            (
                "observable_effects",
                JsonValue::Array(
                    self.observable_effects
                        .iter()
                        .map(|s| JsonValue::from(s.as_str()))
                        .collect(),
                ),
            ),
            (
                "invariants",
                JsonValue::Array(
                    self.invariants
                        .iter()
                        .map(|s| JsonValue::from(s.as_str()))
                        .collect(),
                ),
            ),
            (
                "state_transfer_mode",
                JsonValue::from(self.state_transfer_mode.as_str()),
            ),
            (
                "current_realization_ref",
                self.current_realization_ref.to_json(),
            ),
            (
                "verification_mode",
                JsonValue::from(self.verification_mode.as_str()),
            ),
            (
                "replacement_authority",
                JsonValue::from(self.replacement_authority.as_str()),
            ),
            (
                "trusted_inputs",
                JsonValue::Array(
                    self.trusted_inputs
                        .iter()
                        .map(|s| JsonValue::from(s.as_str()))
                        .collect(),
                ),
            ),
            ("notes", JsonValue::from(self.notes.as_str())),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, InventoryError> {
        let contract_id = req_nonempty_str(v, "contract_id")?;
        let component_name = req_nonempty_str(v, "component_name")?;
        let tier = TrustTier::parse(req_str(v, "tier")?)?;
        let subject_category = SubjectCategory::parse(req_str(v, "subject_category")?)?;
        let role = ToolRoleClass::parse(req_str(v, "role")?)?;
        let observable_effects = req_nonempty_string_vec(v, "observable_effects")?;
        let invariants = req_nonempty_string_vec(v, "invariants")?;
        let state_transfer_mode = StateTransferMode::parse(req_str(v, "state_transfer_mode")?)?;
        let current_realization_ref =
            RealizationRef::from_json(v.req_object("current_realization_ref").map_err(|e| {
                InventoryError::InvalidField {
                    field: "current_realization_ref".to_string(),
                    detail: e,
                }
            })?)?;
        let verification_mode = VerificationMode::parse(req_str(v, "verification_mode")?)?;
        let replacement_authority =
            ReplacementAuthority::parse(req_str(v, "replacement_authority")?)?;
        let trusted_inputs = req_nonempty_string_vec(v, "trusted_inputs")?;
        let notes = v
            .get("notes")
            .and_then(JsonValue::as_str)
            .unwrap_or("")
            .to_string();

        Ok(Self {
            contract_id,
            component_name,
            tier,
            subject_category,
            role,
            observable_effects,
            invariants,
            state_transfer_mode,
            current_realization_ref,
            verification_mode,
            replacement_authority,
            trusted_inputs,
            notes,
        })
    }

    /// Validates Contract H trust-boundary invariants on a single component contract.
    pub fn validate(&self) -> Result<(), InventoryError> {
        if self.contract_id.trim().is_empty() {
            return Err(InventoryError::InvalidField {
                field: "contract_id".to_string(),
                detail: "must be non-empty".to_string(),
            });
        }
        if self.component_name.trim().is_empty() {
            return Err(InventoryError::InvalidField {
                field: "component_name".to_string(),
                detail: "must be non-empty".to_string(),
            });
        }
        if self.observable_effects.is_empty()
            || self.invariants.is_empty()
            || self.trusted_inputs.is_empty()
        {
            return Err(InventoryError::InvalidField {
                field: self.contract_id.clone(),
                detail: "observable_effects, invariants, and trusted_inputs must all be non-empty"
                    .to_string(),
            });
        }

        // Tier 0A, Tier 0B, and Tier 1 MUST be classified as ProtectedBasis.
        if self.tier.is_protected_tcb_tier() && self.role != ToolRoleClass::ProtectedBasis {
            return Err(InventoryError::TrustBoundaryViolation {
                contract_id: self.contract_id.clone(),
                detail: format!(
                    "tier '{}' must be classified as 'protected_basis', found '{}'",
                    self.tier.as_str(),
                    self.role.as_str()
                ),
            });
        }

        // Enforce strict role <-> verification_mode / replacement_authority / state_transfer invariants.
        match self.role {
            ToolRoleClass::ProtectedBasis => {
                if self.replacement_authority != ReplacementAuthority::OfflineOperatorAdoptionOnly {
                    return Err(InventoryError::TrustBoundaryViolation {
                        contract_id: self.contract_id.clone(),
                        detail: "ProtectedBasis requires replacement_authority = offline_operator_adoption_only"
                            .to_string(),
                    });
                }
                if self.verification_mode != VerificationMode::OfflineRepoReviewAndCleanBootstrap {
                    return Err(InventoryError::TrustBoundaryViolation {
                        contract_id: self.contract_id.clone(),
                        detail: "ProtectedBasis requires verification_mode = offline_repo_review_and_clean_bootstrap"
                            .to_string(),
                    });
                }
                if self.state_transfer_mode != StateTransferMode::OfflineCleanBootstrap {
                    return Err(InventoryError::TrustBoundaryViolation {
                        contract_id: self.contract_id.clone(),
                        detail:
                            "ProtectedBasis requires state_transfer_mode = offline_clean_bootstrap"
                                .to_string(),
                    });
                }
                if self.subject_category != SubjectCategory::TrustedBasis {
                    return Err(InventoryError::TrustBoundaryViolation {
                        contract_id: self.contract_id.clone(),
                        detail: "ProtectedBasis requires subject_category = trusted_basis"
                            .to_string(),
                    });
                }
            }
            ToolRoleClass::IsolatedProposer => {
                if self.verification_mode != VerificationMode::IsolatedQuotaAndLineageAudit {
                    return Err(InventoryError::TrustBoundaryViolation {
                        contract_id: self.contract_id.clone(),
                        detail: "IsolatedProposer requires verification_mode = isolated_quota_and_lineage_audit"
                            .to_string(),
                    });
                }
                if self.replacement_authority != ReplacementAuthority::FixedSupervisorEmpiricalGate
                {
                    return Err(InventoryError::TrustBoundaryViolation {
                        contract_id: self.contract_id.clone(),
                        detail: "IsolatedProposer requires replacement_authority = fixed_supervisor_empirical_gate"
                            .to_string(),
                    });
                }
            }
            ToolRoleClass::AdmittedReplaceableImpl => {
                if self.replacement_authority != ReplacementAuthority::IndependentActivationOwner {
                    return Err(InventoryError::TrustBoundaryViolation {
                        contract_id: self.contract_id.clone(),
                        detail: "AdmittedReplaceableImpl requires replacement_authority = independent_activation_owner"
                            .to_string(),
                    });
                }
                if !matches!(
                    self.verification_mode,
                    VerificationMode::SixKernelSandboxedQuorum
                        | VerificationMode::ReferenceEquivalenceAndDifferentialCheck
                ) {
                    return Err(InventoryError::TrustBoundaryViolation {
                        contract_id: self.contract_id.clone(),
                        detail: format!(
                            "AdmittedReplaceableImpl cannot use verification_mode '{}'",
                            self.verification_mode.as_str()
                        ),
                    });
                }
            }
        }

        Ok(())
    }
}

/// Complete installed Wrela toolchain contract inventory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolchainContractInventory {
    pub schema_version: String,
    pub baseline_gate: String,
    pub pinned_g4_commit: String,
    pub core_kernel_id: Digest,
    pub runtime_id: Digest,
    pub allow_implicit_privileged_plugins: bool,
    pub components: Vec<ToolContract>,
}

/// Errors returned when loading or validating a `ToolchainContractInventory`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InventoryError {
    IoError(String),
    JsonParse(String),
    UnsupportedSchemaVersion { expected: String, found: String },
    ImplicitPrivilegedPluginsForbidden,
    ForbiddenOrUnknownRole { role: String },
    DuplicateContractId { contract_id: String },
    InvalidField { field: String, detail: String },
    TrustBoundaryViolation { contract_id: String, detail: String },
    MissingRequiredTierCoverage { tier: TrustTier },
}

impl fmt::Display for InventoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IoError(msg) => write!(f, "inventory I/O error: {msg}"),
            Self::JsonParse(msg) => write!(f, "inventory JSON parse error: {msg}"),
            Self::UnsupportedSchemaVersion { expected, found } => {
                write!(
                    f,
                    "unsupported inventory schema_version: expected '{expected}', found '{found}'"
                )
            }
            Self::ImplicitPrivilegedPluginsForbidden => f.write_str(
                "allow_implicit_privileged_plugins must be false: Design Contract H forbids any implicit privileged plugin class",
            ),
            Self::ForbiddenOrUnknownRole { role } => write!(
                f,
                "forbidden or unknown tool role '{role}': only admitted_replaceable_impl, isolated_proposer, and protected_basis are permitted"
            ),
            Self::DuplicateContractId { contract_id } => {
                write!(f, "duplicate contract_id '{contract_id}' in inventory")
            }
            Self::InvalidField { field, detail } => {
                write!(f, "invalid inventory field '{field}': {detail}")
            }
            Self::TrustBoundaryViolation {
                contract_id,
                detail,
            } => write!(
                f,
                "trust-boundary violation on contract '{contract_id}': {detail}"
            ),
            Self::MissingRequiredTierCoverage { tier } => write!(
                f,
                "toolchain inventory missing required coverage for tier '{}'",
                tier.as_str()
            ),
        }
    }
}

impl std::error::Error for InventoryError {}

impl ToolchainContractInventory {
    /// Loads and validates a `ToolchainContractInventory` from a JSON file path.
    pub fn load_from_path(path: &Path) -> Result<Self, InventoryError> {
        let raw = std::fs::read_to_string(path)
            .map_err(|e| InventoryError::IoError(format!("{}: {e}", path.display())))?;
        Self::from_json_str(&raw)
    }

    /// Parses and validates a `ToolchainContractInventory` from a JSON string.
    pub fn from_json_str(input: &str) -> Result<Self, InventoryError> {
        let val = parse_json(input).map_err(|e| InventoryError::JsonParse(e.to_string()))?;
        let inv = Self::from_json(&val)?;
        inv.validate()?;
        Ok(inv)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, InventoryError> {
        let schema_version = req_nonempty_str(v, "schema_version")?;
        if schema_version != TOOLCHAIN_CONTRACTS_SCHEMA_VERSION {
            return Err(InventoryError::UnsupportedSchemaVersion {
                expected: TOOLCHAIN_CONTRACTS_SCHEMA_VERSION.to_string(),
                found: schema_version,
            });
        }
        let baseline_gate = req_nonempty_str(v, "baseline_gate")?;
        let pinned_g4_commit = req_nonempty_str(v, "pinned_g4_commit")?;
        let core_kernel_id = parse_nonzero_digest(req_str(v, "core_kernel_id")?, "core_kernel_id")?;
        let runtime_id = parse_nonzero_digest(req_str(v, "runtime_id")?, "runtime_id")?;
        let allow_implicit_privileged_plugins = v
            .req_bool("allow_implicit_privileged_plugins")
            .map_err(|e| InventoryError::InvalidField {
                field: "allow_implicit_privileged_plugins".to_string(),
                detail: e,
            })?;
        let raw_components =
            v.req_array("components")
                .map_err(|e| InventoryError::InvalidField {
                    field: "components".to_string(),
                    detail: e,
                })?;
        let mut components = Vec::with_capacity(raw_components.len());
        for item in raw_components {
            components.push(ToolContract::from_json(item)?);
        }
        Ok(Self {
            schema_version,
            baseline_gate,
            pinned_g4_commit,
            core_kernel_id,
            runtime_id,
            allow_implicit_privileged_plugins,
            components,
        })
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            (
                "baseline_gate",
                JsonValue::from(self.baseline_gate.as_str()),
            ),
            (
                "pinned_g4_commit",
                JsonValue::from(self.pinned_g4_commit.as_str()),
            ),
            (
                "core_kernel_id",
                JsonValue::from(self.core_kernel_id.to_hex()),
            ),
            ("runtime_id", JsonValue::from(self.runtime_id.to_hex())),
            (
                "allow_implicit_privileged_plugins",
                JsonValue::from(self.allow_implicit_privileged_plugins),
            ),
            (
                "components",
                JsonValue::Array(self.components.iter().map(ToolContract::to_json).collect()),
            ),
        ])
    }

    /// Computes a canonical domain-separated SHA-256 digest of this inventory.
    pub fn canonical_digest(&self) -> Digest {
        let canon = self.to_json().to_canonical_string();
        let mut h = Hasher::new();
        h.update_domain(INVENTORY_HASH_DOMAIN);
        h.update_len_prefixed(canon.as_bytes());
        h.finalize()
    }

    /// Validates all schema, uniqueness, tier-coverage, and trust-boundary invariants.
    pub fn validate(&self) -> Result<(), InventoryError> {
        if self.schema_version != TOOLCHAIN_CONTRACTS_SCHEMA_VERSION {
            return Err(InventoryError::UnsupportedSchemaVersion {
                expected: TOOLCHAIN_CONTRACTS_SCHEMA_VERSION.to_string(),
                found: self.schema_version.clone(),
            });
        }
        if self.allow_implicit_privileged_plugins {
            return Err(InventoryError::ImplicitPrivilegedPluginsForbidden);
        }
        if self.core_kernel_id == Digest::from_bytes([0u8; 32]) {
            return Err(InventoryError::InvalidField {
                field: "core_kernel_id".to_string(),
                detail: "must be non-zero digest".to_string(),
            });
        }
        if self.runtime_id == Digest::from_bytes([0u8; 32]) {
            return Err(InventoryError::InvalidField {
                field: "runtime_id".to_string(),
                detail: "must be non-zero digest".to_string(),
            });
        }

        let mut seen_ids = BTreeSet::new();
        let mut seen_tiers = BTreeSet::new();
        for comp in &self.components {
            if !seen_ids.insert(comp.contract_id.as_str()) {
                return Err(InventoryError::DuplicateContractId {
                    contract_id: comp.contract_id.clone(),
                });
            }
            comp.validate()?;
            seen_tiers.insert(comp.tier);
        }

        for required_tier in [
            TrustTier::Tier0A,
            TrustTier::Tier0B,
            TrustTier::Tier1,
            TrustTier::Tier2A,
            TrustTier::Tier3,
        ] {
            if !seen_tiers.contains(&required_tier) {
                return Err(InventoryError::MissingRequiredTierCoverage {
                    tier: required_tier,
                });
            }
        }

        Ok(())
    }

    /// Looks up a component contract by its exact `contract_id`.
    pub fn get(&self, contract_id: &str) -> Option<&ToolContract> {
        self.components
            .iter()
            .find(|c| c.contract_id == contract_id)
    }

    /// Returns a map from `contract_id` to `&ToolContract`.
    pub fn by_id(&self) -> BTreeMap<&str, &ToolContract> {
        self.components
            .iter()
            .map(|c| (c.contract_id.as_str(), c))
            .collect()
    }

    /// Counts installed components grouped by `ToolRoleClass`.
    pub fn role_counts(&self) -> BTreeMap<ToolRoleClass, usize> {
        let mut counts = BTreeMap::new();
        for c in &self.components {
            *counts.entry(c.role).or_insert(0) += 1;
        }
        counts
    }

    /// Counts installed components grouped by `TrustTier`.
    pub fn tier_counts(&self) -> BTreeMap<TrustTier, usize> {
        let mut counts = BTreeMap::new();
        for c in &self.components {
            *counts.entry(c.tier).or_insert(0) += 1;
        }
        counts
    }
}

fn req_str<'a>(v: &'a JsonValue, field: &str) -> Result<&'a str, InventoryError> {
    v.req_str(field).map_err(|e| InventoryError::InvalidField {
        field: field.to_string(),
        detail: e,
    })
}

fn req_nonempty_str(v: &JsonValue, field: &str) -> Result<String, InventoryError> {
    let s = req_str(v, field)?;
    if s.trim().is_empty() {
        return Err(InventoryError::InvalidField {
            field: field.to_string(),
            detail: "must be non-empty string".to_string(),
        });
    }
    Ok(s.to_string())
}

fn req_nonempty_string_vec(v: &JsonValue, field: &str) -> Result<Vec<String>, InventoryError> {
    let arr = v
        .req_array(field)
        .map_err(|e| InventoryError::InvalidField {
            field: field.to_string(),
            detail: e,
        })?;
    if arr.is_empty() {
        return Err(InventoryError::InvalidField {
            field: field.to_string(),
            detail: "must be non-empty array".to_string(),
        });
    }
    let mut out = Vec::with_capacity(arr.len());
    for (idx, item) in arr.iter().enumerate() {
        let s = item.as_str().ok_or_else(|| InventoryError::InvalidField {
            field: format!("{field}[{idx}]"),
            detail: "expected non-empty string".to_string(),
        })?;
        if s.trim().is_empty() {
            return Err(InventoryError::InvalidField {
                field: format!("{field}[{idx}]"),
                detail: "string element must be non-empty".to_string(),
            });
        }
        out.push(s.to_string());
    }
    Ok(out)
}

fn parse_nonzero_digest(hex: &str, field: &str) -> Result<Digest, InventoryError> {
    let d = Digest::from_hex(hex).map_err(|e| InventoryError::InvalidField {
        field: field.to_string(),
        detail: e.to_string(),
    })?;
    if d == Digest::from_bytes([0u8; 32]) {
        return Err(InventoryError::InvalidField {
            field: field.to_string(),
            detail: "all-zero digest is forbidden".to_string(),
        });
    }
    Ok(d)
}
