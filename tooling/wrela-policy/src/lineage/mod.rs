//! Replaceable toolchain contract map, versioned generation lineage, editable
//! search-program data, switch evidence, and opportunity impact indexing (`AU-L1`).
//!
//! Strictly Tier 2A (excluded from `CoreKernelId`): provides typed contracts,
//! lineage validation, and self-improvement proposal data structures while
//! keeping mathematical soundness in Tier 0A and execution safety in Tier 1.

pub mod graph;
pub mod inventory;
pub mod records;
pub mod search_program;

pub use graph::{
    ADMISSION_LINEAGE_SCHEMA_VERSION, AdmissionLineageRecord, AuditedAdmissionLineage,
    AuditedGenerationNode, LINEAGE_BUNDLE_SCHEMA_VERSION, LineageBundle, LineageError,
    LineageValidationContext, MAX_LINEAGE_CLOSURE_NODES, validate_lineage,
};
pub use inventory::{
    InventoryError, RealizationKind, RealizationRef, ReplacementAuthority, StateTransferMode,
    SubjectCategory, TOOLCHAIN_CONTRACTS_SCHEMA_VERSION, ToolContract, ToolRoleClass,
    ToolchainContractInventory, TrustTier, VerificationMode,
};
pub use records::{
    BehaviorOpportunityProfile, ConsumerDisposition, DataProvenance, EmpiricalSwitchEvidence,
    ImpactConstraint, ImprovementLayer, MAX_FAMILY_WISE_ALPHA_BPS, MaterializeChildRequest,
    ModelArtifactBinding, ModelArtifactRole, OpportunityMatch, ProposalPayload,
    ProvedSwitchEvidence, RecordError, ReproducibilityMode, SWITCH_EVIDENCE_SCHEMA_VERSION,
    SwitchDecision, SwitchEvidenceKind, SwitchEvidenceRecord, SwitchPolicyError, SwitchPolicyMode,
    TOOL_GENERATION_SCHEMA_VERSION, TOOL_IMPACT_SCHEMA_VERSION, TOOL_PROPOSAL_SCHEMA_VERSION,
    ToolGenerationRecord, ToolImpactRecord, ToolProposalRecord, evaluate_switch_policy,
};
pub use search_program::{
    HostBudgetEnvelope, LearnedWeightTable, MAX_SEARCH_AST_DEPTH, MAX_SEARCH_AST_NODES,
    OperatorKind, ProoflibSnapshotRef, SEARCH_PROGRAM_SCHEMA_VERSION, SearchAlgorithmFamily,
    SearchNode, SearchProgramData, SearchProgramEdit, SearchProgramError, WeightedBranch,
};
