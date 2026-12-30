//! Canonical content-addressed evidence graph records and structural identities (`AU-E1`).

use std::fmt;
use std::str::FromStr;

use crate::evidence::codec::{decode_object, encode_object, encode_structural_plan};
use crate::kernel_id::{CoreKernelId, RuntimeId, TargetConeId};
use crate::sha256::{BehaviorId, DeployId, Digest, DigestParseError, Hasher, sha256};

pub const EVIDENCE_TLV_MAGIC: &[u8; 6] = b"WRLEV\0";
pub const EVIDENCE_TLV_VERSION: u16 = 1;
pub const DOMAIN_CONTRACT: &str = "wrela.evidence.contract.v1";
pub const DOMAIN_REALIZATION: &str = "wrela.evidence.realization.v1";
pub const DOMAIN_STRUCTURAL_PLAN: &str = "wrela.evidence.structural_plan.v1";
pub const DOMAIN_CLAIM: &str = "wrela.evidence.claim.v1";
pub const DOMAIN_EVIDENCE: &str = "wrela.evidence.node.v1";
pub const DOMAIN_ADMISSION_ROOT: &str = "wrela.evidence.root.v1";
pub const DOMAIN_ACTIVATION: &str = "wrela.evidence.activation.v1";
pub const DOMAIN_OLEAN_MANIFEST: &str = "wrela.evidence.olean_manifest.v1";
pub const DOMAIN_SNAPSHOT_PIN: &str = "wrela.evidence.snapshot_pin.v1";
pub const MIN_QUORUM_KERNELS: u8 = 6;
pub const CANONICAL_KERNEL_IDS: &[&str] = &[
    "Lean default",
    "Lean paranoid",
    "con-leche",
    "con-ron",
    "lean4lean",
    "nanoda",
];
pub const SUPPORTED_PROPOSITION_VERSION: u16 = 1;
pub const SUPPORTED_RULE_VERSION: u16 = 1;
pub const MAX_SHARED_REGION_PAGES: u32 = 1_200;
pub const MAX_STRING_BYTES: usize = 4_096;
pub const REGION_FLAGS_CANONICAL: u8 = 0x1F;
pub const HARD_LIMITS: GraphLimits = GraphLimits {
    max_record_bytes: 1_048_576,
    max_nodes: 65_536,
    max_fanout: 1_024,
    max_depth: 16_384,
    max_total_decoded_bytes: 134_217_728,
};

macro_rules! impl_ev_id { ($($n:ident);+) => {$(
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct $n(pub Digest);
    impl $n {
        pub const fn new(d: Digest) -> Self { Self(d) }
        pub const fn digest(self) -> Digest { self.0 }
        pub const fn as_bytes(&self) -> &[u8; 32] { self.0.as_bytes() }
        pub fn to_hex(self) -> String { self.0.to_hex() }
        pub fn from_hex(h: &str) -> Result<Self, DigestParseError> { Digest::from_hex(h).map(Self) }
    }
    impl fmt::Display for $n { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.0.fmt(f) } }
    impl fmt::Debug for $n { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}({})", stringify!($n), self.0.to_hex()) } }
    impl FromStr for $n { type Err = DigestParseError; fn from_str(s: &str) -> Result<Self, Self::Err> { Self::from_hex(s) } }
)+}; }
macro_rules! u8_enum { ($($n:ident : $($v:ident = $k:expr),+);+ $(;)?) => {$(
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    #[repr(u8)]
    pub enum $n { $($v = $k),+ }
    impl $n {
        pub fn from_u8(v: u8) -> Result<Self, EvidenceError> {
            match v { $($k => Ok(Self::$v),)+ _ => Err(EvidenceError::MalformedEncoding(format!("unknown {} {v}", stringify!($n)))) }
        }
    }
)+}; }
macro_rules! pub_structs { ($(#[$m:meta] $n:ident { $($f:ident : $t:ty),+ });+ $(;)?) => {$( #[$m] pub struct $n { $(pub $f: $t),+ } )+}; }

impl_ev_id!(ContractId; RealizationId; ClaimId; EvidenceId; AdmissionRootId; ActivationId);
u8_enum!(
    RecordKind: Contract = 1, Realization = 2, Claim = 3, Evidence = 4, AdmissionRoot = 5, Activation = 6;
    PlanKind: Serial = 1, Independent = 2, Partitioned = 3, SplitJoin = 4, SharedRegions = 5;
    MemoryMode: Private = 1, SharedRegions = 2;
    ComponentRole: Worker = 1, Mapper = 2, Reducer = 3, Joiner = 4, Owner = 5;
    ClaimKind: SourceCorrespondence = 1, Refinement = 2, CostBound = 3, BudgetComparison = 4, Composition = 5, SupplierDischarge = 6, Handoff = 7, ToolSoundness = 8, Refutation = 9;
    SubjectKind: Contract = 1, Realization = 2, Claim = 3, Evidence = 4, SourceArtifact = 5, DeployArtifact = 6, ToolArtifact = 7, ProoflibModule = 8, TargetDescriptor = 9;
    EdgeKind: SourceCorrespondence = 1, Refinement = 2, CostBound = 3, BudgetComparison = 4, Composition = 5, SupplierDischarge = 6, Handoff = 7, ToolSoundness = 8, Refutation = 9, ProoflibDependency = 10;
    ToolKind: CheckerK1 = 1, CompilerC = 2, Elaborator = 3, Adapter = 4;
    GoalSlot: SourceCorrespondence = 1, Refinement = 2, CostBound = 3, BudgetComparison = 4, PlanSoundness = 5, SupplierDischarge = 6, Handoff = 7, Refutation = 8;
);
impl RecordKind {
    pub const fn domain(self) -> &'static str {
        const D: [&str; 6] = [
            DOMAIN_CONTRACT,
            DOMAIN_REALIZATION,
            DOMAIN_CLAIM,
            DOMAIN_EVIDENCE,
            DOMAIN_ADMISSION_ROOT,
            DOMAIN_ACTIVATION,
        ];
        D[self as usize - 1]
    }
}
impl EdgeKind {
    pub const fn is_compatible_claim_kind(self, k: ClaimKind) -> bool {
        match self {
            Self::ProoflibDependency => matches!(
                k,
                ClaimKind::Refinement
                    | ClaimKind::Composition
                    | ClaimKind::CostBound
                    | ClaimKind::ToolSoundness
            ),
            _ => (self as u8) == (k as u8),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LimitKind {
    RecordBytes,
    NodeCount,
    Fanout,
    Depth,
    TotalDecodedBytes,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvidenceError {
    InvalidLimits(String),
    LimitExceeded(LimitKind, usize, usize, Option<Digest>),
    MalformedEncoding(String),
    UnsupportedVersion(u16, u16),
    UnknownRecordKind(u8),
    DomainMismatch(&'static str, String),
    DuplicateField(u16),
    NonCanonicalFieldOrder(u16, u16),
    UnknownField(u16),
    MissingField(u16),
    TrailingBytes(&'static str, usize),
    NonCanonicalOrder(&'static str),
    InvalidRecord(String),
    RecordKindMismatch(RecordKind, RecordKind),
    DigestMismatch(Digest, Digest),
    MissingObject(Digest, RecordKind),
    StoreIo(Digest, String),
    CycleDetected(Digest),
    CoreKernelMismatch(Digest, CoreKernelId, CoreKernelId),
    RuntimeIdMismatch(RuntimeId, RuntimeId),
    UnknownTargetCone(Digest, Vec<String>),
    InvalidOleanManifest(Vec<String>, String),
    TargetConeMismatch(Digest, Vec<String>, TargetConeId, TargetConeId),
    UndeclaredTargetModule(AdmissionRootId, String),
    InsufficientQuorum(Digest, u8, u8, bool),
    UnsupportedRuleVersion(Digest, u16),
    UnsupportedPropositionVersion(ClaimId, u16),
    PremiseClaimKindMismatch(EvidenceId, String, ClaimKind, ClaimKind),
    PremiseClaimIdMismatch(EvidenceId, String, ClaimId, ClaimId),
    PremiseSubjectMismatch(EvidenceId, String, SubjectRef),
    MissingGoalSlot(AdmissionRootId, GoalSlot),
    RootBindingMismatch(AdmissionRootId, &'static str),
    SnapshotPinMismatch(String, Digest, Digest),
}
impl fmt::Display for EvidenceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for EvidenceError {}

pub_structs!(
    #[derive(Debug, Clone, Copy, PartialEq, Eq)] GraphLimits { max_record_bytes: usize, max_nodes: usize, max_fanout: usize, max_depth: usize, max_total_decoded_bytes: usize };
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] ComponentRealizationRef { role: ComponentRole, realization_id: RealizationId };
    #[derive(Debug, Clone, PartialEq, Eq)] RegionContract { shared_import: String, shared_pages: u32, entry_arity: u32, layout_fn: String, flags: u8 };
    #[derive(Debug, Clone, PartialEq, Eq)] StructuralPlan { kind: PlanKind, memory_mode: MemoryMode, worker_min: u32, worker_max: u32, components: Vec<ComponentRealizationRef>, ownership_contract_digest: Digest, region_contract: Option<RegionContract> };
    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)] SubjectRef { role: String, kind: SubjectKind, digest: Digest };
    #[derive(Debug, Clone, PartialEq, Eq)] PremiseSlot { slot_name: String, edge_kind: EdgeKind, evidence_id: EvidenceId, expected_claim_kind: ClaimKind, expected_subject: SubjectRef, expected_claim_id: Option<ClaimId> };
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] ToolEvidenceRef { tool_kind: ToolKind, tool_artifact_digest: Digest, evidence_id: EvidenceId };
    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)] ProoflibDepRef { module_name: String, module_digest: Digest, evidence_id: EvidenceId };
    #[derive(Debug, Clone, PartialEq, Eq)] KernelAttestation { kernels_ok: u8, kernels_total: u8, kernel_ids: Vec<String>, sandboxed: bool, transcript_digest: Digest };
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] GoalBinding { slot: GoalSlot, evidence_id: EvidenceId };
    #[derive(Debug, Clone, PartialEq, Eq)] CostAxisBound { axis: String, lin_num: u64, lin_den: u64, log_mul: u64, quad_mul: u64, const_val: u64 };
    #[derive(Debug, Clone, PartialEq, Eq)] ContractRecord { behavior_id: BehaviorId, canonical_behavior_digest: Digest, canonical_behavior_len: u64, defaults_digest: Digest, imported_semantic_closure: Vec<Digest>, environment_semantics_digest: Digest, interaction_semantics_digest: Digest, release_semantics_digest: Digest };
    #[derive(Debug, Clone, PartialEq, Eq)] RealizationRecord { executable_digest: Digest, executable_len: u64, target_descriptor_digest: Digest, entry_symbol: String, entry_offset: u64, external_schema_digest: Digest, state_schema_digest: Digest, structural_plan: StructuralPlan };
    #[derive(Debug, Clone, PartialEq, Eq)] ClaimRecord { proposition_version: u16, kind: ClaimKind, subjects: Vec<SubjectRef>, quantified_domain_digest: Digest, observation_model_digest: Digest, assumption_digests: Vec<Digest>, conclusion_digest: Digest };
    #[derive(Debug, Clone, PartialEq, Eq)] EvidenceRecord { claim_id: ClaimId, rule_version: u16, lean_export_digest: Digest, proof_dependency_digests: Vec<Digest>, premises: Vec<PremiseSlot>, prooflib_deps: Vec<ProoflibDepRef>, tool_evidence: Vec<ToolEvidenceRef>, attestation: KernelAttestation, core_kernel_id: CoreKernelId, target_cone_modules: Vec<String>, target_cone_id: TargetConeId };
    #[derive(Debug, Clone, PartialEq, Eq)] AdmissionRootRecord { source_digest: Digest, contract_id: ContractId, deploy_id: DeployId, target_descriptor_digest: Digest, structural_plan_digest: Digest, realization_id: RealizationId, goal_slots: Vec<GoalBinding>, core_kernel_id: CoreKernelId, target_cone_modules: Vec<String>, target_cone_id: TargetConeId, cost_model: String, cost_axes: Vec<CostAxisBound>, unresolved_assumptions: Vec<Digest> };
    #[derive(Debug, Clone, PartialEq, Eq)] ActivationRecord { admission_root_id: AdmissionRootId, parent_activation_id: Option<ActivationId>, host_engine_digest: Digest, runtime_id: RuntimeId, accepted_residual_policy_digest: Digest, capability_scope_digest: Digest, handoff_judgment_id: Option<EvidenceId>, schema_digest: Digest, owner_epoch: u64, sequence: u64, snapshot_version: u64 };
);
impl Default for GraphLimits {
    fn default() -> Self {
        Self {
            max_record_bytes: 262_144,
            max_nodes: 8_192,
            max_fanout: 256,
            max_depth: 4_096,
            max_total_decoded_bytes: 33_554_432,
        }
    }
}
impl GraphLimits {
    pub fn validate(&self) -> Result<(), EvidenceError> {
        let h = HARD_LIMITS;
        let ok = (1..=h.max_record_bytes).contains(&self.max_record_bytes)
            && (1..=h.max_nodes).contains(&self.max_nodes)
            && (1..=h.max_fanout).contains(&self.max_fanout)
            && (1..=h.max_depth).contains(&self.max_depth)
            && (1..=h.max_total_decoded_bytes).contains(&self.max_total_decoded_bytes);
        if ok {
            Ok(())
        } else {
            Err(EvidenceError::InvalidLimits(
                "graph limit out of bounds".into(),
            ))
        }
    }
}
impl RegionContract {
    pub fn canonical_shared(shared_pages: u32) -> Self {
        Self {
            shared_import: "env.memory".into(),
            shared_pages,
            entry_arity: 7,
            layout_fn: "matrix_balanced_host_partition".into(),
            flags: REGION_FLAGS_CANONICAL,
        }
    }
}
impl StructuralPlan {
    pub fn digest(&self, l: &GraphLimits) -> Result<Digest, EvidenceError> {
        let mut h = Hasher::new();
        h.update_domain(DOMAIN_STRUCTURAL_PLAN);
        h.update_len_prefixed(&encode_structural_plan(self, l)?);
        Ok(h.finalize())
    }
}
impl RealizationRecord {
    pub fn structural_plan_digest(&self, l: &GraphLimits) -> Result<Digest, EvidenceError> {
        self.structural_plan.digest(l)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvidenceObject {
    Contract(ContractRecord),
    Realization(RealizationRecord),
    Claim(ClaimRecord),
    Evidence(EvidenceRecord),
    AdmissionRoot(AdmissionRootRecord),
    Activation(ActivationRecord),
}
impl EvidenceObject {
    pub const fn kind(&self) -> RecordKind {
        match self {
            Self::Contract(_) => RecordKind::Contract,
            Self::Realization(_) => RecordKind::Realization,
            Self::Claim(_) => RecordKind::Claim,
            Self::Evidence(_) => RecordKind::Evidence,
            Self::AdmissionRoot(_) => RecordKind::AdmissionRoot,
            Self::Activation(_) => RecordKind::Activation,
        }
    }
    pub fn encode(&self, l: &GraphLimits) -> Result<Vec<u8>, EvidenceError> {
        encode_object(self, l)
    }
    pub fn decode(b: &[u8], l: &GraphLimits) -> Result<Self, EvidenceError> {
        decode_object(b, l)
    }
    pub fn content_digest(&self, l: &GraphLimits) -> Result<Digest, EvidenceError> {
        Ok(sha256(&self.encode(l)?))
    }
}
macro_rules! impl_record_helpers { ($($rec:ty => $var:ident, $id:ty, $kind:ident);+ $(;)?) => {$(
    impl $rec {
        pub fn encode(&self, l: &GraphLimits) -> Result<Vec<u8>, EvidenceError> { encode_object(&EvidenceObject::$var(self.clone()), l) }
        pub fn decode(b: &[u8], l: &GraphLimits) -> Result<Self, EvidenceError> {
            match decode_object(b, l)? { EvidenceObject::$var(v) => Ok(v), o => Err(EvidenceError::RecordKindMismatch(RecordKind::$kind, o.kind())) }
        }
        pub fn id(&self, l: &GraphLimits) -> Result<$id, EvidenceError> { Ok(<$id>::new(sha256(&self.encode(l)?))) }
    }
)+}; }
impl_record_helpers!(ContractRecord => Contract, ContractId, Contract; RealizationRecord => Realization, RealizationId, Realization; ClaimRecord => Claim, ClaimId, Claim; EvidenceRecord => Evidence, EvidenceId, Evidence; AdmissionRootRecord => AdmissionRoot, AdmissionRootId, AdmissionRoot; ActivationRecord => Activation, ActivationId, Activation);
