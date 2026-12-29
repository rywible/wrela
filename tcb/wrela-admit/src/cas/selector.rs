//! Compatibility-aware indexed candidate set (`wrela.candidate_index`) and deterministic
//! fail-closed candidate selector (`select_candidate`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::cas::records::{
    CostBound, CostVec, DominanceVerdict, compare_5d_cost_bound_range,
    compare_cost_bound_range_with_rep, opt_digest, parse_str_vec, req_dig,
};
use crate::cas::target::{
    CANDIDATE_INDEX_SCHEMA_KIND, ExecutionPlanDescriptor, ExecutionPlanId, ExecutionPlanMode,
    MemoryMode, TargetDescriptor, TargetId,
};
use crate::json::JsonValue;
use crate::kernel_id::{CoreKernelId, TargetConeId};
use crate::sha256::{BehaviorId, DeployId, Digest};

/// Compatibility scope key for active winners within one `BehaviorId`.
///
/// Active pointers are partitioned by `(TargetId, plan_kind, MemoryMode)` so distinct
/// targets (e.g. `rv64im` vs `rv64im_standard_16m` vs `rv64im_bulk_64m`) coexist cleanly
/// without overwriting each other, while promotions within the same scope advance that
/// scope's active pointer and record full rollback history.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CandidateScopeKey {
    pub target_id: TargetId,
    pub plan_kind: String,
    pub memory_mode: MemoryMode,
}

/// Active winner and rollback history for one compatibility scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActiveCandidateScope {
    pub target_id: TargetId,
    pub plan_kind: String,
    pub execution_plan_id: ExecutionPlanId,
    pub memory_mode: MemoryMode,
    pub active_receipt_id: Digest,
    pub history: Vec<Digest>,
}

impl ActiveCandidateScope {
    pub fn scope_key(&self) -> CandidateScopeKey {
        CandidateScopeKey {
            target_id: self.target_id,
            plan_kind: self.plan_kind.clone(),
            memory_mode: self.memory_mode,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("plan_kind", JsonValue::from(self.plan_kind.as_str())),
            (
                "execution_plan_id",
                JsonValue::Str(self.execution_plan_id.to_hex()),
            ),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            (
                "active_receipt_id",
                JsonValue::Str(self.active_receipt_id.to_hex()),
            ),
            (
                "history",
                JsonValue::Array(
                    self.history
                        .iter()
                        .map(|d| JsonValue::Str(d.to_hex()))
                        .collect(),
                ),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let history = parse_str_vec(v, "history")?
            .into_iter()
            .map(|s| Digest::from_hex(&s).map_err(|e| format!("invalid scope history digest: {e}")))
            .collect::<Result<Vec<_>, _>>()?;
        if history.is_empty() {
            return Err("active candidate scope history must be non-empty".into());
        }
        let active_receipt_id = req_dig(v, "active_receipt_id")?;
        if history.last().copied() != Some(active_receipt_id) {
            return Err("active candidate scope history tail must match active_receipt_id".into());
        }
        Ok(Self {
            target_id: TargetId::new(req_dig(v, "target_id")?),
            plan_kind: v.req_str("plan_kind")?.into(),
            execution_plan_id: ExecutionPlanId::new(req_dig(v, "execution_plan_id")?),
            memory_mode: MemoryMode::parse(v.req_str("memory_mode")?)?,
            active_receipt_id,
            history,
        })
    }
}

/// Verified projection entry stored in `CandidateIndex` for fast compatibility filtering.
///
/// Every winning selection still re-verifies the full `AdmissionReceipt` on disk before
/// returning it; the index is an authenticated cache anchored by the hash-chained `InstallRecord`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateIndexEntry {
    pub receipt_id: Digest,
    pub deploy_id: Option<DeployId>,
    pub target_id: TargetId,
    pub execution_plan_id: ExecutionPlanId,
    pub plan_kind: String,
    pub memory_mode: MemoryMode,
    pub target_arch: String,
    pub isa_profile: String,
    pub mem_profile: String,
    pub artifact_format: String,
    pub guest_abi: String,
    pub obs_model: String,
    pub cost_model: String,
    pub required_engine_features: Vec<String>,
    pub max_code_bytes: u64,
    pub max_mem_bytes: u64,
    pub artifact_sha256: Digest,
    pub artifact_len: u64,
    pub cost_bound: CostBound,
    pub min_n: u64,
    pub representative_n: u64,
    pub representative_cost: CostVec,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
}

impl CandidateIndexEntry {
    pub fn scope_key(&self) -> CandidateScopeKey {
        CandidateScopeKey {
            target_id: self.target_id,
            plan_kind: self.plan_kind.clone(),
            memory_mode: self.memory_mode,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut features = self.required_engine_features.clone();
        features.sort();
        features.dedup();
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            (
                "deploy_id",
                self.deploy_id
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            (
                "execution_plan_id",
                JsonValue::Str(self.execution_plan_id.to_hex()),
            ),
            ("plan_kind", JsonValue::from(self.plan_kind.as_str())),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("target_arch", JsonValue::from(self.target_arch.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("mem_profile", JsonValue::from(self.mem_profile.as_str())),
            (
                "artifact_format",
                JsonValue::from(self.artifact_format.as_str()),
            ),
            ("guest_abi", JsonValue::from(self.guest_abi.as_str())),
            ("obs_model", JsonValue::from(self.obs_model.as_str())),
            ("cost_model", JsonValue::from(self.cost_model.as_str())),
            (
                "required_engine_features",
                JsonValue::Array(features.into_iter().map(JsonValue::Str).collect()),
            ),
            ("max_code_bytes", JsonValue::Uint(self.max_code_bytes)),
            ("max_mem_bytes", JsonValue::Uint(self.max_mem_bytes)),
            (
                "artifact_sha256",
                JsonValue::Str(self.artifact_sha256.to_hex()),
            ),
            ("artifact_len", JsonValue::Uint(self.artifact_len)),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
            ("min_n", JsonValue::Uint(self.min_n)),
            ("representative_n", JsonValue::Uint(self.representative_n)),
            (
                "representative_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(self.representative_cost.alu)),
                    ("mem", JsonValue::Uint(self.representative_cost.mem)),
                    ("branch", JsonValue::Uint(self.representative_cost.branch)),
                    ("mul_div", JsonValue::Uint(self.representative_cost.mul_div)),
                ]),
            ),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let rc = v.req_object("representative_cost")?;
        let mut features = parse_str_vec(v, "required_engine_features")?;
        features.sort();
        features.dedup();
        let entry = Self {
            receipt_id: req_dig(v, "receipt_id")?,
            deploy_id: opt_digest(v, "deploy_id")?.map(DeployId::new),
            target_id: TargetId::new(req_dig(v, "target_id")?),
            execution_plan_id: ExecutionPlanId::new(req_dig(v, "execution_plan_id")?),
            plan_kind: v.req_str("plan_kind")?.into(),
            memory_mode: MemoryMode::parse(v.req_str("memory_mode")?)?,
            target_arch: v.req_str("target_arch")?.into(),
            isa_profile: v.req_str("isa_profile")?.into(),
            mem_profile: v.req_str("mem_profile")?.into(),
            artifact_format: v.req_str("artifact_format")?.into(),
            guest_abi: v.req_str("guest_abi")?.into(),
            obs_model: v.req_str("obs_model")?.into(),
            cost_model: v.req_str("cost_model")?.into(),
            required_engine_features: features,
            max_code_bytes: v.req_u64("max_code_bytes")?,
            max_mem_bytes: v.req_u64("max_mem_bytes")?,
            artifact_sha256: req_dig(v, "artifact_sha256")?,
            artifact_len: v.req_u64("artifact_len")?,
            cost_bound: CostBound::parse(v.req_str("cost_bound_csv")?)?,
            min_n: v.req_u64("min_n")?,
            representative_n: v.req_u64("representative_n")?,
            representative_cost: CostVec {
                alu: rc.req_u64("alu")?,
                mem: rc.req_u64("mem")?,
                branch: rc.req_u64("branch")?,
                mul_div: rc.req_u64("mul_div")?,
            },
            core_kernel_id: CoreKernelId::new(req_dig(v, "core_kernel_id")?),
            target_cone_id: TargetConeId::new(req_dig(v, "target_cone_id")?),
        };
        if entry.min_n > entry.representative_n {
            return Err("invalid candidate index entry: min_n > representative_n".into());
        }
        Ok(entry)
    }
}

/// Content-addressed compatibility-aware candidate index per `BehaviorId` (`wrela.candidate_index`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateIndex {
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub candidates: BTreeMap<Digest, CandidateIndexEntry>,
    pub active_scopes: BTreeMap<CandidateScopeKey, ActiveCandidateScope>,
}

impl CandidateIndex {
    pub fn new(behavior_id: BehaviorId) -> Self {
        Self {
            schema_version: 1,
            behavior_id,
            candidates: BTreeMap::new(),
            active_scopes: BTreeMap::new(),
        }
    }

    pub fn insert_candidate(&mut self, entry: CandidateIndexEntry) {
        self.candidates.insert(entry.receipt_id, entry);
    }

    pub fn active_for_scope(&self, key: &CandidateScopeKey) -> Option<&ActiveCandidateScope> {
        self.active_scopes.get(key)
    }

    pub fn set_active(&mut self, entry: &CandidateIndexEntry) {
        let key = entry.scope_key();
        match self.active_scopes.get_mut(&key) {
            Some(scope) => {
                if scope.active_receipt_id != entry.receipt_id {
                    scope.active_receipt_id = entry.receipt_id;
                    scope.execution_plan_id = entry.execution_plan_id;
                    scope.history.push(entry.receipt_id);
                }
            }
            None => {
                self.active_scopes.insert(
                    key,
                    ActiveCandidateScope {
                        target_id: entry.target_id,
                        plan_kind: entry.plan_kind.clone(),
                        execution_plan_id: entry.execution_plan_id,
                        memory_mode: entry.memory_mode,
                        active_receipt_id: entry.receipt_id,
                        history: vec![entry.receipt_id],
                    },
                );
            }
        }
    }

    pub fn active_receipt_ids(&self) -> BTreeSet<Digest> {
        self.active_scopes
            .values()
            .map(|s| s.active_receipt_id)
            .collect()
    }

    /// All receipts referenced by this index (all indexed candidates + all active scope histories).
    pub fn referenced_receipts(&self) -> Vec<Digest> {
        let mut set: BTreeSet<Digest> = self.candidates.keys().copied().collect();
        for scope in self.active_scopes.values() {
            set.insert(scope.active_receipt_id);
            for &h in &scope.history {
                set.insert(h);
            }
        }
        set.into_iter().collect()
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from(CANDIDATE_INDEX_SCHEMA_KIND)),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "candidates",
                JsonValue::Array(
                    self.candidates
                        .values()
                        .map(CandidateIndexEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "active_scopes",
                JsonValue::Array(
                    self.active_scopes
                        .values()
                        .map(ActiveCandidateScope::to_json)
                        .collect(),
                ),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != CANDIDATE_INDEX_SCHEMA_KIND {
            return Err(format!(
                "expected record_type '{CANDIDATE_INDEX_SCHEMA_KIND}'"
            ));
        }
        let schema_version = v.req_u64("schema_version")?;
        if schema_version != 1 {
            return Err(format!(
                "unsupported candidate index schema_version {schema_version}"
            ));
        }
        let behavior_id = BehaviorId::new(req_dig(v, "behavior_id")?);
        let mut candidates = BTreeMap::new();
        for item in v.req_array("candidates")? {
            let entry = CandidateIndexEntry::from_json(item)?;
            if candidates.insert(entry.receipt_id, entry).is_some() {
                return Err("duplicate receipt_id in candidate index".into());
            }
        }
        let mut active_scopes = BTreeMap::new();
        for item in v.req_array("active_scopes")? {
            let scope = ActiveCandidateScope::from_json(item)?;
            let Some(active_entry) = candidates.get(&scope.active_receipt_id) else {
                return Err(format!(
                    "active scope references unindexed receipt {}",
                    scope.active_receipt_id
                ));
            };
            let key = scope.scope_key();
            if active_entry.scope_key() != key {
                return Err(format!(
                    "active scope ({}/{}/{}) does not match indexed entry scope ({}/{}/{}) for receipt {}",
                    key.target_id,
                    key.plan_kind,
                    key.memory_mode,
                    active_entry.target_id,
                    active_entry.plan_kind,
                    active_entry.memory_mode,
                    scope.active_receipt_id
                ));
            }
            if active_entry.execution_plan_id != scope.execution_plan_id {
                return Err(format!(
                    "active scope execution_plan_id ({}) != indexed entry execution_plan_id ({}) for receipt {}",
                    scope.execution_plan_id,
                    active_entry.execution_plan_id,
                    scope.active_receipt_id
                ));
            }
            if active_scopes.insert(key, scope).is_some() {
                return Err("duplicate compatibility scope in candidate index".into());
            }
        }
        Ok(Self {
            schema_version,
            behavior_id,
            candidates,
            active_scopes,
        })
    }
}

/// Host capability probe: may REJECT incompatible candidates, NEVER upgrade or mutate a receipt!
pub trait HostCapabilityProbe {
    fn check_candidate(
        &self,
        target: &TargetDescriptor,
        plan: &ExecutionPlanDescriptor,
        receipt: &crate::cas::ReceiptBody,
    ) -> Result<(), String>;
}

/// Declarative host capability profile for compatibility-aware selection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostCapabilities {
    pub supported_arches: BTreeSet<String>,
    pub supported_abis: BTreeSet<String>,
    pub supported_features: BTreeSet<String>,
    pub supported_memory_modes: BTreeSet<String>,
    pub supported_obs_models: BTreeSet<String>,
    pub max_mem_bytes: Option<u64>,
    pub max_workers: Option<u32>,
}

impl HostCapabilities {
    pub fn rv64_default() -> Self {
        Self {
            supported_arches: ["rv64"].into_iter().map(String::from).collect(),
            supported_abis: [
                "rv64_flat_ram_64k",
                "rv64_flat_ram_16m",
                "rv64_flat_ram_64m",
            ]
            .into_iter()
            .map(String::from)
            .collect(),
            supported_features: ["rv64im", "zbb", "rvv128", "rv64a", "zkr"]
                .into_iter()
                .map(String::from)
                .collect(),
            supported_memory_modes: ["private"].into_iter().map(String::from).collect(),
            supported_obs_models: ["rv64_step_obs"].into_iter().map(String::from).collect(),
            max_mem_bytes: None,
            max_workers: None,
        }
    }

    pub fn wasm_private_default() -> Self {
        Self {
            supported_arches: ["wasm32"].into_iter().map(String::from).collect(),
            supported_abis: ["wasm_private_frame"]
                .into_iter()
                .map(String::from)
                .collect(),
            supported_features: BTreeSet::new(),
            supported_memory_modes: ["private"].into_iter().map(String::from).collect(),
            supported_obs_models: ["wasm_step_obs"].into_iter().map(String::from).collect(),
            max_mem_bytes: None,
            max_workers: None,
        }
    }

    pub fn wasm_simd_default() -> Self {
        let mut caps = Self::wasm_private_default();
        caps.supported_features.insert("simd128".into());
        caps.supported_obs_models
            .insert("wasm_simd_step_obs".into());
        caps
    }

    pub fn wasm_shared_regions_default() -> Self {
        let mut caps = Self::wasm_private_default();
        caps.supported_abis.insert("wasm_shared_regions".into());
        caps.supported_features.insert("shared_regions".into());
        caps.supported_memory_modes.insert("shared_regions".into());
        caps.supported_obs_models
            .insert("wasm_shared_regions_obs".into());
        caps
    }

    pub fn wasm_shared_regions_simd_default() -> Self {
        let mut caps = Self::wasm_simd_default();
        caps.supported_abis.insert("wasm_shared_regions".into());
        caps.supported_features.insert("shared_regions".into());
        caps.supported_memory_modes.insert("shared_regions".into());
        caps.supported_obs_models
            .insert("wasm_shared_regions_obs".into());
        caps
    }

    pub fn enable_shared_regions(&mut self) {
        self.supported_arches.insert("wasm32".into());
        self.supported_abis.insert("wasm_shared_regions".into());
        self.supported_features.insert("shared_regions".into());
        self.supported_memory_modes.insert("shared_regions".into());
        self.supported_obs_models
            .insert("wasm_shared_regions_obs".into());
    }

    pub fn rv64_and_wasm_default() -> Self {
        let mut caps = Self::rv64_default();
        let wasm = Self::wasm_simd_default();
        caps.supported_arches.extend(wasm.supported_arches);
        caps.supported_abis.extend(wasm.supported_abis);
        caps.supported_features.extend(wasm.supported_features);
        caps.supported_memory_modes
            .extend(wasm.supported_memory_modes);
        caps.supported_obs_models.extend(wasm.supported_obs_models);
        caps
    }
}

impl HostCapabilityProbe for HostCapabilities {
    fn check_candidate(
        &self,
        target: &TargetDescriptor,
        plan: &ExecutionPlanDescriptor,
        _receipt: &crate::cas::ReceiptBody,
    ) -> Result<(), String> {
        if !self.supported_arches.contains(&target.target_arch) {
            return Err(format!(
                "host does not support target_arch '{}'",
                target.target_arch
            ));
        }
        if !self.supported_abis.contains(&target.guest_abi) {
            return Err(format!(
                "host does not support guest_abi '{}'",
                target.guest_abi
            ));
        }
        for feat in &target.required_engine_features {
            if !self.supported_features.contains(feat) {
                return Err(format!("host missing required engine feature '{feat}'"));
            }
        }
        if !self
            .supported_memory_modes
            .contains(target.memory_mode.as_str())
        {
            return Err(format!(
                "host does not support memory_mode '{}'",
                target.memory_mode.as_str()
            ));
        }
        if !self.supported_obs_models.contains(&target.obs_model) {
            return Err(format!(
                "host does not support obs_model '{}'",
                target.obs_model
            ));
        }
        if let Some(max_w) = self.max_workers
            && plan.worker_min > max_w
        {
            return Err(format!(
                "execution plan requires min_workers ({}) > host max_workers ({max_w})",
                plan.worker_min
            ));
        }
        if let Some(limit) = self.max_mem_bytes {
            let min_required_mem = if target.memory_mode == MemoryMode::SharedRegions {
                target.max_mem_bytes
            } else {
                target.max_mem_bytes.saturating_mul(plan.worker_min as u64)
            };
            if min_required_mem > limit {
                return Err(format!(
                    "candidate aggregate min memory ({min_required_mem} bytes for {} worker(s)) exceeds host cap ({limit})",
                    plan.worker_min
                ));
            }
            if let Some(budget) = plan.parallel_budget
                && budget.max_aggregate_memory_bytes > limit
            {
                return Err(format!(
                    "parallel plan max_aggregate_memory_bytes ({}) exceeds host cap ({limit})",
                    budget.max_aggregate_memory_bytes
                ));
            }
        }
        Ok(())
    }
}

/// Requested deployment/host compatibility constraints for `select_candidate`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SelectionConstraints {
    pub target_id: Option<TargetId>,
    pub target_name: Option<String>,
    pub target_arch: Option<String>,
    pub isa_profile: Option<String>,
    pub mem_profile: Option<String>,
    pub guest_abi: Option<String>,
    pub obs_model: Option<String>,
    pub memory_mode: Option<String>,
    pub execution_plan_id: Option<ExecutionPlanId>,
    pub execution_plan_kind: Option<String>,
    pub deploy_id: Option<DeployId>,
    pub max_budget: Option<CostBound>,
    pub max_total_steps: Option<u64>,
    pub max_mem_bytes: Option<u64>,
    pub max_code_bytes: Option<u64>,
    pub supported_features: Option<BTreeSet<String>>,
    pub pinned_receipt_id: Option<Digest>,
    pub requested_workers: Option<u32>,
}

/// Explicit structured reason why a candidate was rejected during selection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RejectionReason {
    NotPinnedReceipt,
    ReceiptVerificationFailed(String),
    CoreKernelIdMismatch {
        expected: CoreKernelId,
        actual: CoreKernelId,
    },
    TargetConeIdMismatch {
        expected: TargetConeId,
        actual: TargetConeId,
    },
    UnrecognizedTarget(String),
    TargetMismatch(String),
    UnsupportedAbi(String),
    MissingIsaFeature(String),
    UnsupportedMemoryMode(String),
    UnsupportedExecutionPlan(String),
    SubstitutedExecutionPlan(String),
    MissingComponentReceipt(Digest),
    ExecutionPlanCycle(Digest),
    IncompatibleComponentReceipt {
        receipt_id: Digest,
        reason: String,
    },
    InsufficientWorkers {
        required: u32,
        available: u32,
    },
    ParallelBudgetExceeded(String),
    ObservationModelMismatch(String),
    DeployIdMismatch {
        expected: DeployId,
        actual: Option<Digest>,
    },
    BudgetExceeded(String),
    MemoryLimitExceeded {
        candidate: u64,
        limit: u64,
    },
    CodeLimitExceeded {
        candidate: u64,
        limit: u64,
    },
    HostCapabilityRejected(String),
}

impl RejectionReason {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::NotPinnedReceipt => "NotPinnedReceipt",
            Self::ReceiptVerificationFailed(_) => "ReceiptVerificationFailed",
            Self::CoreKernelIdMismatch { .. } => "CoreKernelIdMismatch",
            Self::TargetConeIdMismatch { .. } => "TargetConeIdMismatch",
            Self::UnrecognizedTarget(_) => "UnrecognizedTarget",
            Self::TargetMismatch(_) => "TargetMismatch",
            Self::UnsupportedAbi(_) => "UnsupportedAbi",
            Self::MissingIsaFeature(_) => "MissingIsaFeature",
            Self::UnsupportedMemoryMode(_) => "UnsupportedMemoryMode",
            Self::UnsupportedExecutionPlan(_) => "UnsupportedExecutionPlan",
            Self::SubstitutedExecutionPlan(_) => "SubstitutedExecutionPlan",
            Self::MissingComponentReceipt(_) => "MissingComponentReceipt",
            Self::ExecutionPlanCycle(_) => "ExecutionPlanCycle",
            Self::IncompatibleComponentReceipt { .. } => "IncompatibleComponentReceipt",
            Self::InsufficientWorkers { .. } => "InsufficientWorkers",
            Self::ParallelBudgetExceeded(_) => "ParallelBudgetExceeded",
            Self::ObservationModelMismatch(_) => "ObservationModelMismatch",
            Self::DeployIdMismatch { .. } => "DeployIdMismatch",
            Self::BudgetExceeded(_) => "BudgetExceeded",
            Self::MemoryLimitExceeded { .. } => "MemoryLimitExceeded",
            Self::CodeLimitExceeded { .. } => "CodeLimitExceeded",
            Self::HostCapabilityRejected(_) => "HostCapabilityRejected",
        }
    }
}

impl fmt::Display for RejectionReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotPinnedReceipt => f.write_str("candidate is not the requested pinned receipt"),
            Self::ReceiptVerificationFailed(m) => write!(f, "receipt verification failed: {m}"),
            Self::CoreKernelIdMismatch { expected, actual } => {
                write!(
                    f,
                    "core_kernel_id mismatch: expected {expected}, got {actual}"
                )
            }
            Self::TargetConeIdMismatch { expected, actual } => {
                write!(
                    f,
                    "target_cone_id mismatch: expected {expected}, got {actual}"
                )
            }
            Self::UnrecognizedTarget(m) => write!(f, "unrecognized target: {m}"),
            Self::TargetMismatch(m) => write!(f, "target mismatch: {m}"),
            Self::UnsupportedAbi(m) => write!(f, "unsupported ABI: {m}"),
            Self::MissingIsaFeature(m) => write!(f, "missing ISA feature: {m}"),
            Self::UnsupportedMemoryMode(m) => write!(f, "unsupported memory_mode: {m}"),
            Self::UnsupportedExecutionPlan(m) => write!(f, "unsupported execution plan: {m}"),
            Self::SubstitutedExecutionPlan(m) => write!(f, "substituted execution plan: {m}"),
            Self::MissingComponentReceipt(d) => write!(f, "missing component receipt {d}"),
            Self::ExecutionPlanCycle(d) => {
                write!(f, "execution plan dependency cycle involving receipt {d}")
            }
            Self::IncompatibleComponentReceipt { receipt_id, reason } => {
                write!(f, "incompatible component receipt {receipt_id}: {reason}")
            }
            Self::InsufficientWorkers {
                required,
                available,
            } => {
                write!(
                    f,
                    "execution plan requires at least {required} worker(s), host provides {available}"
                )
            }
            Self::ParallelBudgetExceeded(m) => write!(f, "parallel budget exceeded: {m}"),
            Self::ObservationModelMismatch(m) => write!(f, "observation model mismatch: {m}"),
            Self::DeployIdMismatch { expected, actual } => {
                write!(f, "deploy_id mismatch: expected {expected}, got {actual:?}")
            }
            Self::BudgetExceeded(m) => write!(f, "budget exceeded: {m}"),
            Self::MemoryLimitExceeded { candidate, limit } => {
                write!(f, "target max_mem_bytes ({candidate}) > limit ({limit})")
            }
            Self::CodeLimitExceeded { candidate, limit } => {
                write!(f, "artifact_len ({candidate}) > code limit ({limit})")
            }
            Self::HostCapabilityRejected(m) => write!(f, "host capability rejected: {m}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RejectedCandidate {
    pub receipt_id: Digest,
    pub target_id: Option<TargetId>,
    pub reason: RejectionReason,
}

impl RejectedCandidate {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            (
                "target_id",
                self.target_id
                    .map_or(JsonValue::Null, |t| JsonValue::Str(t.to_hex())),
            ),
            ("code", JsonValue::from(self.reason.code())),
            ("detail", JsonValue::Str(self.reason.to_string())),
        ])
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedCandidate {
    pub receipt_id: Digest,
    pub target_id: TargetId,
    pub execution_plan_id: ExecutionPlanId,
    pub memory_mode: MemoryMode,
    pub target_arch: String,
    pub isa_profile: String,
    pub mem_profile: String,
    pub artifact_format: String,
    pub cost_model: String,
    pub artifact_sha256: Digest,
    pub artifact_len: u64,
    pub is_scoped_active: bool,
    pub record_digest: Digest,
    pub lineage_len: usize,
}

impl SelectedCandidate {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            (
                "execution_plan_id",
                JsonValue::Str(self.execution_plan_id.to_hex()),
            ),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("target_arch", JsonValue::from(self.target_arch.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("mem_profile", JsonValue::from(self.mem_profile.as_str())),
            (
                "artifact_format",
                JsonValue::from(self.artifact_format.as_str()),
            ),
            ("cost_model", JsonValue::from(self.cost_model.as_str())),
            (
                "artifact_sha256",
                JsonValue::Str(self.artifact_sha256.to_hex()),
            ),
            ("artifact_len", JsonValue::Uint(self.artifact_len)),
            ("is_scoped_active", JsonValue::Bool(self.is_scoped_active)),
            ("record_digest", JsonValue::Str(self.record_digest.to_hex())),
            ("lineage_len", JsonValue::from(self.lineage_len)),
        ])
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectionResult {
    pub behavior_id: BehaviorId,
    pub selected: SelectedCandidate,
    pub requested_memory_mode: String,
    pub memory_mode_reason: String,
    pub evaluated_count: usize,
    pub compatible_count: usize,
    pub rejected: Vec<RejectedCandidate>,
    pub elapsed_us: u64,
}

impl SelectionResult {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("selected", self.selected.to_json()),
            (
                "requested_memory_mode",
                JsonValue::from(self.requested_memory_mode.as_str()),
            ),
            (
                "selected_memory_mode",
                JsonValue::from(self.selected.memory_mode.as_str()),
            ),
            (
                "memory_mode_reason",
                JsonValue::from(self.memory_mode_reason.as_str()),
            ),
            ("evaluated_count", JsonValue::from(self.evaluated_count)),
            ("compatible_count", JsonValue::from(self.compatible_count)),
            (
                "rejection_reasons",
                JsonValue::Array(
                    self.rejected
                        .iter()
                        .map(RejectedCandidate::to_json)
                        .collect(),
                ),
            ),
            ("elapsed_us", JsonValue::Uint(self.elapsed_us)),
        ])
    }
}

/// Checks whether a candidate's `cost_bound` stays within `max_budget` across `min_n..=rep_n`.
pub fn cost_bound_within_budget(
    cand: &CostBound,
    max_budget: &CostBound,
    min_n: u64,
    rep_n: u64,
) -> bool {
    let check_n = |n: u64| {
        cand.alu.eval_u128(n) <= max_budget.alu.eval_u128(n)
            && cand.mem.eval_u128(n) <= max_budget.mem.eval_u128(n)
            && cand.branch.eval_u128(n) <= max_budget.branch.eval_u128(n)
            && cand.mul_div.eval_u128(n) <= max_budget.mul_div.eval_u128(n)
    };
    if !check_n(min_n) || !check_n(rep_n) {
        return false;
    }
    matches!(
        compare_cost_bound_range_with_rep(cand, max_budget, min_n, rep_n, rep_n),
        DominanceVerdict::Dominates | DominanceVerdict::Equal
    )
}

/// Provably transitive total preference order between two compatible entries when ranked
/// standalone (without cell-wide Pareto frontier context).
///
/// 1. Active scoped winners always precede non-active candidates.
/// 2. Distinct `(TargetId, cost_model)` cells are ordered strictly by
///    `(max_mem_bytes, target_id, cost_model)` so raw costs are never compared across models.
/// 3. Within the same cell, order by `(representative_cost.total(), artifact_len, receipt_id)`.
pub fn cmp_compatible_entries(
    a: (&CandidateIndexEntry, bool),
    b: (&CandidateIndexEntry, bool),
) -> std::cmp::Ordering {
    let (ea, active_a) = a;
    let (eb, active_b) = b;
    (
        !active_a,
        ea.max_mem_bytes,
        ea.target_id,
        ea.cost_model.as_str(),
        ea.representative_cost.total(),
        ea.artifact_len,
        ea.receipt_id,
    )
        .cmp(&(
            !active_b,
            eb.max_mem_bytes,
            eb.target_id,
            eb.cost_model.as_str(),
            eb.representative_cost.total(),
            eb.artifact_len,
            eb.receipt_id,
        ))
}

/// Deterministic, permutation-invariant, provably transitive ranking among compatible
/// candidates AFTER all support filtering.
///
/// Partitions candidates by `(TargetId, cost_model)` cell, computes a single common
/// `[cell_min_n, cell_rep_n]` range per cell (`min(min_n)` and `max(representative_n)`),
/// computes 5D Pareto-undominated membership strictly within that cell over the common
/// range, and ranks every candidate by the pure total order key:
/// `(!is_active, max_mem_bytes, target_id, cost_model, !is_pareto_undominated, cost_bound.total_steps_u128(cell_rep_n), artifact_len, receipt_id)`.
pub fn rank_compatible_entries<'a>(entries: &mut [(&'a CandidateIndexEntry, bool)]) {
    if entries.len() <= 1 {
        return;
    }
    let mut cells: BTreeMap<(TargetId, &str), Vec<usize>> = BTreeMap::new();
    for (idx, (entry, _)) in entries.iter().enumerate() {
        cells
            .entry((entry.target_id, entry.cost_model.as_str()))
            .or_default()
            .push(idx);
    }

    let mut cell_rep_n_for = vec![0u64; entries.len()];
    let mut is_pareto_undominated = vec![true; entries.len()];
    for indices in cells.values() {
        let mut cell_min_n = u64::MAX;
        let mut cell_rep_n = 0u64;
        for &idx in indices {
            let e = entries[idx].0;
            cell_min_n = cell_min_n.min(e.min_n);
            cell_rep_n = cell_rep_n.max(e.representative_n);
        }
        if cell_min_n > cell_rep_n {
            cell_min_n = cell_rep_n;
        }
        for &i in indices {
            cell_rep_n_for[i] = cell_rep_n;
            let ei = entries[i].0;
            let dominated = indices.iter().any(|&j| {
                if i == j {
                    return false;
                }
                let ej = entries[j].0;
                compare_5d_cost_bound_range(
                    &ej.cost_bound,
                    ej.artifact_len as usize,
                    &ei.cost_bound,
                    ei.artifact_len as usize,
                    cell_min_n,
                    cell_rep_n,
                    cell_rep_n,
                ) == DominanceVerdict::Dominates
            });
            is_pareto_undominated[i] = !dominated;
        }
    }

    let mut ranked: Vec<(usize, (&'a CandidateIndexEntry, bool))> =
        entries.iter().copied().enumerate().collect();
    ranked.sort_by(|&(ia, (ea, active_a)), &(ib, (eb, active_b))| {
        let ka = (
            !active_a,
            ea.max_mem_bytes,
            ea.target_id,
            ea.cost_model.as_str(),
            !is_pareto_undominated[ia],
            ea.cost_bound.total_steps_u128(cell_rep_n_for[ia]),
            ea.artifact_len,
            ea.receipt_id,
        );
        let kb = (
            !active_b,
            eb.max_mem_bytes,
            eb.target_id,
            eb.cost_model.as_str(),
            !is_pareto_undominated[ib],
            eb.cost_bound.total_steps_u128(cell_rep_n_for[ib]),
            eb.artifact_len,
            eb.receipt_id,
        );
        ka.cmp(&kb)
    });
    for (slot, (_, item)) in entries.iter_mut().zip(ranked) {
        *slot = item;
    }
}

/// Evaluates static compatibility filters on a `CandidateIndexEntry` BEFORE ranking.
pub fn filter_index_entry(
    entry: &CandidateIndexEntry,
    constraints: &SelectionConstraints,
    expected_kid: CoreKernelId,
) -> Result<(), RejectionReason> {
    if let Some(pinned) = constraints.pinned_receipt_id
        && entry.receipt_id != pinned
    {
        return Err(RejectionReason::NotPinnedReceipt);
    }
    if entry.core_kernel_id != expected_kid {
        return Err(RejectionReason::CoreKernelIdMismatch {
            expected: expected_kid,
            actual: entry.core_kernel_id,
        });
    }
    if let Some(ref req_mode) = constraints.memory_mode
        && req_mode.trim() != "auto"
    {
        match MemoryMode::parse(req_mode) {
            Err(msg) => return Err(RejectionReason::UnsupportedMemoryMode(msg)),
            Ok(parsed) if entry.memory_mode != parsed => {
                return Err(RejectionReason::UnsupportedMemoryMode(format!(
                    "candidate memory_mode '{}' != requested '{}'",
                    entry.memory_mode, parsed
                )));
            }
            Ok(_) => {}
        }
    }
    if let Some(ref req_pk) = constraints.execution_plan_kind {
        if let Err(msg) = ExecutionPlanMode::parse(req_pk) {
            return Err(RejectionReason::UnsupportedExecutionPlan(msg));
        }
        if entry.plan_kind != *req_pk {
            return Err(RejectionReason::UnsupportedExecutionPlan(format!(
                "candidate plan_kind '{}' != requested '{req_pk}'",
                entry.plan_kind
            )));
        }
    }
    if let Err(msg) = ExecutionPlanMode::parse(&entry.plan_kind) {
        return Err(RejectionReason::UnsupportedExecutionPlan(msg));
    }
    if let Some(req_epid) = constraints.execution_plan_id
        && entry.execution_plan_id != req_epid
    {
        return Err(RejectionReason::UnsupportedExecutionPlan(format!(
            "candidate execution_plan_id {} != requested {req_epid}",
            entry.execution_plan_id
        )));
    }
    if let Some(ref tname) = constraints.target_name {
        let reg = TargetDescriptor::for_registered_target(tname)
            .map_err(RejectionReason::UnrecognizedTarget)?;
        if entry.target_id != reg.target_id() {
            return Err(RejectionReason::TargetMismatch(format!(
                "candidate target ({}/{}) != requested target '{tname}'",
                entry.isa_profile, entry.mem_profile
            )));
        }
    }
    if let Some(req_tid) = constraints.target_id
        && entry.target_id != req_tid
    {
        return Err(RejectionReason::TargetMismatch(format!(
            "candidate target_id {} != requested {req_tid}",
            entry.target_id
        )));
    }
    if let Some(ref arch) = constraints.target_arch
        && entry.target_arch != *arch
    {
        return Err(RejectionReason::TargetMismatch(format!(
            "candidate target_arch '{}' != requested '{arch}'",
            entry.target_arch
        )));
    }
    if let Some(ref isa) = constraints.isa_profile
        && entry.isa_profile != *isa
    {
        return Err(RejectionReason::TargetMismatch(format!(
            "candidate isa_profile '{}' != requested '{isa}'",
            entry.isa_profile
        )));
    }
    if let Some(ref mem) = constraints.mem_profile
        && entry.mem_profile != *mem
    {
        return Err(RejectionReason::TargetMismatch(format!(
            "candidate mem_profile '{}' != requested '{mem}'",
            entry.mem_profile
        )));
    }
    if let Some(ref abi) = constraints.guest_abi
        && entry.guest_abi != *abi
    {
        return Err(RejectionReason::UnsupportedAbi(format!(
            "candidate guest_abi '{}' != requested '{abi}'",
            entry.guest_abi
        )));
    }
    if let Some(ref obs) = constraints.obs_model
        && entry.obs_model != *obs
    {
        return Err(RejectionReason::ObservationModelMismatch(format!(
            "candidate obs_model '{}' != requested '{obs}'",
            entry.obs_model
        )));
    }
    if let Some(ref supported) = constraints.supported_features {
        for feat in &entry.required_engine_features {
            if !supported.contains(feat) {
                return Err(RejectionReason::MissingIsaFeature(format!(
                    "candidate requires engine feature '{feat}' not in host supported_features"
                )));
            }
        }
    }
    if let Some(req_did) = constraints.deploy_id
        && entry.deploy_id != Some(req_did)
    {
        return Err(RejectionReason::DeployIdMismatch {
            expected: req_did,
            actual: entry.deploy_id.map(|d| d.digest()),
        });
    }
    if let Some(ref max_cb) = constraints.max_budget
        && !cost_bound_within_budget(
            &entry.cost_bound,
            max_cb,
            entry.min_n,
            entry.representative_n,
        )
    {
        return Err(RejectionReason::BudgetExceeded(format!(
            "candidate cost_bound ({}) exceeds requested max_budget ({})",
            entry.cost_bound.to_csv(),
            max_cb.to_csv()
        )));
    }
    if let Some(max_steps) = constraints.max_total_steps
        && entry.representative_cost.total() > max_steps
    {
        return Err(RejectionReason::BudgetExceeded(format!(
            "candidate representative steps ({}) exceeds max_total_steps ({max_steps})",
            entry.representative_cost.total()
        )));
    }
    if let Some(limit) = constraints.max_mem_bytes
        && entry.max_mem_bytes > limit
    {
        return Err(RejectionReason::MemoryLimitExceeded {
            candidate: entry.max_mem_bytes,
            limit,
        });
    }
    if let Some(limit) = constraints.max_code_bytes
        && entry.artifact_len > limit
    {
        return Err(RejectionReason::CodeLimitExceeded {
            candidate: entry.artifact_len,
            limit,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha256::sha256;

    fn mk_entry(tag: &str, cost_bound: CostBound, min_n: u64, rep_n: u64) -> CandidateIndexEntry {
        let td = TargetDescriptor::for_registered_target("rv64im").unwrap();
        let art = sha256(format!("art:{tag}").as_bytes());
        let ep = ExecutionPlanDescriptor::serial_for_target(&td, art, 0);
        CandidateIndexEntry {
            receipt_id: sha256(format!("rcpt:{tag}").as_bytes()),
            deploy_id: Some(DeployId::new(sha256(b"deploy"))),
            target_id: td.target_id(),
            execution_plan_id: ep.execution_plan_id(),
            plan_kind: ep.kind,
            memory_mode: td.memory_mode,
            target_arch: td.target_arch,
            isa_profile: td.isa_profile,
            mem_profile: td.mem_profile,
            artifact_format: td.artifact_format,
            guest_abi: td.guest_abi,
            obs_model: td.obs_model,
            cost_model: td.cost_model,
            required_engine_features: td.required_engine_features,
            max_code_bytes: td.max_code_bytes,
            max_mem_bytes: td.max_mem_bytes,
            artifact_sha256: art,
            artifact_len: 16,
            cost_bound,
            min_n,
            representative_n: rep_n,
            representative_cost: cost_bound.eval(rep_n),
            core_kernel_id: CoreKernelId::new(sha256(b"kid")),
            target_cone_id: TargetConeId::empty(),
        }
    }

    #[test]
    fn ranking_and_comparator_are_transitive_on_counterexample_all_permutations() {
        use std::cmp::Ordering;
        // Exact 3-candidate counterexample:
        // A: 1*n, rep_n=10 (rep_cost=10)
        // B: 2*n, rep_n=2  (rep_cost=4)
        // C: 7,   rep_n=1  (rep_cost=7)
        let a = mk_entry("A", CostBound::from_linear(1, 0, 0, 0, 0, 0, 0, 0), 1, 10);
        let b = mk_entry("B", CostBound::from_linear(2, 0, 0, 0, 0, 0, 0, 0), 1, 2);
        let c = mk_entry("C", CostBound::from_linear(0, 7, 0, 0, 0, 0, 0, 0), 1, 1);

        let all = [(&a, false), (&b, false), (&c, false)];
        // 1. Verify cmp_compatible_entries is a strict weak order (irreflexive, antisymmetric, transitive).
        for &x in &all {
            assert_eq!(cmp_compatible_entries(x, x), Ordering::Equal);
            for &y in &all {
                assert_eq!(
                    cmp_compatible_entries(x, y),
                    cmp_compatible_entries(y, x).reverse()
                );
                for &z in &all {
                    if cmp_compatible_entries(x, y) == Ordering::Less
                        && cmp_compatible_entries(y, z) == Ordering::Less
                    {
                        assert_eq!(
                            cmp_compatible_entries(x, z),
                            Ordering::Less,
                            "cmp_compatible_entries violated transitivity!"
                        );
                    }
                }
            }
        }

        // 2. Verify all 6 permutations yield identical sorted order & identical winner
        //    under BOTH cmp_compatible_entries and rank_compatible_entries!
        let perms = [
            [0usize, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        let mut expected_cmp_order: Option<Vec<Digest>> = None;
        let mut expected_rank_order: Option<Vec<Digest>> = None;
        for perm in perms {
            let mut v_cmp = [all[perm[0]], all[perm[1]], all[perm[2]]];
            v_cmp.sort_by(|x, y| cmp_compatible_entries(*x, *y));
            let ids_cmp: Vec<Digest> = v_cmp.iter().map(|(e, _)| e.receipt_id).collect();
            match &expected_cmp_order {
                None => expected_cmp_order = Some(ids_cmp),
                Some(exp) => assert_eq!(
                    &ids_cmp, exp,
                    "cmp_compatible_entries order depended on permutation {perm:?}"
                ),
            }

            let mut v_rank = [all[perm[0]], all[perm[1]], all[perm[2]]];
            rank_compatible_entries(&mut v_rank);
            let ids_rank: Vec<Digest> = v_rank.iter().map(|(e, _)| e.receipt_id).collect();
            // On common cell range [1, 10], A dominates B (so A & C are Pareto-undominated,
            // B is dominated), and at cell_rep_n=10: C(10)=7 < A(10)=10 < B(10)=20 -> [C, A, B].
            assert_eq!(
                ids_rank,
                vec![c.receipt_id, a.receipt_id, b.receipt_id],
                "rank_compatible_entries must produce deterministic [C, A, B] for permutation {perm:?}"
            );
            match &expected_rank_order {
                None => expected_rank_order = Some(ids_rank),
                Some(exp) => assert_eq!(
                    &ids_rank, exp,
                    "rank_compatible_entries order depended on permutation {perm:?}"
                ),
            }
        }
    }

    #[test]
    fn candidate_index_from_json_rejects_mismatched_active_scope() {
        let bid = BehaviorId::new(sha256(b"scope_mismatch_bid"));
        let entry = mk_entry(
            "scope_ok",
            CostBound::from_linear(0, 10, 0, 0, 0, 0, 0, 0),
            1,
            1,
        );
        let mut idx = CandidateIndex::new(bid);
        idx.insert_candidate(entry.clone());
        idx.set_active(&entry);

        // Baseline valid round-trip succeeds.
        assert_eq!(CandidateIndex::from_json(&idx.to_json()).unwrap(), idx);

        // 1. Mismatched active scope target_id fails closed.
        let other_tid = TargetDescriptor::for_registered_target("rv64im_standard_16m")
            .unwrap()
            .target_id();
        let mut bad_target_idx = idx.clone();
        bad_target_idx
            .active_scopes
            .values_mut()
            .next()
            .unwrap()
            .target_id = other_tid;
        let err = CandidateIndex::from_json(&bad_target_idx.to_json()).unwrap_err();
        assert!(
            err.contains("does not match indexed entry scope"),
            "expected scope mismatch error, got: {err}"
        );

        // 2. Mismatched active scope execution_plan_id fails closed.
        let mut bad_plan_idx = idx;
        bad_plan_idx
            .active_scopes
            .values_mut()
            .next()
            .unwrap()
            .execution_plan_id = ExecutionPlanId::new(sha256(b"wrong_execution_plan_id"));
        let err = CandidateIndex::from_json(&bad_plan_idx.to_json()).unwrap_err();
        assert!(
            err.contains("execution_plan_id"),
            "expected execution_plan_id mismatch error, got: {err}"
        );
    }
}
