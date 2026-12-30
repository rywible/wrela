//! Production mining compute supervisor & crash-safe persistent charge ledger (`AU-M1`).
//!
//! Enforces Design Contract G invariants outside candidate control:
//! - Persists owner and job charges atomically (`atomic_write` + `fsync` + dir `fsync`)
//!   strictly OUTSIDE `.cas/` via [`reject_path_overlapping_cas`].
//! - Surviving a mid-window restart NEVER refills quotas; dangling in-flight reservations
//!   from an abrupt crash are conservatively charged so crashes cannot mint fresh credit.
//! - Charges EVERY Contract G cost category (profiling, search workers, descendants,
//!   meta-search, model training/inference, proof construction/checking, distillation,
//!   evaluation, shadows, retries & failed work).
//! - Child jobs receive a bounded **slice** of their parent's remaining allowance, NEVER a
//!   fresh quota (`parent_remaining + sum(children) == parent_initial`).
//! - Jobs exceeding the local allocation queue, move to an explicitly authorized
//!   separately-budgeted pool, or are refused — NEVER weakening the 6-kernel quorum.
//! - Refuses ANY process launch on an unsupported host (`envelope.mining_enabled == false`)
//!   or when the independent [`MinerHealthView`] blocks mining.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    atomic_write, canonicalize_with_existing_ancestor, reject_path_overlapping_cas, sync_dir,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{BehaviorId, Digest};

use crate::mining::health_controller::{ControllerState, MinerHealthView};
use crate::mining::host_controls::{
    CgroupCounters, EnforcementLatencyRecord, HostCommandSpec, HostJobHandle, HostJobLaunchLimits,
    HostJobStatus, ParentCgroupSlice, TerminationReport,
};
use crate::mining::policy::{
    EnforcementBackend, HostAllocationContext, HostControlCapabilities, MiningPolicy,
    OversizedJobDisposition, OversizedJobPolicy, REQUIRED_CHECKER_QUORUM, ResolvedMiningEnvelope,
    resolve_mining_envelope,
};
use crate::mining::{MiningError, validate_bounded_mining_id};

pub const MINING_LEDGER_MANIFEST_TYPE: &str = "wrela.mining.supervisor_ledger_manifest";
pub const MINING_LEDGER_SCHEMA_KIND: &str = "wrela.mining.supervisor_ledger";
pub const MINING_LEDGER_SCHEMA_VERSION: u64 = 1;

const MANIFEST_FILENAME: &str = "manifest.json";
const LEDGER_FILENAME: &str = "supervisor_ledger.json";
const MAX_PERSISTED_JOB_RECORDS: usize = 2_048;

/// Every Contract G activity category charged inside the fixed production envelope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ChargeCategory {
    Profiling,
    SearchWorker,
    DescendantWorker,
    MetaSearch,
    ModelTraining,
    ModelInference,
    ProofConstruction,
    ProofChecking,
    Distillation,
    Evaluation,
    ShadowRun,
    RetryAndFailedWork,
}

impl ChargeCategory {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Profiling => "profiling",
            Self::SearchWorker => "search_worker",
            Self::DescendantWorker => "descendant_worker",
            Self::MetaSearch => "meta_search",
            Self::ModelTraining => "model_training",
            Self::ModelInference => "model_inference",
            Self::ProofConstruction => "proof_construction",
            Self::ProofChecking => "proof_checking",
            Self::Distillation => "distillation",
            Self::Evaluation => "evaluation",
            Self::ShadowRun => "shadow_run",
            Self::RetryAndFailedWork => "retry_and_failed_work",
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, MiningError> {
        match s {
            "profiling" => Ok(Self::Profiling),
            "search_worker" => Ok(Self::SearchWorker),
            "descendant_worker" => Ok(Self::DescendantWorker),
            "meta_search" => Ok(Self::MetaSearch),
            "model_training" => Ok(Self::ModelTraining),
            "model_inference" => Ok(Self::ModelInference),
            "proof_construction" => Ok(Self::ProofConstruction),
            "proof_checking" => Ok(Self::ProofChecking),
            "distillation" => Ok(Self::Distillation),
            "evaluation" => Ok(Self::Evaluation),
            "shadow_run" => Ok(Self::ShadowRun),
            "retry_and_failed_work" => Ok(Self::RetryAndFailedWork),
            other => Err(MiningError::CorruptLedgerState(format!(
                "unknown charge category '{other}'"
            ))),
        }
    }
}

/// Content-addressed job identity key required by Contract G.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct JobKey {
    pub behavior_id: BehaviorId,
    pub generation_id: String,
    pub candidate_family: String,
    pub target_name: String,
    pub search_interval_id: u64,
    pub input_snapshot_digest: Digest,
    pub seed: u64,
}

impl JobKey {
    pub fn validate(&self) -> Result<(), MiningError> {
        validate_bounded_mining_id(&self.generation_id, "job_key.generation_id")?;
        validate_bounded_mining_id(&self.candidate_family, "job_key.candidate_family")?;
        validate_bounded_mining_id(&self.target_name, "job_key.target_name")?;
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("behavior_id", JsonValue::from(self.behavior_id.to_hex())),
            (
                "generation_id",
                JsonValue::from(self.generation_id.as_str()),
            ),
            (
                "candidate_family",
                JsonValue::from(self.candidate_family.as_str()),
            ),
            ("target_name", JsonValue::from(self.target_name.as_str())),
            (
                "search_interval_id",
                JsonValue::Uint(self.search_interval_id),
            ),
            (
                "input_snapshot_digest",
                JsonValue::from(self.input_snapshot_digest.to_hex()),
            ),
            ("seed", JsonValue::Uint(self.seed)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        let key = Self {
            behavior_id: BehaviorId::from_hex(
                val.req_str("behavior_id")
                    .map_err(MiningError::CorruptLedgerState)?,
            )
            .map_err(|e| MiningError::CorruptLedgerState(e.to_string()))?,
            generation_id: val
                .req_str("generation_id")
                .map_err(MiningError::CorruptLedgerState)?
                .to_string(),
            candidate_family: val
                .req_str("candidate_family")
                .map_err(MiningError::CorruptLedgerState)?
                .to_string(),
            target_name: val
                .req_str("target_name")
                .map_err(MiningError::CorruptLedgerState)?
                .to_string(),
            search_interval_id: val
                .req_u64("search_interval_id")
                .map_err(MiningError::CorruptLedgerState)?,
            input_snapshot_digest: Digest::from_hex(
                val.req_str("input_snapshot_digest")
                    .map_err(MiningError::CorruptLedgerState)?,
            )
            .map_err(|e| MiningError::CorruptLedgerState(e.to_string()))?,
            seed: val
                .req_u64("seed")
                .map_err(MiningError::CorruptLedgerState)?,
        };
        key.validate()?;
        Ok(key)
    }
}

/// Cumulative resource charges persisted atomically across restarts (exact integer units).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ResourceChargeTotals {
    pub cpu_us: u64,
    pub wall_ms: u64,
    pub peak_memory_bytes: u64,
    pub storage_bytes: u64,
    pub io_read_bytes: u64,
    pub io_write_bytes: u64,
    pub network_bytes: u64,
    pub accelerator_ms: u64,
    pub external_spend_microcents: u64,
    pub energy_millijoules: u64,
    pub jobs_launched: u64,
    pub jobs_completed: u64,
    pub jobs_killed_oom: u64,
    pub jobs_killed_budget: u64,
    pub jobs_killed_health: u64,
    pub jobs_refused: u64,
    pub jobs_queued: u64,
    pub jobs_offloaded: u64,
    pub retries_charged: u64,
    pub failed_work_cpu_us: u64,
}

impl ResourceChargeTotals {
    pub fn add_assign(&mut self, other: &Self) {
        self.cpu_us = self.cpu_us.saturating_add(other.cpu_us);
        self.wall_ms = self.wall_ms.saturating_add(other.wall_ms);
        self.peak_memory_bytes = self.peak_memory_bytes.max(other.peak_memory_bytes);
        self.storage_bytes = self.storage_bytes.saturating_add(other.storage_bytes);
        self.io_read_bytes = self.io_read_bytes.saturating_add(other.io_read_bytes);
        self.io_write_bytes = self.io_write_bytes.saturating_add(other.io_write_bytes);
        self.network_bytes = self.network_bytes.saturating_add(other.network_bytes);
        self.accelerator_ms = self.accelerator_ms.saturating_add(other.accelerator_ms);
        self.external_spend_microcents = self
            .external_spend_microcents
            .saturating_add(other.external_spend_microcents);
        self.energy_millijoules = self
            .energy_millijoules
            .saturating_add(other.energy_millijoules);
        self.jobs_launched = self.jobs_launched.saturating_add(other.jobs_launched);
        self.jobs_completed = self.jobs_completed.saturating_add(other.jobs_completed);
        self.jobs_killed_oom = self.jobs_killed_oom.saturating_add(other.jobs_killed_oom);
        self.jobs_killed_budget = self
            .jobs_killed_budget
            .saturating_add(other.jobs_killed_budget);
        self.jobs_killed_health = self
            .jobs_killed_health
            .saturating_add(other.jobs_killed_health);
        self.jobs_refused = self.jobs_refused.saturating_add(other.jobs_refused);
        self.jobs_queued = self.jobs_queued.saturating_add(other.jobs_queued);
        self.jobs_offloaded = self.jobs_offloaded.saturating_add(other.jobs_offloaded);
        self.retries_charged = self.retries_charged.saturating_add(other.retries_charged);
        self.failed_work_cpu_us = self
            .failed_work_cpu_us
            .saturating_add(other.failed_work_cpu_us);
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("cpu_us", JsonValue::Uint(self.cpu_us)),
            ("wall_ms", JsonValue::Uint(self.wall_ms)),
            ("peak_memory_bytes", JsonValue::Uint(self.peak_memory_bytes)),
            ("storage_bytes", JsonValue::Uint(self.storage_bytes)),
            ("io_read_bytes", JsonValue::Uint(self.io_read_bytes)),
            ("io_write_bytes", JsonValue::Uint(self.io_write_bytes)),
            ("network_bytes", JsonValue::Uint(self.network_bytes)),
            ("accelerator_ms", JsonValue::Uint(self.accelerator_ms)),
            (
                "external_spend_microcents",
                JsonValue::Uint(self.external_spend_microcents),
            ),
            (
                "energy_millijoules",
                JsonValue::Uint(self.energy_millijoules),
            ),
            ("jobs_launched", JsonValue::Uint(self.jobs_launched)),
            ("jobs_completed", JsonValue::Uint(self.jobs_completed)),
            ("jobs_killed_oom", JsonValue::Uint(self.jobs_killed_oom)),
            (
                "jobs_killed_budget",
                JsonValue::Uint(self.jobs_killed_budget),
            ),
            (
                "jobs_killed_health",
                JsonValue::Uint(self.jobs_killed_health),
            ),
            ("jobs_refused", JsonValue::Uint(self.jobs_refused)),
            ("jobs_queued", JsonValue::Uint(self.jobs_queued)),
            ("jobs_offloaded", JsonValue::Uint(self.jobs_offloaded)),
            ("retries_charged", JsonValue::Uint(self.retries_charged)),
            (
                "failed_work_cpu_us",
                JsonValue::Uint(self.failed_work_cpu_us),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        Ok(Self {
            cpu_us: val
                .req_u64("cpu_us")
                .map_err(MiningError::CorruptLedgerState)?,
            wall_ms: val
                .req_u64("wall_ms")
                .map_err(MiningError::CorruptLedgerState)?,
            peak_memory_bytes: val
                .req_u64("peak_memory_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            storage_bytes: val
                .req_u64("storage_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            io_read_bytes: val
                .req_u64("io_read_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            io_write_bytes: val
                .req_u64("io_write_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            network_bytes: val
                .req_u64("network_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            accelerator_ms: val
                .req_u64("accelerator_ms")
                .map_err(MiningError::CorruptLedgerState)?,
            external_spend_microcents: val
                .req_u64("external_spend_microcents")
                .map_err(MiningError::CorruptLedgerState)?,
            energy_millijoules: val
                .req_u64("energy_millijoules")
                .map_err(MiningError::CorruptLedgerState)?,
            jobs_launched: val
                .req_u64("jobs_launched")
                .map_err(MiningError::CorruptLedgerState)?,
            jobs_completed: val
                .req_u64("jobs_completed")
                .map_err(MiningError::CorruptLedgerState)?,
            jobs_killed_oom: val
                .req_u64("jobs_killed_oom")
                .map_err(MiningError::CorruptLedgerState)?,
            jobs_killed_budget: val
                .req_u64("jobs_killed_budget")
                .map_err(MiningError::CorruptLedgerState)?,
            jobs_killed_health: val
                .req_u64("jobs_killed_health")
                .map_err(MiningError::CorruptLedgerState)?,
            jobs_refused: val
                .req_u64("jobs_refused")
                .map_err(MiningError::CorruptLedgerState)?,
            jobs_queued: val
                .req_u64("jobs_queued")
                .map_err(MiningError::CorruptLedgerState)?,
            jobs_offloaded: val
                .req_u64("jobs_offloaded")
                .map_err(MiningError::CorruptLedgerState)?,
            retries_charged: val
                .req_u64("retries_charged")
                .map_err(MiningError::CorruptLedgerState)?,
            failed_work_cpu_us: val
                .req_u64("failed_work_cpu_us")
                .map_err(MiningError::CorruptLedgerState)?,
        })
    }
}

/// Request to carve a root or child job budget slice under the supervisor's envelope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JobSliceRequest {
    pub job_id: String,
    pub key: JobKey,
    pub category: ChargeCategory,
    pub required_cpu_us: u64,
    pub required_memory_bytes: u64,
    pub required_storage_bytes: u64,
    pub required_io_read_bytes: u64,
    pub required_io_write_bytes: u64,
    pub required_network_bytes: u64,
    pub required_pids: u32,
    pub required_accelerator_ms: u64,
    pub required_external_spend_microcents: u64,
    pub max_wall_ms: u64,
    /// Mandatory admission quorum (`6`, `sandboxed=true`); weakening fails closed!
    pub checker_quorum: u8,
    pub sandboxed: bool,
}

impl JobSliceRequest {
    pub fn validate(&self) -> Result<(), MiningError> {
        validate_bounded_mining_id(&self.job_id, "job_id")?;
        self.key.validate()?;
        if self.checker_quorum != REQUIRED_CHECKER_QUORUM {
            return Err(MiningError::QuorumWeakeningForbidden(format!(
                "job '{}' attempted checker_quorum={} (required {REQUIRED_CHECKER_QUORUM})",
                self.job_id, self.checker_quorum
            )));
        }
        if !self.sandboxed {
            return Err(MiningError::QuorumWeakeningForbidden(format!(
                "job '{}' attempted sandboxed=false (sandboxed admission is mandatory)",
                self.job_id
            )));
        }
        if self.required_cpu_us == 0 || self.required_memory_bytes == 0 || self.required_pids == 0 {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "job '{}' must request non-zero CPU, memory, and PIDs",
                self.job_id
            )));
        }
        if self.max_wall_ms == 0 {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "job '{}' must declare max_wall_ms >= 1",
                self.job_id
            )));
        }
        Ok(())
    }
}

/// Active hierarchical budget allocation for a job or nested child sub-job.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JobBudgetAllocation {
    pub job_id: String,
    pub parent_job_id: Option<String>,
    pub category: ChargeCategory,
    pub initial_cpu_us: u64,
    pub remaining_cpu_us: u64,
    pub initial_memory_bytes: u64,
    pub remaining_memory_bytes: u64,
    pub initial_storage_bytes: u64,
    pub remaining_storage_bytes: u64,
    pub initial_io_read_bytes: u64,
    pub remaining_io_read_bytes: u64,
    pub initial_io_write_bytes: u64,
    pub remaining_io_write_bytes: u64,
    pub initial_network_bytes: u64,
    pub remaining_network_bytes: u64,
    pub initial_accelerator_ms: u64,
    pub remaining_accelerator_ms: u64,
    pub initial_external_spend_microcents: u64,
    pub remaining_external_spend_microcents: u64,
    pub initial_pids: u32,
    pub remaining_pids: u32,
    pub allocated_to_children_cpu_us: u64,
    pub settled_children_cpu_us: u64,
    pub allocated_to_children_memory_bytes: u64,
    pub allocated_to_children_pids: u32,
    pub max_wall_ms: u64,
}

impl JobBudgetAllocation {
    /// Verifies exact hierarchical CPU conservation on this allocation.
    pub const fn is_cpu_conserved(&self) -> bool {
        self.remaining_cpu_us
            .saturating_add(self.allocated_to_children_cpu_us)
            .saturating_add(self.settled_children_cpu_us)
            == self.initial_cpu_us
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("job_id", JsonValue::from(self.job_id.as_str())),
            (
                "parent_job_id",
                match &self.parent_job_id {
                    Some(p) => JsonValue::from(p.as_str()),
                    None => JsonValue::Null,
                },
            ),
            ("category", JsonValue::from(self.category.as_str())),
            ("initial_cpu_us", JsonValue::Uint(self.initial_cpu_us)),
            ("remaining_cpu_us", JsonValue::Uint(self.remaining_cpu_us)),
            (
                "initial_memory_bytes",
                JsonValue::Uint(self.initial_memory_bytes),
            ),
            (
                "remaining_memory_bytes",
                JsonValue::Uint(self.remaining_memory_bytes),
            ),
            (
                "initial_storage_bytes",
                JsonValue::Uint(self.initial_storage_bytes),
            ),
            (
                "remaining_storage_bytes",
                JsonValue::Uint(self.remaining_storage_bytes),
            ),
            (
                "initial_io_read_bytes",
                JsonValue::Uint(self.initial_io_read_bytes),
            ),
            (
                "remaining_io_read_bytes",
                JsonValue::Uint(self.remaining_io_read_bytes),
            ),
            (
                "initial_io_write_bytes",
                JsonValue::Uint(self.initial_io_write_bytes),
            ),
            (
                "remaining_io_write_bytes",
                JsonValue::Uint(self.remaining_io_write_bytes),
            ),
            (
                "initial_network_bytes",
                JsonValue::Uint(self.initial_network_bytes),
            ),
            (
                "remaining_network_bytes",
                JsonValue::Uint(self.remaining_network_bytes),
            ),
            (
                "initial_accelerator_ms",
                JsonValue::Uint(self.initial_accelerator_ms),
            ),
            (
                "remaining_accelerator_ms",
                JsonValue::Uint(self.remaining_accelerator_ms),
            ),
            (
                "initial_external_spend_microcents",
                JsonValue::Uint(self.initial_external_spend_microcents),
            ),
            (
                "remaining_external_spend_microcents",
                JsonValue::Uint(self.remaining_external_spend_microcents),
            ),
            (
                "initial_pids",
                JsonValue::Uint(u64::from(self.initial_pids)),
            ),
            (
                "remaining_pids",
                JsonValue::Uint(u64::from(self.remaining_pids)),
            ),
            (
                "allocated_to_children_cpu_us",
                JsonValue::Uint(self.allocated_to_children_cpu_us),
            ),
            (
                "settled_children_cpu_us",
                JsonValue::Uint(self.settled_children_cpu_us),
            ),
            (
                "allocated_to_children_memory_bytes",
                JsonValue::Uint(self.allocated_to_children_memory_bytes),
            ),
            (
                "allocated_to_children_pids",
                JsonValue::Uint(u64::from(self.allocated_to_children_pids)),
            ),
            ("max_wall_ms", JsonValue::Uint(self.max_wall_ms)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        let parent_job_id = match val.get("parent_job_id") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                v.as_str()
                    .ok_or_else(|| {
                        MiningError::CorruptLedgerState("parent_job_id must be string/null".into())
                    })?
                    .to_string(),
            ),
        };
        Ok(Self {
            job_id: val
                .req_str("job_id")
                .map_err(MiningError::CorruptLedgerState)?
                .to_string(),
            parent_job_id,
            category: ChargeCategory::parse_str(
                val.req_str("category")
                    .map_err(MiningError::CorruptLedgerState)?,
            )?,
            initial_cpu_us: val
                .req_u64("initial_cpu_us")
                .map_err(MiningError::CorruptLedgerState)?,
            remaining_cpu_us: val
                .req_u64("remaining_cpu_us")
                .map_err(MiningError::CorruptLedgerState)?,
            initial_memory_bytes: val
                .req_u64("initial_memory_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            remaining_memory_bytes: val
                .req_u64("remaining_memory_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            initial_storage_bytes: val
                .req_u64("initial_storage_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            remaining_storage_bytes: val
                .req_u64("remaining_storage_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            initial_io_read_bytes: val
                .get("initial_io_read_bytes")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            remaining_io_read_bytes: val
                .get("remaining_io_read_bytes")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            initial_io_write_bytes: val
                .get("initial_io_write_bytes")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            remaining_io_write_bytes: val
                .get("remaining_io_write_bytes")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            initial_network_bytes: val
                .get("initial_network_bytes")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            remaining_network_bytes: val
                .get("remaining_network_bytes")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            initial_accelerator_ms: val
                .get("initial_accelerator_ms")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            remaining_accelerator_ms: val
                .get("remaining_accelerator_ms")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            initial_external_spend_microcents: val
                .get("initial_external_spend_microcents")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            remaining_external_spend_microcents: val
                .get("remaining_external_spend_microcents")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            initial_pids: u32::try_from(
                val.req_u64("initial_pids")
                    .map_err(MiningError::CorruptLedgerState)?,
            )
            .map_err(|_| MiningError::CorruptLedgerState("initial_pids exceeds u32".into()))?,
            remaining_pids: u32::try_from(
                val.req_u64("remaining_pids")
                    .map_err(MiningError::CorruptLedgerState)?,
            )
            .map_err(|_| MiningError::CorruptLedgerState("remaining_pids exceeds u32".into()))?,
            allocated_to_children_cpu_us: val
                .req_u64("allocated_to_children_cpu_us")
                .map_err(MiningError::CorruptLedgerState)?,
            settled_children_cpu_us: val
                .get("settled_children_cpu_us")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            allocated_to_children_memory_bytes: val
                .req_u64("allocated_to_children_memory_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            allocated_to_children_pids: u32::try_from(
                val.req_u64("allocated_to_children_pids")
                    .map_err(MiningError::CorruptLedgerState)?,
            )
            .map_err(|_| {
                MiningError::CorruptLedgerState("allocated_to_children_pids exceeds u32".into())
            })?,
            max_wall_ms: val
                .req_u64("max_wall_ms")
                .map_err(MiningError::CorruptLedgerState)?,
        })
    }
}

/// Token proving a job received a bounded slice from the supervisor prior to OS launch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BudgetSliceToken {
    pub job_id: String,
    pub parent_job_id: Option<String>,
    pub category: ChargeCategory,
    pub cpu_budget_us: u64,
    pub memory_limit_bytes: u64,
    pub storage_limit_bytes: u64,
    pub max_pids: u32,
    pub max_wall_ms: u64,
}

/// Terminal or active state of a supervised job persisted in the ledger.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SupervisedJobState {
    Active,
    Queued,
    Offloaded,
    Completed,
    Failed,
    KilledOom,
    KilledBudget,
    KilledHealth,
    Refused,
    CrashReconciled,
}

impl SupervisedJobState {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Active => "active",
            Self::Queued => "queued",
            Self::Offloaded => "offloaded",
            Self::Completed => "completed",
            Self::Failed => "failed",
            Self::KilledOom => "killed_oom",
            Self::KilledBudget => "killed_budget",
            Self::KilledHealth => "killed_health",
            Self::Refused => "refused",
            Self::CrashReconciled => "crash_reconciled",
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, MiningError> {
        match s {
            "active" => Ok(Self::Active),
            "queued" => Ok(Self::Queued),
            "offloaded" => Ok(Self::Offloaded),
            "completed" => Ok(Self::Completed),
            "failed" => Ok(Self::Failed),
            "killed_oom" => Ok(Self::KilledOom),
            "killed_budget" => Ok(Self::KilledBudget),
            "killed_health" => Ok(Self::KilledHealth),
            "refused" => Ok(Self::Refused),
            "crash_reconciled" => Ok(Self::CrashReconciled),
            other => Err(MiningError::CorruptLedgerState(format!(
                "unknown supervised job state '{other}'"
            ))),
        }
    }
}

/// Bounded persisted record for a supervised mining job.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SupervisedJobRecord {
    pub job_id: String,
    pub parent_job_id: Option<String>,
    pub key: JobKey,
    pub category: ChargeCategory,
    pub state: SupervisedJobState,
    pub charged_cpu_us: u64,
    pub peak_memory_bytes: u64,
    pub wall_ms: u64,
    pub updated_unix_ms: u64,
}

impl SupervisedJobRecord {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("job_id", JsonValue::from(self.job_id.as_str())),
            (
                "parent_job_id",
                match &self.parent_job_id {
                    Some(p) => JsonValue::from(p.as_str()),
                    None => JsonValue::Null,
                },
            ),
            ("key", self.key.to_json()),
            ("category", JsonValue::from(self.category.as_str())),
            ("state", JsonValue::from(self.state.as_str())),
            ("charged_cpu_us", JsonValue::Uint(self.charged_cpu_us)),
            ("peak_memory_bytes", JsonValue::Uint(self.peak_memory_bytes)),
            ("wall_ms", JsonValue::Uint(self.wall_ms)),
            ("updated_unix_ms", JsonValue::Uint(self.updated_unix_ms)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        let parent_job_id = match val.get("parent_job_id") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                v.as_str()
                    .ok_or_else(|| {
                        MiningError::CorruptLedgerState("parent_job_id must be string/null".into())
                    })?
                    .to_string(),
            ),
        };
        Ok(Self {
            job_id: val
                .req_str("job_id")
                .map_err(MiningError::CorruptLedgerState)?
                .to_string(),
            parent_job_id,
            key: JobKey::from_json(
                val.req_object("key")
                    .map_err(MiningError::CorruptLedgerState)?,
            )?,
            category: ChargeCategory::parse_str(
                val.req_str("category")
                    .map_err(MiningError::CorruptLedgerState)?,
            )?,
            state: SupervisedJobState::parse_str(
                val.req_str("state")
                    .map_err(MiningError::CorruptLedgerState)?,
            )?,
            charged_cpu_us: val
                .req_u64("charged_cpu_us")
                .map_err(MiningError::CorruptLedgerState)?,
            peak_memory_bytes: val
                .req_u64("peak_memory_bytes")
                .map_err(MiningError::CorruptLedgerState)?,
            wall_ms: val
                .req_u64("wall_ms")
                .map_err(MiningError::CorruptLedgerState)?,
            updated_unix_ms: val
                .req_u64("updated_unix_ms")
                .map_err(MiningError::CorruptLedgerState)?,
        })
    }
}

/// Complete crash-safe persistent state of a [`MiningSupervisor`], strictly outside `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedMiningLedger {
    pub schema_kind: String,
    pub schema_version: u64,
    pub owner_id: String,
    pub policy_digest: Digest,
    pub policy_epoch: u64,
    pub window_id: u64,
    pub window_started_unix_ms: u64,
    pub window_duration_ms: u64,
    pub owner_charges: ResourceChargeTotals,
    /// Cumulative CPU (remote + transport) charged to the separate authorized offload pool
    /// in the current accounting window (persisted across restarts).
    pub offloaded_pool_cpu_us: u64,
    /// Cumulative remote-only CPU executed on the separate offload pool in the current window
    /// (transport overhead stays charged against the local owner window cap).
    pub offloaded_remote_cpu_us: u64,
    pub category_charges: BTreeMap<ChargeCategory, ResourceChargeTotals>,
    pub active_allocations: BTreeMap<String, JobBudgetAllocation>,
    pub pending_queue: Vec<String>,
    pub job_records: BTreeMap<String, SupervisedJobRecord>,
    pub dedup_content_digests: BTreeSet<Digest>,
    pub last_accounting_update_unix_ms: u64,
    pub crash_reconciliations: u64,
}

impl PersistedMiningLedger {
    pub fn new(
        owner_id: String,
        policy_digest: Digest,
        policy_epoch: u64,
        window_started_unix_ms: u64,
        window_duration_ms: u64,
    ) -> Self {
        Self {
            schema_kind: MINING_LEDGER_SCHEMA_KIND.to_string(),
            schema_version: MINING_LEDGER_SCHEMA_VERSION,
            owner_id,
            policy_digest,
            policy_epoch,
            window_id: 1,
            window_started_unix_ms,
            window_duration_ms,
            owner_charges: ResourceChargeTotals::default(),
            offloaded_pool_cpu_us: 0,
            offloaded_remote_cpu_us: 0,
            category_charges: BTreeMap::new(),
            active_allocations: BTreeMap::new(),
            pending_queue: Vec::new(),
            job_records: BTreeMap::new(),
            dedup_content_digests: BTreeSet::new(),
            last_accounting_update_unix_ms: window_started_unix_ms,
            crash_reconciliations: 0,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let cat_entries: Vec<(String, JsonValue)> = self
            .category_charges
            .iter()
            .map(|(k, v)| (k.as_str().to_string(), v.to_json()))
            .collect();
        let alloc_entries: Vec<(String, JsonValue)> = self
            .active_allocations
            .iter()
            .map(|(k, v)| (k.clone(), v.to_json()))
            .collect();
        let job_entries: Vec<(String, JsonValue)> = self
            .job_records
            .iter()
            .map(|(k, v)| (k.clone(), v.to_json()))
            .collect();
        JsonValue::object(vec![
            ("schema_kind", JsonValue::from(self.schema_kind.as_str())),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            (
                "policy_digest",
                JsonValue::from(self.policy_digest.to_hex()),
            ),
            ("policy_epoch", JsonValue::Uint(self.policy_epoch)),
            ("window_id", JsonValue::Uint(self.window_id)),
            (
                "window_started_unix_ms",
                JsonValue::Uint(self.window_started_unix_ms),
            ),
            (
                "window_duration_ms",
                JsonValue::Uint(self.window_duration_ms),
            ),
            ("owner_charges", self.owner_charges.to_json()),
            (
                "offloaded_pool_cpu_us",
                JsonValue::Uint(self.offloaded_pool_cpu_us),
            ),
            (
                "offloaded_remote_cpu_us",
                JsonValue::Uint(self.offloaded_remote_cpu_us),
            ),
            ("category_charges", JsonValue::Object(cat_entries)),
            ("active_allocations", JsonValue::Object(alloc_entries)),
            (
                "pending_queue",
                JsonValue::Array(
                    self.pending_queue
                        .iter()
                        .map(|s| JsonValue::from(s.as_str()))
                        .collect(),
                ),
            ),
            ("job_records", JsonValue::Object(job_entries)),
            (
                "dedup_content_digests",
                JsonValue::Array(
                    self.dedup_content_digests
                        .iter()
                        .map(|d| JsonValue::from(d.to_hex()))
                        .collect(),
                ),
            ),
            (
                "last_accounting_update_unix_ms",
                JsonValue::Uint(self.last_accounting_update_unix_ms),
            ),
            (
                "crash_reconciliations",
                JsonValue::Uint(self.crash_reconciliations),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        let schema_kind = val
            .req_str("schema_kind")
            .map_err(MiningError::CorruptLedgerState)?
            .to_string();
        let schema_version = val
            .req_u64("schema_version")
            .map_err(MiningError::CorruptLedgerState)?;
        if schema_kind != MINING_LEDGER_SCHEMA_KIND
            || schema_version != MINING_LEDGER_SCHEMA_VERSION
        {
            return Err(MiningError::CorruptLedgerState(format!(
                "incompatible mining ledger schema ({schema_kind} v{schema_version})"
            )));
        }
        let owner_id = val
            .req_str("owner_id")
            .map_err(MiningError::CorruptLedgerState)?
            .to_string();
        let policy_digest = Digest::from_hex(
            val.req_str("policy_digest")
                .map_err(MiningError::CorruptLedgerState)?,
        )
        .map_err(|e| MiningError::CorruptLedgerState(e.to_string()))?;
        let policy_epoch = val
            .req_u64("policy_epoch")
            .map_err(MiningError::CorruptLedgerState)?;
        let window_id = val
            .req_u64("window_id")
            .map_err(MiningError::CorruptLedgerState)?;
        let window_started_unix_ms = val
            .req_u64("window_started_unix_ms")
            .map_err(MiningError::CorruptLedgerState)?;
        let window_duration_ms = val
            .req_u64("window_duration_ms")
            .map_err(MiningError::CorruptLedgerState)?;
        let owner_charges = ResourceChargeTotals::from_json(
            val.req_object("owner_charges")
                .map_err(MiningError::CorruptLedgerState)?,
        )?;
        let offloaded_pool_cpu_us = val
            .get("offloaded_pool_cpu_us")
            .and_then(JsonValue::as_u64)
            .unwrap_or(0);
        let offloaded_remote_cpu_us = val
            .get("offloaded_remote_cpu_us")
            .and_then(JsonValue::as_u64)
            .unwrap_or(0);
        if offloaded_remote_cpu_us > offloaded_pool_cpu_us
            || offloaded_pool_cpu_us > owner_charges.cpu_us
        {
            return Err(MiningError::CorruptLedgerState(format!(
                "inconsistent offloaded pool totals: remote={offloaded_remote_cpu_us}, pool={offloaded_pool_cpu_us}, owner={}",
                owner_charges.cpu_us
            )));
        }

        let mut category_charges = BTreeMap::new();
        for (k, v) in val
            .req_object("category_charges")
            .map_err(MiningError::CorruptLedgerState)?
            .as_object()
            .ok_or_else(|| MiningError::CorruptLedgerState("category_charges not object".into()))?
        {
            category_charges.insert(
                ChargeCategory::parse_str(k)?,
                ResourceChargeTotals::from_json(v)?,
            );
        }

        let mut active_allocations = BTreeMap::new();
        for (k, v) in val
            .req_object("active_allocations")
            .map_err(MiningError::CorruptLedgerState)?
            .as_object()
            .ok_or_else(|| {
                MiningError::CorruptLedgerState("active_allocations not object".into())
            })?
        {
            active_allocations.insert(k.clone(), JobBudgetAllocation::from_json(v)?);
        }

        let mut pending_queue = Vec::new();
        for item in val
            .req_array("pending_queue")
            .map_err(MiningError::CorruptLedgerState)?
        {
            pending_queue.push(
                item.as_str()
                    .ok_or_else(|| {
                        MiningError::CorruptLedgerState("pending_queue element not string".into())
                    })?
                    .to_string(),
            );
        }

        let mut job_records = BTreeMap::new();
        for (k, v) in val
            .req_object("job_records")
            .map_err(MiningError::CorruptLedgerState)?
            .as_object()
            .ok_or_else(|| MiningError::CorruptLedgerState("job_records not object".into()))?
        {
            job_records.insert(k.clone(), SupervisedJobRecord::from_json(v)?);
        }

        let mut dedup_content_digests = BTreeSet::new();
        for item in val
            .req_array("dedup_content_digests")
            .map_err(MiningError::CorruptLedgerState)?
        {
            let hex = item.as_str().ok_or_else(|| {
                MiningError::CorruptLedgerState("dedup digest element not string".into())
            })?;
            dedup_content_digests.insert(
                Digest::from_hex(hex)
                    .map_err(|e| MiningError::CorruptLedgerState(e.to_string()))?,
            );
        }

        let last_accounting_update_unix_ms = val
            .req_u64("last_accounting_update_unix_ms")
            .map_err(MiningError::CorruptLedgerState)?;
        let crash_reconciliations = val
            .req_u64("crash_reconciliations")
            .map_err(MiningError::CorruptLedgerState)?;

        Ok(Self {
            schema_kind,
            schema_version,
            owner_id,
            policy_digest,
            policy_epoch,
            window_id,
            window_started_unix_ms,
            window_duration_ms,
            owner_charges,
            offloaded_pool_cpu_us,
            offloaded_remote_cpu_us,
            category_charges,
            active_allocations,
            pending_queue,
            job_records,
            dedup_content_digests,
            last_accounting_update_unix_ms,
            crash_reconciliations,
        })
    }
}

/// Crash-safe atomic storage for mining supervisor ledgers strictly OUTSIDE `.cas/`.
#[derive(Debug, Clone)]
pub struct MiningLedgerStore {
    root: PathBuf,
    cas_root: PathBuf,
}

impl MiningLedgerStore {
    /// Opens or initializes a mining ledger directory strictly rejecting `.cas/` overlap
    /// (direct, child, parent, or symlink into `.cas/`).
    pub fn open(
        ledger_root: impl AsRef<Path>,
        cas_root: impl AsRef<Path>,
    ) -> Result<Self, MiningError> {
        let root_path = ledger_root.as_ref();
        let cas_path = cas_root.as_ref();

        if let Ok(meta) = fs::symlink_metadata(root_path)
            && meta.file_type().is_symlink()
        {
            return Err(MiningError::CasPathOverlap(format!(
                "refusing symlink mining ledger root '{}'",
                root_path.display()
            )));
        }

        let canon_root = reject_path_overlapping_cas(root_path, "mining ledger", cas_path, true)
            .map_err(MiningError::CasPathOverlap)?;
        let canon_cas =
            canonicalize_with_existing_ancestor(cas_path).map_err(MiningError::CasPathOverlap)?;

        fs::create_dir_all(&canon_root).map_err(|e| {
            MiningError::StorageIo(format!(
                "failed to create mining ledger dir '{}': {e}",
                canon_root.display()
            ))
        })?;

        let store = Self {
            root: canon_root,
            cas_root: canon_cas,
        };
        store.verify_or_init_manifest()?;
        Ok(store)
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn validate_child(&self, path: &Path, label: &str) -> Result<PathBuf, MiningError> {
        if let Ok(meta) = fs::symlink_metadata(path)
            && meta.file_type().is_symlink()
        {
            return Err(MiningError::CasPathOverlap(format!(
                "refusing symlink {label} at '{}'",
                path.display()
            )));
        }
        let canon = reject_path_overlapping_cas(path, label, &self.cas_root, false)
            .map_err(MiningError::CasPathOverlap)?;
        if !canon.starts_with(&self.root) {
            return Err(MiningError::CasPathOverlap(format!(
                "refusing {label} '{}' escaping mining ledger root '{}'",
                path.display(),
                self.root.display()
            )));
        }
        Ok(canon)
    }

    fn verify_or_init_manifest(&self) -> Result<(), MiningError> {
        let path = self.validate_child(&self.root.join(MANIFEST_FILENAME), "ledger manifest")?;
        if path.exists() {
            let raw = fs::read_to_string(&path).map_err(|e| {
                MiningError::StorageIo(format!("failed reading ledger manifest: {e}"))
            })?;
            let val = parse_json(&raw)
                .map_err(|e| MiningError::CorruptLedgerState(format!("corrupt manifest: {e}")))?;
            let rtype = val
                .req_str("record_type")
                .map_err(MiningError::CorruptLedgerState)?;
            let ver = val
                .req_u64("schema_version")
                .map_err(MiningError::CorruptLedgerState)?;
            if rtype != MINING_LEDGER_MANIFEST_TYPE || ver != MINING_LEDGER_SCHEMA_VERSION {
                return Err(MiningError::CorruptLedgerState(format!(
                    "incompatible mining ledger manifest ({rtype} v{ver})"
                )));
            }
            return Ok(());
        }
        let doc = JsonValue::object(vec![
            ("record_type", JsonValue::from(MINING_LEDGER_MANIFEST_TYPE)),
            (
                "schema_version",
                JsonValue::Uint(MINING_LEDGER_SCHEMA_VERSION),
            ),
        ]);
        atomic_write(&path, doc.to_pretty_string().as_bytes())
            .map_err(|e| MiningError::StorageIo(e.to_string()))?;
        sync_dir(&self.root).map_err(|e| MiningError::StorageIo(e.to_string()))?;
        Ok(())
    }

    /// Atomically persists the mining ledger (`write` + `fsync` + `rename` + dir `fsync`).
    pub fn save_ledger(&self, ledger: &PersistedMiningLedger) -> Result<(), MiningError> {
        let path = self.validate_child(&self.root.join(LEDGER_FILENAME), "supervisor ledger")?;
        let bytes = ledger.to_json().to_pretty_string().into_bytes();
        atomic_write(&path, &bytes).map_err(|e| MiningError::StorageIo(e.to_string()))?;
        sync_dir(&self.root).map_err(|e| MiningError::StorageIo(e.to_string()))?;
        Ok(())
    }

    /// Loads an existing persisted ledger or returns `Ok(None)` if fresh.
    pub fn load_ledger(&self) -> Result<Option<PersistedMiningLedger>, MiningError> {
        let path = self.validate_child(&self.root.join(LEDGER_FILENAME), "supervisor ledger")?;
        if !path.exists() {
            return Ok(None);
        }
        let raw = fs::read_to_string(&path).map_err(|e| {
            MiningError::StorageIo(format!("failed reading supervisor ledger: {e}"))
        })?;
        let val = parse_json(&raw)
            .map_err(|e| MiningError::CorruptLedgerState(format!("corrupt ledger JSON: {e}")))?;
        PersistedMiningLedger::from_json(&val).map(Some)
    }
}

/// Complete result of executing a real supervised OS process tree to completion or kill.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SupervisedExecutionOutcome {
    pub job_id: String,
    pub state: SupervisedJobState,
    pub termination: TerminationReport,
    pub wall_ms: u64,
    pub paused_by_health_count: u64,
    pub parent_slice_counters: Option<CgroupCounters>,
}

/// Production compute supervisor enforcing Contract G across OS process trees and restarts.
#[derive(Debug)]
pub struct MiningSupervisor {
    policy: MiningPolicy,
    envelope: ResolvedMiningEnvelope,
    store: MiningLedgerStore,
    ledger: PersistedMiningLedger,
    health_view: Option<MinerHealthView>,
    parent_slice: Option<ParentCgroupSlice>,
}

impl MiningSupervisor {
    /// Opens or recovers a [`MiningSupervisor`] against `ledger_dir` (strictly outside `.cas/`).
    ///
    /// - Resolves `policy` against `host` and `caps`.
    /// - If `ledger_dir` contains a persisted ledger in the SAME accounting window, all prior
    ///   charges are retained (restarting mid-window NEVER refills quotas!).
    /// - Any dangling `active_allocations` from an abrupt prior crash are conservatively
    ///   charged to `owner_charges` and `RetryAndFailedWork` before opening.
    /// - If `envelope.mining_enabled == false`, zero OS slices or processes are created.
    pub fn open(
        policy: MiningPolicy,
        host: HostAllocationContext,
        caps: HostControlCapabilities,
        ledger_dir: impl AsRef<Path>,
        cas_root: impl AsRef<Path>,
        health_view: Option<MinerHealthView>,
        now_unix_ms: u64,
    ) -> Result<Self, MiningError> {
        let envelope = resolve_mining_envelope(&policy, &host, &caps)?;
        let store = MiningLedgerStore::open(ledger_dir, cas_root)?;
        let window_duration_ms = policy.bounds.accounting_window_secs.saturating_mul(1_000);

        let mut ledger = match store.load_ledger()? {
            Some(mut existing) => {
                if existing.owner_id != policy.owner_id {
                    return Err(MiningError::CorruptLedgerState(format!(
                        "ledger owner_id '{}' does not match policy owner_id '{}'",
                        existing.owner_id, policy.owner_id
                    )));
                }
                // Reconcile any active allocations left over from an abrupt crash by charging
                // every dangling allocation's unspent remaining slice (`remaining_cpu_us`)
                // conservatively so depth-N trees conserve exact budget across crashes.
                let dangling: Vec<JobBudgetAllocation> =
                    existing.active_allocations.values().cloned().collect();
                existing.active_allocations.clear();
                for alloc in dangling {
                    let unsettled_cpu = alloc.remaining_cpu_us;
                    let charge = ResourceChargeTotals {
                        cpu_us: unsettled_cpu,
                        peak_memory_bytes: alloc.remaining_memory_bytes,
                        storage_bytes: alloc.remaining_storage_bytes,
                        failed_work_cpu_us: unsettled_cpu,
                        retries_charged: u64::from(alloc.parent_job_id.is_none()),
                        ..ResourceChargeTotals::default()
                    };
                    existing.owner_charges.add_assign(&charge);
                    existing
                        .category_charges
                        .entry(ChargeCategory::RetryAndFailedWork)
                        .or_default()
                        .add_assign(&charge);
                    if alloc.parent_job_id.is_none() {
                        existing.crash_reconciliations =
                            existing.crash_reconciliations.saturating_add(1);
                    }
                    if let Some(rec) = existing.job_records.get_mut(&alloc.job_id) {
                        rec.state = SupervisedJobState::CrashReconciled;
                        rec.charged_cpu_us = rec.charged_cpu_us.max(unsettled_cpu);
                        rec.updated_unix_ms = now_unix_ms;
                    }
                }

                // Only advance to a new window once the full accounting window has actually elapsed!
                let window_end = existing
                    .window_started_unix_ms
                    .saturating_add(existing.window_duration_ms);
                if now_unix_ms >= window_end {
                    let next_window_id = existing.window_id.saturating_add(1);
                    existing = PersistedMiningLedger::new(
                        policy.owner_id.clone(),
                        envelope.policy_digest,
                        policy.policy_epoch,
                        now_unix_ms,
                        window_duration_ms,
                    );
                    existing.window_id = next_window_id;
                } else {
                    existing.policy_digest = envelope.policy_digest;
                    existing.policy_epoch = policy.policy_epoch;
                    existing.last_accounting_update_unix_ms = now_unix_ms;
                }
                existing
            }
            None => PersistedMiningLedger::new(
                policy.owner_id.clone(),
                envelope.policy_digest,
                policy.policy_epoch,
                now_unix_ms,
                window_duration_ms,
            ),
        };
        ledger.last_accounting_update_unix_ms = now_unix_ms;
        store.save_ledger(&ledger)?;

        let parent_slice = if envelope.mining_enabled
            && envelope.enforcement_backend == Some(EnforcementBackend::CgroupV2Systemd)
        {
            Some(ParentCgroupSlice::create(
                &policy.owner_id,
                envelope.allocation_kind,
                envelope.effective_limits.cpu_ceiling_us_per_period,
                envelope.effective_limits.quota_period_us,
                envelope.effective_limits.memory_limit_bytes,
                envelope.effective_limits.max_pids,
            )?)
        } else {
            None
        };

        Ok(Self {
            policy,
            envelope,
            store,
            ledger,
            health_view,
            parent_slice,
        })
    }

    pub fn policy(&self) -> &MiningPolicy {
        &self.policy
    }

    pub fn envelope(&self) -> &ResolvedMiningEnvelope {
        &self.envelope
    }

    pub fn ledger(&self) -> &PersistedMiningLedger {
        &self.ledger
    }

    pub fn parent_slice(&self) -> Option<&ParentCgroupSlice> {
        self.parent_slice.as_ref()
    }

    /// Remaining local owner CPU microseconds in the current persistent accounting window,
    /// subtracting local completed charges (including offload transport overhead) and all
    /// currently unspent active slice reservations across arbitrary tree depths without
    /// temporary double-deduction (`sum(a.remaining_cpu_us)` telescopes exactly!).
    pub fn remaining_window_cpu_us(&self) -> u64 {
        let active_unspent_reserved: u64 = self
            .ledger
            .active_allocations
            .values()
            .map(|a| a.remaining_cpu_us)
            .fold(0u64, u64::saturating_add);
        let local_charged_cpu_us = self
            .ledger
            .owner_charges
            .cpu_us
            .saturating_sub(self.ledger.offloaded_remote_cpu_us);
        self.envelope
            .effective_limits
            .max_window_cpu_us
            .saturating_sub(local_charged_cpu_us)
            .saturating_sub(active_unspent_reserved)
    }

    /// Remaining owner external spend microcents in the current persistent accounting window.
    pub fn remaining_window_external_spend_microcents(&self) -> u64 {
        let active_reserved_spend: u64 = self
            .ledger
            .active_allocations
            .values()
            .filter(|a| a.parent_job_id.is_none())
            .map(|a| a.initial_external_spend_microcents)
            .fold(0u64, u64::saturating_add);
        self.envelope
            .effective_limits
            .external_spend_microcents_per_window
            .saturating_sub(self.ledger.owner_charges.external_spend_microcents)
            .saturating_sub(active_reserved_spend)
    }

    /// Records a direct charge (e.g. profiling, model inference, failed proof check, or retry)
    /// and atomically persists it to disk.
    pub fn record_direct_charge(
        &mut self,
        category: ChargeCategory,
        charge: ResourceChargeTotals,
        now_unix_ms: u64,
    ) -> Result<(), MiningError> {
        self.ledger.owner_charges.add_assign(&charge);
        self.ledger
            .category_charges
            .entry(category)
            .or_default()
            .add_assign(&charge);
        self.ledger.last_accounting_update_unix_ms = now_unix_ms;
        self.store.save_ledger(&self.ledger)
    }

    /// Deduplicates a proposal by content digest (returns `true` if newly seen, `false` if duplicate).
    pub fn register_proposal_content_digest(
        &mut self,
        content_digest: Digest,
        now_unix_ms: u64,
    ) -> Result<bool, MiningError> {
        let inserted = self.ledger.dedup_content_digests.insert(content_digest);
        if inserted {
            self.ledger.last_accounting_update_unix_ms = now_unix_ms;
            self.store.save_ledger(&self.ledger)?;
        }
        Ok(inserted)
    }

    /// Allocates a root job budget slice under the resolved host envelope and persists
    /// the reservation atomically BEFORE any OS process launches.
    pub fn allocate_root_job_slice(
        &mut self,
        req: &JobSliceRequest,
        now_unix_ms: u64,
    ) -> Result<BudgetSliceToken, MiningError> {
        req.validate()?;
        if !self.envelope.mining_enabled {
            let mut reasons = self.envelope.unavailable_reasons.clone();
            if reasons.is_empty() {
                reasons.push("mining_mode_disabled".into());
            }
            return Err(MiningError::HostUnsupported { reasons });
        }
        if let Some(hv) = &self.health_view {
            hv.require_mining_permitted()?;
        }
        if self.ledger.active_allocations.contains_key(&req.job_id) {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "job_id '{}' already has an active allocation",
                req.job_id
            )));
        }

        let eff = self.envelope.effective_limits;

        // Check whether job exceeds local allocation envelope (oversized job handling).
        // Contract G: queue, move to authorized separately-budgeted pool, or refuse — NEVER weaken quorum!
        let max_local_job_cpu = eff.max_window_cpu_us;
        let exceeds_local = req.required_memory_bytes > eff.memory_limit_bytes
            || req.required_storage_bytes > eff.storage_limit_bytes
            || req.required_pids > eff.max_pids
            || req.required_cpu_us > max_local_job_cpu;

        if exceeds_local {
            return self.handle_oversized_job(req, now_unix_ms);
        }

        // Check remaining persistent window & independent axis bounds.
        let rem_cpu = self.remaining_window_cpu_us();
        if req.required_cpu_us > rem_cpu {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "window_cpu_us".into(),
                detail: format!(
                    "job '{}' requires {}us CPU, only {}us remains in persistent window {}",
                    req.job_id, req.required_cpu_us, rem_cpu, self.ledger.window_id
                ),
            });
        }
        if req.required_io_read_bytes > eff.io_read_bytes_per_period {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "io_read_bytes_per_period".into(),
                detail: format!(
                    "job '{}' io_read {} exceeds limit {}",
                    req.job_id, req.required_io_read_bytes, eff.io_read_bytes_per_period
                ),
            });
        }
        if req.required_io_write_bytes > eff.io_write_bytes_per_period {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "io_write_bytes_per_period".into(),
                detail: format!(
                    "job '{}' io_write {} exceeds limit {}",
                    req.job_id, req.required_io_write_bytes, eff.io_write_bytes_per_period
                ),
            });
        }
        if req.required_network_bytes > eff.network_bytes_per_period {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "network_bytes_per_period".into(),
                detail: format!(
                    "job '{}' network {} exceeds limit {}",
                    req.job_id, req.required_network_bytes, eff.network_bytes_per_period
                ),
            });
        }
        if req.required_accelerator_ms > eff.accelerator_ms_per_period {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "accelerator_ms_per_period".into(),
                detail: format!(
                    "job '{}' accelerator {}ms exceeds limit {}ms",
                    req.job_id, req.required_accelerator_ms, eff.accelerator_ms_per_period
                ),
            });
        }
        let rem_spend = self.remaining_window_external_spend_microcents();
        if req.required_external_spend_microcents > rem_spend {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "external_spend_microcents".into(),
                detail: format!(
                    "job '{}' external spend {} exceeds remaining {}",
                    req.job_id, req.required_external_spend_microcents, rem_spend
                ),
            });
        }

        // Check aggregate concurrent reservations across ALL active root jobs on every axis
        // in exact u128 so simultaneous jobs can never oversubscribe any host limit.
        let mut active_root_mem: u128 = 0;
        let mut active_root_storage: u128 = 0;
        let mut active_root_io_read: u128 = 0;
        let mut active_root_io_write: u128 = 0;
        let mut active_root_network: u128 = 0;
        let mut active_root_accel: u128 = 0;
        let mut active_root_pids: u128 = 0;
        for a in self
            .ledger
            .active_allocations
            .values()
            .filter(|a| a.parent_job_id.is_none())
        {
            active_root_mem += u128::from(a.initial_memory_bytes);
            active_root_storage += u128::from(a.initial_storage_bytes);
            active_root_io_read += u128::from(a.initial_io_read_bytes);
            active_root_io_write += u128::from(a.initial_io_write_bytes);
            active_root_network += u128::from(a.initial_network_bytes);
            active_root_accel += u128::from(a.initial_accelerator_ms);
            active_root_pids += u128::from(a.initial_pids);
        }

        if active_root_mem + u128::from(req.required_memory_bytes)
            > u128::from(eff.memory_limit_bytes)
        {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "memory_limit_bytes".into(),
                detail: format!(
                    "concurrent memory reservations ({} + {}) exceed limit {}",
                    active_root_mem, req.required_memory_bytes, eff.memory_limit_bytes
                ),
            });
        }
        if active_root_storage + u128::from(req.required_storage_bytes)
            > u128::from(eff.storage_limit_bytes)
        {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "storage_limit_bytes".into(),
                detail: format!(
                    "concurrent storage reservations ({} + {}) exceed limit {}",
                    active_root_storage, req.required_storage_bytes, eff.storage_limit_bytes
                ),
            });
        }
        if active_root_io_read + u128::from(req.required_io_read_bytes)
            > u128::from(eff.io_read_bytes_per_period)
        {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "io_read_bytes_per_period".into(),
                detail: format!(
                    "concurrent io_read reservations ({} + {}) exceed limit {}",
                    active_root_io_read, req.required_io_read_bytes, eff.io_read_bytes_per_period
                ),
            });
        }
        if active_root_io_write + u128::from(req.required_io_write_bytes)
            > u128::from(eff.io_write_bytes_per_period)
        {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "io_write_bytes_per_period".into(),
                detail: format!(
                    "concurrent io_write reservations ({} + {}) exceed limit {}",
                    active_root_io_write,
                    req.required_io_write_bytes,
                    eff.io_write_bytes_per_period
                ),
            });
        }
        if active_root_network + u128::from(req.required_network_bytes)
            > u128::from(eff.network_bytes_per_period)
        {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "network_bytes_per_period".into(),
                detail: format!(
                    "concurrent network reservations ({} + {}) exceed limit {}",
                    active_root_network, req.required_network_bytes, eff.network_bytes_per_period
                ),
            });
        }
        if active_root_accel + u128::from(req.required_accelerator_ms)
            > u128::from(eff.accelerator_ms_per_period)
        {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "accelerator_ms_per_period".into(),
                detail: format!(
                    "concurrent accelerator reservations ({} + {}) exceed limit {}",
                    active_root_accel, req.required_accelerator_ms, eff.accelerator_ms_per_period
                ),
            });
        }
        if active_root_pids + u128::from(req.required_pids) > u128::from(eff.max_pids) {
            return Err(MiningError::BudgetExhausted {
                owner_id: self.policy.owner_id.clone(),
                axis: "max_pids".into(),
                detail: format!(
                    "concurrent PID reservations ({} + {}) exceed limit {}",
                    active_root_pids, req.required_pids, eff.max_pids
                ),
            });
        }

        let alloc = JobBudgetAllocation {
            job_id: req.job_id.clone(),
            parent_job_id: None,
            category: req.category,
            initial_cpu_us: req.required_cpu_us,
            remaining_cpu_us: req.required_cpu_us,
            initial_memory_bytes: req.required_memory_bytes,
            remaining_memory_bytes: req.required_memory_bytes,
            initial_storage_bytes: req.required_storage_bytes,
            remaining_storage_bytes: req.required_storage_bytes,
            initial_io_read_bytes: req.required_io_read_bytes,
            remaining_io_read_bytes: req.required_io_read_bytes,
            initial_io_write_bytes: req.required_io_write_bytes,
            remaining_io_write_bytes: req.required_io_write_bytes,
            initial_network_bytes: req.required_network_bytes,
            remaining_network_bytes: req.required_network_bytes,
            initial_accelerator_ms: req.required_accelerator_ms,
            remaining_accelerator_ms: req.required_accelerator_ms,
            initial_external_spend_microcents: req.required_external_spend_microcents,
            remaining_external_spend_microcents: req.required_external_spend_microcents,
            initial_pids: req.required_pids,
            remaining_pids: req.required_pids,
            allocated_to_children_cpu_us: 0,
            settled_children_cpu_us: 0,
            allocated_to_children_memory_bytes: 0,
            allocated_to_children_pids: 0,
            max_wall_ms: req.max_wall_ms,
        };
        self.ledger
            .active_allocations
            .insert(req.job_id.clone(), alloc);
        self.insert_job_record(
            SupervisedJobRecord {
                job_id: req.job_id.clone(),
                parent_job_id: None,
                key: req.key.clone(),
                category: req.category,
                state: SupervisedJobState::Active,
                charged_cpu_us: 0,
                peak_memory_bytes: 0,
                wall_ms: 0,
                updated_unix_ms: now_unix_ms,
            },
            now_unix_ms,
        );
        self.ledger.owner_charges.jobs_launched =
            self.ledger.owner_charges.jobs_launched.saturating_add(1);
        self.store.save_ledger(&self.ledger)?;

        Ok(BudgetSliceToken {
            job_id: req.job_id.clone(),
            parent_job_id: None,
            category: req.category,
            cpu_budget_us: req.required_cpu_us,
            memory_limit_bytes: req.required_memory_bytes,
            storage_limit_bytes: req.required_storage_bytes,
            max_pids: req.required_pids,
            max_wall_ms: req.max_wall_ms,
        })
    }

    /// Carves a bounded **child slice** strictly from `parent_job_id`'s remaining allowance.
    ///
    /// Contract G invariant: a child receives a slice of its parent's remaining allowance,
    /// NEVER a fresh quota (`parent.remaining + parent.allocated_to_children == parent.initial`).
    pub fn allocate_child_slice(
        &mut self,
        parent_job_id: &str,
        child_req: &JobSliceRequest,
        now_unix_ms: u64,
    ) -> Result<BudgetSliceToken, MiningError> {
        child_req.validate()?;
        if !self.envelope.mining_enabled {
            let mut reasons = self.envelope.unavailable_reasons.clone();
            if reasons.is_empty() {
                reasons.push("mining_mode_disabled".into());
            }
            return Err(MiningError::HostUnsupported { reasons });
        }
        if let Some(hv) = &self.health_view {
            hv.require_mining_permitted()?;
        }
        if self
            .ledger
            .active_allocations
            .contains_key(&child_req.job_id)
        {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child job_id '{}' already active",
                child_req.job_id
            )));
        }
        let parent = self
            .ledger
            .active_allocations
            .get_mut(parent_job_id)
            .ok_or_else(|| {
                MiningError::InvalidSliceAllocation(format!(
                    "parent job '{parent_job_id}' is not active"
                ))
            })?;

        if child_req.required_cpu_us > parent.remaining_cpu_us {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {}us CPU exceeding parent '{}' remaining {}us (never grants fresh quota)",
                child_req.job_id, child_req.required_cpu_us, parent_job_id, parent.remaining_cpu_us
            )));
        }
        if child_req.required_memory_bytes > parent.remaining_memory_bytes {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {}B memory exceeding parent '{}' remaining {}B",
                child_req.job_id,
                child_req.required_memory_bytes,
                parent_job_id,
                parent.remaining_memory_bytes
            )));
        }
        if child_req.required_storage_bytes > parent.remaining_storage_bytes {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {}B storage exceeding parent '{}' remaining {}B",
                child_req.job_id,
                child_req.required_storage_bytes,
                parent_job_id,
                parent.remaining_storage_bytes
            )));
        }
        if child_req.required_io_read_bytes > parent.remaining_io_read_bytes {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {}B io_read exceeding parent '{}' remaining {}B",
                child_req.job_id,
                child_req.required_io_read_bytes,
                parent_job_id,
                parent.remaining_io_read_bytes
            )));
        }
        if child_req.required_io_write_bytes > parent.remaining_io_write_bytes {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {}B io_write exceeding parent '{}' remaining {}B",
                child_req.job_id,
                child_req.required_io_write_bytes,
                parent_job_id,
                parent.remaining_io_write_bytes
            )));
        }
        if child_req.required_network_bytes > parent.remaining_network_bytes {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {}B network exceeding parent '{}' remaining {}B",
                child_req.job_id,
                child_req.required_network_bytes,
                parent_job_id,
                parent.remaining_network_bytes
            )));
        }
        if child_req.required_accelerator_ms > parent.remaining_accelerator_ms {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {}ms accelerator exceeding parent '{}' remaining {}ms",
                child_req.job_id,
                child_req.required_accelerator_ms,
                parent_job_id,
                parent.remaining_accelerator_ms
            )));
        }
        if child_req.required_external_spend_microcents > parent.remaining_external_spend_microcents
        {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {} external_spend exceeding parent '{}' remaining {}",
                child_req.job_id,
                child_req.required_external_spend_microcents,
                parent_job_id,
                parent.remaining_external_spend_microcents
            )));
        }
        if child_req.required_pids > parent.remaining_pids {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{}' requests {} PIDs exceeding parent '{}' remaining {}",
                child_req.job_id, child_req.required_pids, parent_job_id, parent.remaining_pids
            )));
        }

        // Strict conservation: deduct child slice from parent immediately!
        parent.remaining_cpu_us -= child_req.required_cpu_us;
        parent.remaining_memory_bytes -= child_req.required_memory_bytes;
        parent.remaining_storage_bytes -= child_req.required_storage_bytes;
        parent.remaining_io_read_bytes -= child_req.required_io_read_bytes;
        parent.remaining_io_write_bytes -= child_req.required_io_write_bytes;
        parent.remaining_network_bytes -= child_req.required_network_bytes;
        parent.remaining_accelerator_ms -= child_req.required_accelerator_ms;
        parent.remaining_external_spend_microcents -= child_req.required_external_spend_microcents;
        parent.remaining_pids -= child_req.required_pids;
        parent.allocated_to_children_cpu_us = parent
            .allocated_to_children_cpu_us
            .saturating_add(child_req.required_cpu_us);
        parent.allocated_to_children_memory_bytes = parent
            .allocated_to_children_memory_bytes
            .saturating_add(child_req.required_memory_bytes);
        parent.allocated_to_children_pids = parent
            .allocated_to_children_pids
            .saturating_add(child_req.required_pids);

        let bounded_wall = child_req.max_wall_ms.min(parent.max_wall_ms);

        let child_alloc = JobBudgetAllocation {
            job_id: child_req.job_id.clone(),
            parent_job_id: Some(parent_job_id.to_string()),
            category: child_req.category,
            initial_cpu_us: child_req.required_cpu_us,
            remaining_cpu_us: child_req.required_cpu_us,
            initial_memory_bytes: child_req.required_memory_bytes,
            remaining_memory_bytes: child_req.required_memory_bytes,
            initial_storage_bytes: child_req.required_storage_bytes,
            remaining_storage_bytes: child_req.required_storage_bytes,
            initial_io_read_bytes: child_req.required_io_read_bytes,
            remaining_io_read_bytes: child_req.required_io_read_bytes,
            initial_io_write_bytes: child_req.required_io_write_bytes,
            remaining_io_write_bytes: child_req.required_io_write_bytes,
            initial_network_bytes: child_req.required_network_bytes,
            remaining_network_bytes: child_req.required_network_bytes,
            initial_accelerator_ms: child_req.required_accelerator_ms,
            remaining_accelerator_ms: child_req.required_accelerator_ms,
            initial_external_spend_microcents: child_req.required_external_spend_microcents,
            remaining_external_spend_microcents: child_req.required_external_spend_microcents,
            initial_pids: child_req.required_pids,
            remaining_pids: child_req.required_pids,
            allocated_to_children_cpu_us: 0,
            settled_children_cpu_us: 0,
            allocated_to_children_memory_bytes: 0,
            allocated_to_children_pids: 0,
            max_wall_ms: bounded_wall,
        };
        self.ledger
            .active_allocations
            .insert(child_req.job_id.clone(), child_alloc);
        self.insert_job_record(
            SupervisedJobRecord {
                job_id: child_req.job_id.clone(),
                parent_job_id: Some(parent_job_id.to_string()),
                key: child_req.key.clone(),
                category: child_req.category,
                state: SupervisedJobState::Active,
                charged_cpu_us: 0,
                peak_memory_bytes: 0,
                wall_ms: 0,
                updated_unix_ms: now_unix_ms,
            },
            now_unix_ms,
        );
        self.ledger.owner_charges.jobs_launched =
            self.ledger.owner_charges.jobs_launched.saturating_add(1);
        self.store.save_ledger(&self.ledger)?;

        Ok(BudgetSliceToken {
            job_id: child_req.job_id.clone(),
            parent_job_id: Some(parent_job_id.to_string()),
            category: child_req.category,
            cpu_budget_us: child_req.required_cpu_us,
            memory_limit_bytes: child_req.required_memory_bytes,
            storage_limit_bytes: child_req.required_storage_bytes,
            max_pids: child_req.required_pids,
            max_wall_ms: bounded_wall,
        })
    }

    /// Settles an active job slice upon completion or termination, permanently charging actual
    /// usage to `owner_charges` and `category_charges` and returning unspent headroom to parent.
    pub fn settle_job_slice(
        &mut self,
        job_id: &str,
        state: SupervisedJobState,
        actual_charge: ResourceChargeTotals,
        now_unix_ms: u64,
    ) -> Result<(), MiningError> {
        // Ensure no child allocations remain dangling under this parent.
        let has_active_children = self
            .ledger
            .active_allocations
            .values()
            .any(|a| a.parent_job_id.as_deref() == Some(job_id));
        if has_active_children {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "cannot settle parent job '{job_id}' while nested child slices remain active"
            )));
        }

        let alloc = self
            .ledger
            .active_allocations
            .remove(job_id)
            .ok_or_else(|| {
                MiningError::InvalidSliceAllocation(format!("job '{job_id}' is not active"))
            })?;

        if let Some(parent_id) = &alloc.parent_job_id
            && let Some(parent) = self.ledger.active_allocations.get_mut(parent_id)
        {
            // Return ONLY unused subtree CPU to parent: include both this child's own spend AND
            // all settled descendant spend (`alloc.settled_children_cpu_us`) so depth >= 2 trees
            // (`R -> C -> G`) can NEVER refund grandchild spend back to `R`!
            let total_subtree_spent = actual_charge
                .cpu_us
                .saturating_add(alloc.settled_children_cpu_us);
            let spent_within_slice = total_subtree_spent.min(alloc.initial_cpu_us);
            let unused_cpu = alloc.initial_cpu_us.saturating_sub(spent_within_slice);
            parent.remaining_cpu_us = parent.remaining_cpu_us.saturating_add(unused_cpu);
            parent.settled_children_cpu_us = parent
                .settled_children_cpu_us
                .saturating_add(spent_within_slice);
            parent.remaining_memory_bytes = parent
                .remaining_memory_bytes
                .saturating_add(alloc.initial_memory_bytes);
            parent.remaining_storage_bytes = parent
                .remaining_storage_bytes
                .saturating_add(alloc.initial_storage_bytes);
            parent.remaining_io_read_bytes = parent
                .remaining_io_read_bytes
                .saturating_add(alloc.initial_io_read_bytes);
            parent.remaining_io_write_bytes = parent
                .remaining_io_write_bytes
                .saturating_add(alloc.initial_io_write_bytes);
            parent.remaining_network_bytes = parent
                .remaining_network_bytes
                .saturating_add(alloc.initial_network_bytes);
            parent.remaining_accelerator_ms = parent
                .remaining_accelerator_ms
                .saturating_add(alloc.initial_accelerator_ms);
            parent.remaining_external_spend_microcents = parent
                .remaining_external_spend_microcents
                .saturating_add(alloc.initial_external_spend_microcents);
            parent.remaining_pids = parent.remaining_pids.saturating_add(alloc.initial_pids);
            parent.allocated_to_children_cpu_us = parent
                .allocated_to_children_cpu_us
                .saturating_sub(alloc.initial_cpu_us);
            parent.allocated_to_children_memory_bytes = parent
                .allocated_to_children_memory_bytes
                .saturating_sub(alloc.initial_memory_bytes);
            parent.allocated_to_children_pids = parent
                .allocated_to_children_pids
                .saturating_sub(alloc.initial_pids);
        }

        self.ledger.owner_charges.add_assign(&actual_charge);
        self.ledger
            .category_charges
            .entry(alloc.category)
            .or_default()
            .add_assign(&actual_charge);
        if matches!(
            state,
            SupervisedJobState::Failed
                | SupervisedJobState::KilledOom
                | SupervisedJobState::KilledBudget
                | SupervisedJobState::KilledHealth
                | SupervisedJobState::CrashReconciled
        ) {
            let failed_entry = ResourceChargeTotals {
                cpu_us: actual_charge.cpu_us,
                failed_work_cpu_us: actual_charge.cpu_us,
                retries_charged: 1,
                ..ResourceChargeTotals::default()
            };
            self.ledger
                .category_charges
                .entry(ChargeCategory::RetryAndFailedWork)
                .or_default()
                .add_assign(&failed_entry);
            self.ledger.owner_charges.failed_work_cpu_us = self
                .ledger
                .owner_charges
                .failed_work_cpu_us
                .saturating_add(actual_charge.cpu_us);
        }

        if let Some(rec) = self.ledger.job_records.get_mut(job_id) {
            rec.state = state;
            rec.charged_cpu_us = actual_charge.cpu_us;
            rec.peak_memory_bytes = actual_charge.peak_memory_bytes;
            rec.wall_ms = actual_charge.wall_ms;
            rec.updated_unix_ms = now_unix_ms;
        }
        self.ledger.last_accounting_update_unix_ms = now_unix_ms;
        self.store.save_ledger(&self.ledger)
    }

    /// Spawns a real OS process tree for an approved [`BudgetSliceToken`] inside the host's
    /// cgroup v2 slice (or ceiling-only process group fallback).
    ///
    /// Fail-closed: NEVER launches any process if `!envelope.mining_enabled` or if
    /// [`MinerHealthView`] blocks mining.
    pub fn spawn_supervised_process(
        &self,
        token: &BudgetSliceToken,
        cmd_spec: &HostCommandSpec,
    ) -> Result<HostJobHandle, MiningError> {
        if !self.envelope.mining_enabled {
            let mut reasons = self.envelope.unavailable_reasons.clone();
            if reasons.is_empty() {
                reasons.push("mining_mode_disabled".into());
            }
            return Err(MiningError::HostUnsupported { reasons });
        }
        if let Some(hv) = &self.health_view {
            hv.require_mining_permitted()?;
        }
        let alloc = self
            .ledger
            .active_allocations
            .get(&token.job_id)
            .ok_or_else(|| {
                MiningError::InvalidSliceAllocation(format!(
                    "job '{}' has no active supervisor slice allocation",
                    token.job_id
                ))
            })?;
        let backend =
            self.envelope
                .enforcement_backend
                .ok_or_else(|| MiningError::HostUnsupported {
                    reasons: self.envelope.unavailable_reasons.clone(),
                })?;
        let eff = self.envelope.effective_limits;
        let launch_limits = HostJobLaunchLimits {
            cpu_quota_us: eff.cpu_ceiling_us_per_period,
            cpu_period_us: eff.quota_period_us,
            burst_cap_us: eff.burst_cap_us,
            memory_limit_bytes: alloc
                .remaining_memory_bytes
                .min(token.memory_limit_bytes)
                .min(eff.memory_limit_bytes),
            storage_limit_bytes: alloc
                .remaining_storage_bytes
                .min(token.storage_limit_bytes)
                .min(eff.storage_limit_bytes),
            max_pids: alloc
                .remaining_pids
                .min(token.max_pids)
                .min(eff.max_pids)
                .max(2),
            allocation_kind: self.envelope.allocation_kind,
        };
        HostJobHandle::spawn(
            token.job_id.clone(),
            backend,
            self.parent_slice.as_ref(),
            launch_limits,
            cmd_spec,
        )
    }

    /// Allocates, launches, actively supervises (enforcing CPU slice budget, OOM/memory limit,
    /// wall timeout, and independent health controller pause/resume/drain), and atomically
    /// settles a real OS process tree!
    pub fn run_supervised_job_to_completion(
        &mut self,
        req: &JobSliceRequest,
        cmd_spec: &HostCommandSpec,
        now_unix_ms: u64,
    ) -> Result<SupervisedExecutionOutcome, MiningError> {
        let token = self.allocate_root_job_slice(req, now_unix_ms)?;
        let handle = match self.spawn_supervised_process(&token, cmd_spec) {
            Ok(h) => h,
            Err(err) => {
                let _ = self.settle_job_slice(
                    &token.job_id,
                    SupervisedJobState::Refused,
                    ResourceChargeTotals::default(),
                    now_unix_ms,
                );
                return Err(err);
            }
        };
        self.supervise_handle_to_completion(token, handle, now_unix_ms)
    }

    /// Runs the active OS supervision loop on an already-spawned [`HostJobHandle`] and settles
    /// its real measured charges atomically to disk.
    pub fn supervise_handle_to_completion(
        &mut self,
        token: BudgetSliceToken,
        mut handle: HostJobHandle,
        started_unix_ms: u64,
    ) -> Result<SupervisedExecutionOutcome, MiningError> {
        let start = Instant::now();
        let max_wall = Duration::from_millis(token.max_wall_ms);
        let max_drain_ms = self.policy.health_thresholds.max_inflight_drain_ms;
        let mut paused_by_health_count = 0u64;
        let mut paused_since: Option<Instant> = None;
        let mut final_state = SupervisedJobState::Completed;

        let termination = loop {
            match handle.try_status()? {
                HostJobStatus::Exited { .. } => {
                    let rep = handle.finish_reaped()?;
                    if rep.oom_killed {
                        final_state = SupervisedJobState::KilledOom;
                    } else if rep.exit_code != Some(0)
                        || rep.signal.is_some()
                        || rep.escalated_to_kill
                    {
                        final_state = SupervisedJobState::Failed;
                    }
                    break rep;
                }
                HostJobStatus::Running | HostJobStatus::Frozen => {}
            }

            // 1. Check independent foreground health controller!
            if let Some(hv) = &self.health_view {
                let dec = hv.current_decision();
                match dec.state {
                    ControllerState::EmergencyStopped { .. } => {
                        final_state = SupervisedJobState::KilledHealth;
                        break handle.terminate_graceful(dec.max_inflight_drain_ms)?;
                    }
                    ControllerState::Paused { .. } => {
                        if !handle.is_frozen() {
                            let _ = handle.pause()?;
                            paused_by_health_count = paused_by_health_count.saturating_add(1);
                            paused_since = Some(Instant::now());
                        }
                        if dec.must_drain_inflight
                            && let Some(since) = paused_since
                        {
                            // Bound TOTAL pause + drain elapsed time strictly to `max_inflight_drain_ms`.
                            let elapsed_ms =
                                u64::try_from(since.elapsed().as_millis()).unwrap_or(u64::MAX);
                            let pause_grace_ms = dec.max_inflight_drain_ms / 2;
                            if elapsed_ms >= dec.max_inflight_drain_ms {
                                final_state = SupervisedJobState::KilledHealth;
                                break handle.force_kill()?;
                            } else if elapsed_ms >= pause_grace_ms {
                                let rem_drain_ms =
                                    dec.max_inflight_drain_ms.saturating_sub(elapsed_ms).max(1);
                                final_state = SupervisedJobState::KilledHealth;
                                break handle.terminate_graceful(rem_drain_ms)?;
                            }
                        }
                    }
                    ControllerState::Active | ControllerState::Shedding { .. } => {
                        if handle.is_frozen() {
                            let _ = handle.resume()?;
                        }
                        paused_since = None;
                    }
                }
            }

            // 2. Enforce LIVE remaining job CPU slice budget (never stale `token.cpu_budget_us`
            //    when a parent carved slices for children!).
            let live_cpu_budget_us = self
                .ledger
                .active_allocations
                .get(&token.job_id)
                .map(|a| a.remaining_cpu_us)
                .unwrap_or(0);
            let cpu_us = handle.observed_cpu_us();
            if cpu_us > live_cpu_budget_us {
                final_state = SupervisedJobState::KilledBudget;
                break handle.terminate_graceful(max_drain_ms.min(250))?;
            }

            // 3. Enforce hard job memory limit (defense in depth alongside kernel memory.max):
            //    under CgroupV2Systemd compares kernel cgroup memory (NOT /proc VmRSS) and
            //    invokes `force_kill_oom()` so `oom_killed == true` consistently.
            let live_mem_limit_bytes = self
                .ledger
                .active_allocations
                .get(&token.job_id)
                .map(|a| a.remaining_memory_bytes)
                .unwrap_or(0)
                .min(token.memory_limit_bytes);
            let mem_bytes = handle.observed_enforced_memory_bytes();
            if mem_bytes > live_mem_limit_bytes {
                final_state = SupervisedJobState::KilledOom;
                break handle.force_kill_oom()?;
            }

            // 4. Enforce hard wall-time bound!
            if start.elapsed() >= max_wall {
                final_state = SupervisedJobState::KilledBudget;
                break handle.terminate_graceful(max_drain_ms.min(250))?;
            }

            thread::sleep(Duration::from_millis(10));
        };

        let wall_ms = u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);
        let settled_unix_ms = started_unix_ms.saturating_add(wall_ms);
        let parent_slice_counters = self
            .parent_slice
            .as_ref()
            .and_then(|s| s.read_aggregate_counters().ok());

        let charge = ResourceChargeTotals {
            cpu_us: termination.final_cpu_us,
            wall_ms,
            peak_memory_bytes: termination.peak_memory_bytes,
            storage_bytes: 0,
            io_read_bytes: termination.io_read_bytes,
            io_write_bytes: termination.io_write_bytes,
            network_bytes: 0,
            accelerator_ms: 0,
            external_spend_microcents: 0,
            energy_millijoules: 0,
            jobs_launched: 0,
            jobs_completed: u64::from(final_state == SupervisedJobState::Completed),
            jobs_killed_oom: u64::from(final_state == SupervisedJobState::KilledOom),
            jobs_killed_budget: u64::from(final_state == SupervisedJobState::KilledBudget),
            jobs_killed_health: u64::from(final_state == SupervisedJobState::KilledHealth),
            jobs_refused: 0,
            jobs_queued: 0,
            jobs_offloaded: 0,
            retries_charged: 0,
            failed_work_cpu_us: 0,
        };
        self.settle_job_slice(&token.job_id, final_state, charge, settled_unix_ms)?;

        Ok(SupervisedExecutionOutcome {
            job_id: token.job_id,
            state: final_state,
            termination,
            wall_ms,
            paused_by_health_count,
            parent_slice_counters,
        })
    }

    fn handle_oversized_job(
        &mut self,
        req: &JobSliceRequest,
        now_unix_ms: u64,
    ) -> Result<BudgetSliceToken, MiningError> {
        let eff = self.envelope.effective_limits;
        match &self.policy.oversized_job_policy {
            OversizedJobPolicy::Queue => {
                if self.ledger.pending_queue.len() >= eff.max_pending_jobs as usize {
                    self.ledger.owner_charges.jobs_refused =
                        self.ledger.owner_charges.jobs_refused.saturating_add(1);
                    self.store.save_ledger(&self.ledger)?;
                    return Err(MiningError::JobExceedsLocalAllocation {
                        job_id: req.job_id.clone(),
                        disposition: OversizedJobDisposition::Refused,
                        detail: format!(
                            "oversized job cannot be queued: pending queue full ({}/{})",
                            self.ledger.pending_queue.len(),
                            eff.max_pending_jobs
                        ),
                    });
                }
                self.ledger.pending_queue.push(req.job_id.clone());
                self.ledger.owner_charges.jobs_queued =
                    self.ledger.owner_charges.jobs_queued.saturating_add(1);
                self.insert_job_record(
                    SupervisedJobRecord {
                        job_id: req.job_id.clone(),
                        parent_job_id: None,
                        key: req.key.clone(),
                        category: req.category,
                        state: SupervisedJobState::Queued,
                        charged_cpu_us: 0,
                        peak_memory_bytes: 0,
                        wall_ms: 0,
                        updated_unix_ms: now_unix_ms,
                    },
                    now_unix_ms,
                );
                self.store.save_ledger(&self.ledger)?;
                Err(MiningError::JobExceedsLocalAllocation {
                    job_id: req.job_id.clone(),
                    disposition: OversizedJobDisposition::Queued,
                    detail: format!(
                        "job '{}' exceeds local envelope (req_mem={} > limit={}); queued without weakening 6-kernel quorum",
                        req.job_id, req.required_memory_bytes, eff.memory_limit_bytes
                    ),
                })
            }
            OversizedJobPolicy::OffloadToAuthorizedPool {
                pool_id,
                separate_budget_cpu_us,
                separate_budget_memory_bytes,
                transport_overhead_cpu_us,
            } => {
                let pool_id = pool_id.clone();
                let separate_budget_cpu_us = *separate_budget_cpu_us;
                let separate_budget_memory_bytes = *separate_budget_memory_bytes;
                let transport_overhead_cpu_us = *transport_overhead_cpu_us;

                let total_pool_cpu_opt = req.required_cpu_us.checked_add(transport_overhead_cpu_us);
                let pool_exceeded = match total_pool_cpu_opt {
                    None => true,
                    Some(total_pool_cpu) => {
                        u128::from(self.ledger.offloaded_pool_cpu_us) + u128::from(total_pool_cpu)
                            > u128::from(separate_budget_cpu_us)
                    }
                };
                if pool_exceeded || req.required_memory_bytes > separate_budget_memory_bytes {
                    self.ledger.owner_charges.jobs_refused =
                        self.ledger.owner_charges.jobs_refused.saturating_add(1);
                    self.insert_job_record(
                        SupervisedJobRecord {
                            job_id: req.job_id.clone(),
                            parent_job_id: None,
                            key: req.key.clone(),
                            category: req.category,
                            state: SupervisedJobState::Refused,
                            charged_cpu_us: 0,
                            peak_memory_bytes: 0,
                            wall_ms: 0,
                            updated_unix_ms: now_unix_ms,
                        },
                        now_unix_ms,
                    );
                    self.store.save_ledger(&self.ledger)?;
                    return Err(MiningError::JobExceedsLocalAllocation {
                        job_id: req.job_id.clone(),
                        disposition: OversizedJobDisposition::Refused,
                        detail: format!(
                            "job '{}' exceeds authorized offload pool '{pool_id}' cumulative separate budget ({}us used / {}us cap)",
                            req.job_id, self.ledger.offloaded_pool_cpu_us, separate_budget_cpu_us
                        ),
                    });
                }

                // Check local transport overhead against remaining owner window CPU budget!
                let rem_owner_window = self.remaining_window_cpu_us();
                if transport_overhead_cpu_us > rem_owner_window {
                    self.ledger.owner_charges.jobs_refused =
                        self.ledger.owner_charges.jobs_refused.saturating_add(1);
                    self.insert_job_record(
                        SupervisedJobRecord {
                            job_id: req.job_id.clone(),
                            parent_job_id: None,
                            key: req.key.clone(),
                            category: req.category,
                            state: SupervisedJobState::Refused,
                            charged_cpu_us: 0,
                            peak_memory_bytes: 0,
                            wall_ms: 0,
                            updated_unix_ms: now_unix_ms,
                        },
                        now_unix_ms,
                    );
                    self.store.save_ledger(&self.ledger)?;
                    return Err(MiningError::JobExceedsLocalAllocation {
                        job_id: req.job_id.clone(),
                        disposition: OversizedJobDisposition::Refused,
                        detail: format!(
                            "job '{}' offload transport overhead {}us exceeds remaining local owner window {}us",
                            req.job_id, transport_overhead_cpu_us, rem_owner_window
                        ),
                    });
                }

                let total_pool_cpu = total_pool_cpu_opt.expect("checked_add succeeded above");
                // Contract G: persist cumulative separate pool usage AND price the independent
                // verification pool + transport into owner's total!
                self.ledger.offloaded_pool_cpu_us = self
                    .ledger
                    .offloaded_pool_cpu_us
                    .saturating_add(total_pool_cpu);
                self.ledger.offloaded_remote_cpu_us = self
                    .ledger
                    .offloaded_remote_cpu_us
                    .saturating_add(req.required_cpu_us);
                let offload_charge = ResourceChargeTotals {
                    cpu_us: total_pool_cpu,
                    jobs_offloaded: 1,
                    ..ResourceChargeTotals::default()
                };
                self.ledger.owner_charges.add_assign(&offload_charge);
                self.ledger
                    .category_charges
                    .entry(req.category)
                    .or_default()
                    .add_assign(&offload_charge);
                self.insert_job_record(
                    SupervisedJobRecord {
                        job_id: req.job_id.clone(),
                        parent_job_id: None,
                        key: req.key.clone(),
                        category: req.category,
                        state: SupervisedJobState::Offloaded,
                        charged_cpu_us: total_pool_cpu,
                        peak_memory_bytes: req.required_memory_bytes,
                        wall_ms: 0,
                        updated_unix_ms: now_unix_ms,
                    },
                    now_unix_ms,
                );
                self.store.save_ledger(&self.ledger)?;
                Err(MiningError::JobExceedsLocalAllocation {
                    job_id: req.job_id.clone(),
                    disposition: OversizedJobDisposition::OffloadedToPool(pool_id.clone()),
                    detail: format!(
                        "job '{}' routed to separately budgeted authorized pool '{pool_id}' (charged {}us incl. {}us transport; pool total {}us/{}us; 6-kernel quorum preserved)",
                        req.job_id,
                        total_pool_cpu,
                        transport_overhead_cpu_us,
                        self.ledger.offloaded_pool_cpu_us,
                        separate_budget_cpu_us
                    ),
                })
            }
            OversizedJobPolicy::Refuse => {
                self.ledger.owner_charges.jobs_refused =
                    self.ledger.owner_charges.jobs_refused.saturating_add(1);
                self.insert_job_record(
                    SupervisedJobRecord {
                        job_id: req.job_id.clone(),
                        parent_job_id: None,
                        key: req.key.clone(),
                        category: req.category,
                        state: SupervisedJobState::Refused,
                        charged_cpu_us: 0,
                        peak_memory_bytes: 0,
                        wall_ms: 0,
                        updated_unix_ms: now_unix_ms,
                    },
                    now_unix_ms,
                );
                self.store.save_ledger(&self.ledger)?;
                Err(MiningError::JobExceedsLocalAllocation {
                    job_id: req.job_id.clone(),
                    disposition: OversizedJobDisposition::Refused,
                    detail: format!(
                        "job '{}' exceeds local allocation and policy is refuse (6-kernel quorum never weakened)",
                        req.job_id
                    ),
                })
            }
        }
    }

    fn insert_job_record(&mut self, rec: SupervisedJobRecord, now_unix_ms: u64) {
        if self.ledger.job_records.len() >= MAX_PERSISTED_JOB_RECORDS
            && !self.ledger.job_records.contains_key(&rec.job_id)
            && let Some(oldest_key) = self
                .ledger
                .job_records
                .iter()
                .filter(|(_, r)| r.state != SupervisedJobState::Active)
                .min_by_key(|(_, r)| r.updated_unix_ms)
                .map(|(k, _)| k.clone())
        {
            self.ledger.job_records.remove(&oldest_key);
        }
        self.ledger.job_records.insert(rec.job_id.clone(), rec);
        self.ledger.last_accounting_update_unix_ms = now_unix_ms;
    }

    /// Utility helper exposing recorded enforcement latencies from a completed job handle.
    pub fn last_latency_summary(rep: &TerminationReport) -> EnforcementLatencyRecord {
        rep.latencies
    }
}
