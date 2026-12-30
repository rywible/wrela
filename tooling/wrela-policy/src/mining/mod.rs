//! Tier 2A production mining resource supervisor, deployment policy envelope resolver,
//! real Linux host OS enforcement (`AU-M1`), expected marginal-return payback allocator,
//! and independent foreground health & stop controller (`AU-M3`), implementing Design
//! Contract G from `docs/ARCHITECTURAL_UNIFICATION_PLAN.md`.
//!
//! Hard trust-boundary invariants:
//! - Strictly Tier 2A (zero Tier 0A/0B/1 dependencies or edits; excluded from `CoreKernelId`).
//! - `#![forbid(unsafe_code)]` and zero third-party crates (`std` + `wrela-admit` only).
//! - Zero IEEE-754 floats in deterministic policy, payback, percentile, or accounting math
//!   (exact `u64`/`u128`/`i128` fixed-point basis-point arithmetic only).
//! - All persistent mining ledger & accounting state lives strictly OUTSIDE `.cas/`,
//!   enforced via `reject_path_overlapping_cas` and atomic write + `fsync` + dir `fsync`.
//! - The 6-kernel sandboxed admission quorum can NEVER be weakened to fit a local quota.
//! - The foreground health & stop controller sits strictly outside miner authority: a miner
//!   can read its decision via [`MinerHealthView`] but cannot weaken thresholds, disable
//!   checks, or clear an emergency stop latch.

pub mod allocator;
pub mod health_controller;
pub mod host_controls;
pub mod policy;
pub mod supervisor;

pub use allocator::{
    AllocatorConfig, BackoffConfig, BackoffState, CandidateJobProposal, ExpectedPaybackEstimate,
    ExplorationReserveConfig, HierarchicalBudgetPool, InvestmentClass, MultiAxisCostReport,
    PaybackComparisonReport, PaybackJobRecord, PaybackLedger, PaybackScheduler, PaybackUnit,
    SAVING_ATTRIBUTION_SCHEMA_VERSION, SPENDING_LIMIT_DOMAIN, SavingBeneficiary, SavingCreditShare,
    SavingsAttributionLedger, ScheduleDecision, ScheduledJobGrant, SignedSpendingLimit,
    SkippedJobReason, WorkloadDemandMap,
};
pub use health_controller::{
    ControllerDecision, ControllerState, ForegroundHealthSample, HealthController,
    HealthControllerSnapshot, MinerHealthView, OPERATOR_AUTHORITY_DOMAIN, OperatorAuthority,
    PauseReason,
};
pub use host_controls::{
    CgroupCounters, EnforcementLatencyRecord, HostCommandSpec, HostHardwareSnapshot, HostJobHandle,
    HostJobStatus, ParentCgroupSlice, ProcTreeMetrics, TerminationReport, probe_host_capabilities,
    probe_host_hardware, read_cgroup_counters, sample_descendant_tree_proc,
};
pub use policy::{
    AllocationKind, EffectiveLimits, EnforcementBackend, HealthThresholdPolicy,
    HostAllocationContext, HostControlCapabilities, IndependentResourceBounds,
    MINING_POLICY_DOMAIN, MINING_POLICY_SCHEMA_KIND, MINING_POLICY_SCHEMA_VERSION, MiningMode,
    MiningObjective, MiningObjectiveMetric, MiningPolicy, OversizedJobDisposition,
    OversizedJobPolicy, ProfileScope, PromotionPolicy, REQUIRED_CHECKER_QUORUM, RequestedLimits,
    ResolvedMiningEnvelope, ResourceUnitConversion, resolve_mining_envelope,
};
pub use supervisor::{
    BudgetSliceToken, ChargeCategory, JobBudgetAllocation, JobKey, JobSliceRequest,
    MINING_LEDGER_MANIFEST_TYPE, MINING_LEDGER_SCHEMA_KIND, MINING_LEDGER_SCHEMA_VERSION,
    MiningLedgerStore, MiningSupervisor, PersistedMiningLedger, ResourceChargeTotals,
    SupervisedExecutionOutcome, SupervisedJobRecord, SupervisedJobState,
};

use std::fmt;

/// Unified error type for Tier 2A production mining policy parsing, host qualification,
/// OS-level resource enforcement, payback allocation, and independent health control.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MiningError {
    InvalidPolicy(String),
    HostUnsupported {
        reasons: Vec<String>,
    },
    CasPathOverlap(String),
    StorageIo(String),
    CorruptLedgerState(String),
    BudgetExhausted {
        owner_id: String,
        axis: String,
        detail: String,
    },
    JobExceedsLocalAllocation {
        job_id: String,
        disposition: OversizedJobDisposition,
        detail: String,
    },
    QuorumWeakeningForbidden(String),
    HealthControllerBlocked {
        state: String,
        reason: String,
    },
    AuthorityViolation(String),
    InvalidSliceAllocation(String),
    ProcessControlFailed(String),
    AccountingError(String),
    InvalidConfig(String),
}

impl fmt::Display for MiningError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPolicy(msg) => write!(f, "invalid mining policy: {msg}"),
            Self::HostUnsupported { reasons } => {
                write!(
                    f,
                    "host cannot enforce mining policy (mining remains OFF): {}",
                    reasons.join(", ")
                )
            }
            Self::CasPathOverlap(msg) => {
                write!(f, "mining operational path overlaps verified .cas/: {msg}")
            }
            Self::StorageIo(msg) => write!(f, "mining ledger storage I/O error: {msg}"),
            Self::CorruptLedgerState(msg) => write!(f, "corrupt mining ledger state: {msg}"),
            Self::BudgetExhausted {
                owner_id,
                axis,
                detail,
            } => write!(
                f,
                "mining budget exhausted for owner '{owner_id}' on axis '{axis}': {detail}"
            ),
            Self::JobExceedsLocalAllocation {
                job_id,
                disposition,
                detail,
            } => write!(
                f,
                "mining job '{job_id}' exceeds local allocation (disposition={}): {detail}",
                disposition.as_str()
            ),
            Self::QuorumWeakeningForbidden(msg) => {
                write!(f, "weakening 6-kernel admission quorum is forbidden: {msg}")
            }
            Self::HealthControllerBlocked { state, reason } => write!(
                f,
                "independent health controller blocks mining (state={state}): {reason}"
            ),
            Self::AuthorityViolation(msg) => {
                write!(f, "mining authority boundary violation: {msg}")
            }
            Self::InvalidSliceAllocation(msg) => {
                write!(f, "invalid hierarchical job slice allocation: {msg}")
            }
            Self::ProcessControlFailed(msg) => write!(f, "host process control failed: {msg}"),
            Self::AccountingError(msg) => write!(f, "mining accounting error: {msg}"),
            Self::InvalidConfig(msg) => write!(f, "invalid mining configuration: {msg}"),
        }
    }
}

impl std::error::Error for MiningError {}

pub(crate) fn validate_bounded_mining_id(value: &str, label: &str) -> Result<(), MiningError> {
    if value.is_empty() || value.len() > 128 {
        return Err(MiningError::InvalidPolicy(format!(
            "{label} length {} outside valid range 1..=128",
            value.len()
        )));
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':' | b'/'))
    {
        return Err(MiningError::InvalidPolicy(format!(
            "{label} '{value}' contains disallowed characters"
        )));
    }
    Ok(())
}

pub(crate) fn check_allowed_keys(
    val: &wrela_admit::json::JsonValue,
    allowed: &[&str],
    ctx: &str,
) -> Result<(), MiningError> {
    let entries = val
        .as_object()
        .ok_or_else(|| MiningError::InvalidPolicy(format!("{ctx} must be a JSON object")))?;
    for (k, _) in entries {
        if !allowed.contains(&k.as_str()) {
            return Err(MiningError::InvalidPolicy(format!(
                "unknown field '{k}' in {ctx} (fail-closed)"
            )));
        }
    }
    Ok(())
}
