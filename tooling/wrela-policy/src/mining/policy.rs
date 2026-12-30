//! Deployment mining policy parser (`JSON` and Contract G `mining { ... }` DSL)
//! and fail-closed host envelope resolver (`AU-M1`).
//!
//! Enforces Design Contract G invariants:
//! - CPU share percentages resolve strictly against **allocated service capacity**
//!   (`allocated_service_millicores`), NEVER against the host's advertised core count.
//!   Example: 5% (`500` bps) of 8 allocated vCPUs (`8_000` millicores) per `1_000 ms`
//!   period resolves to `400_000 us / 1_000_000 us` (`400 ms/s` aggregate across ALL
//!   miners and descendants), NOT 5% per process and NOT 5% of a 32-vCPU host!
//! - Distinguishes an actual dedicated **reservation** (`MiningMode::Reserved`) from
//!   an opportunistic **ceiling** (`MiningMode::IdleOnly`).
//! - Admits a `Reserved` configuration ONLY when the host has sufficient unallocated
//!   headroom above foreground guaranteed capacity AND kernel cgroup v2 controls to
//!   enforce it without silently taking foreground headroom.
//! - Bounds resident memory, storage, I/O, network, pending jobs, PIDs, accelerator
//!   time, and external spend independently.
//! - Exposes `requested_limits`, `effective_limits`, and exact `unavailable_reasons`.
//!   When unsupported, keeps serving running with mining OFF (`mining_enabled == false`).
//! - Refuses any policy attempting to weaken the 6-kernel sandboxed admission quorum.

use std::collections::BTreeSet;

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, Hasher};

use crate::mining::{MiningError, check_allowed_keys, validate_bounded_mining_id};

pub const MINING_POLICY_SCHEMA_KIND: &str = "wrela.mining.policy";
pub const MINING_POLICY_SCHEMA_VERSION: u64 = 1;
pub const MINING_POLICY_DOMAIN: &str = "wrela.mining.policy.v1";

/// Mandatory production 6-kernel sandboxed admission quorum (never weakened to fit a budget).
pub const REQUIRED_CHECKER_QUORUM: u8 = 6;

/// Basis-point denominator (`10_000` bps = 100.00%).
pub const BPS_SCALE: u32 = 10_000;

/// Minimum and maximum CPU quota period in milliseconds (`10 ms ..= 10_000 ms`).
pub const MIN_QUOTA_PERIOD_MS: u64 = 10;
pub const MAX_QUOTA_PERIOD_MS: u64 = 10_000;

/// Declared enforcement granularity for Linux cgroup v2 kernel CFS quota enforcement (50 ms).
pub const CGROUP_V2_ENFORCEMENT_GRANULARITY_US: u64 = 50_000;

/// Declared enforcement granularity for process-group polling fallback (150 ms).
pub const PROC_GROUP_ENFORCEMENT_GRANULARITY_US: u64 = 150_000;

/// Opt-in production mining mode (Contract G).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum MiningMode {
    Disabled,
    Reserved,
    IdleOnly,
}

impl MiningMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::Reserved => "reserved",
            Self::IdleOnly => "idle_only",
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, MiningError> {
        match s.trim() {
            "disabled" => Ok(Self::Disabled),
            "reserved" => Ok(Self::Reserved),
            "idle_only" | "idle-only" => Ok(Self::IdleOnly),
            other => Err(MiningError::InvalidPolicy(format!(
                "unsupported mining mode '{other}' (expected disabled|reserved|idle_only)"
            ))),
        }
    }
}

/// Distinguishes dedicated reservation vs opportunistic ceiling vs disabled.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocationKind {
    Disabled,
    DedicatedReservation,
    OpportunisticCeiling,
}

impl AllocationKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::DedicatedReservation => "dedicated_reservation",
            Self::OpportunisticCeiling => "opportunistic_ceiling",
        }
    }
}

/// Enforcement backend selected during host qualification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnforcementBackend {
    /// Real Linux cgroup v2 (`cpu` + `memory` + `pids` + `cgroup.freeze`/`cgroup.kill`)
    /// via `systemd-run --user --scope` + runtime parent slice + `/proc` tree cross-check.
    CgroupV2Systemd,
    /// Ceiling-only fallback via `setsid` + `prlimit` + `/proc` descendant metering +
    /// `SIGSTOP`/`SIGCONT`/`SIGTERM`/`SIGKILL` (only allowed for `IdleOnly` if opted in).
    ProcessGroupMetered,
}

impl EnforcementBackend {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CgroupV2Systemd => "cgroup_v2_systemd",
            Self::ProcessGroupMetered => "process_group_metered",
        }
    }

    pub const fn granularity_us(self) -> u64 {
        match self {
            Self::CgroupV2Systemd => CGROUP_V2_ENFORCEMENT_GRANULARITY_US,
            Self::ProcessGroupMetered => PROC_GROUP_ENFORCEMENT_GRANULARITY_US,
        }
    }
}

/// Opt-in production profile input scope (default: `Disabled`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProfileScope {
    Disabled,
    LocalPublicAggregates,
}

impl ProfileScope {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::LocalPublicAggregates => "local_public_aggregates",
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, MiningError> {
        match s.trim() {
            "disabled" | "none" => Ok(Self::Disabled),
            "local_public_aggregates" => Ok(Self::LocalPublicAggregates),
            other => Err(MiningError::InvalidPolicy(format!(
                "unsupported profile scope '{other}' (expected disabled|local_public_aggregates)"
            ))),
        }
    }
}

/// Promotion authority rule declared in mining policy (mining NEVER self-activates).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PromotionPolicy {
    ManualOnly,
    AutomaticWithinSignedPolicy,
}

impl PromotionPolicy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ManualOnly => "manual_only",
            Self::AutomaticWithinSignedPolicy => "automatic_within_signed_policy",
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, MiningError> {
        match s.trim() {
            "manual_only" | "manual" => Ok(Self::ManualOnly),
            "automatic_within_signed_policy" | "automatic within signed policy" => {
                Ok(Self::AutomaticWithinSignedPolicy)
            }
            other => Err(MiningError::InvalidPolicy(format!(
                "unsupported promotion policy '{other}'"
            ))),
        }
    }
}

/// Target metric minimized by mining over its declared horizon.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MiningObjectiveMetric {
    TotalCpuSeconds,
    MemoryBytesSeconds,
    TotalEnergyMillijoules,
    TotalCostMicrocents,
}

impl MiningObjectiveMetric {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::TotalCpuSeconds => "total_cpu_seconds",
            Self::MemoryBytesSeconds => "memory_bytes_seconds",
            Self::TotalEnergyMillijoules => "total_energy_millijoules",
            Self::TotalCostMicrocents => "total_cost_microcents",
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, MiningError> {
        match s.trim() {
            "total_cpu_seconds" => Ok(Self::TotalCpuSeconds),
            "memory_bytes_seconds" => Ok(Self::MemoryBytesSeconds),
            "total_energy_millijoules" => Ok(Self::TotalEnergyMillijoules),
            "total_cost_microcents" => Ok(Self::TotalCostMicrocents),
            other => Err(MiningError::InvalidPolicy(format!(
                "unsupported objective metric '{other}'"
            ))),
        }
    }
}

/// Objective and horizon over which payback is evaluated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MiningObjective {
    pub metric: MiningObjectiveMetric,
    pub horizon_secs: u64,
    pub minimum_gain_bps: u32,
}

impl Default for MiningObjective {
    fn default() -> Self {
        Self {
            metric: MiningObjectiveMetric::TotalCpuSeconds,
            horizon_secs: 7 * 24 * 3600,
            minimum_gain_bps: 200,
        }
    }
}

impl MiningObjective {
    pub fn validate(&self) -> Result<(), MiningError> {
        if self.horizon_secs == 0 {
            return Err(MiningError::InvalidPolicy(
                "objective.horizon_secs must be >= 1".into(),
            ));
        }
        if self.minimum_gain_bps == 0 || self.minimum_gain_bps > BPS_SCALE {
            return Err(MiningError::InvalidPolicy(format!(
                "objective.minimum_gain_bps {} outside valid range 1..={BPS_SCALE}",
                self.minimum_gain_bps
            )));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("metric", JsonValue::from(self.metric.as_str())),
            ("horizon_secs", JsonValue::Uint(self.horizon_secs)),
            (
                "minimum_gain_bps",
                JsonValue::Uint(u64::from(self.minimum_gain_bps)),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        check_allowed_keys(
            val,
            &["metric", "horizon_secs", "minimum_gain_bps"],
            "mining policy objective",
        )?;
        let metric = MiningObjectiveMetric::parse_str(
            val.req_str("metric").map_err(MiningError::InvalidPolicy)?,
        )?;
        let horizon_secs = val
            .req_u64("horizon_secs")
            .map_err(MiningError::InvalidPolicy)?;
        let minimum_gain_bps = u32::try_from(
            val.req_u64("minimum_gain_bps")
                .map_err(MiningError::InvalidPolicy)?,
        )
        .map_err(|_| MiningError::InvalidPolicy("minimum_gain_bps exceeds u32".into()))?;
        let obj = Self {
            metric,
            horizon_secs,
            minimum_gain_bps,
        };
        obj.validate()?;
        Ok(obj)
    }
}

/// Disposition taken when a job exceeds the local allocation envelope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OversizedJobDisposition {
    Queued,
    OffloadedToPool(String),
    Refused,
}

impl OversizedJobDisposition {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Queued => "queued",
            Self::OffloadedToPool(_) => "offloaded_to_pool",
            Self::Refused => "refused",
        }
    }
}

/// Policy for jobs larger than the local host mining allocation.
///
/// Contract G: a job too large for the local allocation MUST queue, move to an
/// explicitly authorized separately-budgeted pool, or be refused — NEVER weaken
/// the 6-kernel admission quorum to make it fit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OversizedJobPolicy {
    Queue,
    OffloadToAuthorizedPool {
        pool_id: String,
        separate_budget_cpu_us: u64,
        separate_budget_memory_bytes: u64,
        transport_overhead_cpu_us: u64,
    },
    Refuse,
}

impl OversizedJobPolicy {
    pub fn validate(&self) -> Result<(), MiningError> {
        if let Self::OffloadToAuthorizedPool {
            pool_id,
            separate_budget_cpu_us,
            separate_budget_memory_bytes,
            ..
        } = self
        {
            validate_bounded_mining_id(pool_id, "oversized_job_policy.pool_id")?;
            if *separate_budget_cpu_us == 0 || *separate_budget_memory_bytes == 0 {
                return Err(MiningError::InvalidPolicy(
                    "authorized offload pool must have non-zero separate CPU and memory budgets"
                        .into(),
                ));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Queue => JsonValue::object(vec![("action", JsonValue::from("queue"))]),
            Self::Refuse => JsonValue::object(vec![("action", JsonValue::from("refuse"))]),
            Self::OffloadToAuthorizedPool {
                pool_id,
                separate_budget_cpu_us,
                separate_budget_memory_bytes,
                transport_overhead_cpu_us,
            } => JsonValue::object(vec![
                ("action", JsonValue::from("offload_to_authorized_pool")),
                ("pool_id", JsonValue::from(pool_id.as_str())),
                (
                    "separate_budget_cpu_us",
                    JsonValue::Uint(*separate_budget_cpu_us),
                ),
                (
                    "separate_budget_memory_bytes",
                    JsonValue::Uint(*separate_budget_memory_bytes),
                ),
                (
                    "transport_overhead_cpu_us",
                    JsonValue::Uint(*transport_overhead_cpu_us),
                ),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        let action = val.req_str("action").map_err(MiningError::InvalidPolicy)?;
        let parsed = match action {
            "queue" => {
                check_allowed_keys(val, &["action"], "oversized_job_policy")?;
                Self::Queue
            }
            "refuse" => {
                check_allowed_keys(val, &["action"], "oversized_job_policy")?;
                Self::Refuse
            }
            "offload_to_authorized_pool" => {
                check_allowed_keys(
                    val,
                    &[
                        "action",
                        "pool_id",
                        "separate_budget_cpu_us",
                        "separate_budget_memory_bytes",
                        "transport_overhead_cpu_us",
                    ],
                    "oversized_job_policy",
                )?;
                Self::OffloadToAuthorizedPool {
                    pool_id: val
                        .req_str("pool_id")
                        .map_err(MiningError::InvalidPolicy)?
                        .to_string(),
                    separate_budget_cpu_us: val
                        .req_u64("separate_budget_cpu_us")
                        .map_err(MiningError::InvalidPolicy)?,
                    separate_budget_memory_bytes: val
                        .req_u64("separate_budget_memory_bytes")
                        .map_err(MiningError::InvalidPolicy)?,
                    transport_overhead_cpu_us: val
                        .req_u64("transport_overhead_cpu_us")
                        .map_err(MiningError::InvalidPolicy)?,
                }
            }
            other => {
                return Err(MiningError::InvalidPolicy(format!(
                    "unsupported oversized_job_policy action '{other}'"
                )));
            }
        };
        parsed.validate()?;
        Ok(parsed)
    }
}

/// Optional explicit exact-integer conversion rates between compute, energy, and money.
///
/// Unless supplied explicitly by policy, compute (`cpu_us`), energy (`millijoules`),
/// and money (`microcents`) are reported strictly separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResourceUnitConversion {
    /// Microcents per 1,000,000 microseconds (1 CPU-second).
    pub microcents_per_cpu_second: u64,
    /// Microcents per 1,000 millijoules (1 Joule).
    pub microcents_per_joule: u64,
}

impl ResourceUnitConversion {
    pub fn validate(&self) -> Result<(), MiningError> {
        if self.microcents_per_cpu_second == 0 && self.microcents_per_joule == 0 {
            return Err(MiningError::InvalidPolicy(
                "unit_conversion rates cannot both be zero".into(),
            ));
        }
        Ok(())
    }

    /// Converts `(cpu_us, energy_millijoules, money_microcents)` into total microcents
    /// using exact `u128` arithmetic (ceiling division to avoid undercharging cost).
    pub fn convert_to_microcents(
        &self,
        cpu_us: u128,
        energy_millijoules: u128,
        money_microcents: u128,
    ) -> u128 {
        let cpu_cost = cpu_us
            .saturating_mul(u128::from(self.microcents_per_cpu_second))
            .div_ceil(1_000_000);
        let energy_cost = energy_millijoules
            .saturating_mul(u128::from(self.microcents_per_joule))
            .div_ceil(1_000);
        cpu_cost
            .saturating_add(energy_cost)
            .saturating_add(money_microcents)
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "microcents_per_cpu_second",
                JsonValue::Uint(self.microcents_per_cpu_second),
            ),
            (
                "microcents_per_joule",
                JsonValue::Uint(self.microcents_per_joule),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        check_allowed_keys(
            val,
            &["microcents_per_cpu_second", "microcents_per_joule"],
            "unit_conversion",
        )?;
        let conv = Self {
            microcents_per_cpu_second: val
                .req_u64("microcents_per_cpu_second")
                .map_err(MiningError::InvalidPolicy)?,
            microcents_per_joule: val
                .req_u64("microcents_per_joule")
                .map_err(MiningError::InvalidPolicy)?,
        };
        conv.validate()?;
        Ok(conv)
    }
}

/// Independent resource bounds enforced across every axis (Contract G).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IndependentResourceBounds {
    pub memory_limit_bytes: u64,
    pub storage_limit_bytes: u64,
    pub io_read_bytes_per_period: u64,
    pub io_write_bytes_per_period: u64,
    pub network_bytes_per_period: u64,
    pub max_pending_jobs: u32,
    pub max_pids: u32,
    pub accelerator_ms_per_period: u64,
    pub external_spend_microcents_per_window: u64,
    pub max_window_cpu_us: u64,
    pub accounting_window_secs: u64,
}

impl Default for IndependentResourceBounds {
    fn default() -> Self {
        Self {
            memory_limit_bytes: 2 * 1024 * 1024 * 1024,
            storage_limit_bytes: 4 * 1024 * 1024 * 1024,
            io_read_bytes_per_period: 64 * 1024 * 1024,
            io_write_bytes_per_period: 64 * 1024 * 1024,
            network_bytes_per_period: 0,
            max_pending_jobs: 8,
            max_pids: 64,
            accelerator_ms_per_period: 0,
            external_spend_microcents_per_window: 0,
            max_window_cpu_us: 3_600_000_000,
            accounting_window_secs: 3_600,
        }
    }
}

impl IndependentResourceBounds {
    pub fn validate(&self, mode: MiningMode) -> Result<(), MiningError> {
        if self.accounting_window_secs == 0 {
            return Err(MiningError::InvalidPolicy(
                "bounds.accounting_window_secs must be >= 1".into(),
            ));
        }
        if mode != MiningMode::Disabled {
            if self.memory_limit_bytes < 4 * 1024 * 1024 {
                return Err(MiningError::InvalidPolicy(
                    "bounds.memory_limit_bytes must be >= 4 MiB when mining is enabled".into(),
                ));
            }
            if self.storage_limit_bytes == 0 {
                return Err(MiningError::InvalidPolicy(
                    "bounds.storage_limit_bytes must be >= 1 when mining is enabled".into(),
                ));
            }
            if self.max_pending_jobs == 0 {
                return Err(MiningError::InvalidPolicy(
                    "bounds.max_pending_jobs must be >= 1 when mining is enabled".into(),
                ));
            }
            if self.max_pids < 2 {
                return Err(MiningError::InvalidPolicy(
                    "bounds.max_pids must be >= 2 when mining is enabled".into(),
                ));
            }
            if self.max_window_cpu_us == 0 {
                return Err(MiningError::InvalidPolicy(
                    "bounds.max_window_cpu_us must be >= 1 when mining is enabled".into(),
                ));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "memory_limit_bytes",
                JsonValue::Uint(self.memory_limit_bytes),
            ),
            (
                "storage_limit_bytes",
                JsonValue::Uint(self.storage_limit_bytes),
            ),
            (
                "io_read_bytes_per_period",
                JsonValue::Uint(self.io_read_bytes_per_period),
            ),
            (
                "io_write_bytes_per_period",
                JsonValue::Uint(self.io_write_bytes_per_period),
            ),
            (
                "network_bytes_per_period",
                JsonValue::Uint(self.network_bytes_per_period),
            ),
            (
                "max_pending_jobs",
                JsonValue::Uint(u64::from(self.max_pending_jobs)),
            ),
            ("max_pids", JsonValue::Uint(u64::from(self.max_pids))),
            (
                "accelerator_ms_per_period",
                JsonValue::Uint(self.accelerator_ms_per_period),
            ),
            (
                "external_spend_microcents_per_window",
                JsonValue::Uint(self.external_spend_microcents_per_window),
            ),
            ("max_window_cpu_us", JsonValue::Uint(self.max_window_cpu_us)),
            (
                "accounting_window_secs",
                JsonValue::Uint(self.accounting_window_secs),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue, mode: MiningMode) -> Result<Self, MiningError> {
        check_allowed_keys(
            val,
            &[
                "memory_limit_bytes",
                "storage_limit_bytes",
                "io_read_bytes_per_period",
                "io_write_bytes_per_period",
                "network_bytes_per_period",
                "max_pending_jobs",
                "max_pids",
                "accelerator_ms_per_period",
                "external_spend_microcents_per_window",
                "max_window_cpu_us",
                "accounting_window_secs",
            ],
            "mining policy bounds",
        )?;
        let bounds = Self {
            memory_limit_bytes: val
                .req_u64("memory_limit_bytes")
                .map_err(MiningError::InvalidPolicy)?,
            storage_limit_bytes: val
                .req_u64("storage_limit_bytes")
                .map_err(MiningError::InvalidPolicy)?,
            io_read_bytes_per_period: val
                .req_u64("io_read_bytes_per_period")
                .map_err(MiningError::InvalidPolicy)?,
            io_write_bytes_per_period: val
                .req_u64("io_write_bytes_per_period")
                .map_err(MiningError::InvalidPolicy)?,
            network_bytes_per_period: val
                .req_u64("network_bytes_per_period")
                .map_err(MiningError::InvalidPolicy)?,
            max_pending_jobs: u32::try_from(
                val.req_u64("max_pending_jobs")
                    .map_err(MiningError::InvalidPolicy)?,
            )
            .map_err(|_| MiningError::InvalidPolicy("max_pending_jobs exceeds u32".into()))?,
            max_pids: u32::try_from(
                val.req_u64("max_pids")
                    .map_err(MiningError::InvalidPolicy)?,
            )
            .map_err(|_| MiningError::InvalidPolicy("max_pids exceeds u32".into()))?,
            accelerator_ms_per_period: val
                .req_u64("accelerator_ms_per_period")
                .map_err(MiningError::InvalidPolicy)?,
            external_spend_microcents_per_window: val
                .req_u64("external_spend_microcents_per_window")
                .map_err(MiningError::InvalidPolicy)?,
            max_window_cpu_us: val
                .req_u64("max_window_cpu_us")
                .map_err(MiningError::InvalidPolicy)?,
            accounting_window_secs: val
                .req_u64("accounting_window_secs")
                .map_err(MiningError::InvalidPolicy)?,
        };
        bounds.validate(mode)?;
        Ok(bounds)
    }
}

/// Foreground health protection thresholds with strict hysteresis & freshness rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HealthThresholdPolicy {
    /// Target latency percentile in basis points (e.g., `9900` = p99, `9500` = p95).
    pub percentile_bps: u32,
    /// Sliding sample window duration in milliseconds.
    pub window_ms: u64,
    /// Minimum samples required in the window before permitting active mining.
    pub min_samples: u32,
    /// Maximum allowed age of the newest foreground health sample before auto-pause.
    pub sample_freshness_deadline_ms: u64,
    /// Maximum allowed age of the supervisor accounting heartbeat before auto-pause.
    pub accounting_freshness_deadline_ms: u64,
    /// Pause threshold for foreground tail latency in microseconds (e.g. `4_000` = 4 ms).
    pub pause_latency_us: u64,
    /// Strictly lower resume threshold in microseconds (hysteresis prevents flapping).
    pub resume_latency_us: u64,
    /// Memory pressure pause threshold in basis points of foreground headroom (`0..=10_000`).
    pub pause_memory_pressure_bps: u32,
    /// Strictly lower memory pressure resume threshold in basis points.
    pub resume_memory_pressure_bps: u32,
    /// Cooldown duration in milliseconds after pausing before resume is eligible.
    pub cooldown_ms: u64,
    /// Maximum bounded drain time in milliseconds for in-flight jobs on pause/stop.
    pub max_inflight_drain_ms: u64,
    /// Initial emergency stop state (if true, mining starts latched stopped).
    pub emergency_stop: bool,
}

impl Default for HealthThresholdPolicy {
    fn default() -> Self {
        Self {
            percentile_bps: 9900,
            window_ms: 10_000,
            min_samples: 20,
            sample_freshness_deadline_ms: 5_000,
            accounting_freshness_deadline_ms: 5_000,
            pause_latency_us: 4_000,
            resume_latency_us: 2_000,
            pause_memory_pressure_bps: 8_500,
            resume_memory_pressure_bps: 6_500,
            cooldown_ms: 30_000,
            max_inflight_drain_ms: 2_000,
            emergency_stop: false,
        }
    }
}

impl HealthThresholdPolicy {
    pub fn validate(&self) -> Result<(), MiningError> {
        if self.percentile_bps == 0 || self.percentile_bps > BPS_SCALE {
            return Err(MiningError::InvalidPolicy(format!(
                "health_thresholds.percentile_bps {} outside 1..={BPS_SCALE}",
                self.percentile_bps
            )));
        }
        if self.window_ms == 0 {
            return Err(MiningError::InvalidPolicy(
                "health_thresholds.window_ms must be >= 1".into(),
            ));
        }
        if self.min_samples == 0 {
            return Err(MiningError::InvalidPolicy(
                "health_thresholds.min_samples must be >= 1".into(),
            ));
        }
        if self.sample_freshness_deadline_ms == 0 || self.accounting_freshness_deadline_ms == 0 {
            return Err(MiningError::InvalidPolicy(
                "health_thresholds freshness deadlines must be >= 1 ms".into(),
            ));
        }
        if self.pause_latency_us == 0 {
            return Err(MiningError::InvalidPolicy(
                "health_thresholds.pause_latency_us must be >= 1".into(),
            ));
        }
        if self.resume_latency_us >= self.pause_latency_us {
            return Err(MiningError::InvalidPolicy(format!(
                "health_thresholds.resume_latency_us ({}) must be strictly less than pause_latency_us ({}) to enforce hysteresis",
                self.resume_latency_us, self.pause_latency_us
            )));
        }
        if self.pause_memory_pressure_bps == 0 || self.pause_memory_pressure_bps > BPS_SCALE {
            return Err(MiningError::InvalidPolicy(format!(
                "health_thresholds.pause_memory_pressure_bps {} outside 1..={BPS_SCALE}",
                self.pause_memory_pressure_bps
            )));
        }
        if self.resume_memory_pressure_bps >= self.pause_memory_pressure_bps {
            return Err(MiningError::InvalidPolicy(format!(
                "health_thresholds.resume_memory_pressure_bps ({}) must be strictly less than pause_memory_pressure_bps ({}) to enforce hysteresis",
                self.resume_memory_pressure_bps, self.pause_memory_pressure_bps
            )));
        }
        if self.cooldown_ms == 0 {
            return Err(MiningError::InvalidPolicy(
                "health_thresholds.cooldown_ms must be >= 1".into(),
            ));
        }
        if self.max_inflight_drain_ms == 0 {
            return Err(MiningError::InvalidPolicy(
                "health_thresholds.max_inflight_drain_ms must be >= 1".into(),
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "percentile_bps",
                JsonValue::Uint(u64::from(self.percentile_bps)),
            ),
            ("window_ms", JsonValue::Uint(self.window_ms)),
            ("min_samples", JsonValue::Uint(u64::from(self.min_samples))),
            (
                "sample_freshness_deadline_ms",
                JsonValue::Uint(self.sample_freshness_deadline_ms),
            ),
            (
                "accounting_freshness_deadline_ms",
                JsonValue::Uint(self.accounting_freshness_deadline_ms),
            ),
            ("pause_latency_us", JsonValue::Uint(self.pause_latency_us)),
            ("resume_latency_us", JsonValue::Uint(self.resume_latency_us)),
            (
                "pause_memory_pressure_bps",
                JsonValue::Uint(u64::from(self.pause_memory_pressure_bps)),
            ),
            (
                "resume_memory_pressure_bps",
                JsonValue::Uint(u64::from(self.resume_memory_pressure_bps)),
            ),
            ("cooldown_ms", JsonValue::Uint(self.cooldown_ms)),
            (
                "max_inflight_drain_ms",
                JsonValue::Uint(self.max_inflight_drain_ms),
            ),
            ("emergency_stop", JsonValue::Bool(self.emergency_stop)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        check_allowed_keys(
            val,
            &[
                "percentile_bps",
                "window_ms",
                "min_samples",
                "sample_freshness_deadline_ms",
                "accounting_freshness_deadline_ms",
                "pause_latency_us",
                "resume_latency_us",
                "pause_memory_pressure_bps",
                "resume_memory_pressure_bps",
                "cooldown_ms",
                "max_inflight_drain_ms",
                "emergency_stop",
            ],
            "health_thresholds",
        )?;
        let policy = Self {
            percentile_bps: u32::try_from(
                val.req_u64("percentile_bps")
                    .map_err(MiningError::InvalidPolicy)?,
            )
            .map_err(|_| MiningError::InvalidPolicy("percentile_bps exceeds u32".into()))?,
            window_ms: val
                .req_u64("window_ms")
                .map_err(MiningError::InvalidPolicy)?,
            min_samples: u32::try_from(
                val.req_u64("min_samples")
                    .map_err(MiningError::InvalidPolicy)?,
            )
            .map_err(|_| MiningError::InvalidPolicy("min_samples exceeds u32".into()))?,
            sample_freshness_deadline_ms: val
                .req_u64("sample_freshness_deadline_ms")
                .map_err(MiningError::InvalidPolicy)?,
            accounting_freshness_deadline_ms: val
                .req_u64("accounting_freshness_deadline_ms")
                .map_err(MiningError::InvalidPolicy)?,
            pause_latency_us: val
                .req_u64("pause_latency_us")
                .map_err(MiningError::InvalidPolicy)?,
            resume_latency_us: val
                .req_u64("resume_latency_us")
                .map_err(MiningError::InvalidPolicy)?,
            pause_memory_pressure_bps: u32::try_from(
                val.req_u64("pause_memory_pressure_bps")
                    .map_err(MiningError::InvalidPolicy)?,
            )
            .map_err(|_| {
                MiningError::InvalidPolicy("pause_memory_pressure_bps exceeds u32".into())
            })?,
            resume_memory_pressure_bps: u32::try_from(
                val.req_u64("resume_memory_pressure_bps")
                    .map_err(MiningError::InvalidPolicy)?,
            )
            .map_err(|_| {
                MiningError::InvalidPolicy("resume_memory_pressure_bps exceeds u32".into())
            })?,
            cooldown_ms: val
                .req_u64("cooldown_ms")
                .map_err(MiningError::InvalidPolicy)?,
            max_inflight_drain_ms: val
                .req_u64("max_inflight_drain_ms")
                .map_err(MiningError::InvalidPolicy)?,
            emergency_stop: val
                .req_bool("emergency_stop")
                .map_err(MiningError::InvalidPolicy)?,
        };
        policy.validate()?;
        Ok(policy)
    }
}

/// Complete deployment mining policy (`wrela.mining.policy` v1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MiningPolicy {
    pub schema_kind: String,
    pub schema_version: u64,
    pub owner_id: String,
    pub policy_epoch: u64,
    pub mode: MiningMode,
    /// CPU share in basis points (`10_000 = 100%`) resolved strictly against
    /// **allocated service capacity**, never host core count.
    pub cpu_share_bps: u32,
    /// Quota accounting period in milliseconds (e.g., `1_000` for 1 s, `100` for 100 ms).
    pub quota_period_ms: u64,
    /// Maximum burst credit in basis points of one quota period (`0..=10_000`).
    pub burst_cap_bps: u32,
    pub bounds: IndependentResourceBounds,
    pub profile_scope: ProfileScope,
    pub objective: MiningObjective,
    pub health_thresholds: HealthThresholdPolicy,
    pub promotion: PromotionPolicy,
    pub oversized_job_policy: OversizedJobPolicy,
    pub required_checker_quorum: u8,
    pub require_sandboxed_admission: bool,
    pub allow_ceiling_only_fallback: bool,
    pub unit_conversion: Option<ResourceUnitConversion>,
}

impl MiningPolicy {
    /// Returns a fail-closed default `Disabled` policy for `owner_id`.
    pub fn disabled(owner_id: impl Into<String>) -> Self {
        Self {
            schema_kind: MINING_POLICY_SCHEMA_KIND.to_string(),
            schema_version: MINING_POLICY_SCHEMA_VERSION,
            owner_id: owner_id.into(),
            policy_epoch: 1,
            mode: MiningMode::Disabled,
            cpu_share_bps: 0,
            quota_period_ms: 1_000,
            burst_cap_bps: 0,
            bounds: IndependentResourceBounds::default(),
            profile_scope: ProfileScope::Disabled,
            objective: MiningObjective::default(),
            health_thresholds: HealthThresholdPolicy::default(),
            promotion: PromotionPolicy::ManualOnly,
            oversized_job_policy: OversizedJobPolicy::Refuse,
            required_checker_quorum: REQUIRED_CHECKER_QUORUM,
            require_sandboxed_admission: true,
            allow_ceiling_only_fallback: false,
            unit_conversion: None,
        }
    }

    pub fn validate(&self) -> Result<(), MiningError> {
        if self.schema_kind != MINING_POLICY_SCHEMA_KIND {
            return Err(MiningError::InvalidPolicy(format!(
                "unsupported mining policy schema_kind '{}' (expected '{MINING_POLICY_SCHEMA_KIND}')",
                self.schema_kind
            )));
        }
        if self.schema_version != MINING_POLICY_SCHEMA_VERSION {
            return Err(MiningError::InvalidPolicy(format!(
                "unsupported mining policy schema_version {} (expected {MINING_POLICY_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        validate_bounded_mining_id(&self.owner_id, "owner_id")?;
        if self.policy_epoch == 0 {
            return Err(MiningError::InvalidPolicy(
                "policy_epoch must be >= 1".into(),
            ));
        }
        if self.required_checker_quorum != REQUIRED_CHECKER_QUORUM {
            return Err(MiningError::QuorumWeakeningForbidden(format!(
                "required_checker_quorum={} rejected; production requires exact {REQUIRED_CHECKER_QUORUM}-kernel quorum",
                self.required_checker_quorum
            )));
        }
        if !self.require_sandboxed_admission {
            return Err(MiningError::QuorumWeakeningForbidden(
                "require_sandboxed_admission=false rejected; sandboxed admission is mandatory"
                    .into(),
            ));
        }
        if self.quota_period_ms < MIN_QUOTA_PERIOD_MS || self.quota_period_ms > MAX_QUOTA_PERIOD_MS
        {
            return Err(MiningError::InvalidPolicy(format!(
                "quota_period_ms {} outside valid range {MIN_QUOTA_PERIOD_MS}..={MAX_QUOTA_PERIOD_MS}",
                self.quota_period_ms
            )));
        }
        if self.burst_cap_bps > BPS_SCALE {
            return Err(MiningError::InvalidPolicy(format!(
                "burst_cap_bps {} exceeds maximum {BPS_SCALE}",
                self.burst_cap_bps
            )));
        }
        match self.mode {
            MiningMode::Disabled => {
                if self.cpu_share_bps != 0 {
                    return Err(MiningError::InvalidPolicy(format!(
                        "mode=disabled requires cpu_share_bps=0 (found {})",
                        self.cpu_share_bps
                    )));
                }
            }
            MiningMode::Reserved | MiningMode::IdleOnly => {
                if self.cpu_share_bps == 0 || self.cpu_share_bps > BPS_SCALE {
                    return Err(MiningError::InvalidPolicy(format!(
                        "mode={} requires cpu_share_bps in 1..={BPS_SCALE} (found {})",
                        self.mode.as_str(),
                        self.cpu_share_bps
                    )));
                }
            }
        }
        self.bounds.validate(self.mode)?;
        self.objective.validate()?;
        self.health_thresholds.validate()?;
        self.oversized_job_policy.validate()?;
        if let Some(conv) = &self.unit_conversion {
            conv.validate()?;
        }
        Ok(())
    }

    /// Computes a deterministic domain-separated SHA-256 digest of this canonical policy.
    pub fn policy_digest(&self) -> Result<Digest, MiningError> {
        self.validate()?;
        let canonical = self.to_json().to_canonical_string();
        let mut h = Hasher::new();
        h.update_domain(MINING_POLICY_DOMAIN);
        h.update_len_prefixed(canonical.as_bytes());
        Ok(h.finalize())
    }

    pub fn to_json(&self) -> JsonValue {
        let conv = match &self.unit_conversion {
            Some(c) => c.to_json(),
            None => JsonValue::Null,
        };
        JsonValue::object(vec![
            ("schema_kind", JsonValue::from(self.schema_kind.as_str())),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("policy_epoch", JsonValue::Uint(self.policy_epoch)),
            ("mode", JsonValue::from(self.mode.as_str())),
            (
                "cpu_share_bps",
                JsonValue::Uint(u64::from(self.cpu_share_bps)),
            ),
            ("quota_period_ms", JsonValue::Uint(self.quota_period_ms)),
            (
                "burst_cap_bps",
                JsonValue::Uint(u64::from(self.burst_cap_bps)),
            ),
            ("bounds", self.bounds.to_json()),
            (
                "profile_scope",
                JsonValue::from(self.profile_scope.as_str()),
            ),
            ("objective", self.objective.to_json()),
            ("health_thresholds", self.health_thresholds.to_json()),
            ("promotion", JsonValue::from(self.promotion.as_str())),
            ("oversized_job_policy", self.oversized_job_policy.to_json()),
            (
                "required_checker_quorum",
                JsonValue::Uint(u64::from(self.required_checker_quorum)),
            ),
            (
                "require_sandboxed_admission",
                JsonValue::Bool(self.require_sandboxed_admission),
            ),
            (
                "allow_ceiling_only_fallback",
                JsonValue::Bool(self.allow_ceiling_only_fallback),
            ),
            ("unit_conversion", conv),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, MiningError> {
        check_allowed_keys(
            val,
            &[
                "schema_kind",
                "schema_version",
                "owner_id",
                "policy_epoch",
                "mode",
                "cpu_share_bps",
                "quota_period_ms",
                "burst_cap_bps",
                "bounds",
                "profile_scope",
                "objective",
                "health_thresholds",
                "promotion",
                "oversized_job_policy",
                "required_checker_quorum",
                "require_sandboxed_admission",
                "allow_ceiling_only_fallback",
                "unit_conversion",
            ],
            "mining policy",
        )?;
        let schema_kind = val
            .req_str("schema_kind")
            .map_err(MiningError::InvalidPolicy)?
            .to_string();
        let schema_version = val
            .req_u64("schema_version")
            .map_err(MiningError::InvalidPolicy)?;
        let owner_id = val
            .req_str("owner_id")
            .map_err(MiningError::InvalidPolicy)?
            .to_string();
        let policy_epoch = val
            .req_u64("policy_epoch")
            .map_err(MiningError::InvalidPolicy)?;
        let mode = MiningMode::parse_str(val.req_str("mode").map_err(MiningError::InvalidPolicy)?)?;
        let cpu_share_bps = u32::try_from(
            val.req_u64("cpu_share_bps")
                .map_err(MiningError::InvalidPolicy)?,
        )
        .map_err(|_| MiningError::InvalidPolicy("cpu_share_bps exceeds u32".into()))?;
        let quota_period_ms = val
            .req_u64("quota_period_ms")
            .map_err(MiningError::InvalidPolicy)?;
        let burst_cap_bps = u32::try_from(
            val.req_u64("burst_cap_bps")
                .map_err(MiningError::InvalidPolicy)?,
        )
        .map_err(|_| MiningError::InvalidPolicy("burst_cap_bps exceeds u32".into()))?;
        let bounds = IndependentResourceBounds::from_json(
            val.req_object("bounds")
                .map_err(MiningError::InvalidPolicy)?,
            mode,
        )?;
        let profile_scope = ProfileScope::parse_str(
            val.req_str("profile_scope")
                .map_err(MiningError::InvalidPolicy)?,
        )?;
        let objective = MiningObjective::from_json(
            val.req_object("objective")
                .map_err(MiningError::InvalidPolicy)?,
        )?;
        let health_thresholds = HealthThresholdPolicy::from_json(
            val.req_object("health_thresholds")
                .map_err(MiningError::InvalidPolicy)?,
        )?;
        let promotion = PromotionPolicy::parse_str(
            val.req_str("promotion")
                .map_err(MiningError::InvalidPolicy)?,
        )?;
        let oversized_job_policy = OversizedJobPolicy::from_json(
            val.req_object("oversized_job_policy")
                .map_err(MiningError::InvalidPolicy)?,
        )?;
        let required_checker_quorum = u8::try_from(
            val.req_u64("required_checker_quorum")
                .map_err(MiningError::InvalidPolicy)?,
        )
        .map_err(|_| MiningError::InvalidPolicy("required_checker_quorum exceeds u8".into()))?;
        let require_sandboxed_admission = val
            .req_bool("require_sandboxed_admission")
            .map_err(MiningError::InvalidPolicy)?;
        let allow_ceiling_only_fallback = val
            .req_bool("allow_ceiling_only_fallback")
            .map_err(MiningError::InvalidPolicy)?;
        let unit_conversion = match val.get("unit_conversion") {
            None | Some(JsonValue::Null) => None,
            Some(other) => Some(ResourceUnitConversion::from_json(other)?),
        };
        let policy = Self {
            schema_kind,
            schema_version,
            owner_id,
            policy_epoch,
            mode,
            cpu_share_bps,
            quota_period_ms,
            burst_cap_bps,
            bounds,
            profile_scope,
            objective,
            health_thresholds,
            promotion,
            oversized_job_policy,
            required_checker_quorum,
            require_sandboxed_admission,
            allow_ceiling_only_fallback,
            unit_conversion,
        };
        policy.validate()?;
        Ok(policy)
    }

    pub fn from_json_str(raw: &str) -> Result<Self, MiningError> {
        let val = parse_json(raw).map_err(|e| {
            MiningError::InvalidPolicy(format!("malformed mining policy JSON: {e}"))
        })?;
        Self::from_json(&val)
    }

    /// Parses the declarative Contract G `mining { ... }` block syntax into a validated
    /// [`MiningPolicy`]. Rejects unknown keys, malformed units, and quorum weakening fail-closed.
    pub fn parse_dsl(owner_id: impl Into<String>, dsl: &str) -> Result<Self, MiningError> {
        let trimmed = dsl.trim();
        let rest = trimmed
            .strip_prefix("mining")
            .ok_or_else(|| {
                MiningError::InvalidPolicy("mining DSL must begin with 'mining {'".into())
            })?
            .trim();
        let body = rest
            .strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .ok_or_else(|| {
                MiningError::InvalidPolicy("mining DSL block must be enclosed in '{ ... }'".into())
            })?;

        let mut policy = Self::disabled(owner_id);
        let mut seen_keys: BTreeSet<&str> = BTreeSet::new();
        let mut pause_pct_bps: Option<u32> = None;
        let mut resume_pct_bps: Option<u32> = None;
        for (line_idx, raw_line) in body.lines().enumerate() {
            let line = raw_line.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            let (raw_key, raw_val) = line.split_once('=').ok_or_else(|| {
                MiningError::InvalidPolicy(format!(
                    "mining DSL line {} missing '=': '{line}'",
                    line_idx + 1
                ))
            })?;
            let key = raw_key.trim();
            let val = raw_val.trim();
            if !seen_keys.insert(key) {
                return Err(MiningError::InvalidPolicy(format!(
                    "duplicate key '{key}' in mining DSL (line {})",
                    line_idx + 1
                )));
            }
            match key {
                "owner" => policy.owner_id = val.to_string(),
                "policy_epoch" => {
                    policy.policy_epoch = parse_u64_strict(val, "policy_epoch")?;
                }
                "mode" => policy.mode = MiningMode::parse_str(val)?,
                "cpu" => {
                    let (share_bps, period_ms) = parse_cpu_clause(val)?;
                    policy.cpu_share_bps = share_bps;
                    policy.quota_period_ms = period_ms;
                }
                "burst" => {
                    policy.burst_cap_bps = parse_percent_to_bps(val, "burst")?;
                }
                "memory" => {
                    policy.bounds.memory_limit_bytes = parse_byte_size(val, "memory")?;
                }
                "storage" => {
                    policy.bounds.storage_limit_bytes = parse_byte_size(val, "storage")?;
                }
                "io_read" => {
                    policy.bounds.io_read_bytes_per_period = parse_byte_size(val, "io_read")?;
                }
                "io_write" => {
                    policy.bounds.io_write_bytes_per_period = parse_byte_size(val, "io_write")?;
                }
                "network" => {
                    policy.bounds.network_bytes_per_period = parse_byte_size(val, "network")?;
                }
                "pending_jobs" => {
                    policy.bounds.max_pending_jobs =
                        u32::try_from(parse_u64_strict(val, "pending_jobs")?).map_err(|_| {
                            MiningError::InvalidPolicy("pending_jobs exceeds u32".into())
                        })?;
                }
                "max_pids" => {
                    policy.bounds.max_pids = u32::try_from(parse_u64_strict(val, "max_pids")?)
                        .map_err(|_| MiningError::InvalidPolicy("max_pids exceeds u32".into()))?;
                }
                "accelerator" => {
                    policy.bounds.accelerator_ms_per_period =
                        parse_duration_ms(val, "accelerator")?;
                }
                "external_spend" => {
                    let digits = val.strip_suffix("microcents").unwrap_or(val).trim();
                    policy.bounds.external_spend_microcents_per_window =
                        parse_u64_strict(digits, "external_spend")?;
                }
                "window_cpu" => {
                    policy.bounds.max_window_cpu_us = parse_duration_us(val, "window_cpu")?;
                }
                "accounting_window" => {
                    policy.bounds.accounting_window_secs =
                        parse_duration_secs(val, "accounting_window")?;
                }
                "profile" => policy.profile_scope = ProfileScope::parse_str(val)?,
                "objective" => {
                    let (metric, horizon_secs) = parse_objective_clause(val)?;
                    policy.objective.metric = metric;
                    policy.objective.horizon_secs = horizon_secs;
                }
                "minimum_gain" => {
                    policy.objective.minimum_gain_bps = parse_percent_to_bps(val, "minimum_gain")?;
                }
                "pause_if" => {
                    let (pct_bps, lat_us) = parse_latency_condition(val, '>', "pause_if")?;
                    if let Some(res_pct) = resume_pct_bps
                        && res_pct != pct_bps
                    {
                        return Err(MiningError::InvalidPolicy(format!(
                            "mismatched latency percentiles between pause_if ({pct_bps} bps) and resume_if ({res_pct} bps)"
                        )));
                    }
                    pause_pct_bps = Some(pct_bps);
                    policy.health_thresholds.percentile_bps = pct_bps;
                    policy.health_thresholds.pause_latency_us = lat_us;
                    if resume_pct_bps.is_none() {
                        policy.health_thresholds.resume_latency_us = (lat_us / 2).max(1);
                    }
                }
                "resume_if" => {
                    let (pct_bps, lat_us) = parse_latency_condition(val, '<', "resume_if")?;
                    if let Some(p_pct) = pause_pct_bps
                        && p_pct != pct_bps
                    {
                        return Err(MiningError::InvalidPolicy(format!(
                            "mismatched latency percentiles between pause_if ({p_pct} bps) and resume_if ({pct_bps} bps)"
                        )));
                    }
                    resume_pct_bps = Some(pct_bps);
                    policy.health_thresholds.percentile_bps = pct_bps;
                    policy.health_thresholds.resume_latency_us = lat_us;
                }
                "cooldown" => {
                    policy.health_thresholds.cooldown_ms = parse_duration_ms(val, "cooldown")?;
                }
                "max_drain" => {
                    policy.health_thresholds.max_inflight_drain_ms =
                        parse_duration_ms(val, "max_drain")?;
                }
                "emergency_stop" => {
                    policy.health_thresholds.emergency_stop = match val {
                        "true" => true,
                        "false" => false,
                        other => {
                            return Err(MiningError::InvalidPolicy(format!(
                                "invalid boolean for emergency_stop: '{other}'"
                            )));
                        }
                    };
                }
                "promotion" => policy.promotion = PromotionPolicy::parse_str(val)?,
                "oversized_job" => {
                    policy.oversized_job_policy = match val {
                        "queue" => OversizedJobPolicy::Queue,
                        "refuse" => OversizedJobPolicy::Refuse,
                        other => {
                            return Err(MiningError::InvalidPolicy(format!(
                                "unsupported DSL oversized_job '{other}' (use queue|refuse or JSON for pool offload)"
                            )));
                        }
                    };
                }
                "checker_quorum" => {
                    let q = parse_u64_strict(val, "checker_quorum")?;
                    policy.required_checker_quorum = u8::try_from(q).unwrap_or(u8::MAX);
                }
                unknown => {
                    return Err(MiningError::InvalidPolicy(format!(
                        "unknown key '{unknown}' in mining DSL (fail-closed)"
                    )));
                }
            }
        }
        policy.validate()?;
        Ok(policy)
    }
}

/// Host capacity and foreground guarantee snapshot against which a policy is resolved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostAllocationContext {
    /// Advertised host vCPU count (informational only; NEVER used as CPU share denominator).
    pub host_advertised_vcpus: u32,
    /// Total allocatable CPU capacity on this host in millicores (`1_000` = 1 vCPU).
    pub host_allocatable_millicores: u64,
    /// Allocated service capacity in millicores (the strict denominator for `cpu_share_bps`).
    pub allocated_service_millicores: u64,
    /// Foreground service guaranteed CPU headroom in millicores (mining MUST NOT steal this).
    pub foreground_guaranteed_millicores: u64,
    /// Total allocatable host memory in bytes.
    pub host_allocatable_memory_bytes: u64,
    /// Foreground guaranteed memory headroom in bytes.
    pub foreground_guaranteed_memory_bytes: u64,
    /// Total allocatable host storage in bytes.
    pub host_allocatable_storage_bytes: u64,
    /// Foreground guaranteed storage headroom in bytes.
    pub foreground_guaranteed_storage_bytes: u64,
    /// Whether an accelerator device is available and metered on this host.
    pub has_accelerator: bool,
}

/// Real OS-level isolation and metering controls probed on the local host.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostControlCapabilities {
    pub os_is_linux: bool,
    pub cgroup_v2_available: bool,
    pub cgroup_cpu_controller: bool,
    pub cgroup_memory_controller: bool,
    pub cgroup_pids_controller: bool,
    pub cgroup_freeze_supported: bool,
    pub cgroup_kill_supported: bool,
    pub systemd_user_scope_available: bool,
    pub prlimit_available: bool,
    pub procfs_available: bool,
    pub signal_control_available: bool,
}

impl HostControlCapabilities {
    /// Fully unsupported capability set (used to test fail-closed behavior).
    pub const fn unsupported() -> Self {
        Self {
            os_is_linux: false,
            cgroup_v2_available: false,
            cgroup_cpu_controller: false,
            cgroup_memory_controller: false,
            cgroup_pids_controller: false,
            cgroup_freeze_supported: false,
            cgroup_kill_supported: false,
            systemd_user_scope_available: false,
            prlimit_available: false,
            procfs_available: false,
            signal_control_available: false,
        }
    }

    pub const fn supports_cgroup_v2_systemd(&self) -> bool {
        self.os_is_linux
            && self.cgroup_v2_available
            && self.cgroup_cpu_controller
            && self.cgroup_memory_controller
            && self.cgroup_pids_controller
            && self.systemd_user_scope_available
            && self.procfs_available
    }

    pub const fn supports_process_group_metered(&self) -> bool {
        self.os_is_linux
            && self.prlimit_available
            && self.procfs_available
            && self.signal_control_available
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("os_is_linux", JsonValue::Bool(self.os_is_linux)),
            (
                "cgroup_v2_available",
                JsonValue::Bool(self.cgroup_v2_available),
            ),
            (
                "cgroup_cpu_controller",
                JsonValue::Bool(self.cgroup_cpu_controller),
            ),
            (
                "cgroup_memory_controller",
                JsonValue::Bool(self.cgroup_memory_controller),
            ),
            (
                "cgroup_pids_controller",
                JsonValue::Bool(self.cgroup_pids_controller),
            ),
            (
                "cgroup_freeze_supported",
                JsonValue::Bool(self.cgroup_freeze_supported),
            ),
            (
                "cgroup_kill_supported",
                JsonValue::Bool(self.cgroup_kill_supported),
            ),
            (
                "systemd_user_scope_available",
                JsonValue::Bool(self.systemd_user_scope_available),
            ),
            ("prlimit_available", JsonValue::Bool(self.prlimit_available)),
            ("procfs_available", JsonValue::Bool(self.procfs_available)),
            (
                "signal_control_available",
                JsonValue::Bool(self.signal_control_available),
            ),
        ])
    }
}

/// Requested resource limits computed deterministically from [`MiningPolicy`] and
/// [`HostAllocationContext`] BEFORE host capability admission.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RequestedLimits {
    pub allocation_kind: AllocationKind,
    pub cpu_reservation_us_per_period: u64,
    pub cpu_ceiling_us_per_period: u64,
    pub quota_period_us: u64,
    pub burst_cap_us: u64,
    pub cpu_millicores_equivalent: u64,
    pub memory_limit_bytes: u64,
    pub storage_limit_bytes: u64,
    pub io_read_bytes_per_period: u64,
    pub io_write_bytes_per_period: u64,
    pub network_bytes_per_period: u64,
    pub max_pending_jobs: u32,
    pub max_pids: u32,
    pub accelerator_ms_per_period: u64,
    pub external_spend_microcents_per_window: u64,
    pub max_window_cpu_us: u64,
}

impl RequestedLimits {
    pub const fn disabled(quota_period_us: u64) -> Self {
        Self {
            allocation_kind: AllocationKind::Disabled,
            cpu_reservation_us_per_period: 0,
            cpu_ceiling_us_per_period: 0,
            quota_period_us,
            burst_cap_us: 0,
            cpu_millicores_equivalent: 0,
            memory_limit_bytes: 0,
            storage_limit_bytes: 0,
            io_read_bytes_per_period: 0,
            io_write_bytes_per_period: 0,
            network_bytes_per_period: 0,
            max_pending_jobs: 0,
            max_pids: 0,
            accelerator_ms_per_period: 0,
            external_spend_microcents_per_window: 0,
            max_window_cpu_us: 0,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "allocation_kind",
                JsonValue::from(self.allocation_kind.as_str()),
            ),
            (
                "cpu_reservation_us_per_period",
                JsonValue::Uint(self.cpu_reservation_us_per_period),
            ),
            (
                "cpu_ceiling_us_per_period",
                JsonValue::Uint(self.cpu_ceiling_us_per_period),
            ),
            ("quota_period_us", JsonValue::Uint(self.quota_period_us)),
            ("burst_cap_us", JsonValue::Uint(self.burst_cap_us)),
            (
                "cpu_millicores_equivalent",
                JsonValue::Uint(self.cpu_millicores_equivalent),
            ),
            (
                "memory_limit_bytes",
                JsonValue::Uint(self.memory_limit_bytes),
            ),
            (
                "storage_limit_bytes",
                JsonValue::Uint(self.storage_limit_bytes),
            ),
            (
                "io_read_bytes_per_period",
                JsonValue::Uint(self.io_read_bytes_per_period),
            ),
            (
                "io_write_bytes_per_period",
                JsonValue::Uint(self.io_write_bytes_per_period),
            ),
            (
                "network_bytes_per_period",
                JsonValue::Uint(self.network_bytes_per_period),
            ),
            (
                "max_pending_jobs",
                JsonValue::Uint(u64::from(self.max_pending_jobs)),
            ),
            ("max_pids", JsonValue::Uint(u64::from(self.max_pids))),
            (
                "accelerator_ms_per_period",
                JsonValue::Uint(self.accelerator_ms_per_period),
            ),
            (
                "external_spend_microcents_per_window",
                JsonValue::Uint(self.external_spend_microcents_per_window),
            ),
            ("max_window_cpu_us", JsonValue::Uint(self.max_window_cpu_us)),
        ])
    }
}

/// Effective resource limits actually admitted on the host.
///
/// Whenever the host cannot enforce the requested envelope, `EffectiveLimits::disabled()`
/// is returned so serving continues with mining OFF.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EffectiveLimits {
    pub mining_active: bool,
    pub allocation_kind: AllocationKind,
    pub cpu_reservation_us_per_period: u64,
    pub cpu_ceiling_us_per_period: u64,
    pub quota_period_us: u64,
    pub burst_cap_us: u64,
    pub memory_limit_bytes: u64,
    pub storage_limit_bytes: u64,
    pub io_read_bytes_per_period: u64,
    pub io_write_bytes_per_period: u64,
    pub network_bytes_per_period: u64,
    pub max_pending_jobs: u32,
    pub max_pids: u32,
    pub accelerator_ms_per_period: u64,
    pub external_spend_microcents_per_window: u64,
    pub max_window_cpu_us: u64,
}

impl EffectiveLimits {
    pub const fn disabled(quota_period_us: u64) -> Self {
        Self {
            mining_active: false,
            allocation_kind: AllocationKind::Disabled,
            cpu_reservation_us_per_period: 0,
            cpu_ceiling_us_per_period: 0,
            quota_period_us,
            burst_cap_us: 0,
            memory_limit_bytes: 0,
            storage_limit_bytes: 0,
            io_read_bytes_per_period: 0,
            io_write_bytes_per_period: 0,
            network_bytes_per_period: 0,
            max_pending_jobs: 0,
            max_pids: 0,
            accelerator_ms_per_period: 0,
            external_spend_microcents_per_window: 0,
            max_window_cpu_us: 0,
        }
    }

    pub const fn from_requested(req: RequestedLimits) -> Self {
        Self {
            mining_active: !matches!(req.allocation_kind, AllocationKind::Disabled),
            allocation_kind: req.allocation_kind,
            cpu_reservation_us_per_period: req.cpu_reservation_us_per_period,
            cpu_ceiling_us_per_period: req.cpu_ceiling_us_per_period,
            quota_period_us: req.quota_period_us,
            burst_cap_us: req.burst_cap_us,
            memory_limit_bytes: req.memory_limit_bytes,
            storage_limit_bytes: req.storage_limit_bytes,
            io_read_bytes_per_period: req.io_read_bytes_per_period,
            io_write_bytes_per_period: req.io_write_bytes_per_period,
            network_bytes_per_period: req.network_bytes_per_period,
            max_pending_jobs: req.max_pending_jobs,
            max_pids: req.max_pids,
            accelerator_ms_per_period: req.accelerator_ms_per_period,
            external_spend_microcents_per_window: req.external_spend_microcents_per_window,
            max_window_cpu_us: req.max_window_cpu_us,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("mining_active", JsonValue::Bool(self.mining_active)),
            (
                "allocation_kind",
                JsonValue::from(self.allocation_kind.as_str()),
            ),
            (
                "cpu_reservation_us_per_period",
                JsonValue::Uint(self.cpu_reservation_us_per_period),
            ),
            (
                "cpu_ceiling_us_per_period",
                JsonValue::Uint(self.cpu_ceiling_us_per_period),
            ),
            ("quota_period_us", JsonValue::Uint(self.quota_period_us)),
            ("burst_cap_us", JsonValue::Uint(self.burst_cap_us)),
            (
                "memory_limit_bytes",
                JsonValue::Uint(self.memory_limit_bytes),
            ),
            (
                "storage_limit_bytes",
                JsonValue::Uint(self.storage_limit_bytes),
            ),
            (
                "io_read_bytes_per_period",
                JsonValue::Uint(self.io_read_bytes_per_period),
            ),
            (
                "io_write_bytes_per_period",
                JsonValue::Uint(self.io_write_bytes_per_period),
            ),
            (
                "network_bytes_per_period",
                JsonValue::Uint(self.network_bytes_per_period),
            ),
            (
                "max_pending_jobs",
                JsonValue::Uint(u64::from(self.max_pending_jobs)),
            ),
            ("max_pids", JsonValue::Uint(u64::from(self.max_pids))),
            (
                "accelerator_ms_per_period",
                JsonValue::Uint(self.accelerator_ms_per_period),
            ),
            (
                "external_spend_microcents_per_window",
                JsonValue::Uint(self.external_spend_microcents_per_window),
            ),
            ("max_window_cpu_us", JsonValue::Uint(self.max_window_cpu_us)),
        ])
    }
}

/// Complete fail-closed resolution comparing `requested_limits` vs `effective_limits`
/// and exposing exact `unavailable_reasons`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedMiningEnvelope {
    pub owner_id: String,
    pub policy_epoch: u64,
    pub policy_digest: Digest,
    pub requested_mode: MiningMode,
    pub effective_mode: MiningMode,
    pub mining_enabled: bool,
    pub allocation_kind: AllocationKind,
    pub enforcement_backend: Option<EnforcementBackend>,
    pub declared_enforcement_granularity_us: u64,
    pub allocated_service_millicores: u64,
    pub host_advertised_vcpus: u32,
    pub requested_limits: RequestedLimits,
    pub effective_limits: EffectiveLimits,
    pub unavailable_reasons: Vec<String>,
}

impl ResolvedMiningEnvelope {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("policy_epoch", JsonValue::Uint(self.policy_epoch)),
            (
                "policy_digest",
                JsonValue::from(self.policy_digest.to_hex()),
            ),
            (
                "requested_mode",
                JsonValue::from(self.requested_mode.as_str()),
            ),
            (
                "effective_mode",
                JsonValue::from(self.effective_mode.as_str()),
            ),
            ("mining_enabled", JsonValue::Bool(self.mining_enabled)),
            (
                "allocation_kind",
                JsonValue::from(self.allocation_kind.as_str()),
            ),
            (
                "enforcement_backend",
                match self.enforcement_backend {
                    Some(b) => JsonValue::from(b.as_str()),
                    None => JsonValue::Null,
                },
            ),
            (
                "declared_enforcement_granularity_us",
                JsonValue::Uint(self.declared_enforcement_granularity_us),
            ),
            (
                "allocated_service_millicores",
                JsonValue::Uint(self.allocated_service_millicores),
            ),
            (
                "host_advertised_vcpus",
                JsonValue::Uint(u64::from(self.host_advertised_vcpus)),
            ),
            ("requested_limits", self.requested_limits.to_json()),
            ("effective_limits", self.effective_limits.to_json()),
            (
                "unavailable_reasons",
                JsonValue::Array(
                    self.unavailable_reasons
                        .iter()
                        .map(|r| JsonValue::from(r.as_str()))
                        .collect(),
                ),
            ),
        ])
    }
}

/// Resolves a validated [`MiningPolicy`] against [`HostAllocationContext`] and
/// [`HostControlCapabilities`] using exact integer arithmetic (`u128`).
///
/// Fail-closed: if the host lacks headroom (without taking foreground guaranteed capacity)
/// or lacks required OS enforcement controls, `mining_enabled` is `false`, `effective_limits`
/// are zeroed, and exact `unavailable_reasons` are populated so foreground serving continues
/// uninterrupted with mining OFF.
pub fn resolve_mining_envelope(
    policy: &MiningPolicy,
    host: &HostAllocationContext,
    caps: &HostControlCapabilities,
) -> Result<ResolvedMiningEnvelope, MiningError> {
    policy.validate()?;
    let policy_digest = policy.policy_digest()?;
    let quota_period_us = policy.quota_period_ms.saturating_mul(1_000);

    if policy.mode == MiningMode::Disabled {
        return Ok(ResolvedMiningEnvelope {
            owner_id: policy.owner_id.clone(),
            policy_epoch: policy.policy_epoch,
            policy_digest,
            requested_mode: MiningMode::Disabled,
            effective_mode: MiningMode::Disabled,
            mining_enabled: false,
            allocation_kind: AllocationKind::Disabled,
            enforcement_backend: None,
            declared_enforcement_granularity_us: 0,
            allocated_service_millicores: host.allocated_service_millicores,
            host_advertised_vcpus: host.host_advertised_vcpus,
            requested_limits: RequestedLimits::disabled(quota_period_us),
            effective_limits: EffectiveLimits::disabled(quota_period_us),
            unavailable_reasons: Vec::new(),
        });
    }

    // Resolve CPU share strictly against allocated_service_millicores, NEVER host_advertised_vcpus!
    // Unit identity: 1 millicore * 1 ms = 1 us of CPU time.
    // quota_us = (allocated_service_millicores * cpu_share_bps * quota_period_ms) / 10_000
    let computed_quota_us_u128 = (u128::from(host.allocated_service_millicores)
        * u128::from(policy.cpu_share_bps)
        * u128::from(policy.quota_period_ms))
        / u128::from(BPS_SCALE);
    let computed_millicores_u128 = (u128::from(host.allocated_service_millicores)
        * u128::from(policy.cpu_share_bps))
    .div_ceil(u128::from(BPS_SCALE));
    let computed_burst_us_u128 =
        (computed_quota_us_u128 * u128::from(policy.burst_cap_bps)) / u128::from(BPS_SCALE);

    let cpu_quota_us = u64::try_from(computed_quota_us_u128).unwrap_or(u64::MAX);
    let cpu_millicores = u64::try_from(computed_millicores_u128).unwrap_or(u64::MAX);
    let burst_cap_us = u64::try_from(computed_burst_us_u128).unwrap_or(u64::MAX);

    let allocation_kind = match policy.mode {
        MiningMode::Disabled => AllocationKind::Disabled,
        MiningMode::Reserved => AllocationKind::DedicatedReservation,
        MiningMode::IdleOnly => AllocationKind::OpportunisticCeiling,
    };

    let requested_limits = RequestedLimits {
        allocation_kind,
        cpu_reservation_us_per_period: match policy.mode {
            MiningMode::Reserved => cpu_quota_us,
            MiningMode::IdleOnly | MiningMode::Disabled => 0,
        },
        cpu_ceiling_us_per_period: cpu_quota_us,
        quota_period_us,
        burst_cap_us,
        cpu_millicores_equivalent: cpu_millicores,
        memory_limit_bytes: policy.bounds.memory_limit_bytes,
        storage_limit_bytes: policy.bounds.storage_limit_bytes,
        io_read_bytes_per_period: policy.bounds.io_read_bytes_per_period,
        io_write_bytes_per_period: policy.bounds.io_write_bytes_per_period,
        network_bytes_per_period: policy.bounds.network_bytes_per_period,
        max_pending_jobs: policy.bounds.max_pending_jobs,
        max_pids: policy.bounds.max_pids,
        accelerator_ms_per_period: policy.bounds.accelerator_ms_per_period,
        external_spend_microcents_per_window: policy.bounds.external_spend_microcents_per_window,
        max_window_cpu_us: policy.bounds.max_window_cpu_us,
    };

    let mut unavailable_reasons: Vec<String> = Vec::new();

    if policy.health_thresholds.emergency_stop {
        unavailable_reasons.push("emergency_stop_active".to_string());
    }
    if host.allocated_service_millicores == 0 {
        unavailable_reasons.push("zero_allocated_service_capacity".to_string());
    }
    if host.allocated_service_millicores > host.host_allocatable_millicores {
        unavailable_reasons.push("allocated_service_exceeds_host_capacity".to_string());
    }
    if cpu_quota_us == 0 {
        unavailable_reasons.push("computed_cpu_quota_underflow_to_zero".to_string());
    }

    // Headroom checks in exact u128 (zero floor-truncation or u64 overflow bypass):
    // NEVER silently take guaranteed foreground capacity.
    if policy.mode == MiningMode::Reserved {
        let bps = u128::from(BPS_SCALE);
        let required_total_cpu_scaled = u128::from(host.foreground_guaranteed_millicores) * bps
            + u128::from(host.allocated_service_millicores) * u128::from(policy.cpu_share_bps);
        let host_allocatable_scaled = u128::from(host.host_allocatable_millicores) * bps;
        if required_total_cpu_scaled > host_allocatable_scaled {
            unavailable_reasons.push("insufficient_host_cpu_headroom_for_reserved_mining".into());
        }
    }
    let required_total_mem = u128::from(host.foreground_guaranteed_memory_bytes)
        + u128::from(policy.bounds.memory_limit_bytes);
    if required_total_mem > u128::from(host.host_allocatable_memory_bytes) {
        unavailable_reasons.push("insufficient_host_memory_headroom".into());
    }
    let required_total_storage = u128::from(host.foreground_guaranteed_storage_bytes)
        + u128::from(policy.bounds.storage_limit_bytes);
    if required_total_storage > u128::from(host.host_allocatable_storage_bytes) {
        unavailable_reasons.push("insufficient_host_storage_headroom".into());
    }
    if policy.bounds.accelerator_ms_per_period > 0 && !host.has_accelerator {
        unavailable_reasons.push("requested_accelerator_unavailable".into());
    }

    // OS enforcement controls check.
    let selected_backend = if caps.supports_cgroup_v2_systemd() {
        Some(EnforcementBackend::CgroupV2Systemd)
    } else if policy.mode == MiningMode::IdleOnly
        && policy.allow_ceiling_only_fallback
        && caps.supports_process_group_metered()
    {
        Some(EnforcementBackend::ProcessGroupMetered)
    } else {
        if !caps.os_is_linux {
            unavailable_reasons.push("non_linux_host_unsupported".into());
        }
        if !caps.cgroup_v2_available {
            unavailable_reasons.push("cgroup_v2_unavailable".into());
        }
        if !caps.cgroup_cpu_controller {
            unavailable_reasons.push("cgroup_cpu_controller_unavailable".into());
        }
        if !caps.cgroup_memory_controller {
            unavailable_reasons.push("cgroup_memory_controller_unavailable".into());
        }
        if !caps.cgroup_pids_controller {
            unavailable_reasons.push("cgroup_pids_controller_unavailable".into());
        }
        if !caps.systemd_user_scope_available {
            unavailable_reasons.push("systemd_user_scope_unavailable".into());
        }
        if !caps.procfs_available {
            unavailable_reasons.push("procfs_unavailable".into());
        }
        None
    };

    if unavailable_reasons.is_empty()
        && let Some(backend) = selected_backend
    {
        Ok(ResolvedMiningEnvelope {
            owner_id: policy.owner_id.clone(),
            policy_epoch: policy.policy_epoch,
            policy_digest,
            requested_mode: policy.mode,
            effective_mode: policy.mode,
            mining_enabled: true,
            allocation_kind,
            enforcement_backend: Some(backend),
            declared_enforcement_granularity_us: backend.granularity_us(),
            allocated_service_millicores: host.allocated_service_millicores,
            host_advertised_vcpus: host.host_advertised_vcpus,
            requested_limits,
            effective_limits: EffectiveLimits::from_requested(requested_limits),
            unavailable_reasons,
        })
    } else {
        Ok(ResolvedMiningEnvelope {
            owner_id: policy.owner_id.clone(),
            policy_epoch: policy.policy_epoch,
            policy_digest,
            requested_mode: policy.mode,
            effective_mode: MiningMode::Disabled,
            mining_enabled: false,
            allocation_kind: AllocationKind::Disabled,
            enforcement_backend: None,
            declared_enforcement_granularity_us: 0,
            allocated_service_millicores: host.allocated_service_millicores,
            host_advertised_vcpus: host.host_advertised_vcpus,
            requested_limits,
            effective_limits: EffectiveLimits::disabled(quota_period_us),
            unavailable_reasons,
        })
    }
}

// ---------------------------------------------------------------------------
// Strict float-free DSL parsing helpers
// ---------------------------------------------------------------------------

fn parse_u64_strict(s: &str, label: &str) -> Result<u64, MiningError> {
    let clean = s.trim().replace('_', "");
    if clean.is_empty() || !clean.bytes().all(|b| b.is_ascii_digit()) {
        return Err(MiningError::InvalidPolicy(format!(
            "invalid unsigned integer for {label}: '{s}'"
        )));
    }
    clean
        .parse::<u64>()
        .map_err(|_| MiningError::InvalidPolicy(format!("integer overflow for {label}: '{s}'")))
}

/// Parses exact decimal percentage like `5%`, `2.5%`, `0.25%` into basis points (`1% = 100 bps`)
/// with ZERO floating-point arithmetic.
fn parse_percent_to_bps(s: &str, label: &str) -> Result<u32, MiningError> {
    let body = s.trim().strip_suffix('%').ok_or_else(|| {
        MiningError::InvalidPolicy(format!("{label} must end with '%' (found '{s}')"))
    })?;
    let body = body.trim();
    if let Some((whole_s, frac_s)) = body.split_once('.') {
        if frac_s.is_empty() || frac_s.len() > 2 {
            return Err(MiningError::InvalidPolicy(format!(
                "{label} supports at most 2 decimal places (basis-point precision): '{s}'"
            )));
        }
        let whole = parse_u64_strict(whole_s, label)?;
        let frac = parse_u64_strict(frac_s, label)?;
        let scaled_frac = if frac_s.len() == 1 { frac * 10 } else { frac };
        let bps = whole
            .checked_mul(100)
            .and_then(|v| v.checked_add(scaled_frac))
            .ok_or_else(|| MiningError::InvalidPolicy(format!("{label} overflow: '{s}'")))?;
        u32::try_from(bps)
            .map_err(|_| MiningError::InvalidPolicy(format!("{label} exceeds u32: '{s}'")))
    } else {
        let whole = parse_u64_strict(body, label)?;
        let bps = whole
            .checked_mul(100)
            .ok_or_else(|| MiningError::InvalidPolicy(format!("{label} overflow: '{s}'")))?;
        u32::try_from(bps)
            .map_err(|_| MiningError::InvalidPolicy(format!("{label} exceeds u32: '{s}'")))
    }
}

/// Parses `"5% of allocated CPU time per 1 s"` (or `"5% per 100 ms"`).
fn parse_cpu_clause(val: &str) -> Result<(u32, u64), MiningError> {
    let (lhs, rhs) = val.split_once("per").ok_or_else(|| {
        MiningError::InvalidPolicy(format!(
            "cpu clause must contain 'per <period>' (found '{val}')"
        ))
    })?;
    let pct_token = lhs
        .split_whitespace()
        .next()
        .ok_or_else(|| MiningError::InvalidPolicy(format!("missing percentage in cpu: '{val}'")))?;
    let lhs_lower = lhs.to_ascii_lowercase();
    if lhs_lower.contains("host") || lhs_lower.contains("per process") {
        return Err(MiningError::InvalidPolicy(format!(
            "cpu share must resolve against allocated service capacity, not host/process: '{val}'"
        )));
    }
    let share_bps = parse_percent_to_bps(pct_token, "cpu")?;
    let period_ms = parse_duration_ms(rhs.trim(), "cpu period")?;
    Ok((share_bps, period_ms))
}

fn parse_byte_size(val: &str, label: &str) -> Result<u64, MiningError> {
    let parts: Vec<&str> = val.split_whitespace().collect();
    if parts.len() != 2 {
        return Err(MiningError::InvalidPolicy(format!(
            "{label} must be '<count> <unit>' (found '{val}')"
        )));
    }
    let n = parse_u64_strict(parts[0], label)?;
    let mult: u64 = match parts[1] {
        "B" => 1,
        "KiB" => 1024,
        "MiB" => 1024 * 1024,
        "GiB" => 1024 * 1024 * 1024,
        "KB" => 1_000,
        "MB" => 1_000_000,
        "GB" => 1_000_000_000,
        other => {
            return Err(MiningError::InvalidPolicy(format!(
                "unsupported byte unit '{other}' for {label}"
            )));
        }
    };
    n.checked_mul(mult)
        .ok_or_else(|| MiningError::InvalidPolicy(format!("byte size overflow for {label}")))
}

fn parse_duration_us(val: &str, label: &str) -> Result<u64, MiningError> {
    let parts: Vec<&str> = val.split_whitespace().collect();
    if parts.len() != 2 {
        return Err(MiningError::InvalidPolicy(format!(
            "{label} must be '<count> <unit>' (found '{val}')"
        )));
    }
    let n = parse_u64_strict(parts[0], label)?;
    let mult: u64 = match parts[1] {
        "us" => 1,
        "ms" => 1_000,
        "s" | "sec" | "secs" => 1_000_000,
        "m" | "min" | "mins" => 60 * 1_000_000,
        "h" | "hour" | "hours" => 3600 * 1_000_000,
        "d" | "day" | "days" => 86_400 * 1_000_000,
        other => {
            return Err(MiningError::InvalidPolicy(format!(
                "unsupported duration unit '{other}' for {label}"
            )));
        }
    };
    n.checked_mul(mult)
        .ok_or_else(|| MiningError::InvalidPolicy(format!("duration overflow for {label}")))
}

fn parse_duration_ms(val: &str, label: &str) -> Result<u64, MiningError> {
    let us = parse_duration_us(val, label)?;
    if us % 1_000 != 0 {
        return Err(MiningError::InvalidPolicy(format!(
            "{label} must be an integer number of milliseconds (found '{val}')"
        )));
    }
    Ok(us / 1_000)
}

fn parse_duration_secs(val: &str, label: &str) -> Result<u64, MiningError> {
    let us = parse_duration_us(val, label)?;
    if us % 1_000_000 != 0 {
        return Err(MiningError::InvalidPolicy(format!(
            "{label} must be an integer number of seconds (found '{val}')"
        )));
    }
    Ok(us / 1_000_000)
}

fn parse_objective_clause(val: &str) -> Result<(MiningObjectiveMetric, u64), MiningError> {
    let rest = val.strip_prefix("minimize").ok_or_else(|| {
        MiningError::InvalidPolicy(format!("objective must begin with 'minimize': '{val}'"))
    })?;
    let (metric_s, horizon_s) = rest.split_once("over").ok_or_else(|| {
        MiningError::InvalidPolicy(format!("objective must contain 'over <horizon>': '{val}'"))
    })?;
    let metric = MiningObjectiveMetric::parse_str(metric_s.trim())?;
    let horizon_secs = parse_duration_secs(horizon_s.trim(), "objective horizon")?;
    Ok((metric, horizon_secs))
}

fn parse_latency_condition(val: &str, op: char, label: &str) -> Result<(u32, u64), MiningError> {
    let (lhs, rhs) = val.split_once(op).ok_or_else(|| {
        MiningError::InvalidPolicy(format!(
            "{label} must use comparison operator '{op}' (found '{val}')"
        ))
    })?;
    let pct_bps = match lhs.trim() {
        "p99_latency" => 9900,
        "p95_latency" => 9500,
        "p90_latency" => 9000,
        "p50_latency" => 5000,
        other => {
            return Err(MiningError::InvalidPolicy(format!(
                "unsupported latency metric '{other}' in {label}"
            )));
        }
    };
    let lat_us = parse_duration_us(rhs.trim(), label)?;
    Ok((pct_bps, lat_us))
}
