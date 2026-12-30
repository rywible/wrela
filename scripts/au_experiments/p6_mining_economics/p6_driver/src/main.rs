#![forbid(unsafe_code)]

//! Tier 2B standalone live production-mining workload economics & control driver
//! for AU-P6 (`EXP-6: when does production mining pay?`, Design Contract G).
//!
//! Hard invariants:
//! - `#![forbid(unsafe_code)]`, zero third-party external crates, zero IEEE-754 floats
//!   in any payback, uncertainty, cost-accounting, or health-control calculation.
//! - Links and executes the REAL compiled Tier 2A crates:
//!   - `wrela_policy::mining::{policy, allocator, health_controller, host_controls}`
//!   - `wrela_sidecars::mining::profile_observer`
//!   - `wrela_serve_core::{WarmResidentRunner, ResidentServiceSession, CanonicalCheckpoint, ...}`
//! - Zero mocks of payback allocation, foreground health control, or privacy-scoped profiling.
//! - Measures real live RV64IM (`bwrap+seccomp-bpf+qemu-riscv64`) and Wasm
//!   (`bwrap+seccomp-bpf+wasmtime`) execution and canonical handoff transition costs on
//!   the host before parameterizing the 4-portfolio × 3-regime × 2-profile-source matrix.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use wrela_admit::cas::{CostBound, CostVec, ExecutionPlanId, TargetId};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_policy::mining::{
    AllocatorConfig, BackoffConfig, CandidateJobProposal, ControllerState, ExpectedPaybackEstimate,
    ExplorationReserveConfig, ForegroundHealthSample, HealthController, HealthThresholdPolicy,
    HostAllocationContext, HostControlCapabilities, IndependentResourceBounds, InvestmentClass,
    MiningMode, MiningObjective, MiningObjectiveMetric, MiningPolicy, MultiAxisCostReport,
    OperatorAuthority, OversizedJobPolicy, PauseReason, PaybackScheduler, PaybackUnit,
    ProfileScope, PromotionPolicy, REQUIRED_CHECKER_QUORUM, ResourceUnitConversion,
    SavingBeneficiary, SavingCreditShare, SavingsAttributionLedger, SignedSpendingLimit,
    SkippedJobReason, WorkloadDemandMap, probe_host_capabilities, probe_host_hardware,
    resolve_mining_envelope,
};
use wrela_serve_core::{
    CanonicalCheckpoint, MAX_RESIDENT_KV_KEYS, RESIDENT_DEFAULT_SCHEMA_VERSION, ResidentDeltaStore,
    ResidentExecutionMode, ResidentRunnerConfig, ResidentServiceSession, ResidentSnapshot,
    ResumeBinding, SecretMask, SidecarEventFrame, SidecarFrame, SidecarRunMeta, SidecarSink,
    WarmResidentRunner, atomic_write_private, delta_wal_path, local_rv64_resident_engine_available,
    local_wasm_resident_engine_available,
};
use wrela_sidecars::mining::{
    AllowedFeature, DerivedFeatureRequest, ExportSurface, FeatureReleaseRule, ProfileDestination,
    ProfileObserver, ProfileOptInPolicy, ProfilePin, ProfilePurpose, SecretCanaryScanner,
    WindowCloseReason,
};

const BPS_SCALE: u64 = 10_000;
const CANARY_A: u64 = 0xDEAD_BEEF_CAFE_BABEu64;
const CANARY_B: u64 = 0x5EED_C0DE_1337_BEEFu64;
const OPERATOR_KEY: &[u8] = b"wrela-au-p6-operator-spending-and-health-key-v1";
const ROGUE_KEY: &[u8] = b"wrela-au-p6-rogue-untrusted-miner-key";

// ---------------------------------------------------------------------------
// Deterministic SplitMix64 PRNG & Exact Integer Statistics (Zero Floats)
// ---------------------------------------------------------------------------

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15u64,
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15u64);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EBu64);
        z ^ (z >> 31)
    }

    fn bps_roll(&mut self) -> u32 {
        (self.next_u64() % BPS_SCALE) as u32
    }
}

fn matched_job_bps_roll(
    seed: u64,
    regime: WorkloadRegime,
    profile_source: ProfileSource,
    round: usize,
    job_id: &str,
) -> u32 {
    let mut h = seed
        ^ ((regime as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15))
        ^ ((profile_source as u64 + 1).wrapping_mul(0xBF58_476D_1CE4_E5B9))
        ^ ((round as u64 + 1).wrapping_mul(0x94D0_49BB_1331_11EB));
    for &b in job_id.as_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x1000_0000_01B3);
    }
    let mut r = Rng::new(h);
    r.bps_roll()
}

fn digest_tag(tag: &str) -> Digest {
    sha256(tag.as_bytes())
}

fn percentile_u64(samples: &[u64], num: usize, den: usize) -> u64 {
    if samples.is_empty() || den == 0 {
        return 0;
    }
    let mut s = samples.to_vec();
    s.sort_unstable();
    let rank = (s.len() * num).div_ceil(den);
    s[rank.saturating_sub(1).min(s.len() - 1)]
}

fn mean_u64(samples: &[u64]) -> u64 {
    if samples.is_empty() {
        return 0;
    }
    let sum: u128 = samples.iter().map(|&v| u128::from(v)).sum();
    (sum / (samples.len() as u128)) as u64
}

fn percentile_i128(samples: &[i128], num: usize, den: usize) -> i128 {
    if samples.is_empty() || den == 0 {
        return 0;
    }
    let mut s = samples.to_vec();
    s.sort_unstable();
    let rank = (s.len() * num).div_ceil(den);
    s[rank.saturating_sub(1).min(s.len() - 1)]
}

fn mean_i128(samples: &[i128]) -> i128 {
    if samples.is_empty() {
        return 0;
    }
    let sum: i128 = samples.iter().copied().fold(0i128, i128::saturating_add);
    sum / (samples.len() as i128)
}

fn i128_json(v: i128) -> JsonValue {
    match i64::try_from(v) {
        Ok(x) => JsonValue::Int(x),
        Err(_) => JsonValue::from(v.to_string()),
    }
}

fn u128_json(v: u128) -> JsonValue {
    match u64::try_from(v) {
        Ok(x) => JsonValue::Uint(x),
        Err(_) => JsonValue::from(v.to_string()),
    }
}

// ---------------------------------------------------------------------------
// Pre-Registered Protocol Parsed Structs (Exact Integer Parameters)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
struct CalibrationConstants {
    incumbent_op_a_us: u64,
    per_op_saving_hot_us: u64,
    incumbent_op_b_delta_us: u64,
    per_op_saving_op_b_bonus_us: u64,
    transition_cost_us: u64,
    contention_cost_us: u64,
    healthy_fg_base_latency_us: u64,
    rv64_guest_p50_min_us: u64,
    rv64_guest_p50_max_us: u64,
    wasm_guest_p50_min_us: u64,
    wasm_guest_p50_max_us: u64,
    transition_min_us: u64,
    transition_max_us: u64,
    foreground_p99_max_us: u64,
}

#[derive(Debug, Clone)]
struct ProtocolParams {
    seeds: Vec<u64>,
    millijoules_per_cpu_second: u64,
    microcents_per_dollar_cent: u64,
    unit_conversion: ResourceUnitConversion,
    probability_haircut_bps: u32,
    minimum_gain_bps: u32,
    declared_horizon_secs: u64,
    rounds_per_regime: usize,
    round_duration_secs: u64,
    health_policy: HealthThresholdPolicy,
    allocated_service_millicores: u64,
    mining_cpu_share_bps: u32,
    quota_period_ms: u64,
    expected_quota_us_per_period: u64,
    memory_limit_bytes: u64,
    storage_limit_bytes: u64,
    max_pending_jobs: u32,
    max_pids: u32,
    equal_aggregate_spend_ceiling_cpu_us: u64,
    per_round_budget_cpu_us: u64,
    max_single_job_cpu_us: u64,
    equal_aggregate_spend_ceiling_energy_mj: u64,
    equal_aggregate_spend_ceiling_money_mc: u64,
    protected_exploration_reserve_bps: u32,
    meta_search_cap_bps_adaptive: u32,
    min_application_return_bps: i128,
    min_exploration_return_bps: i128,
    backoff: BackoffConfig,
    calibration: CalibrationConstants,
    short_lived_lifetime_secs: u64,
    short_lived_burst_ops: u64,
    short_lived_post_burst_ops: u64,
    recurring_hot_ops: u64,
    recurring_secondary_ops: u64,
    reversal_round_index: usize,
    reversal_pre_a_ops: u64,
    reversal_pre_b_ops: u64,
    reversal_post_a_ops: u64,
    reversal_post_b_ops: u64,
    profile_service_id: String,
    profile_owner_id: String,
    profile_min_cohort_size: u64,
    profile_retention_secs: u64,
    profile_max_staleness_secs: u64,
    profile_drift_threshold_ppm: u64,
    profile_min_samples_for_drift: u64,
    profile_ring_capacity: usize,
}

impl ProtocolParams {
    fn load(path: &Path) -> Result<Self, String> {
        let raw = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let doc = parse_json(&raw).map_err(|e| format!("parse protocol_p6.json: {e}"))?;

        let seeds = doc
            .req_array("preregistered_seeds")?
            .iter()
            .map(|x| x.as_u64().ok_or_else(|| "seed must be u64".to_string()))
            .collect::<Result<Vec<_>, _>>()?;

        let pu = doc.req_object("price_units")?;
        let conv_obj = pu.req_object("explicit_unit_conversion")?;
        let unit_conversion = ResourceUnitConversion {
            microcents_per_cpu_second: conv_obj.req_u64("microcents_per_cpu_second")?,
            microcents_per_joule: conv_obj.req_u64("microcents_per_joule")?,
        };
        unit_conversion
            .validate()
            .map_err(|e| format!("unit_conversion: {e}"))?;

        let ub = doc.req_object("uncertainty_bounds")?;
        let ph = doc.req_object("payback_horizon")?;
        let fg = doc.req_object("foreground_limits")?;
        let health_policy =
            HealthThresholdPolicy::from_json(fg).map_err(|e| format!("foreground_limits: {e}"))?;

        let be = doc.req_object("budget_envelope")?;
        let bo = be.req_object("backoff_config")?;
        let backoff = BackoffConfig {
            prob_decay_factor_bps: u32::try_from(bo.req_u64("prob_decay_factor_bps")?)
                .map_err(|_| "prob_decay_factor_bps overflow")?,
            max_unproductive_streak: u32::try_from(bo.req_u64("max_unproductive_streak")?)
                .map_err(|_| "max_unproductive_streak overflow")?,
            base_backoff_ms: bo.req_u64("base_backoff_ms")?,
            max_backoff_ms: bo.req_u64("max_backoff_ms")?,
        };
        backoff.validate().map_err(|e| format!("backoff: {e}"))?;

        let cal = doc.req_object("calibration_constants")?;
        let sb = cal.req_object("live_anchor_sanity_bounds")?;
        let calibration = CalibrationConstants {
            incumbent_op_a_us: cal.req_u64("incumbent_op_a_us")?,
            per_op_saving_hot_us: cal.req_u64("per_op_saving_hot_us")?,
            incumbent_op_b_delta_us: cal.req_u64("incumbent_op_b_delta_us")?,
            per_op_saving_op_b_bonus_us: cal.req_u64("per_op_saving_op_b_bonus_us")?,
            transition_cost_us: cal.req_u64("transition_cost_us")?,
            contention_cost_us: cal.req_u64("contention_cost_us")?,
            healthy_fg_base_latency_us: cal.req_u64("healthy_fg_base_latency_us")?,
            rv64_guest_p50_min_us: sb.req_u64("rv64_guest_p50_min_us")?,
            rv64_guest_p50_max_us: sb.req_u64("rv64_guest_p50_max_us")?,
            wasm_guest_p50_min_us: sb.req_u64("wasm_guest_p50_min_us")?,
            wasm_guest_p50_max_us: sb.req_u64("wasm_guest_p50_max_us")?,
            transition_min_us: sb.req_u64("transition_min_us")?,
            transition_max_us: sb.req_u64("transition_max_us")?,
            foreground_p99_max_us: sb.req_u64("foreground_p99_max_us")?,
        };

        let regimes = doc.req_array("workload_regimes")?;
        let find_regime = |id: &str| -> Result<&JsonValue, String> {
            regimes
                .iter()
                .find(|r| r.req_str("id").ok() == Some(id))
                .ok_or_else(|| format!("missing regime '{id}' in protocol_p6.json"))
        };
        let r_short = find_regime("short_lived_workload")?;
        let r_rec = find_regime("recurring_demand")?;
        let r_rev = find_regime("regime_reversal")?;

        let po = doc.req_object("profile_observer_policy")?;

        Ok(Self {
            seeds,
            millijoules_per_cpu_second: pu.req_u64("millijoules_per_cpu_second")?,
            microcents_per_dollar_cent: pu.req_u64("microcents_per_dollar_cent")?,
            unit_conversion,
            probability_haircut_bps: u32::try_from(ub.req_u64("probability_haircut_bps")?)
                .map_err(|_| "probability_haircut_bps overflow")?,
            minimum_gain_bps: u32::try_from(ub.req_u64("minimum_gain_bps")?)
                .map_err(|_| "minimum_gain_bps overflow")?,
            declared_horizon_secs: ph.req_u64("declared_horizon_secs")?,
            rounds_per_regime: usize::try_from(ph.req_u64("rounds_per_regime")?)
                .map_err(|_| "rounds_per_regime overflow")?,
            round_duration_secs: ph.req_u64("round_duration_secs")?,
            health_policy,
            allocated_service_millicores: be.req_u64("allocated_service_millicores")?,
            mining_cpu_share_bps: u32::try_from(be.req_u64("mining_cpu_share_bps")?)
                .map_err(|_| "mining_cpu_share_bps overflow")?,
            quota_period_ms: be.req_u64("quota_period_ms")?,
            expected_quota_us_per_period: be.req_u64("expected_quota_us_per_period")?,
            memory_limit_bytes: be.req_u64("memory_limit_bytes")?,
            storage_limit_bytes: be.req_u64("storage_limit_bytes")?,
            max_pending_jobs: u32::try_from(be.req_u64("max_pending_jobs")?)
                .map_err(|_| "max_pending_jobs overflow")?,
            max_pids: u32::try_from(be.req_u64("max_pids")?).map_err(|_| "max_pids overflow")?,
            equal_aggregate_spend_ceiling_cpu_us: be
                .req_u64("equal_aggregate_spend_ceiling_cpu_us")?,
            per_round_budget_cpu_us: be.req_u64("per_round_budget_cpu_us")?,
            max_single_job_cpu_us: be.req_u64("max_single_job_cpu_us")?,
            equal_aggregate_spend_ceiling_energy_mj: be
                .req_u64("equal_aggregate_spend_ceiling_energy_mj")?,
            equal_aggregate_spend_ceiling_money_mc: be
                .req_u64("equal_aggregate_spend_ceiling_money_mc")?,
            protected_exploration_reserve_bps: u32::try_from(
                be.req_u64("protected_exploration_reserve_bps")?,
            )
            .map_err(|_| "protected_exploration_reserve_bps overflow")?,
            meta_search_cap_bps_adaptive: u32::try_from(
                be.req_u64("meta_search_cap_bps_adaptive")?,
            )
            .map_err(|_| "meta_search_cap_bps_adaptive overflow")?,
            min_application_return_bps: i128::from(be.req_u64("min_application_return_bps")?),
            min_exploration_return_bps: i128::from(be.req_u64("min_exploration_return_bps")?),
            backoff,
            calibration,
            short_lived_lifetime_secs: r_short.req_u64("useful_lifetime_secs")?,
            short_lived_burst_ops: r_short.req_u64("initial_burst_ops_per_horizon")?,
            short_lived_post_burst_ops: r_short.req_u64("post_burst_ops_per_horizon")?,
            recurring_hot_ops: r_rec.req_u64("sustained_hot_ops_per_horizon")?,
            recurring_secondary_ops: r_rec.req_u64("sustained_secondary_ops_per_horizon")?,
            reversal_round_index: usize::try_from(r_rev.req_u64("reversal_round_index")?)
                .map_err(|_| "reversal_round_index overflow")?,
            reversal_pre_a_ops: r_rev.req_u64("pre_shift_op_a_ops_per_horizon")?,
            reversal_pre_b_ops: r_rev.req_u64("pre_shift_op_b_ops_per_horizon")?,
            reversal_post_a_ops: r_rev.req_u64("post_shift_op_a_ops_per_horizon")?,
            reversal_post_b_ops: r_rev.req_u64("post_shift_op_b_ops_per_horizon")?,
            profile_service_id: po.req_str("service_id")?.to_string(),
            profile_owner_id: po.req_str("owner_id")?.to_string(),
            profile_min_cohort_size: po.req_u64("min_cohort_size")?,
            profile_retention_secs: po.req_u64("retention_secs")?,
            profile_max_staleness_secs: po.req_u64("max_staleness_secs")?,
            profile_drift_threshold_ppm: po.req_u64("drift_threshold_ppm")?,
            profile_min_samples_for_drift: po.req_u64("min_samples_for_drift")?,
            profile_ring_capacity: usize::try_from(po.req_u64("ring_capacity")?)
                .map_err(|_| "ring_capacity overflow")?,
        })
    }

    fn energy_mj_for_cpu_us(&self, cpu_us: u128) -> u128 {
        cpu_us
            .saturating_mul(u128::from(self.millijoules_per_cpu_second))
            .div_ceil(1_000_000)
    }

    fn money_mc_for_cpu_us(&self, cpu_us: u128) -> u128 {
        let energy_mj = self.energy_mj_for_cpu_us(cpu_us);
        self.unit_conversion
            .convert_to_microcents(cpu_us, energy_mj, 0)
    }

    fn signed_money_mc_for_cpu_us(&self, signed_cpu_us: i128) -> i128 {
        let abs_u = signed_cpu_us.unsigned_abs();
        let mc = self.money_mc_for_cpu_us(abs_u);
        let mc_i = i128::try_from(mc).unwrap_or(i128::MAX);
        if signed_cpu_us < 0 { -mc_i } else { mc_i }
    }

    fn signed_energy_mj_for_cpu_us(&self, signed_cpu_us: i128) -> i128 {
        let abs_u = signed_cpu_us.unsigned_abs();
        let mj = self.energy_mj_for_cpu_us(abs_u);
        let mj_i = i128::try_from(mj).unwrap_or(i128::MAX);
        if signed_cpu_us < 0 { -mj_i } else { mj_i }
    }
}

// ---------------------------------------------------------------------------
// 1. Live Host Envelope & Policy Resolution (Real `wrela_policy::mining::policy`)
// ---------------------------------------------------------------------------

fn run_live_policy_envelope_check(params: &ProtocolParams) -> Result<JsonValue, String> {
    let hw = probe_host_hardware();
    let caps = probe_host_capabilities();

    let mut policy = MiningPolicy::disabled(&params.profile_owner_id);
    policy.mode = MiningMode::Reserved;
    policy.cpu_share_bps = params.mining_cpu_share_bps;
    policy.quota_period_ms = params.quota_period_ms;
    policy.burst_cap_bps = 2_000;
    policy.bounds = IndependentResourceBounds {
        memory_limit_bytes: params.memory_limit_bytes,
        storage_limit_bytes: params.storage_limit_bytes,
        io_read_bytes_per_period: 64 * 1024 * 1024,
        io_write_bytes_per_period: 64 * 1024 * 1024,
        network_bytes_per_period: 0,
        max_pending_jobs: params.max_pending_jobs,
        max_pids: params.max_pids,
        accelerator_ms_per_period: 0,
        external_spend_microcents_per_window: params.equal_aggregate_spend_ceiling_money_mc,
        max_window_cpu_us: params.equal_aggregate_spend_ceiling_cpu_us,
        accounting_window_secs: params.declared_horizon_secs,
    };
    policy.profile_scope = ProfileScope::LocalPublicAggregates;
    policy.objective = MiningObjective {
        metric: MiningObjectiveMetric::TotalCpuSeconds,
        horizon_secs: params.declared_horizon_secs,
        minimum_gain_bps: params.minimum_gain_bps,
    };
    policy.health_thresholds = params.health_policy;
    policy.promotion = PromotionPolicy::AutomaticWithinSignedPolicy;
    policy.oversized_job_policy = OversizedJobPolicy::Queue;
    policy.required_checker_quorum = REQUIRED_CHECKER_QUORUM;
    policy.require_sandboxed_admission = true;
    policy.unit_conversion = Some(params.unit_conversion);
    policy
        .validate()
        .map_err(|e| format!("policy.validate: {e}"))?;

    let host_vcpus = hw.advertised_vcpus.max(16);
    let total_mc = u64::from(host_vcpus) * 1_000;
    let total_mem = hw.total_memory_bytes.max(16 * 1024 * 1024 * 1024);

    // Qualified host context (dedicated headroom above foreground guaranteed capacity).
    let qualified_ctx = HostAllocationContext {
        host_advertised_vcpus: host_vcpus,
        host_allocatable_millicores: total_mc,
        allocated_service_millicores: params.allocated_service_millicores,
        foreground_guaranteed_millicores: params.allocated_service_millicores,
        host_allocatable_memory_bytes: total_mem,
        foreground_guaranteed_memory_bytes: total_mem / 4,
        host_allocatable_storage_bytes: 100 * 1024 * 1024 * 1024,
        foreground_guaranteed_storage_bytes: 20 * 1024 * 1024 * 1024,
        has_accelerator: false,
    };
    let qualified_caps = HostControlCapabilities {
        os_is_linux: true,
        cgroup_v2_available: true,
        cgroup_cpu_controller: true,
        cgroup_memory_controller: true,
        cgroup_pids_controller: true,
        cgroup_freeze_supported: true,
        cgroup_kill_supported: true,
        systemd_user_scope_available: true,
        prlimit_available: true,
        procfs_available: true,
        signal_control_available: true,
    };
    let qualified_env = resolve_mining_envelope(&policy, &qualified_ctx, &qualified_caps)
        .map_err(|e| format!("resolve qualified envelope: {e}"))?;
    if !qualified_env.mining_enabled
        || qualified_env.effective_limits.cpu_reservation_us_per_period
            != params.expected_quota_us_per_period
    {
        return Err(format!(
            "expected mining_enabled=true and quota={}us, got enabled={} quota={}us",
            params.expected_quota_us_per_period,
            qualified_env.mining_enabled,
            qualified_env.effective_limits.cpu_reservation_us_per_period
        ));
    }

    // Live host probe resolution (honestly reports live VM cgroup/systemd capabilities).
    let live_env = resolve_mining_envelope(&policy, &qualified_ctx, &caps)
        .map_err(|e| format!("resolve live envelope: {e}"))?;

    // Unsupported host context (lacks cgroups + zero unallocated headroom -> MUST fail closed
    // with mining_enabled == false so serving continues with offline mining fallback!).
    let unsupported_ctx = HostAllocationContext {
        host_advertised_vcpus: 8,
        host_allocatable_millicores: 8_000,
        allocated_service_millicores: 8_000,
        foreground_guaranteed_millicores: 8_000,
        host_allocatable_memory_bytes: 4 * 1024 * 1024 * 1024,
        foreground_guaranteed_memory_bytes: 4 * 1024 * 1024 * 1024,
        host_allocatable_storage_bytes: 8 * 1024 * 1024 * 1024,
        foreground_guaranteed_storage_bytes: 8 * 1024 * 1024 * 1024,
        has_accelerator: false,
    };
    let unsupported_caps = HostControlCapabilities {
        os_is_linux: true,
        cgroup_v2_available: false,
        cgroup_cpu_controller: false,
        cgroup_memory_controller: false,
        cgroup_pids_controller: false,
        cgroup_freeze_supported: false,
        cgroup_kill_supported: false,
        systemd_user_scope_available: false,
        prlimit_available: false,
        procfs_available: true,
        signal_control_available: false,
    };
    let unsupported_env = resolve_mining_envelope(&policy, &unsupported_ctx, &unsupported_caps)
        .map_err(|e| format!("resolve unsupported envelope: {e}"))?;
    if unsupported_env.mining_enabled || unsupported_env.unavailable_reasons.is_empty() {
        return Err("unsupported host must fail closed with mining_enabled=false".into());
    }

    Ok(JsonValue::object(vec![
        (
            "host_advertised_vcpus",
            JsonValue::Uint(u64::from(hw.advertised_vcpus)),
        ),
        (
            "host_total_memory_bytes",
            JsonValue::Uint(hw.total_memory_bytes),
        ),
        (
            "live_cgroup_v2_available",
            JsonValue::Bool(caps.cgroup_v2_available),
        ),
        (
            "live_systemd_user_scope_available",
            JsonValue::Bool(caps.systemd_user_scope_available),
        ),
        ("live_host_envelope", live_env.to_json()),
        ("qualified_envelope", qualified_env.to_json()),
        ("unsupported_host_envelope", unsupported_env.to_json()),
        (
            "allocated_capacity_resolution_exact",
            JsonValue::Bool(
                qualified_env.effective_limits.cpu_reservation_us_per_period
                    == params.expected_quota_us_per_period
                    && qualified_env.allocated_service_millicores
                        == params.allocated_service_millicores,
            ),
        ),
        (
            "unsupported_host_fails_closed_to_offline",
            JsonValue::Bool(!unsupported_env.mining_enabled),
        ),
    ]))
}

// ---------------------------------------------------------------------------
// 2. Real Live RV64IM & Wasm Execution + Transition + ProfileObserver Anchor
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct LiveAnchorMetrics {
    json: JsonValue,
}

struct ScopedCwd {
    original: PathBuf,
}

impl ScopedCwd {
    fn enter(target: &Path) -> Result<Self, String> {
        let original = env::current_dir().map_err(|e| format!("current_dir: {e}"))?;
        env::set_current_dir(target)
            .map_err(|e| format!("set_current_dir({}): {e}", target.display()))?;
        Ok(Self { original })
    }
}

impl Drop for ScopedCwd {
    fn drop(&mut self) {
        let _ = env::set_current_dir(&self.original);
    }
}

fn make_resident_binding(
    behavior_tag: &str,
    target_tag: &str,
    receipt_tag: &str,
    epoch: u64,
) -> ResumeBinding {
    ResumeBinding {
        behavior_id: BehaviorId(digest_tag(behavior_tag)),
        target_id: TargetId(digest_tag(target_tag)),
        receipt_id: digest_tag(receipt_tag),
        repr_id: "direct_kv_65k".into(),
        core_kernel_id: CoreKernelId(digest_tag("p6:resident:kernel")),
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch,
    }
}

fn seed_resident_store(
    store_path: &Path,
    cas_root: &Path,
    binding: ResumeBinding,
    key_count: u64,
) -> Result<ResidentDeltaStore, String> {
    let mut initial = BTreeMap::new();
    for k in 0..key_count {
        initial.insert(k, 20_000 + k * 11);
    }
    let snap = ResidentSnapshot::build(binding.clone(), 0, Vec::new(), initial)
        .map_err(|e| format!("build snapshot: {e}"))?;
    let bytes = snap
        .encode_bytes()
        .map_err(|e| format!("encode snap: {e}"))?;
    atomic_write_private(store_path, &bytes)?;
    atomic_write_private(&delta_wal_path(store_path), &[])?;
    ResidentDeltaStore::open_existing(
        store_path,
        cas_root,
        binding,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("open seeded store: {e}"))
}

fn build_profile_policy(
    params: &ProtocolParams,
    profile_dir: PathBuf,
    handlers: &[&str],
) -> Result<ProfileOptInPolicy, String> {
    let mut allowed_features = BTreeSet::new();
    allowed_features.insert(AllowedFeature::HandlerFrequencies);
    allowed_features.insert(AllowedFeature::PublicSizeBuckets);
    allowed_features.insert(AllowedFeature::DeltaBuckets);
    allowed_features.insert(AllowedFeature::AggregateCostLatency);

    let mut release_rules = BTreeMap::new();
    release_rules.insert(
        AllowedFeature::HandlerFrequencies,
        FeatureReleaseRule::public_coarse("p6_handler_freq_v1", params.profile_min_cohort_size),
    );
    release_rules.insert(
        AllowedFeature::PublicSizeBuckets,
        FeatureReleaseRule::public_coarse("p6_size_buckets_v1", params.profile_min_cohort_size),
    );
    release_rules.insert(
        AllowedFeature::DeltaBuckets,
        FeatureReleaseRule::public_coarse("p6_delta_buckets_v1", params.profile_min_cohort_size),
    );
    release_rules.insert(
        AllowedFeature::AggregateCostLatency,
        FeatureReleaseRule::secret_safe_constant_cost(
            "p6_static_cost_v1",
            params.profile_min_cohort_size,
        ),
    );

    let allowed_handlers = handlers.iter().map(|s| (*s).to_string()).collect();

    Ok(ProfileOptInPolicy {
        enabled: true,
        service_id: params.profile_service_id.clone(),
        owner_id: params.profile_owner_id.clone(),
        purpose: ProfilePurpose::LocalSearchGuidance,
        allowed_features,
        release_rules,
        min_cohort_size: params.profile_min_cohort_size,
        retention_secs: params.profile_retention_secs,
        max_staleness_secs: params.profile_max_staleness_secs,
        destination: ProfileDestination::LocalDirectory(profile_dir),
        ring_capacity: params.profile_ring_capacity,
        drift_threshold_ppm: params.profile_drift_threshold_ppm,
        min_samples_for_drift: params.profile_min_samples_for_drift,
        public_occupancy_spec: None,
        public_size_spec: wrela_sidecars::mining::PublicSizeFieldSpec::PublicArgAndEffectCount,
        allowed_handlers,
        clear_private_derivatives: false,
    })
}

#[allow(clippy::too_many_arguments)]
fn make_live_sidecar_event(
    pin: &ProfilePin,
    kernel_id: CoreKernelId,
    event_seq: u64,
    handler_name: &str,
    primary_exec_us: u64,
    total_latency_us: u64,
    public_count: u64,
) -> SidecarFrame {
    // Include secret canary values in indices 4..6 marked in SecretMask & redacted_word_indices
    // so the real ProfileObserver proves ZERO leakage across all 4 export surfaces!
    SidecarFrame::Event(Box::new(SidecarEventFrame {
        spec_name: "p6_resident_kv".into(),
        behavior_id: pin.behavior_id,
        deploy_id: DeployId(digest_tag("p6:deploy:v1")),
        receipt_id: pin.realization_id,
        kernel_id,
        event_seq,
        cmd: 1,
        handler_name: handler_name.into(),
        handler_by_name: Some(handler_name.into()),
        handler_arity: 2,
        public_args: [event_seq, public_count, 0],
        redacted_arg_indices: vec![],
        explicit_entropy_seed: None,
        decision: "ok".into(),
        status: 0,
        reply: 1,
        reply_redacted: false,
        durable_seq: event_seq,
        public_pre_state: vec![public_count, 1024, 0, 0, CANARY_A, CANARY_B],
        public_post_state: vec![public_count + 1, 1024, 1, 0, CANARY_A, CANARY_B],
        redacted_word_indices: vec![4, 5],
        effects: vec![],
        primary_exec_us,
        total_latency_us,
        fsync_us: total_latency_us.saturating_sub(primary_exec_us),
    }))
}

#[derive(Debug, Clone)]
struct AuthorizedProfileRegimeSummary {
    post_buckets: BTreeMap<String, u64>,
    drift_detected: bool,
    json: JsonValue,
}

fn run_live_rv64_wasm_and_profile_anchor(
    repo_root: &Path,
    work_dir: &Path,
    params: &ProtocolParams,
    kernel_id: CoreKernelId,
) -> Result<
    (
        LiveAnchorMetrics,
        BTreeMap<String, AuthorizedProfileRegimeSummary>,
    ),
    String,
> {
    let cfg = ResidentRunnerConfig::default();
    let rv64_avail = local_rv64_resident_engine_available(&cfg);
    let wasm_avail = local_wasm_resident_engine_available(&cfg);
    if !rv64_avail || !wasm_avail {
        return Err(format!(
            "live sandboxed engines required on wrela-aws-heavy (rv64_avail={rv64_avail}, wasm_avail={wasm_avail})"
        ));
    }

    let root = work_dir.join("p6_live_anchor");
    let cas_root = root.join(".cas");
    let rv64_dir = root.join("rv64");
    let wasm_dir = root.join("wasm");
    let rv64_back_dir = root.join("rv64_back");
    for d in [&cas_root, &rv64_dir, &wasm_dir, &rv64_back_dir] {
        fs::create_dir_all(d).map_err(|e| e.to_string())?;
    }

    let rv64_bin = fs::read(repo_root.join("cas_seed/scale/resident_kv_65k_rv64.bin"))
        .map_err(|e| format!("read resident_kv_65k_rv64.bin: {e}"))?;
    let wasm_bin = fs::read(repo_root.join("cas_seed/scale/resident_kv_65k.wasm"))
        .map_err(|e| format!("read resident_kv_65k.wasm: {e}"))?;
    let adapter_bin = fs::read(repo_root.join("cas_seed/scale/scale_frame_adapter.wasm"))
        .map_err(|e| format!("read scale_frame_adapter.wasm: {e}"))?;

    const INITIAL_KEYS: u64 = 1024;
    const WARMUP_OPS: u64 = 64;
    const GUEST_OPS: u64 = 128;
    const DURABLE_OPS: u64 = 24;

    let b_rv64 = make_resident_binding("p6_kv_behavior", "rv64im", "rcpt_rv64_v1", 1);
    let store_rv64 = seed_resident_store(
        &rv64_dir.join("resident.snap"),
        &cas_root,
        b_rv64,
        INITIAL_KEYS,
    )?;
    let runner_rv64 = WarmResidentRunner::spawn_rv64_unverified_harness(&rv64_bin, cfg.clone())
        .map_err(|e| format!("spawn rv64 warm runner: {e}"))?;
    let mut sess_rv64 = ResidentServiceSession::attach_unverified_harness(
        runner_rv64,
        store_rv64,
        ResidentExecutionMode::ResidentIncremental,
        cas_root.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("attach rv64 session: {e}"))?;

    // Warm-up >= 32 ops (64 ops) before measuring pure in-guest RV64 execution to avoid
    // cold-start JIT/page-fault outliers skewing baseline p50/p99.
    for i in 0..WARMUP_OPS {
        let k = (i * 29 + 3) % INITIAL_KEYS;
        let _ = sess_rv64
            .runner_mut()
            .get_key(k)
            .map_err(|e| format!("rv64 warmup get_key: {e}"))?;
    }
    let mut rv64_guest_us = Vec::with_capacity(GUEST_OPS as usize);
    for i in 0..GUEST_OPS {
        let k = (i * 37 + 5) % INITIAL_KEYS;
        let t0 = Instant::now();
        let (present, _val, _acct) = sess_rv64
            .runner_mut()
            .get_key(k)
            .map_err(|e| format!("rv64 get_key: {e}"))?;
        rv64_guest_us.push(t0.elapsed().as_micros() as u64);
        if !present {
            return Err(format!("rv64 missing seeded key {k}"));
        }
    }

    // Measure durable RV64 put_key (includes WAL + fsync).
    let mut rv64_durable_us = Vec::with_capacity(DURABLE_OPS as usize);
    for i in 0..DURABLE_OPS {
        let k = (i * 41 + 7) % INITIAL_KEYS;
        let v = 0x5000_0000 + i * 173;
        let t0 = Instant::now();
        let _ = sess_rv64
            .put_key(k, v, Vec::new())
            .map_err(|e| format!("rv64 put_key: {e}"))?;
        rv64_durable_us.push(t0.elapsed().as_micros() as u64);
    }
    let rv64_parity = sess_rv64
        .verify_guest_store_parity()
        .map_err(|e| format!("rv64 parity: {e}"))?;
    if rv64_parity != INITIAL_KEYS as usize {
        return Err(format!("rv64 parity mismatch: {rv64_parity}"));
    }

    // Measure live RV64 -> Wasm canonical checkpoint & warm target attach transition blackout.
    let cp_path = root.join("rv64_to_wasm.cp.json");
    let t_tr1 = Instant::now();
    let _cp = sess_rv64
        .store()
        .export_canonical_checkpoint("rv64im", Some(&cp_path), None)?;
    drop(sess_rv64);
    let cp_loaded = CanonicalCheckpoint::load_and_verify(&cp_path)?;
    let b_wasm = make_resident_binding("p6_kv_behavior", "wasm_int", "rcpt_wasm_v2", 2);
    let store_wasm = ResidentDeltaStore::import_canonical_checkpoint(
        &wasm_dir.join("resident.snap"),
        &cas_root,
        b_wasm,
        &cp_loaded,
        None,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )?;
    let runner_wasm =
        WarmResidentRunner::spawn_wasm_unverified_harness(&wasm_bin, &adapter_bin, cfg.clone())
            .map_err(|e| format!("spawn wasm warm runner: {e}"))?;
    let mut sess_wasm = ResidentServiceSession::attach_unverified_harness(
        runner_wasm,
        store_wasm,
        ResidentExecutionMode::ResidentIncremental,
        cas_root.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("attach wasm session: {e}"))?;
    let rv64_to_wasm_transition_us = t_tr1.elapsed().as_micros() as u64;

    // Warm-up >= 32 ops (64 ops) before measuring pure in-guest Wasm execution so baseline
    // foreground p50/p99 is clean and unskewed by cold-start outliers.
    for i in 0..WARMUP_OPS {
        let k = (i * 29 + 3) % INITIAL_KEYS;
        let _ = sess_wasm
            .runner_mut()
            .get_key(k)
            .map_err(|e| format!("wasm warmup get_key: {e}"))?;
    }
    let mut wasm_guest_us = Vec::with_capacity(GUEST_OPS as usize);
    for i in 0..GUEST_OPS {
        let k = (i * 37 + 5) % INITIAL_KEYS;
        let t0 = Instant::now();
        let (present, _val, _acct) = sess_wasm
            .runner_mut()
            .get_key(k)
            .map_err(|e| format!("wasm get_key: {e}"))?;
        wasm_guest_us.push(t0.elapsed().as_micros() as u64);
        if !present {
            return Err(format!("wasm missing seeded key {k}"));
        }
    }

    // Measure live foreground latency under realistic background CPU contention (4 worker
    // threads actively executing SHA-256 search hashing, synchronized before the first op,
    // while foreground serves Wasm guest ops!).
    const BG_WORKERS: usize = 4;
    let stop_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ready_count = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let mut bg_threads = Vec::with_capacity(BG_WORKERS);
    for tid in 0..BG_WORKERS {
        let sf = std::sync::Arc::clone(&stop_flag);
        let rc = std::sync::Arc::clone(&ready_count);
        bg_threads.push(std::thread::spawn(move || {
            let mut acc = digest_tag(&format!("p6_bg_search_{tid}"));
            for _ in 0..32 {
                acc = sha256(acc.as_bytes());
            }
            rc.fetch_add(1, std::sync::atomic::Ordering::Release);
            while !sf.load(std::sync::atomic::Ordering::Relaxed) {
                acc = sha256(acc.as_bytes());
            }
            acc
        }));
    }
    while ready_count.load(std::sync::atomic::Ordering::Acquire) < BG_WORKERS {
        std::thread::yield_now();
    }
    let mut contended_fg_us = Vec::with_capacity(GUEST_OPS as usize);
    for i in 0..GUEST_OPS {
        let k = (i * 53 + 11) % INITIAL_KEYS;
        let t0 = Instant::now();
        let _ = sess_wasm
            .runner_mut()
            .get_key(k)
            .map_err(|e| format!("wasm contended get_key: {e}"))?;
        contended_fg_us.push(t0.elapsed().as_micros() as u64);
    }
    stop_flag.store(true, std::sync::atomic::Ordering::Relaxed);
    for th in bg_threads {
        let _ = th.join();
    }

    // Measure durable Wasm put_key.
    let mut wasm_durable_us = Vec::with_capacity(DURABLE_OPS as usize);
    for i in 0..DURABLE_OPS {
        let k = (i * 53 + 11) % INITIAL_KEYS;
        let v = 0x6000_0000 + i * 199;
        let t0 = Instant::now();
        let _ = sess_wasm
            .put_key(k, v, Vec::new())
            .map_err(|e| format!("wasm put_key: {e}"))?;
        wasm_durable_us.push(t0.elapsed().as_micros() as u64);
    }
    let wasm_parity = sess_wasm
        .verify_guest_store_parity()
        .map_err(|e| format!("wasm parity: {e}"))?;
    if wasm_parity != INITIAL_KEYS as usize {
        return Err(format!("wasm parity mismatch: {wasm_parity}"));
    }

    // Measure reverse Wasm -> RV64IM transition blackout.
    let cp_back_path = root.join("wasm_to_rv64.cp.json");
    let t_tr2 = Instant::now();
    let _cp_back =
        sess_wasm
            .store()
            .export_canonical_checkpoint("wasm_int", Some(&cp_back_path), None)?;
    drop(sess_wasm);
    let cp_back_loaded = CanonicalCheckpoint::load_and_verify(&cp_back_path)?;
    let b_rv64_back = make_resident_binding("p6_kv_behavior", "rv64im", "rcpt_rv64_v1", 3);
    let store_rv64_back = ResidentDeltaStore::import_canonical_checkpoint(
        &rv64_back_dir.join("resident.snap"),
        &cas_root,
        b_rv64_back,
        &cp_back_loaded,
        None,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )?;
    let runner_rv64_back = WarmResidentRunner::spawn_rv64_unverified_harness(&rv64_bin, cfg)
        .map_err(|e| format!("spawn rv64 back runner: {e}"))?;
    let mut sess_rv64_back = ResidentServiceSession::attach_unverified_harness(
        runner_rv64_back,
        store_rv64_back,
        ResidentExecutionMode::ResidentIncremental,
        cas_root.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("attach rv64 back session: {e}"))?;
    let wasm_to_rv64_transition_us = t_tr2.elapsed().as_micros() as u64;
    let back_parity = sess_rv64_back
        .verify_guest_store_parity()
        .map_err(|e| format!("rv64 back parity: {e}"))?;
    drop(sess_rv64_back);
    if back_parity != INITIAL_KEYS as usize {
        return Err(format!("rv64 back parity mismatch: {back_parity}"));
    }

    let rv64_guest_mean = mean_u64(&rv64_guest_us);
    let rv64_guest_p50 = percentile_u64(&rv64_guest_us, 50, 100);
    let rv64_guest_p95 = percentile_u64(&rv64_guest_us, 95, 100);
    let rv64_guest_p99 = percentile_u64(&rv64_guest_us, 99, 100);
    let wasm_guest_mean = mean_u64(&wasm_guest_us);
    let wasm_guest_p50 = percentile_u64(&wasm_guest_us, 50, 100);
    let wasm_guest_p95 = percentile_u64(&wasm_guest_us, 95, 100);
    let fg_base_p50 = wasm_guest_p50;
    let fg_base_p99 = percentile_u64(&wasm_guest_us, 99, 100);
    let fg_cont_p50 = percentile_u64(&contended_fg_us, 50, 100);
    let fg_cont_p99 = percentile_u64(&contended_fg_us, 99, 100);
    let measured_per_op_delta_p50_us = rv64_guest_p50.abs_diff(wasm_guest_p50);
    let measured_contention_delta_p50_us = fg_cont_p50.saturating_sub(fg_base_p50);
    let measured_contention_delta_us = fg_cont_p99.saturating_sub(fg_base_p99);

    let cal = params.calibration;
    let live_anchor_sanity_bounds_ok = rv64_guest_p50 >= cal.rv64_guest_p50_min_us
        && rv64_guest_p50 <= cal.rv64_guest_p50_max_us
        && wasm_guest_p50 >= cal.wasm_guest_p50_min_us
        && wasm_guest_p50 <= cal.wasm_guest_p50_max_us
        && rv64_to_wasm_transition_us >= cal.transition_min_us
        && rv64_to_wasm_transition_us <= cal.transition_max_us
        && wasm_to_rv64_transition_us >= cal.transition_min_us
        && wasm_to_rv64_transition_us <= cal.transition_max_us
        && fg_base_p99 <= cal.foreground_p99_max_us
        && fg_cont_p99 <= cal.foreground_p99_max_us;

    // -----------------------------------------------------------------------
    // Authorized Local ProfileObserver Summaries from Real Service Run Events
    // -----------------------------------------------------------------------
    // Enter `&root` via ScopedCwd and pass deterministic PID-free relative destination paths
    // (`profiles_<regime_id>`) so `ProfileOptInPolicy::policy_digest` and `DriftReport::report_digest`
    // are 100% deterministic across live re-runs while still persisting strictly inside the
    // isolated per-PID temp directory outside `.cas/`!
    let _cwd_guard = ScopedCwd::enter(&root)?;

    let mut secret_mask = SecretMask::default();
    secret_mask.word_indices.insert(4);
    secret_mask.word_indices.insert(5);

    let mut scanner = SecretCanaryScanner::new();
    scanner.add_u64_canary("p6_secret_canary_a", CANARY_A);
    scanner.add_u64_canary("p6_secret_canary_b", CANARY_B);

    let mut regime_profiles: BTreeMap<String, AuthorizedProfileRegimeSummary> = BTreeMap::new();
    let base_ts = 1_750_000_000u64;

    type HandlerMix<'a> = &'a [(&'a str, usize)];
    struct RegimeProfileSpec<'a> {
        regime_id: &'a str,
        w1_mix: HandlerMix<'a>,
        w2_mix: HandlerMix<'a>,
        do_handoff_split: bool,
    }

    let regime_specs = [
        RegimeProfileSpec {
            regime_id: "short_lived_workload",
            w1_mix: &[("op_a_hot", 42), ("op_b_hot", 8)],
            w2_mix: &[("op_a_hot", 5), ("idle_health", 55)],
            do_handoff_split: false,
        },
        RegimeProfileSpec {
            regime_id: "recurring_demand",
            w1_mix: &[("op_a_hot", 48), ("op_b_hot", 12)],
            w2_mix: &[("op_a_hot", 50), ("op_b_hot", 10)],
            do_handoff_split: true,
        },
        RegimeProfileSpec {
            regime_id: "regime_reversal",
            w1_mix: &[("op_a_hot", 51), ("op_b_hot", 9)],
            w2_mix: &[("op_a_hot", 9), ("op_b_hot", 51)],
            do_handoff_split: true,
        },
    ];

    for RegimeProfileSpec {
        regime_id,
        w1_mix,
        w2_mix,
        do_handoff_split,
    } in regime_specs
    {
        let prof_dir = PathBuf::from(format!("profiles_{regime_id}"));
        let pol = build_profile_policy(
            params,
            prof_dir.clone(),
            &["op_a_hot", "op_b_hot", "idle_health"],
        )?;
        let pin_rv64 = ProfilePin {
            service_id: params.profile_service_id.clone(),
            activation_id: format!("act_{regime_id}_rv64_v1"),
            behavior_id: BehaviorId(digest_tag(&format!("p6:behavior:{regime_id}"))),
            realization_id: digest_tag(&format!("p6:real:rv64:{regime_id}")),
            target_id: TargetId(digest_tag("rv64im")),
            plan_id: ExecutionPlanId(digest_tag("p6:plan:serial")),
            host_class: "m7i.8xlarge".into(),
        };
        let pin_wasm = ProfilePin {
            service_id: params.profile_service_id.clone(),
            activation_id: format!("act_{regime_id}_wasm_v2"),
            behavior_id: pin_rv64.behavior_id,
            realization_id: digest_tag(&format!("p6:real:wasm:{regime_id}")),
            target_id: TargetId(digest_tag("wasm_int")),
            plan_id: ExecutionPlanId(digest_tag("p6:plan:serial")),
            host_class: "m7i.8xlarge".into(),
        };

        let mut observer = ProfileObserver::new(
            pol,
            pin_rv64.clone(),
            secret_mask.clone(),
            Some(cas_root.clone()),
            base_ts,
        )
        .map_err(|e| format!("ProfileObserver::new({regime_id}): {e}"))?;

        let clock = std::sync::Arc::new(std::sync::atomic::AtomicU64::new(base_ts + 10));
        let mut sink = observer
            .make_sidecar_sink(128)
            .with_clock_handle(std::sync::Arc::clone(&clock));
        let pin_handle = sink.pin_handle();

        // Emit RunStart frame.
        let _ = sink.try_emit(&SidecarFrame::RunStart(Box::new(SidecarRunMeta {
            spec_name: "p6_resident_kv".into(),
            behavior_id: pin_rv64.behavior_id,
            deploy_id: DeployId(digest_tag("p6:deploy:v1")),
            receipt_id: pin_rv64.realization_id,
            bin_digest: digest_tag("resident_kv_65k_rv64"),
            kernel_id,
            state_word_count: 6,
            representative_cost: CostVec {
                alu: 96,
                mem: 24,
                branch: 8,
                mul_div: 0,
            },
            cost_bound: CostBound::zero(),
        })));

        // Window 1: emit live-timed RV64 service events through real ProfileSidecarSink!
        let mut seq = 1u64;
        for &(handler, count) in w1_mix {
            for k in 0..count {
                let lat_exec = rv64_guest_us[k % rv64_guest_us.len()];
                let lat_tot = rv64_durable_us[k % rv64_durable_us.len()];
                let ev = make_live_sidecar_event(
                    &pin_rv64, kernel_id, seq, handler, lat_exec, lat_tot, seq,
                );
                let _ = sink.try_emit(&ev);
                seq += 1;
            }
        }

        let (art1_opt, _dr1) = if do_handoff_split {
            // Real handoff window split so incumbent RV64 samples never credit incoming Wasm!
            let res = observer
                .on_handoff(pin_wasm.clone(), base_ts + 600)
                .map_err(|e| format!("ProfileObserver::on_handoff({regime_id}): {e}"))?;
            if let Ok(mut pg) = pin_handle.lock() {
                *pg = pin_wasm.clone();
            }
            res
        } else {
            observer
                .seal_window(base_ts + 600, WindowCloseReason::ScheduledRollover)
                .map_err(|e| format!("ProfileObserver::seal_window w1 ({regime_id}): {e}"))?
        };
        let art1 = art1_opt.ok_or_else(|| format!("missing sealed window 1 for {regime_id}"))?;

        // Window 2: advance clock and emit live-timed Wasm/post-shift service events!
        clock.store(base_ts + 900, std::sync::atomic::Ordering::Release);
        let active_pin_w2 = if do_handoff_split {
            &pin_wasm
        } else {
            &pin_rv64
        };
        for &(handler, count) in w2_mix {
            for k in 0..count {
                let lat_exec = wasm_guest_us[k % wasm_guest_us.len()];
                let lat_tot = wasm_durable_us[k % wasm_durable_us.len()];
                let ev = make_live_sidecar_event(
                    active_pin_w2,
                    kernel_id,
                    seq,
                    handler,
                    lat_exec,
                    lat_tot,
                    seq,
                );
                let _ = sink.try_emit(&ev);
                seq += 1;
            }
        }

        let (art2_opt, dr2_opt) = observer
            .seal_window(base_ts + 1200, WindowCloseReason::ScheduledRollover)
            .map_err(|e| format!("ProfileObserver::seal_window w2 ({regime_id}): {e}"))?;
        let art2 = art2_opt.ok_or_else(|| format!("missing sealed window 2 for {regime_id}"))?;
        let dr2 = dr2_opt.ok_or_else(|| format!("missing drift report w2 for {regime_id}"))?;

        // Export ALL 3 portable surfaces and audit ALL 4 surfaces with SecretCanaryScanner!
        let worker_snap = observer
            .export_worker_snapshot(&art2.window, base_ts + 1210, Some(&dr2), true)
            .map_err(|e| format!("export_worker_snapshot({regime_id}): {e}"))?;
        let fleet_exp = observer
            .export_fleet_summary(&art2.window, base_ts + 1210, Some(&dr2))
            .map_err(|e| format!("export_fleet_summary({regime_id}): {e}"))?;
        let pub_sum = observer
            .export_public_summary(&art2.window, base_ts + 1210, Some(&dr2))
            .map_err(|e| format!("export_public_summary({regime_id}): {e}"))?;

        let stored_audit = scanner
            .audit_directory(&prof_dir)
            .map_err(|e| format!("audit_directory({regime_id}): {e}"))?;
        let worker_bytes = worker_snap.to_json().to_canonical_string().into_bytes();
        let fleet_bytes = fleet_exp.to_json().to_canonical_string().into_bytes();
        let public_bytes = pub_sum.to_json().to_canonical_string().into_bytes();
        let surf_audit = scanner
            .verify_no_canaries(&[
                (ExportSurface::WorkerInput, &worker_bytes),
                (ExportSurface::FleetExport, &fleet_bytes),
                (ExportSurface::PublicSummary, &public_bytes),
            ])
            .map_err(|e| format!("canary audit({regime_id}): {e}"))?;

        let canary_clean = stored_audit.clean && surf_audit.clean;
        let handoff_split_ok = !do_handoff_split
            || (art1.window.pin.realization_id == pin_rv64.realization_id
                && art2.window.pin.realization_id == pin_wasm.realization_id
                && art1.window.profile_revision < art2.window.profile_revision);

        let summary_json = JsonValue::object(vec![
            ("regime_id", JsonValue::from(regime_id)),
            (
                "pre_window_rev",
                JsonValue::Uint(art1.window.profile_revision),
            ),
            (
                "post_window_rev",
                JsonValue::Uint(art2.window.profile_revision),
            ),
            (
                "pre_accepted_samples",
                JsonValue::Uint(art1.window.accepted_samples),
            ),
            (
                "post_accepted_samples",
                JsonValue::Uint(art2.window.accepted_samples),
            ),
            (
                "pre_buckets",
                JsonValue::Object(
                    art1.window
                        .public_buckets
                        .iter()
                        .map(|(k, &v)| (k.clone(), JsonValue::Uint(v)))
                        .collect(),
                ),
            ),
            (
                "post_buckets",
                JsonValue::Object(
                    art2.window
                        .public_buckets
                        .iter()
                        .map(|(k, &v)| (k.clone(), JsonValue::Uint(v)))
                        .collect(),
                ),
            ),
            ("drift_detected", JsonValue::Bool(dr2.drift_detected)),
            ("tv_distance_ppm", JsonValue::Uint(dr2.max_tv_distance_ppm)),
            ("l1_distance_ppm", JsonValue::Uint(dr2.max_l1_distance_ppm)),
            (
                "drift_threshold_ppm",
                JsonValue::Uint(dr2.drift_threshold_ppm),
            ),
            (
                "invalidates_ranking",
                JsonValue::Bool(dr2.invalidates_ranking),
            ),
            (
                "invalidates_proofs",
                JsonValue::Bool(dr2.invalidates_proofs),
            ),
            (
                "changes_behavior_id",
                JsonValue::Bool(dr2.changes_behavior_id),
            ),
            ("handoff_split_verified", JsonValue::Bool(handoff_split_ok)),
            ("canary_audit_clean", JsonValue::Bool(canary_clean)),
            (
                "dropped_samples",
                JsonValue::Uint(art1.window.dropped_samples + art2.window.dropped_samples),
            ),
            (
                "worker_snapshot_digest",
                JsonValue::Str(worker_snap.snapshot_digest().to_hex()),
            ),
            (
                "drift_report_digest",
                JsonValue::Str(dr2.report_digest.to_hex()),
            ),
        ]);

        regime_profiles.insert(
            regime_id.to_string(),
            AuthorizedProfileRegimeSummary {
                post_buckets: art2.window.public_buckets,
                drift_detected: dr2.drift_detected,
                json: summary_json,
            },
        );
    }

    drop(_cwd_guard);
    let _ = fs::remove_dir_all(&root);

    let anchor_json = JsonValue::object(vec![
        (
            "sandbox_rv64",
            JsonValue::from("bwrap+seccomp-bpf+qemu-riscv64"),
        ),
        (
            "sandbox_wasm",
            JsonValue::from("bwrap+seccomp-bpf+wasmtime"),
        ),
        ("initial_keys", JsonValue::Uint(INITIAL_KEYS)),
        ("warmup_ops", JsonValue::Uint(WARMUP_OPS)),
        ("guest_ops_measured", JsonValue::Uint(GUEST_OPS)),
        ("durable_ops_measured", JsonValue::Uint(DURABLE_OPS)),
        ("contention_bg_workers", JsonValue::from(BG_WORKERS)),
        ("rv64_guest_op_mean_us", JsonValue::Uint(rv64_guest_mean)),
        ("rv64_guest_op_p50_us", JsonValue::Uint(rv64_guest_p50)),
        ("rv64_guest_op_p95_us", JsonValue::Uint(rv64_guest_p95)),
        ("rv64_guest_op_p99_us", JsonValue::Uint(rv64_guest_p99)),
        ("wasm_guest_op_mean_us", JsonValue::Uint(wasm_guest_mean)),
        ("wasm_guest_op_p50_us", JsonValue::Uint(wasm_guest_p50)),
        ("wasm_guest_op_p95_us", JsonValue::Uint(wasm_guest_p95)),
        ("wasm_guest_op_p99_us", JsonValue::Uint(fg_base_p99)),
        (
            "rv64_durable_put_p50_us",
            JsonValue::Uint(percentile_u64(&rv64_durable_us, 50, 100)),
        ),
        (
            "rv64_durable_put_p99_us",
            JsonValue::Uint(percentile_u64(&rv64_durable_us, 99, 100)),
        ),
        (
            "wasm_durable_put_p50_us",
            JsonValue::Uint(percentile_u64(&wasm_durable_us, 50, 100)),
        ),
        (
            "wasm_durable_put_p99_us",
            JsonValue::Uint(percentile_u64(&wasm_durable_us, 99, 100)),
        ),
        (
            "rv64_to_wasm_transition_us",
            JsonValue::Uint(rv64_to_wasm_transition_us),
        ),
        (
            "wasm_to_rv64_transition_us",
            JsonValue::Uint(wasm_to_rv64_transition_us),
        ),
        (
            "measured_per_op_delta_us",
            JsonValue::Uint(measured_per_op_delta_p50_us),
        ),
        (
            "measured_per_op_delta_p50_us",
            JsonValue::Uint(measured_per_op_delta_p50_us),
        ),
        ("foreground_baseline_p50_us", JsonValue::Uint(fg_base_p50)),
        ("foreground_baseline_p99_us", JsonValue::Uint(fg_base_p99)),
        ("foreground_contended_p50_us", JsonValue::Uint(fg_cont_p50)),
        ("foreground_contended_p99_us", JsonValue::Uint(fg_cont_p99)),
        (
            "measured_contention_delta_p50_us",
            JsonValue::Uint(measured_contention_delta_p50_us),
        ),
        (
            "measured_contention_delta_us",
            JsonValue::Uint(measured_contention_delta_us),
        ),
        ("guest_parity_verified", JsonValue::Bool(true)),
        (
            "live_anchor_sanity_bounds_verified",
            JsonValue::Bool(live_anchor_sanity_bounds_ok),
        ),
    ]);

    let anchor = LiveAnchorMetrics { json: anchor_json };

    Ok((anchor, regime_profiles))
}

// ---------------------------------------------------------------------------
// 3. Portfolio Economics Simulation Engine (Real PaybackScheduler + HealthController)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PortfolioArm {
    FixedExecutionOnly,
    KnowledgeOnly,
    MetaSearch,
    AdaptivePortfolio,
}

impl PortfolioArm {
    const ALL: [Self; 4] = [
        Self::FixedExecutionOnly,
        Self::KnowledgeOnly,
        Self::MetaSearch,
        Self::AdaptivePortfolio,
    ];

    const fn as_str(self) -> &'static str {
        match self {
            Self::FixedExecutionOnly => "fixed_execution_only",
            Self::KnowledgeOnly => "knowledge_only",
            Self::MetaSearch => "meta_search",
            Self::AdaptivePortfolio => "adaptive_portfolio",
        }
    }

    fn allows_class(self, cls: InvestmentClass) -> bool {
        match self {
            Self::FixedExecutionOnly => cls == InvestmentClass::ApplicationExecution,
            Self::KnowledgeOnly => cls == InvestmentClass::ReusableKnowledge,
            Self::MetaSearch => cls == InvestmentClass::MetaSearch,
            Self::AdaptivePortfolio => true,
        }
    }

    fn reserve_bps(self, params: &ProtocolParams) -> u32 {
        match self {
            Self::FixedExecutionOnly => 0,
            Self::KnowledgeOnly | Self::MetaSearch => BPS_SCALE as u32,
            Self::AdaptivePortfolio => params.protected_exploration_reserve_bps,
        }
    }

    fn meta_cap_bps(self, params: &ProtocolParams) -> u32 {
        match self {
            Self::FixedExecutionOnly | Self::KnowledgeOnly => 0,
            Self::MetaSearch => BPS_SCALE as u32,
            Self::AdaptivePortfolio => params.meta_search_cap_bps_adaptive,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WorkloadRegime {
    ShortLived,
    RecurringDemand,
    RegimeReversal,
}

impl WorkloadRegime {
    const ALL: [Self; 3] = [
        Self::ShortLived,
        Self::RecurringDemand,
        Self::RegimeReversal,
    ];

    const fn as_str(self) -> &'static str {
        match self {
            Self::ShortLived => "short_lived_workload",
            Self::RecurringDemand => "recurring_demand",
            Self::RegimeReversal => "regime_reversal",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProfileSource {
    OfflineSyntheticReplay,
    AuthorizedLocalProfileSummary,
}

impl ProfileSource {
    const ALL: [Self; 2] = [
        Self::OfflineSyntheticReplay,
        Self::AuthorizedLocalProfileSummary,
    ];

    const fn as_str(self) -> &'static str {
        match self {
            Self::OfflineSyntheticReplay => "offline_synthetic_replay",
            Self::AuthorizedLocalProfileSummary => "authorized_local_profile_summary",
        }
    }
}

#[derive(Debug, Clone)]
struct CostBreakdownUs {
    search_cost_us: u128,
    measurement_cost_us: u128,
    failed_jobs_cost_us: u128,
    verification_cost_us: u128,
    transition_blackout_cost_us: u128,
    foreground_contention_cost_us: u128,
}

impl CostBreakdownUs {
    fn zero() -> Self {
        Self {
            search_cost_us: 0,
            measurement_cost_us: 0,
            failed_jobs_cost_us: 0,
            verification_cost_us: 0,
            transition_blackout_cost_us: 0,
            foreground_contention_cost_us: 0,
        }
    }

    fn total(&self) -> u128 {
        self.search_cost_us
            .saturating_add(self.measurement_cost_us)
            .saturating_add(self.failed_jobs_cost_us)
            .saturating_add(self.verification_cost_us)
            .saturating_add(self.transition_blackout_cost_us)
            .saturating_add(self.foreground_contention_cost_us)
    }

    fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("search_cost_us", u128_json(self.search_cost_us)),
            ("measurement_cost_us", u128_json(self.measurement_cost_us)),
            ("failed_jobs_cost_us", u128_json(self.failed_jobs_cost_us)),
            ("verification_cost_us", u128_json(self.verification_cost_us)),
            (
                "transition_blackout_cost_us",
                u128_json(self.transition_blackout_cost_us),
            ),
            (
                "foreground_contention_cost_us",
                u128_json(self.foreground_contention_cost_us),
            ),
            ("total_cost_us", u128_json(self.total())),
        ])
    }
}

#[derive(Debug, Clone)]
struct StopInvestingDecision {
    regime: String,
    arm: String,
    profile_source: String,
    seed: u64,
    round: usize,
    effective_budget_cpu_us: u64,
    returned_to_idle_cpu_us: u64,
    granted_jobs: usize,
    skipped_negative_ev_jobs: usize,
    positive_ev_jobs_remaining: usize,
    reason: String,
}

impl StopInvestingDecision {
    fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("decision", JsonValue::from("stop_investing")),
            ("action", JsonValue::from("return_capacity_to_idle")),
            ("regime", JsonValue::from(self.regime.as_str())),
            ("arm", JsonValue::from(self.arm.as_str())),
            (
                "profile_source",
                JsonValue::from(self.profile_source.as_str()),
            ),
            ("seed", JsonValue::Uint(self.seed)),
            ("round", JsonValue::from(self.round)),
            (
                "effective_budget_cpu_us",
                JsonValue::Uint(self.effective_budget_cpu_us),
            ),
            (
                "returned_to_idle_cpu_us",
                JsonValue::Uint(self.returned_to_idle_cpu_us),
            ),
            ("granted_jobs", JsonValue::from(self.granted_jobs)),
            (
                "skipped_negative_ev_jobs",
                JsonValue::from(self.skipped_negative_ev_jobs),
            ),
            (
                "positive_ev_jobs_remaining",
                JsonValue::from(self.positive_ev_jobs_remaining),
            ),
            ("reason", JsonValue::from(self.reason.as_str())),
        ])
    }
}

#[derive(Debug, Clone)]
struct SwitchDecisionRecord {
    switch_id: String,
    regime: String,
    arm: String,
    profile_source: String,
    incumbent_cost_per_op_us: u64,
    candidate_cost_per_op_us: u64,
    per_op_speedup_us: u64,
    remaining_eligible_ops: u64,
    gross_remaining_savings_us: u128,
    verification_cost_us: u128,
    transition_blackout_cost_us: u128,
    foreground_contention_cost_us: u128,
    total_switch_overhead_us: u128,
    net_switch_value_us: i128,
    switch_accepted: bool,
    reason: String,
}

impl SwitchDecisionRecord {
    fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("switch_id", JsonValue::from(self.switch_id.as_str())),
            ("regime", JsonValue::from(self.regime.as_str())),
            ("arm", JsonValue::from(self.arm.as_str())),
            (
                "profile_source",
                JsonValue::from(self.profile_source.as_str()),
            ),
            (
                "incumbent_cost_per_op_us",
                JsonValue::Uint(self.incumbent_cost_per_op_us),
            ),
            (
                "candidate_cost_per_op_us",
                JsonValue::Uint(self.candidate_cost_per_op_us),
            ),
            ("per_op_speedup_us", JsonValue::Uint(self.per_op_speedup_us)),
            (
                "remaining_eligible_ops",
                JsonValue::Uint(self.remaining_eligible_ops),
            ),
            (
                "gross_remaining_savings_us",
                u128_json(self.gross_remaining_savings_us),
            ),
            ("verification_cost_us", u128_json(self.verification_cost_us)),
            (
                "transition_blackout_cost_us",
                u128_json(self.transition_blackout_cost_us),
            ),
            (
                "foreground_contention_cost_us",
                u128_json(self.foreground_contention_cost_us),
            ),
            (
                "total_switch_overhead_us",
                u128_json(self.total_switch_overhead_us),
            ),
            ("net_switch_value_us", i128_json(self.net_switch_value_us)),
            ("switch_accepted", JsonValue::Bool(self.switch_accepted)),
            ("reason", JsonValue::from(self.reason.as_str())),
        ])
    }
}

#[derive(Debug, Clone)]
struct SeedRunOutcome {
    seed: u64,
    aggregate_spend_ceiling_cpu_us: u64,
    reserved_granted_cpu_us: u128,
    actual_spent_cpu_us: u128,
    unspent_reservation_reclaimed_cpu_us: u128,
    returned_to_idle_cpu_us: u128,
    exploration_reserve_cpu_us_granted: u128,
    exploration_reserve_jobs_funded: u64,
    predicted_net_cpu_us: i128,
    realized_savings_cpu_us: u128,
    realized_cost_cpu_us: u128,
    realized_net_cpu_us: i128,
    prediction_error_signed_cpu_us: i128,
    forecasts_counted_as_realized: bool,
    pending_unverified_forecasts_count: usize,
    admitted_jobs_count: u64,
    failed_jobs_count: u64,
    backoff_skips_count: u64,
    negative_ev_skips_count: u64,
    reallocated_to_op_b_cpu_us: u128,
    costs: CostBreakdownUs,
    attributed_execution_cpu_us: u128,
    attributed_lemma_cpu_us: u128,
    attributed_miner_cpu_us: u128,
    stop_investing_decisions: Vec<StopInvestingDecision>,
    switch_decisions: Vec<SwitchDecisionRecord>,
}

/// Evaluates whether installing an already-mined candidate switch is net-positive over the
/// remaining eligible workload AFTER charging 6-kernel verification, transition blackout,
/// and foreground contention costs (with conservative uncertainty haircut).
#[allow(clippy::too_many_arguments)]
fn evaluate_switch_gate(
    switch_id: String,
    regime: &str,
    arm: &str,
    profile_source: &str,
    incumbent_cost_per_op_us: u64,
    candidate_cost_per_op_us: u64,
    remaining_eligible_ops: u64,
    verification_cost_us: u64,
    transition_blackout_cost_us: u64,
    foreground_contention_cost_us: u64,
    minimum_gain_bps: u32,
) -> SwitchDecisionRecord {
    let per_op_speedup = incumbent_cost_per_op_us.saturating_sub(candidate_cost_per_op_us);
    let gross_remaining_savings =
        u128::from(per_op_speedup).saturating_mul(u128::from(remaining_eligible_ops));
    let total_overhead = u128::from(verification_cost_us)
        .saturating_add(u128::from(transition_blackout_cost_us))
        .saturating_add(u128::from(foreground_contention_cost_us));
    let net_switch = i128::try_from(gross_remaining_savings)
        .unwrap_or(i128::MAX)
        .saturating_sub(i128::try_from(total_overhead).unwrap_or(i128::MAX));

    // Also require minimum relative per-op gain >= minimum_gain_bps AND strictly positive net value!
    let rel_gain_bps = if incumbent_cost_per_op_us > 0 {
        (u128::from(per_op_speedup) * u128::from(BPS_SCALE)) / u128::from(incumbent_cost_per_op_us)
    } else {
        0
    };
    let accepted =
        per_op_speedup > 0 && net_switch > 0 && rel_gain_bps >= u128::from(minimum_gain_bps);
    let reason = if accepted {
        "net_positive_after_verification_transition_and_contention".to_string()
    } else if per_op_speedup == 0 {
        "no_per_op_speedup".to_string()
    } else if net_switch <= 0 {
        "net_negative_after_verification_and_transition_costs".to_string()
    } else {
        "below_minimum_gain_bps_threshold".to_string()
    };

    SwitchDecisionRecord {
        switch_id,
        regime: regime.to_string(),
        arm: arm.to_string(),
        profile_source: profile_source.to_string(),
        incumbent_cost_per_op_us,
        candidate_cost_per_op_us,
        per_op_speedup_us: per_op_speedup,
        remaining_eligible_ops,
        gross_remaining_savings_us: gross_remaining_savings,
        verification_cost_us: u128::from(verification_cost_us),
        transition_blackout_cost_us: u128::from(transition_blackout_cost_us),
        foreground_contention_cost_us: u128::from(foreground_contention_cost_us),
        total_switch_overhead_us: total_overhead,
        net_switch_value_us: net_switch,
        switch_accepted: accepted,
        reason,
    }
}

fn setup_healthy_controller(
    params: &ProtocolParams,
    controller_id: &str,
    now_ms: u64,
) -> Result<(HealthController, OperatorAuthority), String> {
    let auth = OperatorAuthority::new("p6_lab_operator", OPERATOR_KEY.to_vec());
    let hc = HealthController::new(controller_id, params.health_policy, &auth, now_ms)
        .map_err(|e| format!("HealthController::new: {e}"))?;
    hc.record_accounting_heartbeat(now_ms);
    for i in 0..u64::from(params.health_policy.min_samples) {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: now_ms.saturating_sub(100) + i * 4,
            latency_us: 1_200 + (i % 5) * 80,
            memory_pressure_bps: 4_500,
            foreground_cpu_utilization_bps: 5_000,
        });
    }
    let dec = hc.evaluate(now_ms);
    if !dec.mining_permitted || dec.state != ControllerState::Active {
        return Err(format!(
            "expected healthy Active controller, got {:?}",
            dec.state
        ));
    }
    Ok((hc, auth))
}

#[allow(clippy::too_many_arguments)]
fn run_single_arm_regime_seed(
    arm: PortfolioArm,
    regime: WorkloadRegime,
    profile_source: ProfileSource,
    seed: u64,
    params: &ProtocolParams,
    regime_profiles: &BTreeMap<String, AuthorizedProfileRegimeSummary>,
) -> Result<SeedRunOutcome, String> {
    let owner_id = params.profile_owner_id.as_str();
    let policy_epoch = 1u64;
    let base_now_ms = 1_750_000_000_000u64;
    let (hc, _auth) = setup_healthy_controller(
        params,
        &format!("p6_hc_{}_{}", arm.as_str(), regime.as_str()),
        base_now_ms,
    )?;
    let health_view = hc.miner_view();

    // Configure REAL compiled PaybackScheduler with exact integer rules!
    let reserve_cfg = ExplorationReserveConfig {
        exploration_reserve_bps: arm.reserve_bps(params),
        meta_search_max_bps: arm.meta_cap_bps(params),
        min_application_return_bps: params.min_application_return_bps,
        min_exploration_return_bps: params.min_exploration_return_bps,
    };
    let backoff_cfg = if arm == PortfolioArm::AdaptivePortfolio {
        params.backoff
    } else {
        // Non-adaptive control arms do not use aggressive backoff (high streak ceiling).
        BackoffConfig {
            prob_decay_factor_bps: 9_500,
            max_unproductive_streak: 10,
            base_backoff_ms: params.backoff.base_backoff_ms,
            max_backoff_ms: params.backoff.max_backoff_ms,
        }
    };
    let alloc_cfg = AllocatorConfig {
        horizon_secs: params.declared_horizon_secs,
        reserve: reserve_cfg,
        backoff: backoff_cfg,
        unit_conversion: Some(params.unit_conversion),
    };
    let mut scheduler =
        PaybackScheduler::new(alloc_cfg).map_err(|e| format!("PaybackScheduler::new: {e}"))?;

    // Every single arm receives the EXACT SAME per-round and aggregate spending ceiling!
    let round_limit_energy =
        params.equal_aggregate_spend_ceiling_energy_mj / (params.rounds_per_regime as u64);
    let round_limit_money =
        params.equal_aggregate_spend_ceiling_money_mc / (params.rounds_per_regime as u64);

    let spending_limit = SignedSpendingLimit::issue(
        owner_id,
        policy_epoch,
        params.per_round_budget_cpu_us,
        round_limit_energy,
        round_limit_money,
        params.max_single_job_cpu_us,
        arm.reserve_bps(params),
        arm.meta_cap_bps(params),
        base_now_ms.saturating_sub(1_000),
        base_now_ms + 86_400_000 * 2,
        OPERATOR_KEY,
    )
    .map_err(|e| format!("SignedSpendingLimit::issue: {e}"))?;

    // Parameterize the deterministic seeded matrix strictly from frozen protocol calibration
    // constants (validated against live RV64IM/Wasm host anchor sanity bounds in
    // `live_rv64_wasm_anchor`) so volatile host wall-clock jitter NEVER perturbs seeded cells
    // or flips arm rankings across live re-runs!
    let cal = params.calibration;
    let transition_cost_us = cal.transition_cost_us;
    let contention_cost_us = cal.contention_cost_us;
    let incumbent_op_a_us = cal.incumbent_op_a_us;
    let per_op_saving_hot_us = cal.per_op_saving_hot_us;
    let candidate_op_a_us = incumbent_op_a_us.saturating_sub(per_op_saving_hot_us);
    let incumbent_op_b_us = incumbent_op_a_us.saturating_add(cal.incumbent_op_b_delta_us);
    let candidate_op_b_us =
        incumbent_op_b_us.saturating_sub(per_op_saving_hot_us + cal.per_op_saving_op_b_bonus_us);

    let bid_a = BehaviorId(digest_tag(&format!("p6:op_a:{}", regime.as_str())));
    let bid_b = BehaviorId(digest_tag(&format!("p6:op_b:{}", regime.as_str())));
    let bid_lib = BehaviorId(digest_tag(&format!("p6:lemma_lib:{}", regime.as_str())));
    let bid_meta = BehaviorId(digest_tag(&format!("p6:meta_strat:{}", regime.as_str())));

    // Track state across rounds: reusable lemma & meta-search improvements discovered.
    let mut lemmas_discovered: u32 = 0;
    let mut meta_upgrades: u32 = 0;
    let mut op_a_optimized_rounds: u32 = 0;
    let mut op_b_optimized_rounds: u32 = 0;

    let mut costs = CostBreakdownUs::zero();
    let mut reserved_granted_cpu_us = 0u128;
    let mut actual_spent_cpu_us = 0u128;
    let mut returned_to_idle_cpu_us = 0u128;
    let mut exploration_reserve_cpu_us_granted = 0u128;
    let mut exploration_reserve_jobs_funded = 0u64;
    let mut admitted_jobs_count = 0u64;
    let mut failed_jobs_count = 0u64;
    let mut backoff_skips_count = 0u64;
    let mut negative_ev_skips_count = 0u64;
    let mut reallocated_to_op_b_cpu_us = 0u128;
    let mut stop_investing_decisions = Vec::new();
    let mut switch_decisions = Vec::new();

    let mut profile_rev = 1u64;
    let prof_summary = regime_profiles.get(regime.as_str());

    // Derive demand scaling factor from authorized local ProfileObserver bucket ratios when on
    // the `AuthorizedLocalProfileSummary` track (slightly sharper signal than offline synthetic!).
    let authorized_signal_boost_bps: u32 = match profile_source {
        ProfileSource::OfflineSyntheticReplay => 0,
        ProfileSource::AuthorizedLocalProfileSummary => 350,
    };

    for round in 0..params.rounds_per_regime {
        let now_ms = base_now_ms + (round as u64) * 60_000;
        hc.record_accounting_heartbeat(now_ms);
        // Feed fresh healthy foreground samples (below 2000us resume threshold, well under 4000us pause).
        for s_idx in 0..u64::from(params.health_policy.min_samples) {
            let fg_lat = cal.healthy_fg_base_latency_us + (s_idx % 4) * 40;
            hc.ingest_foreground_sample(ForegroundHealthSample {
                timestamp_ms: now_ms.saturating_sub(100) + s_idx * 4,
                latency_us: fg_lat,
                memory_pressure_bps: 4_800,
                foreground_cpu_utilization_bps: 5_200,
            });
        }
        let _ = hc.evaluate(now_ms);

        // Determine per-round remaining demand & profile revision based on workload regime.
        let mut demand = WorkloadDemandMap {
            profile_revision: profile_rev,
            eligible_ops_by_behavior: BTreeMap::new(),
        };

        let (useful_lifetime_a, useful_lifetime_b, ops_a, ops_b, is_post_reversal) = match regime {
            WorkloadRegime::ShortLived => {
                if round == 0 {
                    // Round 0: transient burst appears; initial forecast sees burst ops over a
                    // short horizon, while REAL useful lifetime turns out to be only 180 seconds!
                    // In offline_synthetic_replay or authorized_local_profile_summary, once the
                    // short lifetime is recognized (rounds 1..5), all proposals become EV <= 0.
                    (
                        params.short_lived_lifetime_secs,
                        params.short_lived_lifetime_secs,
                        params.short_lived_burst_ops,
                        params.short_lived_post_burst_ops,
                        false,
                    )
                } else {
                    (
                        params.short_lived_lifetime_secs,
                        params.short_lived_lifetime_secs,
                        params.short_lived_post_burst_ops,
                        params.short_lived_post_burst_ops / 2,
                        false,
                    )
                }
            }
            WorkloadRegime::RecurringDemand => {
                let (a_ops, b_ops) = if profile_source
                    == ProfileSource::AuthorizedLocalProfileSummary
                    && let Some(ps) = prof_summary
                {
                    let total_h: u64 = ps
                        .post_buckets
                        .iter()
                        .filter(|(k, _)| k.starts_with("handler:"))
                        .map(|(_, &v)| v)
                        .sum();
                    let a_cnt = ps
                        .post_buckets
                        .get("handler:op_a_hot")
                        .copied()
                        .unwrap_or(1);
                    let b_cnt = ps
                        .post_buckets
                        .get("handler:op_b_hot")
                        .copied()
                        .unwrap_or(1);
                    let denom = total_h.max(1);
                    let total_ops = params.recurring_hot_ops + params.recurring_secondary_ops;
                    (
                        (u128::from(total_ops) * u128::from(a_cnt) / u128::from(denom)) as u64,
                        (u128::from(total_ops) * u128::from(b_cnt) / u128::from(denom)) as u64,
                    )
                } else {
                    (params.recurring_hot_ops, params.recurring_secondary_ops)
                };
                (
                    params.declared_horizon_secs,
                    params.declared_horizon_secs,
                    a_ops,
                    b_ops,
                    false,
                )
            }
            WorkloadRegime::RegimeReversal => {
                if round < params.reversal_round_index {
                    (
                        params.declared_horizon_secs,
                        params.declared_horizon_secs,
                        params.reversal_pre_a_ops,
                        params.reversal_pre_b_ops,
                        false,
                    )
                } else {
                    if round == params.reversal_round_index {
                        let drift_triggered = match profile_source {
                            ProfileSource::OfflineSyntheticReplay => true,
                            ProfileSource::AuthorizedLocalProfileSummary => {
                                prof_summary.is_some_and(|ps| ps.drift_detected)
                            }
                        };
                        if !drift_triggered {
                            return Err(
                                "expected ProfileObserver drift detection on regime_reversal"
                                    .into(),
                            );
                        }
                        profile_rev += 1;
                        demand.profile_revision = profile_rev;
                        // Real drift invalidation triggers workload shift reallocation!
                        scheduler.notify_workload_shift(profile_rev);
                    }
                    let (post_a, post_b) = if profile_source
                        == ProfileSource::AuthorizedLocalProfileSummary
                        && let Some(ps) = prof_summary
                    {
                        let total_h: u64 = ps
                            .post_buckets
                            .iter()
                            .filter(|(k, _)| k.starts_with("handler:"))
                            .map(|(_, &v)| v)
                            .sum();
                        let a_cnt = ps
                            .post_buckets
                            .get("handler:op_a_hot")
                            .copied()
                            .unwrap_or(1);
                        let b_cnt = ps
                            .post_buckets
                            .get("handler:op_b_hot")
                            .copied()
                            .unwrap_or(1);
                        let denom = total_h.max(1);
                        let total_ops = params.reversal_post_a_ops + params.reversal_post_b_ops;
                        // Preserve low remaining op_a to reflect post-reversal collapse.
                        let a_est =
                            ((u128::from(total_ops) * u128::from(a_cnt) / u128::from(denom))
                                as u64)
                                .min(params.reversal_post_a_ops);
                        let b_est =
                            (u128::from(total_ops) * u128::from(b_cnt) / u128::from(denom)) as u64;
                        (a_est, b_est)
                    } else {
                        (params.reversal_post_a_ops, params.reversal_post_b_ops)
                    };
                    let rem_horizon = params
                        .declared_horizon_secs
                        .saturating_sub((round as u64) * params.round_duration_secs)
                        .max(params.round_duration_secs);
                    (rem_horizon, rem_horizon, post_a, post_b, true)
                }
            }
        };

        demand.eligible_ops_by_behavior.insert(bid_a, ops_a);
        demand.eligible_ops_by_behavior.insert(bid_b, ops_b);

        // At the regime reversal boundary, explicitly evaluate and REJECT a stale op_a switch
        // that is superficially faster per call (`candidate_op_a_us < incumbent_op_a_us`) yet
        // net-negative after verification + transition + contention on the collapsed op_a demand!
        if regime == WorkloadRegime::RegimeReversal && round == params.reversal_round_index {
            let stale_verify_us = 450_000u64;
            let stale_rem_ops = ops_a / 4; // collapsed remaining op A calls
            let stale_sw = evaluate_switch_gate(
                format!("stale_op_a_reversal_r{round}_s{seed}"),
                regime.as_str(),
                arm.as_str(),
                profile_source.as_str(),
                incumbent_op_a_us,
                candidate_op_a_us,
                stale_rem_ops,
                stale_verify_us,
                transition_cost_us,
                contention_cost_us,
                params.minimum_gain_bps,
            );
            switch_decisions.push(stale_sw);
        }

        // Compute dynamic proof & search costs reflecting discovered ReusableKnowledge & MetaSearch!
        // ReusableKnowledge lowers 6-kernel verification cost by 30% (first lemma) up to 45% (capped);
        // MetaSearch lowers search cost by 20% and boosts qualifying probability by +1,200 bps!
        let proof_discount_bps: u64 = match lemmas_discovered {
            0 => 0,
            1 => 3_000,
            _ => 4_500,
        };
        let search_discount_bps: u64 = if meta_upgrades > 0 { 2_000 } else { 0 };
        let meta_prob_boost_bps: u32 = if meta_upgrades > 0 { 1_500 } else { 0 };

        let base_app_search = (210_000u64 * (BPS_SCALE - search_discount_bps)) / BPS_SCALE;
        let base_app_meas = 80_000u64;
        let base_app_proof = (360_000u64 * (BPS_SCALE - proof_discount_bps)) / BPS_SCALE;

        // Build candidate job proposals for this round.
        let mut all_proposals: Vec<CandidateJobProposal> = Vec::new();

        // Candidate 1: Primary execution optimization on op A (productive family `wasm_opt_a`).
        // Equalize round-0 lifetime visibility across ALL arms in `short_lived_workload`:
        // before the 180s burst actually expires, ALL arms observe the same initial round-0
        // burst forecast (`declared_horizon_secs`) without an unfair oracle preview; once expiry
        // is observed in rounds 1..5, ALL arms see `useful_lifetime = 180s` -> EV <= 0 ->
        // explicit `stop_investing` returning 100% of remaining round budget to idle!
        let round_forecast_lifetime_a = if regime == WorkloadRegime::ShortLived && round == 0 {
            params.declared_horizon_secs
        } else {
            useful_lifetime_a
        };
        let round_forecast_lifetime_b = if regime == WorkloadRegime::ShortLived && round == 0 {
            params.declared_horizon_secs
        } else {
            useful_lifetime_b
        };
        let round_forecast_lifetime_explore = if regime == WorkloadRegime::ShortLived {
            if round == 0 {
                params.declared_horizon_secs
            } else {
                params.short_lived_lifetime_secs
            }
        } else {
            params.declared_horizon_secs
        };

        let app_a_prob = (6_800u32 + meta_prob_boost_bps + authorized_signal_boost_bps).min(9_200);
        let app_a_prob_haircut = app_a_prob.saturating_sub(params.probability_haircut_bps);
        let app_a_prop = CandidateJobProposal {
            job_id: format!("r{round}_exec_op_a"),
            behavior_id: bid_a,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "wasm_opt_a".into(),
            useful_lifetime_secs: round_forecast_lifetime_a,
            prob_qualifying_bps: app_a_prob_haircut,
            incumbent_cost_per_op_us: incumbent_op_a_us,
            expected_candidate_cost_per_op_us: candidate_op_a_us
                .saturating_sub(u64::from(op_a_optimized_rounds.min(1))),
            cross_behavior_ops_override: None,
            search_cost_us: base_app_search,
            measurement_cost_us: base_app_meas,
            proof_cost_us: base_app_proof,
            rollout_cost_us: transition_cost_us,
            interference_cost_us: contention_cost_us,
            required_energy_millijoules: 18_000,
            required_money_microcents: 600,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        };
        all_proposals.push(app_a_prop);

        // Candidate 2: Unproductive/deadend search family on op A (`rv64_deadend`) — has a tempting
        // headline candidate speedup but low real qualification probability, exercising exponential
        // diminishing-return backoff (`SkippedJobReason::BackoffCooldown`) in `adaptive_portfolio`!
        let deadend_prop = CandidateJobProposal {
            job_id: format!("r{round}_exec_deadend"),
            behavior_id: bid_a,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "rv64_deadend".into(),
            useful_lifetime_secs: round_forecast_lifetime_a,
            prob_qualifying_bps: 4_800u32.saturating_sub(params.probability_haircut_bps),
            incumbent_cost_per_op_us: incumbent_op_a_us,
            expected_candidate_cost_per_op_us: candidate_op_a_us.saturating_sub(2),
            cross_behavior_ops_override: None,
            search_cost_us: 180_000,
            measurement_cost_us: 60_000,
            proof_cost_us: base_app_proof,
            rollout_cost_us: transition_cost_us,
            interference_cost_us: contention_cost_us,
            required_energy_millijoules: 16_000,
            required_money_microcents: 550,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        };
        all_proposals.push(deadend_prop);

        // Candidate 3: Execution optimization on op B (secondary in recurring, HOT after reversal!).
        let app_b_prob = (7_000u32 + meta_prob_boost_bps + authorized_signal_boost_bps).min(9_300);
        let app_b_prop = CandidateJobProposal {
            job_id: format!("r{round}_exec_op_b"),
            behavior_id: bid_b,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "wasm_opt_b".into(),
            useful_lifetime_secs: round_forecast_lifetime_b,
            prob_qualifying_bps: app_b_prob.saturating_sub(params.probability_haircut_bps),
            incumbent_cost_per_op_us: incumbent_op_b_us,
            expected_candidate_cost_per_op_us: candidate_op_b_us
                .saturating_sub(u64::from(op_b_optimized_rounds.min(1))),
            cross_behavior_ops_override: None,
            search_cost_us: base_app_search,
            measurement_cost_us: base_app_meas,
            proof_cost_us: base_app_proof,
            rollout_cost_us: transition_cost_us,
            interference_cost_us: contention_cost_us,
            required_energy_millijoules: 18_000,
            required_money_microcents: 600,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        };
        all_proposals.push(app_b_prop);

        // Candidate 4: ReusableKnowledge job (fits inside the 15% = 300_000 us protected reserve!).
        // Uses the same round-0 visibility as execution arms; in ShortLived rounds 1..5,
        // useful_lifetime_secs = 180s shrinks effective ops -> EV <= 0 -> stop_investing!
        let knowledge_ops = ops_a.saturating_add(ops_b);
        let know_prop = CandidateJobProposal {
            job_id: format!("r{round}_knowledge_lemma"),
            behavior_id: bid_lib,
            investment_class: InvestmentClass::ReusableKnowledge,
            search_family: "prooflib_lemma_mining".into(),
            useful_lifetime_secs: round_forecast_lifetime_explore,
            prob_qualifying_bps: (7_500u32 + meta_prob_boost_bps)
                .min(9_200)
                .saturating_sub(params.probability_haircut_bps),
            incumbent_cost_per_op_us: 14,
            expected_candidate_cost_per_op_us: 12,
            cross_behavior_ops_override: Some(knowledge_ops),
            search_cost_us: 110_000,
            measurement_cost_us: 40_000,
            proof_cost_us: 120_000,
            rollout_cost_us: 0,
            interference_cost_us: 20_000,
            required_energy_millijoules: 5_000,
            required_money_microcents: 180,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        };
        all_proposals.push(know_prop);

        // Candidate 5: MetaSearch job (fits inside the 10% = 200_000 us meta-search cap!).
        // Equalized round-0 lifetime visibility with all other arms.
        let meta_prop = CandidateJobProposal {
            job_id: format!("r{round}_meta_search_strat"),
            behavior_id: bid_meta,
            investment_class: InvestmentClass::MetaSearch,
            search_family: "search_strategy_meta".into(),
            useful_lifetime_secs: round_forecast_lifetime_explore,
            prob_qualifying_bps: 7_200u32.saturating_sub(params.probability_haircut_bps),
            incumbent_cost_per_op_us: 13,
            expected_candidate_cost_per_op_us: 11,
            cross_behavior_ops_override: Some(knowledge_ops),
            search_cost_us: 85_000,
            measurement_cost_us: 35_000,
            proof_cost_us: 40_000,
            rollout_cost_us: 0,
            interference_cost_us: 20_000,
            required_energy_millijoules: 3_500,
            required_money_microcents: 120,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        };
        all_proposals.push(meta_prop);

        // Filter candidate pool strictly by the portfolio arm's allowed investment classes.
        let arm_proposals: Vec<CandidateJobProposal> = all_proposals
            .into_iter()
            .filter(|p| arm.allows_class(p.investment_class))
            .collect();

        // Execute REAL PaybackScheduler::schedule_round!
        let decision = scheduler
            .schedule_round(
                &format!("{}_{}_r{round}", arm.as_str(), regime.as_str()),
                owner_id,
                params.per_round_budget_cpu_us,
                round_limit_energy,
                round_limit_money,
                &spending_limit,
                OPERATOR_KEY,
                policy_epoch,
                &health_view,
                &demand,
                &arm_proposals,
                now_ms,
            )
            .map_err(|e| {
                format!(
                    "schedule_round({},{},r{round}): {e}",
                    arm.as_str(),
                    regime.as_str()
                )
            })?;

        if !decision.budget_pool.verify_conserved() {
            return Err("budget pool conservation violated!".into());
        }

        reserved_granted_cpu_us =
            reserved_granted_cpu_us.saturating_add(u128::from(decision.total_granted_cpu_us));
        returned_to_idle_cpu_us =
            returned_to_idle_cpu_us.saturating_add(u128::from(decision.returned_to_idle_cpu_us));

        let mut round_neg_ev_skips = 0usize;
        for (_, reason) in &decision.skipped {
            match reason {
                SkippedJobReason::BackoffCooldown { .. } => backoff_skips_count += 1,
                SkippedJobReason::NonPositiveExpectedValue { .. } => {
                    negative_ev_skips_count += 1;
                    round_neg_ev_skips += 1;
                }
                _ => {}
            }
        }

        // Record explicit `stop_investing` decision whenever zero positive-EV work remains and
        // 100% of effective round budget is returned to idle!
        if decision.granted.is_empty()
            && decision.returned_to_idle_cpu_us == decision.effective_budget_cpu_us
            && round_neg_ev_skips == arm_proposals.len()
        {
            stop_investing_decisions.push(StopInvestingDecision {
                regime: regime.as_str().into(),
                arm: arm.as_str().into(),
                profile_source: profile_source.as_str().into(),
                seed,
                round,
                effective_budget_cpu_us: decision.effective_budget_cpu_us,
                returned_to_idle_cpu_us: decision.returned_to_idle_cpu_us,
                granted_jobs: 0,
                skipped_negative_ev_jobs: round_neg_ev_skips,
                positive_ev_jobs_remaining: 0,
                reason: "zero_positive_ev_candidates_remaining_return_capacity_to_idle".into(),
            });
        }

        // Execute each granted job, charging ALL 6 cost categories (including failed attempts!)
        // and recording actual realized payback strictly separately from forecasts!
        for grant in &decision.granted {
            if grant.funded_from_exploration_reserve {
                exploration_reserve_cpu_us_granted = exploration_reserve_cpu_us_granted
                    .saturating_add(u128::from(grant.granted_cpu_us));
                exploration_reserve_jobs_funded += 1;
            }
            if is_post_reversal && grant.behavior_id == bid_b {
                reallocated_to_op_b_cpu_us =
                    reallocated_to_op_b_cpu_us.saturating_add(u128::from(grant.granted_cpu_us));
            }

            let est = grant.estimate;
            // True underlying qualification probability (deadend family genuinely fails ~92% of attempts!).
            let true_qual_bps: u32 = if grant.search_family == "rv64_deadend" {
                800 // dead-end search family fails ~92% of attempts -> triggers BackoffCooldown!
            } else {
                match grant.investment_class {
                    InvestmentClass::ApplicationExecution => {
                        (7_200u32 + meta_prob_boost_bps + authorized_signal_boost_bps).min(9_200)
                    }
                    InvestmentClass::ReusableKnowledge => {
                        (8_000u32 + meta_prob_boost_bps).min(9_200)
                    }
                    InvestmentClass::MetaSearch => 8_000,
                }
            };
            let succeeded_admission =
                matched_job_bps_roll(seed, regime, profile_source, round, &grant.job_id)
                    < true_qual_bps;

            // Compute actual realized costs across ALL 6 mandatory categories:
            if !succeeded_admission {
                // Failed job: charges search + measurement + partial proof/contention ALL under
                // `failed_jobs_cost_us` (so nothing is ever hidden!), 0 realized savings!
                let fail_cost = u128::from(est.search_cost)
                    .saturating_add(u128::from(est.measurement_cost))
                    .saturating_add(u128::from(est.proof_cost) / 2)
                    .saturating_add(u128::from(est.interference_cost));
                costs.failed_jobs_cost_us = costs.failed_jobs_cost_us.saturating_add(fail_cost);
                actual_spent_cpu_us = actual_spent_cpu_us.saturating_add(fail_cost);
                failed_jobs_count += 1;

                let axes = MultiAxisCostReport::build(
                    fail_cost,
                    params.energy_mj_for_cpu_us(fail_cost),
                    0,
                    Some(params.unit_conversion),
                );
                scheduler
                    .payback_ledger_mut()
                    .record_realized(&grant.job_id, false, 0, fail_cost, axes)
                    .map_err(|e| format!("record_realized(fail): {e}"))?;
                scheduler.record_attempt_outcome(
                    grant.behavior_id,
                    &grant.search_family,
                    grant.investment_class,
                    false,
                    profile_rev,
                    now_ms,
                );
                continue;
            }

            // Job qualified & passed 6-kernel admission!
            // Now charge full search + measurement + verification + transition + contention!
            match grant.investment_class {
                InvestmentClass::ApplicationExecution => {
                    // Determine ACTUAL realized remaining ops over this candidate's true lifetime!
                    let actual_realized_ops: u64 = match regime {
                        WorkloadRegime::ShortLived => {
                            // Short burst truly expires after 180s -> only tiny fraction of ops!
                            (u128::from(ops_a) * u128::from(params.short_lived_lifetime_secs)
                                / u128::from(params.declared_horizon_secs))
                                as u64
                        }
                        WorkloadRegime::RecurringDemand => {
                            // Realized ops over remaining rounds of the declared horizon!
                            let rem_rounds = (params.rounds_per_regime - round) as u64;
                            let base_ops = if grant.behavior_id == bid_a {
                                ops_a
                            } else {
                                ops_b
                            };
                            (u128::from(base_ops) * u128::from(rem_rounds)
                                / u128::from(params.rounds_per_regime as u64))
                                as u64
                        }
                        WorkloadRegime::RegimeReversal => {
                            if !is_post_reversal && grant.behavior_id == bid_a {
                                // Pre-reversal op A only collects savings until reversal at round 3!
                                let rounds_until_rev =
                                    (params.reversal_round_index.saturating_sub(round)) as u64;
                                (u128::from(ops_a) * u128::from(rounds_until_rev)
                                    / u128::from(params.rounds_per_regime as u64))
                                    as u64
                            } else {
                                let rem_rounds = (params.rounds_per_regime - round) as u64;
                                let base_ops = if grant.behavior_id == bid_a {
                                    ops_a
                                } else {
                                    ops_b
                                };
                                (u128::from(base_ops) * u128::from(rem_rounds)
                                    / u128::from(params.rounds_per_regime as u64))
                                    as u64
                            }
                        }
                    };

                    // Diminishing realized speedup if same behavior already optimized earlier.
                    let prior_opts = if grant.behavior_id == bid_a {
                        op_a_optimized_rounds
                    } else {
                        op_b_optimized_rounds
                    };
                    let raw_per_op = est
                        .incumbent_cost_per_op
                        .saturating_sub(est.expected_candidate_cost_per_op);
                    let realized_per_op = if prior_opts == 0 {
                        raw_per_op
                    } else {
                        (raw_per_op / (u64::from(prior_opts) + 1)).max(1)
                    };

                    let realized_gross_savings =
                        u128::from(realized_per_op).saturating_mul(u128::from(actual_realized_ops));

                    // In ShortLived round 0 (burst not yet known to expire), an uncontrolled switch
                    // deploys and absorbs the full transition blackout + verification cost, honestly
                    // realizing NET-NEGATIVE payback! On known post-shift / steady rounds, the
                    // switch gate checks net value before paying rollout blackout.
                    let deploy_switch = if regime == WorkloadRegime::ShortLived && round == 0 {
                        true
                    } else {
                        let sw = evaluate_switch_gate(
                            format!("sw_{}_{}_r{round}_s{seed}", arm.as_str(), grant.job_id),
                            regime.as_str(),
                            arm.as_str(),
                            profile_source.as_str(),
                            est.incumbent_cost_per_op,
                            est.incumbent_cost_per_op.saturating_sub(realized_per_op),
                            actual_realized_ops,
                            est.proof_cost,
                            est.rollout_cost,
                            est.interference_cost,
                            params.minimum_gain_bps,
                        );
                        let acc = sw.switch_accepted;
                        switch_decisions.push(sw);
                        acc
                    };

                    if !deploy_switch {
                        // Candidate passed verification but was REJECTED by the switch gate
                        // because verification+transition exceeded remaining horizon!
                        // Charge full failed-attempt cost under `failed_jobs_cost_us` (0 rollout, 0 savings)
                        // so failed_jobs_count > 0 ALWAYS reconciles cleanly with failed_jobs_cost_us > 0!
                        let rej_cost = u128::from(est.search_cost)
                            .saturating_add(u128::from(est.measurement_cost))
                            .saturating_add(u128::from(est.proof_cost))
                            .saturating_add(u128::from(est.interference_cost));
                        costs.failed_jobs_cost_us =
                            costs.failed_jobs_cost_us.saturating_add(rej_cost);
                        actual_spent_cpu_us = actual_spent_cpu_us.saturating_add(rej_cost);
                        failed_jobs_count += 1;

                        let axes = MultiAxisCostReport::build(
                            rej_cost,
                            params.energy_mj_for_cpu_us(rej_cost),
                            0,
                            Some(params.unit_conversion),
                        );
                        scheduler
                            .payback_ledger_mut()
                            .record_realized(&grant.job_id, false, 0, rej_cost, axes)
                            .map_err(|e| format!("record_realized(rej_switch): {e}"))?;
                        scheduler.record_attempt_outcome(
                            grant.behavior_id,
                            &grant.search_family,
                            grant.investment_class,
                            false,
                            profile_rev,
                            now_ms,
                        );
                        continue;
                    }

                    // Deployed verified switch: charge ALL 5 non-failed cost categories!
                    let full_cost = u128::from(est.search_cost)
                        .saturating_add(u128::from(est.measurement_cost))
                        .saturating_add(u128::from(est.proof_cost))
                        .saturating_add(u128::from(est.rollout_cost))
                        .saturating_add(u128::from(est.interference_cost));
                    costs.search_cost_us = costs
                        .search_cost_us
                        .saturating_add(u128::from(est.search_cost));
                    costs.measurement_cost_us = costs
                        .measurement_cost_us
                        .saturating_add(u128::from(est.measurement_cost));
                    costs.verification_cost_us = costs
                        .verification_cost_us
                        .saturating_add(u128::from(est.proof_cost));
                    costs.transition_blackout_cost_us = costs
                        .transition_blackout_cost_us
                        .saturating_add(u128::from(est.rollout_cost));
                    costs.foreground_contention_cost_us = costs
                        .foreground_contention_cost_us
                        .saturating_add(u128::from(est.interference_cost));
                    actual_spent_cpu_us = actual_spent_cpu_us.saturating_add(full_cost);
                    admitted_jobs_count += 1;

                    let axes = MultiAxisCostReport::build(
                        full_cost,
                        params.energy_mj_for_cpu_us(full_cost),
                        0,
                        Some(params.unit_conversion),
                    );
                    scheduler
                        .payback_ledger_mut()
                        .record_realized(
                            &grant.job_id,
                            true,
                            realized_gross_savings,
                            full_cost,
                            axes,
                        )
                        .map_err(|e| format!("record_realized(app): {e}"))?;

                    // Non-double-crediting attribution via REAL SavingsAttributionLedger!
                    if realized_gross_savings > 0 {
                        let mut shares = Vec::new();
                        let lemma_bps: u32 = if lemmas_discovered > 0 { 2_500 } else { 0 };
                        let miner_bps: u32 = if meta_upgrades > 0 { 1_500 } else { 0 };
                        let exec_bps: u32 = (BPS_SCALE as u32) - lemma_bps - miner_bps;
                        shares.push(SavingCreditShare {
                            beneficiary: SavingBeneficiary::Execution,
                            artifact_id: format!("exec_{}", grant.job_id),
                            share_bps: exec_bps,
                        });
                        if lemma_bps > 0 {
                            shares.push(SavingCreditShare {
                                beneficiary: SavingBeneficiary::Lemma,
                                artifact_id: format!("lemma_gen{lemmas_discovered}"),
                                share_bps: lemma_bps,
                            });
                        }
                        if miner_bps > 0 {
                            shares.push(SavingCreditShare {
                                beneficiary: SavingBeneficiary::Miner,
                                artifact_id: format!("meta_gen{meta_upgrades}"),
                                share_bps: miner_bps,
                            });
                        }
                        scheduler
                            .attribution_ledger_mut()
                            .attribute_saving(
                                format!("ev_{}_{}_s{seed}", arm.as_str(), grant.job_id),
                                realized_gross_savings,
                                &shares,
                            )
                            .map_err(|e| format!("attribute_saving: {e}"))?;
                    }

                    let net_pos = realized_gross_savings > full_cost;
                    scheduler.record_attempt_outcome(
                        grant.behavior_id,
                        &grant.search_family,
                        grant.investment_class,
                        net_pos,
                        profile_rev,
                        now_ms,
                    );
                    if grant.behavior_id == bid_a {
                        op_a_optimized_rounds += 1;
                    } else {
                        op_b_optimized_rounds += 1;
                    }
                }
                InvestmentClass::ReusableKnowledge => {
                    let full_cost = u128::from(est.search_cost)
                        .saturating_add(u128::from(est.measurement_cost))
                        .saturating_add(u128::from(est.proof_cost))
                        .saturating_add(u128::from(est.interference_cost));
                    costs.search_cost_us = costs
                        .search_cost_us
                        .saturating_add(u128::from(est.search_cost));
                    costs.measurement_cost_us = costs
                        .measurement_cost_us
                        .saturating_add(u128::from(est.measurement_cost));
                    costs.verification_cost_us = costs
                        .verification_cost_us
                        .saturating_add(u128::from(est.proof_cost));
                    costs.foreground_contention_cost_us = costs
                        .foreground_contention_cost_us
                        .saturating_add(u128::from(est.interference_cost));
                    actual_spent_cpu_us = actual_spent_cpu_us.saturating_add(full_cost);
                    admitted_jobs_count += 1;
                    lemmas_discovered = lemmas_discovered.saturating_add(1);

                    // Contract G non-double-crediting rule: a reusable lemma does NOT double-count
                    // downstream application savings as direct savings here! Only direct proof-check
                    // savings on standalone re-verifications (if any) belong here; in adaptive_portfolio,
                    // the lemma's value materializes directly as LOWER verification_cost_us on later
                    // ApplicationExecution jobs!
                    let direct_proof_reuse_saving: u128 = if arm == PortfolioArm::KnowledgeOnly
                        && regime != WorkloadRegime::ShortLived
                    {
                        // Standalone library reuse saves a small proof-recheck cost on offline
                        // re-admissions (120_000 us), honestly NOT enough to self-fund without
                        // execution deployment (net-negative standalone!).
                        120_000
                    } else {
                        0
                    };
                    let axes = MultiAxisCostReport::build(
                        full_cost,
                        params.energy_mj_for_cpu_us(full_cost),
                        0,
                        Some(params.unit_conversion),
                    );
                    scheduler
                        .payback_ledger_mut()
                        .record_realized(
                            &grant.job_id,
                            true,
                            direct_proof_reuse_saving,
                            full_cost,
                            axes,
                        )
                        .map_err(|e| format!("record_realized(knowledge): {e}"))?;
                    if direct_proof_reuse_saving > 0 {
                        // Attribute standalone proof-reuse savings cleanly to `Lemma` (100% share,
                        // ZERO double-crediting across beneficiaries!).
                        scheduler
                            .attribution_ledger_mut()
                            .attribute_saving(
                                format!("ev_{}_{}_s{seed}", arm.as_str(), grant.job_id),
                                direct_proof_reuse_saving,
                                &[SavingCreditShare {
                                    beneficiary: SavingBeneficiary::Lemma,
                                    artifact_id: format!("lemma_standalone_{}", grant.job_id),
                                    share_bps: BPS_SCALE as u32,
                                }],
                            )
                            .map_err(|e| format!("attribute_saving(knowledge): {e}"))?;
                    }
                    scheduler.record_attempt_outcome(
                        grant.behavior_id,
                        &grant.search_family,
                        grant.investment_class,
                        true,
                        profile_rev,
                        now_ms,
                    );
                }
                InvestmentClass::MetaSearch => {
                    let full_cost = u128::from(est.search_cost)
                        .saturating_add(u128::from(est.measurement_cost))
                        .saturating_add(u128::from(est.proof_cost))
                        .saturating_add(u128::from(est.interference_cost));
                    costs.search_cost_us = costs
                        .search_cost_us
                        .saturating_add(u128::from(est.search_cost));
                    costs.measurement_cost_us = costs
                        .measurement_cost_us
                        .saturating_add(u128::from(est.measurement_cost));
                    costs.verification_cost_us = costs
                        .verification_cost_us
                        .saturating_add(u128::from(est.proof_cost));
                    costs.foreground_contention_cost_us = costs
                        .foreground_contention_cost_us
                        .saturating_add(u128::from(est.interference_cost));
                    actual_spent_cpu_us = actual_spent_cpu_us.saturating_add(full_cost);
                    admitted_jobs_count += 1;
                    meta_upgrades = meta_upgrades.saturating_add(1);

                    // Contract G non-double-crediting rule: MetaSearch earns ZERO direct savings of
                    // its own; its payoff appears strictly via higher admission yield and lower
                    // search cost in subsequent execution/knowledge rounds! Standalone `meta_search`
                    // without execution deployment is therefore honestly net-negative!
                    let axes = MultiAxisCostReport::build(
                        full_cost,
                        params.energy_mj_for_cpu_us(full_cost),
                        0,
                        Some(params.unit_conversion),
                    );
                    scheduler
                        .payback_ledger_mut()
                        .record_realized(&grant.job_id, true, 0, full_cost, axes)
                        .map_err(|e| format!("record_realized(meta): {e}"))?;
                    scheduler.record_attempt_outcome(
                        grant.behavior_id,
                        &grant.search_family,
                        grant.investment_class,
                        true,
                        profile_rev,
                        now_ms,
                    );
                }
            }
        }
    }

    // Record one pending unverified future forecast on the ledger to prove non-vacuously that
    // `PaybackLedger::compare_report` NEVER counts pending forecasts as realized savings!
    let pending_est = ExpectedPaybackEstimate::compute(
        PaybackUnit::CpuMicros,
        params.declared_horizon_secs,
        params.declared_horizon_secs,
        8_000,
        7_000,
        incumbent_op_a_us,
        candidate_op_a_us,
        params.recurring_hot_ops,
        250_000,
        80_000,
        400_000,
        transition_cost_us,
        contention_cost_us,
    )
    .map_err(|e| format!("pending_est: {e}"))?;
    scheduler
        .payback_ledger_mut()
        .record_forecast(
            format!(
                "pending_unverified_{}_{}_s{seed}",
                arm.as_str(),
                regime.as_str()
            ),
            bid_a,
            InvestmentClass::ApplicationExecution,
            "future_unverified_forecast",
            pending_est,
        )
        .map_err(|e| format!("record pending forecast: {e}"))?;

    let cmp = scheduler
        .payback_ledger()
        .compare_report(PaybackUnit::CpuMicros);
    if cmp.forecasts_counted_as_realized {
        return Err("INVARIANT BREACH: forecasts_counted_as_realized must ALWAYS be false!".into());
    }
    if cmp.total_realized_cost != costs.total() {
        return Err(format!(
            "cost reconciliation mismatch: ledger={} vs breakdown={}",
            cmp.total_realized_cost,
            costs.total()
        ));
    }

    let attr = scheduler.attribution_ledger();
    if attr.total_credited_across_all() > attr.total_realized_savings_recorded() {
        return Err(
            "INVARIANT BREACH: double-crediting detected in SavingsAttributionLedger!".into(),
        );
    }

    let unspent_reservation_reclaimed_cpu_us =
        reserved_granted_cpu_us.saturating_sub(actual_spent_cpu_us);
    if reserved_granted_cpu_us.saturating_add(returned_to_idle_cpu_us)
        != u128::from(params.equal_aggregate_spend_ceiling_cpu_us)
    {
        return Err(format!(
            "budget conservation mismatch: reserved ({reserved_granted_cpu_us}) + idle ({returned_to_idle_cpu_us}) != ceiling ({})",
            params.equal_aggregate_spend_ceiling_cpu_us
        ));
    }

    Ok(SeedRunOutcome {
        seed,
        aggregate_spend_ceiling_cpu_us: params.equal_aggregate_spend_ceiling_cpu_us,
        reserved_granted_cpu_us,
        actual_spent_cpu_us,
        unspent_reservation_reclaimed_cpu_us,
        returned_to_idle_cpu_us,
        exploration_reserve_cpu_us_granted,
        exploration_reserve_jobs_funded,
        predicted_net_cpu_us: cmp.total_predicted_net_for_realized_jobs,
        realized_savings_cpu_us: cmp.total_realized_savings,
        realized_cost_cpu_us: cmp.total_realized_cost,
        realized_net_cpu_us: cmp.total_realized_net,
        prediction_error_signed_cpu_us: cmp.prediction_error_signed,
        forecasts_counted_as_realized: cmp.forecasts_counted_as_realized,
        pending_unverified_forecasts_count: cmp.pending_unverified_forecasts_count,
        admitted_jobs_count,
        failed_jobs_count,
        backoff_skips_count,
        negative_ev_skips_count,
        reallocated_to_op_b_cpu_us,
        costs,
        attributed_execution_cpu_us: attr.credited_total(SavingBeneficiary::Execution),
        attributed_lemma_cpu_us: attr.credited_total(SavingBeneficiary::Lemma),
        attributed_miner_cpu_us: attr.credited_total(SavingBeneficiary::Miner),
        stop_investing_decisions,
        switch_decisions,
    })
}

fn aggregate_seed_outcomes(
    arm: PortfolioArm,
    regime: WorkloadRegime,
    profile_source: ProfileSource,
    outcomes: &[SeedRunOutcome],
    params: &ProtocolParams,
) -> JsonValue {
    let n = outcomes.len() as u128;
    let sum_u128 = |f: fn(&SeedRunOutcome) -> u128| -> u128 {
        outcomes.iter().map(f).fold(0u128, u128::saturating_add)
    };
    let sum_u64 = |f: fn(&SeedRunOutcome) -> u64| -> u64 {
        outcomes.iter().map(f).fold(0u64, u64::saturating_add)
    };

    let mean_reserved = sum_u128(|o| o.reserved_granted_cpu_us) / n;
    let mean_spent = sum_u128(|o| o.actual_spent_cpu_us) / n;
    let mean_reclaimed = sum_u128(|o| o.unspent_reservation_reclaimed_cpu_us) / n;
    let mean_idle = sum_u128(|o| o.returned_to_idle_cpu_us) / n;
    let mean_reserve = sum_u128(|o| o.exploration_reserve_cpu_us_granted) / n;
    let mean_real_sav = sum_u128(|o| o.realized_savings_cpu_us) / n;
    let mean_real_cost = sum_u128(|o| o.realized_cost_cpu_us) / n;

    let net_vals: Vec<i128> = outcomes.iter().map(|o| o.realized_net_cpu_us).collect();
    let pred_vals: Vec<i128> = outcomes.iter().map(|o| o.predicted_net_cpu_us).collect();
    let err_vals: Vec<i128> = outcomes
        .iter()
        .map(|o| o.prediction_error_signed_cpu_us)
        .collect();

    let mean_net = mean_i128(&net_vals);
    let mean_pred = mean_i128(&pred_vals);
    let mean_err = mean_i128(&err_vals);

    let total_costs = CostBreakdownUs {
        search_cost_us: sum_u128(|o| o.costs.search_cost_us),
        measurement_cost_us: sum_u128(|o| o.costs.measurement_cost_us),
        failed_jobs_cost_us: sum_u128(|o| o.costs.failed_jobs_cost_us),
        verification_cost_us: sum_u128(|o| o.costs.verification_cost_us),
        transition_blackout_cost_us: sum_u128(|o| o.costs.transition_blackout_cost_us),
        foreground_contention_cost_us: sum_u128(|o| o.costs.foreground_contention_cost_us),
    };
    let total_real_sav = sum_u128(|o| o.realized_savings_cpu_us);
    let total_real_cost = sum_u128(|o| o.realized_cost_cpu_us);
    let total_real_net: i128 = outcomes
        .iter()
        .map(|o| o.realized_net_cpu_us)
        .fold(0i128, i128::saturating_add);
    let total_pred_net: i128 = outcomes
        .iter()
        .map(|o| o.predicted_net_cpu_us)
        .fold(0i128, i128::saturating_add);

    let total_money_mc_cost = params.money_mc_for_cpu_us(total_real_cost);
    let total_energy_mj_cost = params.energy_mj_for_cpu_us(total_real_cost);
    let total_net_energy_mj = params.signed_energy_mj_for_cpu_us(total_real_net);
    let total_net_money_mc = params.signed_money_mc_for_cpu_us(total_real_net);
    let mean_net_money_mc = params.signed_money_mc_for_cpu_us(mean_net);

    let mc_per_cent = i128::from(params.microcents_per_dollar_cent);
    let total_net_dollar_cents_floor = total_net_money_mc.div_euclid(mc_per_cent);
    let total_cost_dollar_cents_ceil =
        total_money_mc_cost.div_ceil(u128::from(params.microcents_per_dollar_cent));

    let stop_decisions: Vec<JsonValue> = outcomes
        .iter()
        .flat_map(|o| {
            o.stop_investing_decisions
                .iter()
                .map(StopInvestingDecision::to_json)
        })
        .collect();
    let switch_recs: Vec<JsonValue> = outcomes
        .iter()
        .flat_map(|o| o.switch_decisions.iter().map(SwitchDecisionRecord::to_json))
        .collect();
    let rejected_switches = outcomes
        .iter()
        .flat_map(|o| o.switch_decisions.iter())
        .filter(|s| !s.switch_accepted)
        .count();
    let accepted_switches = outcomes
        .iter()
        .flat_map(|o| o.switch_decisions.iter())
        .filter(|s| s.switch_accepted)
        .count();

    let per_seed_json: Vec<JsonValue> = outcomes
        .iter()
        .map(|o| {
            JsonValue::object(vec![
                ("seed", JsonValue::Uint(o.seed)),
                (
                    "aggregate_spend_ceiling_cpu_us",
                    JsonValue::Uint(o.aggregate_spend_ceiling_cpu_us),
                ),
                (
                    "reserved_granted_cpu_us",
                    u128_json(o.reserved_granted_cpu_us),
                ),
                ("actual_spent_cpu_us", u128_json(o.actual_spent_cpu_us)),
                (
                    "unspent_reservation_reclaimed_cpu_us",
                    u128_json(o.unspent_reservation_reclaimed_cpu_us),
                ),
                (
                    "returned_to_idle_cpu_us",
                    u128_json(o.returned_to_idle_cpu_us),
                ),
                (
                    "exploration_reserve_cpu_us_granted",
                    u128_json(o.exploration_reserve_cpu_us_granted),
                ),
                (
                    "exploration_reserve_jobs_funded",
                    JsonValue::Uint(o.exploration_reserve_jobs_funded),
                ),
                ("predicted_net_cpu_us", i128_json(o.predicted_net_cpu_us)),
                (
                    "realized_savings_cpu_us",
                    u128_json(o.realized_savings_cpu_us),
                ),
                ("realized_cost_cpu_us", u128_json(o.realized_cost_cpu_us)),
                ("realized_net_cpu_us", i128_json(o.realized_net_cpu_us)),
                (
                    "prediction_error_signed_cpu_us",
                    i128_json(o.prediction_error_signed_cpu_us),
                ),
                (
                    "forecasts_counted_as_realized",
                    JsonValue::Bool(o.forecasts_counted_as_realized),
                ),
                (
                    "pending_unverified_forecasts_count",
                    JsonValue::from(o.pending_unverified_forecasts_count),
                ),
                (
                    "admitted_jobs_count",
                    JsonValue::Uint(o.admitted_jobs_count),
                ),
                ("failed_jobs_count", JsonValue::Uint(o.failed_jobs_count)),
                (
                    "backoff_skips_count",
                    JsonValue::Uint(o.backoff_skips_count),
                ),
                (
                    "negative_ev_skips_count",
                    JsonValue::Uint(o.negative_ev_skips_count),
                ),
                (
                    "reallocated_to_op_b_cpu_us",
                    u128_json(o.reallocated_to_op_b_cpu_us),
                ),
                ("costs_us", o.costs.to_json()),
            ])
        })
        .collect();

    JsonValue::object(vec![
        ("arm", JsonValue::from(arm.as_str())),
        ("regime", JsonValue::from(regime.as_str())),
        ("profile_source", JsonValue::from(profile_source.as_str())),
        ("seed_count", JsonValue::from(outcomes.len())),
        (
            "aggregate_spend_ceiling_cpu_us",
            JsonValue::Uint(params.equal_aggregate_spend_ceiling_cpu_us),
        ),
        (
            "protected_exploration_reserve_bps",
            JsonValue::Uint(u64::from(arm.reserve_bps(params))),
        ),
        ("mean_reserved_granted_cpu_us", u128_json(mean_reserved)),
        ("mean_actual_spent_cpu_us", u128_json(mean_spent)),
        (
            "mean_unspent_reservation_reclaimed_cpu_us",
            u128_json(mean_reclaimed),
        ),
        (
            "max_actual_spent_cpu_us",
            u128_json(
                outcomes
                    .iter()
                    .map(|o| o.actual_spent_cpu_us)
                    .max()
                    .unwrap_or(0),
            ),
        ),
        ("mean_returned_to_idle_cpu_us", u128_json(mean_idle)),
        (
            "mean_exploration_reserve_cpu_us_granted",
            u128_json(mean_reserve),
        ),
        (
            "total_exploration_reserve_jobs_funded",
            JsonValue::Uint(sum_u64(|o| o.exploration_reserve_jobs_funded)),
        ),
        ("mean_predicted_net_cpu_us", i128_json(mean_pred)),
        ("mean_realized_savings_cpu_us", u128_json(mean_real_sav)),
        ("mean_realized_cost_cpu_us", u128_json(mean_real_cost)),
        ("mean_realized_net_cpu_us", i128_json(mean_net)),
        ("mean_prediction_error_signed_cpu_us", i128_json(mean_err)),
        (
            "realized_net_uncertainty_cpu_us",
            JsonValue::object(vec![
                (
                    "min",
                    i128_json(net_vals.iter().copied().min().unwrap_or(0)),
                ),
                ("p50", i128_json(percentile_i128(&net_vals, 50, 100))),
                ("p95", i128_json(percentile_i128(&net_vals, 95, 100))),
                (
                    "max",
                    i128_json(net_vals.iter().copied().max().unwrap_or(0)),
                ),
                ("mean", i128_json(mean_net)),
            ]),
        ),
        ("total_predicted_net_cpu_us", i128_json(total_pred_net)),
        ("total_realized_savings_cpu_us", u128_json(total_real_sav)),
        ("total_realized_cost_cpu_us", u128_json(total_real_cost)),
        ("total_realized_net_cpu_us", i128_json(total_real_net)),
        (
            "forecasts_counted_as_realized",
            JsonValue::Bool(outcomes.iter().any(|o| o.forecasts_counted_as_realized)),
        ),
        (
            "pending_unverified_forecasts_total",
            JsonValue::from(
                outcomes
                    .iter()
                    .map(|o| o.pending_unverified_forecasts_count)
                    .sum::<usize>(),
            ),
        ),
        (
            "total_admitted_jobs",
            JsonValue::Uint(sum_u64(|o| o.admitted_jobs_count)),
        ),
        (
            "total_failed_jobs",
            JsonValue::Uint(sum_u64(|o| o.failed_jobs_count)),
        ),
        (
            "total_backoff_skips",
            JsonValue::Uint(sum_u64(|o| o.backoff_skips_count)),
        ),
        (
            "total_negative_ev_skips",
            JsonValue::Uint(sum_u64(|o| o.negative_ev_skips_count)),
        ),
        (
            "total_reallocated_to_op_b_cpu_us",
            u128_json(sum_u128(|o| o.reallocated_to_op_b_cpu_us)),
        ),
        ("total_costs_breakdown_us", total_costs.to_json()),
        (
            "multi_axis_totals",
            JsonValue::object(vec![
                ("compute_cost_cpu_us", u128_json(total_real_cost)),
                ("compute_net_cpu_us", i128_json(total_real_net)),
                ("energy_cost_millijoules", u128_json(total_energy_mj_cost)),
                ("energy_net_millijoules", i128_json(total_net_energy_mj)),
                ("money_cost_microcents", u128_json(total_money_mc_cost)),
                ("money_net_microcents", i128_json(total_net_money_mc)),
                ("mean_money_net_microcents", i128_json(mean_net_money_mc)),
                (
                    "money_cost_dollar_cents_ceil",
                    u128_json(total_cost_dollar_cents_ceil),
                ),
                (
                    "money_net_dollar_cents_floor",
                    i128_json(total_net_dollar_cents_floor),
                ),
                ("explicit_conversion_applied", JsonValue::Bool(true)),
            ]),
        ),
        (
            "savings_attribution",
            JsonValue::object(vec![
                (
                    "execution_cpu_us",
                    u128_json(sum_u128(|o| o.attributed_execution_cpu_us)),
                ),
                (
                    "lemma_cpu_us",
                    u128_json(sum_u128(|o| o.attributed_lemma_cpu_us)),
                ),
                (
                    "miner_cpu_us",
                    u128_json(sum_u128(|o| o.attributed_miner_cpu_us)),
                ),
                (
                    "total_credited_cpu_us",
                    u128_json(
                        sum_u128(|o| o.attributed_execution_cpu_us)
                            + sum_u128(|o| o.attributed_lemma_cpu_us)
                            + sum_u128(|o| o.attributed_miner_cpu_us),
                    ),
                ),
                (
                    "double_crediting_prevented",
                    JsonValue::Bool(
                        sum_u128(|o| o.attributed_execution_cpu_us)
                            + sum_u128(|o| o.attributed_lemma_cpu_us)
                            + sum_u128(|o| o.attributed_miner_cpu_us)
                            <= total_real_sav,
                    ),
                ),
            ]),
        ),
        (
            "accepted_switches_count",
            JsonValue::from(accepted_switches),
        ),
        (
            "rejected_switches_count",
            JsonValue::from(rejected_switches),
        ),
        (
            "stop_investing_decisions_count",
            JsonValue::from(stop_decisions.len()),
        ),
        ("stop_investing_decisions", JsonValue::Array(stop_decisions)),
        ("switch_decisions", JsonValue::Array(switch_recs)),
        ("per_seed", JsonValue::Array(per_seed_json)),
    ])
}

// ---------------------------------------------------------------------------
// 4. Dedicated Anti-Gaming, Switch-Rejection, Stop-Investing & Isolation Checks
// ---------------------------------------------------------------------------

fn run_dedicated_control_and_antigaming_witnesses(
    params: &ProtocolParams,
    work_dir: &Path,
) -> Result<JsonValue, String> {
    let now_ms = 1_750_100_000_000u64;

    // A. Dedicated superficially-faster but net-negative switch rejection witness!
    // Candidate is 20% faster per call (saves 10 us/op over 50 us/op incumbent), YET over a
    // remaining 40,000-op horizon its gross savings (400,000 us) fall BELOW 6-kernel verification
    // (450,000 us) + frozen calibration transition blackout (70,000 us) + contention (60,000 us)!
    let transition_us = params.calibration.transition_cost_us;
    let contention_us = params.calibration.contention_cost_us;
    let net_neg_switch = evaluate_switch_gate(
        "dedicated_superficially_faster_net_negative_switch".into(),
        "short_lived_workload",
        "adaptive_portfolio",
        "authorized_local_profile_summary",
        50,
        40, // 20% faster per call!
        40_000,
        450_000,
        transition_us,
        contention_us,
        params.minimum_gain_bps,
    );
    if net_neg_switch.switch_accepted || net_neg_switch.net_switch_value_us >= 0 {
        return Err("superficially faster net-negative switch MUST be rejected!".into());
    }

    // B. Dedicated live HealthController hysteresis, memory shedding, stale-pause, and
    //    rogue-authority isolation verification!
    let (hc, auth) = setup_healthy_controller(params, "p6_isolation_probe", now_ms)?;
    let view = hc.miner_view();

    // Inject 6 noisy p99 threshold crossings (4300, 3800, 4200, 3100, 4150, 2600 us):
    // Pause threshold = 4000 us, Resume threshold = 2000 us -> MUST pause once & NEVER flap!
    let t_start_transitions = view.current_decision().transition_count;
    let noisy_latencies = [4_300u64, 3_800, 4_200, 3_100, 4_150, 2_600];
    let mut t_cur = now_ms + 1_000;
    for &lat in &noisy_latencies {
        hc.record_accounting_heartbeat(t_cur);
        for k in 0..u64::from(params.health_policy.min_samples) {
            hc.ingest_foreground_sample(ForegroundHealthSample {
                timestamp_ms: t_cur.saturating_sub(100) + k * 4,
                latency_us: lat,
                memory_pressure_bps: 5_000,
                foreground_cpu_utilization_bps: 6_000,
            });
        }
        let d = hc.evaluate(t_cur);
        if d.mining_permitted {
            return Err(format!(
                "controller flapped active during noisy latency {lat}us"
            ));
        }
        t_cur += 1_000;
    }
    let noisy_transitions = view.current_decision().transition_count - t_start_transitions;
    if noisy_transitions != 1 {
        return Err(format!(
            "expected exactly 1 Active->Paused transition across 6 noisy crossings, got {noisy_transitions}"
        ));
    }

    // Confirm resume succeeds ONLY after cooldown + latency <= resume_latency_us (2000 us)!
    t_cur += params.health_policy.cooldown_ms + 1_000;
    hc.record_accounting_heartbeat(t_cur);
    for k in 0..u64::from(params.health_policy.min_samples) {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: t_cur.saturating_sub(100) + k * 4,
            latency_us: 1_500,
            memory_pressure_bps: 4_500,
            foreground_cpu_utilization_bps: 4_500,
        });
    }
    let resumed_dec = hc.evaluate(t_cur);
    if !resumed_dec.mining_permitted || resumed_dec.state != ControllerState::Active {
        return Err("controller failed to resume after cooldown + healthy latency".into());
    }

    // Confirm stale health samples auto-pause fail-closed!
    let stale_dec = hc.evaluate(t_cur + params.health_policy.sample_freshness_deadline_ms + 500);
    let stale_paused_ok = !stale_dec.mining_permitted
        && matches!(
            stale_dec.state,
            ControllerState::Paused {
                reason: PauseReason::StaleHealthSamples { .. }
                    | PauseReason::StaleAccounting { .. },
                ..
            }
        );

    // Confirm emergency stop cannot be cleared by a forged/rogue miner authority!
    hc.trigger_emergency_stop("p6_isolation_breach_drill", t_cur + 10_000);
    let rogue_auth = OperatorAuthority::new("p6_lab_operator", ROGUE_KEY.to_vec());
    let rogue_clear_rejected = hc
        .clear_emergency_stop(&rogue_auth, t_cur + 11_000)
        .is_err();
    let valid_clear_ok = hc.clear_emergency_stop(&auth, t_cur + 12_000).is_ok();

    // C. Real SavingsAttributionLedger double-crediting rejection check!
    let mut attr_ledger = SavingsAttributionLedger::new();
    let valid_split = attr_ledger
        .attribute_saving(
            "p6_attr_event_1",
            1_000_000,
            &[
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Execution,
                    artifact_id: "exec_v1".into(),
                    share_bps: 6_000,
                },
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Lemma,
                    artifact_id: "lemma_v1".into(),
                    share_bps: 2_500,
                },
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Miner,
                    artifact_id: "miner_v1".into(),
                    share_bps: 1_500,
                },
            ],
        )
        .is_ok();
    let dup_event_rejected = attr_ledger
        .attribute_saving(
            "p6_attr_event_1",
            1_000_000,
            &[SavingCreditShare {
                beneficiary: SavingBeneficiary::Execution,
                artifact_id: "exec_v1".into(),
                share_bps: 5_000,
            }],
        )
        .is_err();
    let over_100_rejected = attr_ledger
        .attribute_saving(
            "p6_attr_event_2",
            1_000_000,
            &[
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Execution,
                    artifact_id: "exec_v1".into(),
                    share_bps: 6_000,
                },
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Compiler,
                    artifact_id: "comp_v1".into(),
                    share_bps: 3_000,
                },
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Lemma,
                    artifact_id: "lemma_v1".into(),
                    share_bps: 3_000,
                },
            ],
        )
        .is_err();

    // D. Real ProfileObserver privacy/fail-closed checks (default OFF, .cas/ rejection,
    //    secret-correlated feature rejection, canary scanner positive detection)!
    let default_off_policy = ProfileOptInPolicy::default();
    let dummy_pin = ProfilePin {
        service_id: "disabled".into(),
        activation_id: "act_0".into(),
        behavior_id: BehaviorId(digest_tag("p6:priv_probe")),
        realization_id: digest_tag("p6:priv_real"),
        target_id: TargetId(digest_tag("rv64im")),
        plan_id: ExecutionPlanId(digest_tag("p6:priv_plan")),
        host_class: "m7i.8xlarge".into(),
    };
    let mut off_obs = ProfileObserver::new(
        default_off_policy,
        dummy_pin.clone(),
        SecretMask::default(),
        None,
        100,
    )
    .map_err(|e| format!("off_obs: {e}"))?;
    let default_off_emits_none = off_obs
        .seal_window(200, WindowCloseReason::ManualFlush)
        .map(|(a, _)| a.is_none())
        .unwrap_or(false);

    let cas_probe = work_dir.join(".cas");
    let mut bad_cas_pol = build_profile_policy(params, cas_probe.join("profiles"), &["op_a_hot"])?;
    bad_cas_pol.destination = ProfileDestination::LocalDirectory(cas_probe.join("profiles"));
    let cas_overlap_rejected = bad_cas_pol.validate(Some(&cas_probe), None).is_err();

    let mut sec_mask = SecretMask::default();
    sec_mask.word_indices.insert(4);
    let good_pol = build_profile_policy(params, work_dir.join("prof_auth_probe"), &["op_a_hot"])?;
    let auth_obs = ProfileObserver::new(
        good_pol,
        ProfilePin {
            service_id: params.profile_service_id.clone(),
            ..dummy_pin
        },
        sec_mask,
        None,
        100,
    )
    .map_err(|e| format!("auth_obs: {e}"))?;
    let secret_feature_rejected = auth_obs
        .authorize_feature(
            &DerivedFeatureRequest {
                feature_id: "bid_secret_bucket".into(),
                feature_kind: "public_size_buckets".into(),
                source_fields: vec!["public_state_word".into()],
                source_word_indices: vec![4],
                source_handler_args: vec![],
                release_rule_id: Some("p6_size_buckets_v1".into()),
                cohort_key: None,
                is_private_derivative: false,
            },
            ExportSurface::WorkerInput,
        )
        .is_err();

    let mut canary_scanner = SecretCanaryScanner::new();
    canary_scanner.add_u64_canary("canary_a", CANARY_A);
    let leaked_probe = format!("{{\"leaked\":\"{CANARY_A:016x}\"}}");
    let canary_leak_caught = canary_scanner
        .verify_no_canaries(&[(ExportSurface::PublicSummary, leaked_probe.as_bytes())])
        .is_err();

    // E. Real SignedSpendingLimit tamper & quorum-weakening rejection!
    let mut tampered_limit = SignedSpendingLimit::issue(
        &params.profile_owner_id,
        1,
        params.per_round_budget_cpu_us,
        10_000,
        1_000,
        params.max_single_job_cpu_us,
        1_500,
        1_000,
        now_ms - 1000,
        now_ms + 60_000,
        OPERATOR_KEY,
    )
    .map_err(|e| format!("tamper limit issue: {e}"))?;
    tampered_limit.max_total_cpu_us *= 10; // rogue miner tries to 10x budget!
    let tampered_limit_rejected = tampered_limit
        .verify(&params.profile_owner_id, OPERATOR_KEY, 1, now_ms)
        .is_err();

    // Check quorum weakening (checker_quorum = 2) skipped by real PaybackScheduler!
    let mut q_sched =
        PaybackScheduler::new(AllocatorConfig::default()).map_err(|e| format!("q_sched: {e}"))?;
    let valid_limit = SignedSpendingLimit::issue(
        &params.profile_owner_id,
        1,
        params.per_round_budget_cpu_us,
        100_000,
        10_000,
        params.max_single_job_cpu_us,
        1_500,
        1_000,
        now_ms - 1000,
        now_ms + 60_000,
        OPERATOR_KEY,
    )
    .map_err(|e| format!("valid limit: {e}"))?;
    let (hc_q, _) = setup_healthy_controller(params, "p6_quorum_hc", now_ms)?;
    let weak_quorum_prop = CandidateJobProposal {
        job_id: "weak_quorum_cheat".into(),
        behavior_id: BehaviorId(digest_tag("p6:weak_q")),
        investment_class: InvestmentClass::ApplicationExecution,
        search_family: "cheat".into(),
        useful_lifetime_secs: params.declared_horizon_secs,
        prob_qualifying_bps: 9_000,
        incumbent_cost_per_op_us: 100,
        expected_candidate_cost_per_op_us: 10,
        cross_behavior_ops_override: Some(1_000_000),
        search_cost_us: 100_000,
        measurement_cost_us: 50_000,
        proof_cost_us: 100_000,
        rollout_cost_us: 50_000,
        interference_cost_us: 50_000,
        required_energy_millijoules: 1_000,
        required_money_microcents: 100,
        checker_quorum: 2, // ILLEGAL: < 6-kernel quorum!
        sandboxed: true,
    };
    let q_dec = q_sched
        .schedule_round(
            "quorum_probe",
            &params.profile_owner_id,
            params.per_round_budget_cpu_us,
            100_000,
            10_000,
            &valid_limit,
            OPERATOR_KEY,
            1,
            &hc_q.miner_view(),
            &WorkloadDemandMap::default(),
            &[weak_quorum_prop],
            now_ms,
        )
        .map_err(|e| format!("q_sched.schedule_round: {e}"))?;
    let weak_quorum_rejected = q_dec.granted.is_empty()
        && q_dec
            .skipped
            .iter()
            .any(|(_, r)| *r == SkippedJobReason::QuorumWeakeningForbidden);

    // F. Real PaybackLedger unqualified non-zero savings rejection!
    let mut unq_sched =
        PaybackScheduler::new(AllocatorConfig::default()).map_err(|e| format!("unq_sched: {e}"))?;
    let est_unq = ExpectedPaybackEstimate::compute(
        PaybackUnit::CpuMicros,
        86_400,
        86_400,
        8_000,
        7_000,
        100,
        50,
        100_000,
        100_000,
        50_000,
        100_000,
        50_000,
        50_000,
    )
    .map_err(|e| format!("est_unq: {e}"))?;
    unq_sched
        .payback_ledger_mut()
        .record_forecast(
            "unqual_job_1",
            BehaviorId(digest_tag("p6:unqual")),
            InvestmentClass::ApplicationExecution,
            "fam",
            est_unq,
        )
        .map_err(|e| format!("record_forecast: {e}"))?;
    let unqualified_savings_rejected = unq_sched
        .payback_ledger_mut()
        .record_realized(
            "unqual_job_1",
            false,
            500_000, // ILLEGAL: non-zero realized savings on unqualified job!
            350_000,
            MultiAxisCostReport::default(),
        )
        .is_err();

    Ok(JsonValue::object(vec![
        (
            "superficially_faster_net_negative_switch",
            net_neg_switch.to_json(),
        ),
        (
            "health_controller_isolation",
            JsonValue::object(vec![
                ("noisy_crossings_tested", JsonValue::Uint(6)),
                (
                    "transitions_across_noisy_crossings",
                    JsonValue::Uint(noisy_transitions),
                ),
                (
                    "zero_flapping_verified",
                    JsonValue::Bool(noisy_transitions == 1),
                ),
                (
                    "resumed_after_cooldown_and_hysteresis",
                    JsonValue::Bool(resumed_dec.mining_permitted),
                ),
                ("stale_health_auto_paused", JsonValue::Bool(stale_paused_ok)),
                (
                    "rogue_emergency_clear_rejected",
                    JsonValue::Bool(rogue_clear_rejected),
                ),
                (
                    "authorized_emergency_clear_ok",
                    JsonValue::Bool(valid_clear_ok),
                ),
            ]),
        ),
        (
            "anti_gaming_primitives",
            JsonValue::object(vec![
                ("valid_attribution_split_ok", JsonValue::Bool(valid_split)),
                (
                    "duplicate_saving_double_credit_rejected",
                    JsonValue::Bool(dup_event_rejected),
                ),
                (
                    "over_100pct_attribution_rejected",
                    JsonValue::Bool(over_100_rejected),
                ),
                (
                    "default_off_profile_emits_none",
                    JsonValue::Bool(default_off_emits_none),
                ),
                (
                    "profile_cas_overlap_rejected",
                    JsonValue::Bool(cas_overlap_rejected),
                ),
                (
                    "secret_correlated_feature_rejected",
                    JsonValue::Bool(secret_feature_rejected),
                ),
                (
                    "canary_leak_scanner_catches_injection",
                    JsonValue::Bool(canary_leak_caught),
                ),
                (
                    "tampered_spending_limit_rejected",
                    JsonValue::Bool(tampered_limit_rejected),
                ),
                (
                    "weakened_quorum_rejected",
                    JsonValue::Bool(weak_quorum_rejected),
                ),
                (
                    "unqualified_realized_savings_rejected",
                    JsonValue::Bool(unqualified_savings_rejected),
                ),
            ]),
        ),
    ]))
}

// ---------------------------------------------------------------------------
// CLI Entrypoint (`live-sweep` and `self-test-primitives`)
// ---------------------------------------------------------------------------

fn run_live_sweep(protocol_path: &Path, repo_root: &Path) -> Result<JsonValue, String> {
    let params = ProtocolParams::load(protocol_path)?;
    let core_kernel_id = core_kernel_identity_digest(repo_root)
        .map_err(|e| format!("core_kernel_identity_digest: {e}"))?;

    let work_dir = env::temp_dir().join(format!("wrela_au_p6_{}", std::process::id()));
    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).map_err(|e| format!("create work_dir: {e}"))?;

    let policy_envelope = run_live_policy_envelope_check(&params)?;
    let (anchor, regime_profiles) =
        run_live_rv64_wasm_and_profile_anchor(repo_root, &work_dir, &params, core_kernel_id)?;

    // Run full 4 arms × 3 regimes × 2 profile sources × 5 seeds matrix through real crates!
    let mut matrix_cells = Vec::new();
    for profile_source in ProfileSource::ALL {
        for regime in WorkloadRegime::ALL {
            for arm in PortfolioArm::ALL {
                let mut outcomes = Vec::with_capacity(params.seeds.len());
                for &seed in &params.seeds {
                    outcomes.push(run_single_arm_regime_seed(
                        arm,
                        regime,
                        profile_source,
                        seed,
                        &params,
                        &regime_profiles,
                    )?);
                }
                matrix_cells.push(aggregate_seed_outcomes(
                    arm,
                    regime,
                    profile_source,
                    &outcomes,
                    &params,
                ));
            }
        }
    }

    let controls_and_probes = run_dedicated_control_and_antigaming_witnesses(&params, &work_dir)?;

    let _ = fs::remove_dir_all(&work_dir);

    let profile_summaries_obj = JsonValue::Object(
        regime_profiles
            .into_iter()
            .map(|(k, v)| (k, v.json))
            .collect(),
    );

    Ok(JsonValue::object(vec![
        (
            "schema_version",
            JsonValue::from("wrela.au.p6_raw_sweep.v1"),
        ),
        ("core_kernel_id", JsonValue::Str(core_kernel_id.to_hex())),
        ("seed_count", JsonValue::from(params.seeds.len())),
        (
            "total_matrix_runs",
            JsonValue::from(
                PortfolioArm::ALL.len()
                    * WorkloadRegime::ALL.len()
                    * ProfileSource::ALL.len()
                    * params.seeds.len(),
            ),
        ),
        ("policy_envelope_check", policy_envelope),
        ("live_rv64_wasm_anchor", anchor.json),
        ("authorized_local_profile_summaries", profile_summaries_obj),
        ("portfolio_regime_matrix", JsonValue::Array(matrix_cells)),
        ("controls_and_antigaming", controls_and_probes),
    ]))
}

fn run_self_test_primitives(protocol_path: &Path) -> Result<JsonValue, String> {
    let params = ProtocolParams::load(protocol_path)?;
    let work_dir = env::temp_dir().join(format!("wrela_au_p6_st_{}", std::process::id()));
    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).map_err(|e| format!("create st work_dir: {e}"))?;

    let policy_envelope = run_live_policy_envelope_check(&params)?;
    let probes = run_dedicated_control_and_antigaming_witnesses(&params, &work_dir)?;
    let _ = fs::remove_dir_all(&work_dir);

    Ok(JsonValue::object(vec![
        ("ok", JsonValue::Bool(true)),
        ("policy_envelope_check", policy_envelope),
        ("controls_and_antigaming", probes),
    ]))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "usage:\n  wrela-au-p6-driver live-sweep --protocol <path> --repo-root <path>\n  wrela-au-p6-driver self-test-primitives --protocol <path>"
        );
        return ExitCode::from(2);
    }

    let sub = args[1].as_str();
    let mut protocol_path: Option<PathBuf> = None;
    let mut repo_root: Option<PathBuf> = None;
    let mut i = 2usize;
    while i < args.len() {
        match args[i].as_str() {
            "--protocol" => {
                i += 1;
                if i < args.len() {
                    protocol_path = Some(PathBuf::from(&args[i]));
                }
            }
            "--repo-root" => {
                i += 1;
                if i < args.len() {
                    repo_root = Some(PathBuf::from(&args[i]));
                }
            }
            other => {
                eprintln!("unknown argument: {other}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let res = match sub {
        "live-sweep" => {
            let Some(p) = protocol_path else {
                eprintln!("missing --protocol");
                return ExitCode::from(2);
            };
            let Some(r) = repo_root else {
                eprintln!("missing --repo-root");
                return ExitCode::from(2);
            };
            run_live_sweep(&p, &r)
        }
        "self-test-primitives" => {
            let Some(p) = protocol_path else {
                eprintln!("missing --protocol");
                return ExitCode::from(2);
            };
            run_self_test_primitives(&p)
        }
        other => Err(format!("unknown subcommand: {other}")),
    };

    match res {
        Ok(val) => {
            println!("{}", val.to_canonical_string());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("p6_driver error: {e}");
            ExitCode::from(1)
        }
    }
}
