//! Live Linux host qualification, compute envelope enforcement, restart-persistent quota,
//! OOM containment, payback scheduling, and independent health controller tests for
//! `AU-M1` + `AU-M3` (Design Contract G).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{BehaviorId, sha256};
use wrela_policy::mining::{
    AllocatorConfig, BackoffConfig, CandidateJobProposal, ChargeCategory, ControllerState,
    EnforcementBackend, ExpectedPaybackEstimate, ExplorationReserveConfig, ForegroundHealthSample,
    HealthController, HealthThresholdPolicy, HierarchicalBudgetPool, HostAllocationContext,
    HostCommandSpec, HostControlCapabilities, IndependentResourceBounds, InvestmentClass, JobKey,
    JobSliceRequest, MiningError, MiningMode, MiningPolicy, MiningSupervisor, MultiAxisCostReport,
    OperatorAuthority, OversizedJobDisposition, OversizedJobPolicy, PauseReason, PaybackScheduler,
    PaybackUnit, ProfileScope, PromotionPolicy, REQUIRED_CHECKER_QUORUM, ResourceChargeTotals,
    ResourceUnitConversion, SavingBeneficiary, SavingCreditShare, SavingsAttributionLedger,
    SignedSpendingLimit, SkippedJobReason, SupervisedJobState, WorkloadDemandMap,
    probe_host_capabilities, probe_host_hardware, resolve_mining_envelope,
};
use wrela_policy::scratch::TempDirGuard;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tooling/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn fresh_temp_pair(prefix: &str) -> (TempDirGuard, PathBuf, PathBuf) {
    let guard = TempDirGuard::create(&format!("wrela_mining_{prefix}")).expect("create temp root");
    let base = guard.path().to_path_buf();
    let cas_dir = base.join(".cas");
    let ledger_dir = base.join("mining_ledger");
    fs::create_dir_all(&cas_dir).expect("create fake cas dir");
    (guard, ledger_dir, cas_dir)
}

fn sample_job_key(label: &str, seed: u64) -> JobKey {
    JobKey {
        behavior_id: BehaviorId::new(sha256(format!("behavior:{label}").as_bytes())),
        generation_id: "gen0_seed".into(),
        candidate_family: "rv64_peephole".into(),
        target_name: "rv64im".into(),
        search_interval_id: 1,
        input_snapshot_digest: sha256(format!("snapshot:{label}").as_bytes()),
        seed,
    }
}

fn parse_host_ctx(v: &JsonValue) -> HostAllocationContext {
    HostAllocationContext {
        host_advertised_vcpus: u32::try_from(v.req_u64("host_advertised_vcpus").unwrap()).unwrap(),
        host_allocatable_millicores: v.req_u64("host_allocatable_millicores").unwrap(),
        allocated_service_millicores: v.req_u64("allocated_service_millicores").unwrap(),
        foreground_guaranteed_millicores: v.req_u64("foreground_guaranteed_millicores").unwrap(),
        host_allocatable_memory_bytes: v.req_u64("host_allocatable_memory_bytes").unwrap(),
        foreground_guaranteed_memory_bytes: v
            .req_u64("foreground_guaranteed_memory_bytes")
            .unwrap(),
        host_allocatable_storage_bytes: v.req_u64("host_allocatable_storage_bytes").unwrap(),
        foreground_guaranteed_storage_bytes: v
            .req_u64("foreground_guaranteed_storage_bytes")
            .unwrap(),
        has_accelerator: v.req_bool("has_accelerator").unwrap(),
    }
}

fn parse_host_caps(v: &JsonValue) -> HostControlCapabilities {
    let cg = v.req_bool("cgroup_v2_systemd").unwrap();
    let pg = v.req_bool("proc_group_metered").unwrap();
    HostControlCapabilities {
        os_is_linux: cg || pg,
        cgroup_v2_available: cg,
        cgroup_cpu_controller: cg,
        cgroup_memory_controller: cg,
        cgroup_pids_controller: cg,
        cgroup_freeze_supported: cg,
        cgroup_kill_supported: cg,
        systemd_user_scope_available: cg,
        prlimit_available: pg,
        procfs_available: cg || pg,
        signal_control_available: cg || pg,
    }
}

fn healthy_host_context_for_live_linux() -> HostAllocationContext {
    let hw = probe_host_hardware();
    let alloc_vcpus = hw.advertised_vcpus.max(4);
    let total_mc = u64::from(alloc_vcpus) * 1_000;
    // Simulate a service allocated 8 vCPUs (or half host if smaller) with foreground headroom guaranteed
    // AND free host headroom remaining for dedicated Reserved mining!
    let service_mc = 8_000u64.min(total_mc / 2).max(2_000);
    let fg_mc = service_mc;
    let total_mem = hw.total_memory_bytes.max(8 * 1024 * 1024 * 1024);
    HostAllocationContext {
        host_advertised_vcpus: hw.advertised_vcpus,
        host_allocatable_millicores: total_mc,
        allocated_service_millicores: service_mc,
        foreground_guaranteed_millicores: fg_mc,
        host_allocatable_memory_bytes: total_mem,
        foreground_guaranteed_memory_bytes: total_mem / 4,
        host_allocatable_storage_bytes: 100 * 1024 * 1024 * 1024,
        foreground_guaranteed_storage_bytes: 20 * 1024 * 1024 * 1024,
        has_accelerator: false,
    }
}

fn live_reserved_policy(
    owner_id: &str,
    cpu_share_bps: u32,
    quota_period_ms: u64,
    memory_limit_bytes: u64,
    max_window_cpu_us: u64,
) -> MiningPolicy {
    let mut p = MiningPolicy::disabled(owner_id);
    p.mode = MiningMode::Reserved;
    p.cpu_share_bps = cpu_share_bps;
    p.quota_period_ms = quota_period_ms;
    p.burst_cap_bps = 2_000; // 20% burst ceiling
    p.bounds = IndependentResourceBounds {
        memory_limit_bytes,
        storage_limit_bytes: 512 * 1024 * 1024,
        io_read_bytes_per_period: 64 * 1024 * 1024,
        io_write_bytes_per_period: 64 * 1024 * 1024,
        network_bytes_per_period: 0,
        max_pending_jobs: 4,
        max_pids: 64,
        accelerator_ms_per_period: 0,
        external_spend_microcents_per_window: 0,
        max_window_cpu_us,
        accounting_window_secs: 3_600,
    };
    p.profile_scope = ProfileScope::LocalPublicAggregates;
    p.promotion = PromotionPolicy::AutomaticWithinSignedPolicy;
    p.oversized_job_policy = OversizedJobPolicy::Queue;
    p.health_thresholds = HealthThresholdPolicy {
        percentile_bps: 9900,
        window_ms: 5_000,
        min_samples: 10,
        sample_freshness_deadline_ms: 2_000,
        accounting_freshness_deadline_ms: 2_000,
        pause_latency_us: 4_000,
        resume_latency_us: 2_000,
        pause_memory_pressure_bps: 8_500,
        resume_memory_pressure_bps: 6_500,
        cooldown_ms: 500,
        max_inflight_drain_ms: 400,
        emergency_stop: false,
    };
    p.validate().expect("valid live reserved policy");
    p
}

// ===========================================================================
// Test 1: Canonical Mining Policy Vectors + Contract G DSL Round-Trip
// ===========================================================================

#[test]
fn mining_policy_vectors_and_contract_g_dsl_roundtrip() {
    let vec_path = repo_root().join("docs/unification/vectors/mining_policy_vectors.json");
    let raw = fs::read_to_string(&vec_path).expect("read mining_policy_vectors.json");
    let doc = parse_json(&raw).expect("parse mining_policy_vectors.json");

    // 1. Positive policy vectors (including 5% of 8 allocated vCPUs on 32-vCPU host = 400ms/1s!).
    for entry in doc.req_array("positive_policy_vectors").unwrap() {
        let id = entry.req_str("id").unwrap();
        let policy = MiningPolicy::from_json(entry.req_object("policy").unwrap())
            .unwrap_or_else(|e| panic!("positive vector '{id}' failed to parse: {e}"));
        let roundtrip = MiningPolicy::from_json(&policy.to_json())
            .unwrap_or_else(|e| panic!("positive vector '{id}' roundtrip failed: {e}"));
        assert_eq!(policy, roundtrip, "canonical roundtrip mismatch for '{id}'");
        assert_eq!(
            policy.policy_digest().unwrap(),
            roundtrip.policy_digest().unwrap()
        );

        let host = parse_host_ctx(entry.req_object("host_context").unwrap());
        let caps = parse_host_caps(entry.req_object("host_capabilities").unwrap());
        let env = resolve_mining_envelope(&policy, &host, &caps)
            .unwrap_or_else(|e| panic!("resolve failed for '{id}': {e}"));
        let exp = entry.req_object("expected_resolution").unwrap();
        assert_eq!(
            env.mining_enabled,
            exp.req_bool("mining_enabled").unwrap(),
            "mining_enabled mismatch for '{id}'"
        );
        assert_eq!(
            env.effective_mode.as_str(),
            exp.req_str("effective_mode").unwrap(),
            "effective_mode mismatch for '{id}'"
        );
        assert_eq!(
            env.allocation_kind.as_str(),
            exp.req_str("allocation_kind").unwrap(),
            "allocation_kind mismatch for '{id}'"
        );
        assert_eq!(
            env.requested_limits.cpu_ceiling_us_per_period,
            exp.req_u64("requested_cpu_ceiling_us_per_period").unwrap(),
            "requested_cpu_ceiling mismatch for '{id}'"
        );
        assert_eq!(
            env.effective_limits.cpu_reservation_us_per_period,
            exp.req_u64("effective_cpu_reservation_us_per_period")
                .unwrap(),
            "effective_cpu_reservation mismatch for '{id}'"
        );
        assert_eq!(
            env.effective_limits.cpu_ceiling_us_per_period,
            exp.req_u64("effective_cpu_ceiling_us_per_period").unwrap(),
            "effective_cpu_ceiling mismatch for '{id}'"
        );
        assert!(
            env.unavailable_reasons.is_empty(),
            "unexpected unavailable_reasons for '{id}': {:?}",
            env.unavailable_reasons
        );
    }

    // 2. Negative policy parse / validation vectors (all fail closed).
    for entry in doc.req_array("negative_policy_vectors").unwrap() {
        let id = entry.req_str("id").unwrap();
        let expected_sub = entry.req_str("expected_error_substring").unwrap();
        let err = MiningPolicy::from_json(entry.req_object("policy").unwrap())
            .expect_err(&format!("negative vector '{id}' unexpectedly passed"));
        let msg = err.to_string();
        assert!(
            msg.contains(expected_sub),
            "negative vector '{id}' error '{msg}' did not contain '{expected_sub}'"
        );
    }

    // 3. Negative resolution vectors (reserved stealing foreground headroom, missing cgroups).
    let reserved_policy = MiningPolicy::from_json(
        doc.req_array("positive_policy_vectors").unwrap()[1]
            .req_object("policy")
            .unwrap(),
    )
    .unwrap();
    for entry in doc.req_array("negative_resolution_vectors").unwrap() {
        let id = entry.req_str("id").unwrap();
        let expected_reason = entry.req_str("expected_unavailable_reason").unwrap();
        let host = parse_host_ctx(entry.req_object("host_context").unwrap());
        let caps = parse_host_caps(entry.req_object("host_capabilities").unwrap());
        let env = resolve_mining_envelope(&reserved_policy, &host, &caps).unwrap();
        assert!(
            !env.mining_enabled,
            "negative resolution '{id}' must keep mining OFF"
        );
        assert_eq!(env.effective_mode, MiningMode::Disabled);
        assert_eq!(env.effective_limits.cpu_ceiling_us_per_period, 0);
        assert_eq!(env.effective_limits.memory_limit_bytes, 0);
        assert!(
            env.unavailable_reasons.iter().any(|r| r == expected_reason),
            "negative resolution '{id}' missing expected reason '{expected_reason}': {:?}",
            env.unavailable_reasons
        );
    }

    // 4. Contract G declarative `mining { ... }` DSL parser + negative DSL checks.
    let dsl = r#"
        mining {
          mode             = reserved
          cpu              = 5% of allocated CPU time per 1 s
          burst            = 25%
          memory           = 2 GiB
          storage          = 4 GiB
          io_read          = 64 MiB
          io_write         = 64 MiB
          network          = 0 B
          pending_jobs     = 8
          max_pids         = 64
          accelerator      = 0 ms
          external_spend   = 0 microcents
          profile          = local_public_aggregates
          objective        = minimize total_cpu_seconds over 7 days
          pause_if         = p99_latency > 4 ms
          resume_if        = p99_latency < 2 ms
          cooldown         = 30 s
          max_drain        = 2 s
          promotion        = automatic within signed policy
          minimum_gain     = 2%
        }
    "#;
    let parsed_dsl =
        MiningPolicy::parse_dsl("booking_svc_prod", dsl).expect("parse Contract G DSL");
    assert_eq!(parsed_dsl.mode, MiningMode::Reserved);
    assert_eq!(parsed_dsl.cpu_share_bps, 500);
    assert_eq!(parsed_dsl.quota_period_ms, 1_000);
    assert_eq!(parsed_dsl.bounds.memory_limit_bytes, 2 * 1024 * 1024 * 1024);
    assert_eq!(parsed_dsl.health_thresholds.pause_latency_us, 4_000);
    assert_eq!(parsed_dsl.health_thresholds.resume_latency_us, 2_000);
    assert_eq!(parsed_dsl.required_checker_quorum, REQUIRED_CHECKER_QUORUM);

    // Reject DSL trying to use "per process" or "host" CPU percentage or weakened quorum!
    assert!(
        MiningPolicy::parse_dsl(
            "bad_svc",
            "mining {\n mode = reserved\n cpu = 5% of host cores per 1 s\n}"
        )
        .is_err()
    );
    assert!(
        MiningPolicy::parse_dsl(
            "bad_svc",
            "mining {\n mode = reserved\n cpu = 5% per 1 s\n checker_quorum = 2\n}"
        )
        .is_err()
    );

    // 5. Payback vectors exact integer math verification (zero floats).
    for entry in doc.req_array("payback_vectors").unwrap() {
        let id = entry.req_str("id").unwrap();
        let est = ExpectedPaybackEstimate::compute(
            PaybackUnit::CpuMicros,
            entry.req_u64("horizon_secs").unwrap(),
            entry.req_u64("useful_lifetime_secs").unwrap(),
            u32::try_from(entry.req_u64("prob_qualifying_bps").unwrap()).unwrap(),
            u32::try_from(entry.req_u64("prob_qualifying_bps").unwrap()).unwrap(),
            entry.req_u64("incumbent_cost_per_op").unwrap(),
            entry.req_u64("expected_candidate_cost_per_op").unwrap(),
            entry.req_u64("eligible_future_ops").unwrap(),
            entry.req_u64("search_cost").unwrap(),
            entry.req_u64("measurement_cost").unwrap(),
            entry.req_u64("proof_cost").unwrap(),
            entry.req_u64("rollout_cost").unwrap(),
            entry.req_u64("interference_cost").unwrap(),
        )
        .unwrap();
        assert_eq!(
            est.gross_future_savings.to_string(),
            entry.req_str("expected_gross_future_savings").unwrap(),
            "gross savings mismatch for '{id}'"
        );
        assert_eq!(
            est.expected_gross_savings.to_string(),
            entry.req_str("expected_prob_weighted_savings").unwrap(),
            "prob-weighted savings mismatch for '{id}'"
        );
        assert_eq!(
            est.total_investment_cost.to_string(),
            entry.req_str("expected_total_investment_cost").unwrap(),
            "investment cost mismatch for '{id}'"
        );
        assert_eq!(
            est.expected_net_value.to_string(),
            entry.req_str("expected_net_value").unwrap(),
            "net value mismatch for '{id}'"
        );
        assert!(est.is_forecast_only);
    }
}

// ===========================================================================
// Test 2: LIVE Linux Host Qualification — Aggregate CPU Enforcement across
// Simultaneous Nested Child Workers + Foreground Service + Burst & Intervention Latency
// ===========================================================================

#[test]
fn live_linux_host_qualification_cpu_envelope_with_foreground_and_nested_children() {
    let caps = probe_host_capabilities();
    assert!(
        caps.supports_cgroup_v2_systemd(),
        "LIVE Linux qualification requires delegated cgroup v2 + systemd-run user scopes on wrela-aws-heavy; probed={caps:?}"
    );

    let (_guard, ledger_dir, cas_dir) = fresh_temp_pair("live_cpu_qual");
    let host = healthy_host_context_for_live_linux();
    // 5% of 8 allocated vCPUs = 400ms/1s = 40,000 us per 100,000 us period (aggregate across ALL workers & descendants!).
    let policy = live_reserved_policy(
        "live_qual_owner",
        500,               // 5% of allocated service capacity
        100,               // 100 ms quota period for crisp kernel throttling verification
        256 * 1024 * 1024, // 256 MiB aggregate memory cap
        10_000_000,        // 10 CPU-seconds window budget
    );

    let mut sup = MiningSupervisor::open(
        policy,
        host,
        caps,
        &ledger_dir,
        &cas_dir,
        None,
        1_700_000_000_000,
    )
    .expect("open live MiningSupervisor");
    assert!(sup.envelope().mining_enabled);
    assert_eq!(
        sup.envelope().enforcement_backend,
        Some(EnforcementBackend::CgroupV2Systemd)
    );
    let expected_quota_us = (u128::from(host.allocated_service_millicores) * 500 * 100) / 10_000;
    assert_eq!(
        u128::from(sup.envelope().effective_limits.cpu_ceiling_us_per_period),
        expected_quota_us,
        "resolved quota must match exact integer share of allocated_service_millicores"
    );

    // Start a real foreground service loop executing non-trivial SHA-256 request work and
    // measuring steady per-request latency while mining saturates its cgroup v2 CPU budget.
    let fg_stop = Arc::new(AtomicBool::new(false));
    let fg_stop_cl = Arc::clone(&fg_stop);
    let fg_thread = thread::spawn(move || {
        let mut latencies_us = Vec::with_capacity(500);
        let mut buf = [0x5Au8; 16 * 1024];
        let mut seq: u64 = 0;
        while !fg_stop_cl.load(Ordering::Relaxed) {
            let t0 = Instant::now();
            buf[..8].copy_from_slice(&seq.to_le_bytes());
            let d = sha256(std::hint::black_box(&buf));
            std::hint::black_box(d);
            let dt = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
            latencies_us.push(dt);
            seq = seq.wrapping_add(1);
            thread::sleep(Duration::from_millis(5));
        }
        latencies_us
    });

    // Allocate TWO simultaneous root jobs inside the shared aggregate ParentCgroupSlice,
    // each spawning nested child CPU-burning worker processes (2 parents x 2 nested children = 4 CPU burners!).
    let make_req = |jid: &str, seed: u64| JobSliceRequest {
        job_id: jid.into(),
        key: sample_job_key(jid, seed),
        category: ChargeCategory::SearchWorker,
        required_cpu_us: 3_000_000,
        required_memory_bytes: 96 * 1024 * 1024,
        required_storage_bytes: 64 * 1024 * 1024,
        required_io_read_bytes: 8 * 1024 * 1024,
        required_io_write_bytes: 8 * 1024 * 1024,
        required_network_bytes: 0,
        required_pids: 16,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 5_000,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };

    let tok1 = sup
        .allocate_root_job_slice(&make_req("nested_search_1", 1), 1_700_000_000_100)
        .expect("allocate job 1");
    let tok2 = sup
        .allocate_root_job_slice(&make_req("nested_search_2", 2), 1_700_000_000_100)
        .expect("allocate job 2");

    // Each job spawns 2 nested child Python CPU burners simultaneously!
    let nested_burn_cmd = HostCommandSpec::new(
        "sh",
        vec![
            "-c".into(),
            "python3 -c 'x=0\nwhile True: x=(x+1)&0xffffffff' & python3 -c 'x=0\nwhile True: x=(x+1)&0xffffffff' & wait".into(),
        ],
    );

    let wall_start = Instant::now();
    let mut h1 = sup
        .spawn_supervised_process(&tok1, &nested_burn_cmd)
        .expect("spawn job 1");
    let mut h2 = sup
        .spawn_supervised_process(&tok2, &nested_burn_cmd)
        .expect("spawn job 2");

    // Let all 4 nested CPU burners saturate the aggregate cgroup v2 quota for ~1.2 seconds.
    let mut max_observed_tree_pids = 0usize;
    let mut max_proc_cpu_sum = 0u64;
    while wall_start.elapsed() < Duration::from_millis(1_200) {
        let (_, t1) = h1.sample_metrics();
        let (_, t2) = h2.sample_metrics();
        max_observed_tree_pids = max_observed_tree_pids.max(t1.process_count + t2.process_count);
        max_proc_cpu_sum = max_proc_cpu_sum.max(t1.cpu_time_us.saturating_add(t2.cpu_time_us));
        thread::sleep(Duration::from_millis(40));
    }

    let elapsed_us = u64::try_from(wall_start.elapsed().as_micros()).unwrap_or(u64::MAX);
    let agg_counters = sup
        .parent_slice()
        .expect("active parent slice")
        .read_aggregate_counters()
        .expect("read parent slice aggregate cpu.stat");

    // Test LIVE kernel freeze/pause & intervention latency on job 1 + job 2!
    let pause1_us = h1.pause().expect("pause job 1");
    let pause2_us = h2.pause().expect("pause job 2");
    let frozen_cpu_before = sup
        .parent_slice()
        .unwrap()
        .read_aggregate_counters()
        .unwrap()
        .cpu_usage_us;
    thread::sleep(Duration::from_millis(150));
    let frozen_cpu_after = sup
        .parent_slice()
        .unwrap()
        .read_aggregate_counters()
        .unwrap()
        .cpu_usage_us;
    let frozen_drift_us = frozen_cpu_after.saturating_sub(frozen_cpu_before);

    // Resume briefly then terminate with hard kill / drain latency measurement!
    let resume1_us = h1.resume().expect("resume job 1");
    let _resume2_us = h2.resume().expect("resume job 2");
    let rep1 = h1.terminate_graceful(250).expect("terminate job 1");
    let rep2 = h2.terminate_graceful(250).expect("terminate job 2");

    fg_stop.store(true, Ordering::Relaxed);
    let mut fg_latencies = fg_thread.join().expect("join foreground thread");
    fg_latencies.sort_unstable();
    let fg_p50_us = fg_latencies[((fg_latencies.len() * 50).div_ceil(100)).saturating_sub(1)];
    let fg_p99_us = fg_latencies[((fg_latencies.len() * 99).div_ceil(100)).saturating_sub(1)];

    // Settle both jobs atomically to ledger!
    for (tok, rep) in [(&tok1, &rep1), (&tok2, &rep2)] {
        sup.settle_job_slice(
            &tok.job_id,
            SupervisedJobState::Completed,
            ResourceChargeTotals {
                cpu_us: rep.final_cpu_us,
                wall_ms: 1_400,
                peak_memory_bytes: rep.peak_memory_bytes,
                jobs_completed: 1,
                ..ResourceChargeTotals::default()
            },
            1_700_000_001_500,
        )
        .expect("settle job");
    }

    // Mathematical envelope verification against real kernel counters!
    // Allowed CPU over elapsed_us = (quota_us / period_us) * elapsed_us + burst_cap_us + declared_granularity + 1 period startup slack.
    let eff = sup.envelope().effective_limits;
    let steady_rate_allowed_us = (u128::from(eff.cpu_ceiling_us_per_period)
        * u128::from(elapsed_us))
        / u128::from(eff.quota_period_us);
    let envelope_upper_bound_us = steady_rate_allowed_us
        + u128::from(eff.burst_cap_us)
        + u128::from(sup.envelope().declared_enforcement_granularity_us)
        + u128::from(eff.cpu_ceiling_us_per_period) * 2;

    eprintln!(
        "LIVE_AU_M1_QUALIFICATION: host_vcpus={} allocated_mc={} quota_us={}/{} elapsed_us={} agg_cpu_us={} upper_bound_us={} nr_throttled={} throttled_us={} burst_us={} max_tree_pids={} proc_cpu_sum_us={} pause1_us={} pause2_us={} resume1_us={} frozen_drift_us={} drain1_us={} drain2_us={} fg_samples={} fg_p50_us={} fg_p99_us={}",
        host.host_advertised_vcpus,
        host.allocated_service_millicores,
        eff.cpu_ceiling_us_per_period,
        eff.quota_period_us,
        elapsed_us,
        agg_counters.cpu_usage_us,
        envelope_upper_bound_us,
        agg_counters.nr_throttled,
        agg_counters.throttled_us,
        agg_counters.burst_us,
        max_observed_tree_pids,
        max_proc_cpu_sum,
        pause1_us,
        pause2_us,
        resume1_us,
        frozen_drift_us,
        rep1.drain_elapsed_us,
        rep2.drain_elapsed_us,
        fg_latencies.len(),
        fg_p50_us,
        fg_p99_us,
    );

    // 4 saturating burners trying to consume ~4,800,000 us in 1.2s MUST be throttled down to ~480,000 us!
    assert!(
        agg_counters.cpu_usage_us > 100_000,
        "expected saturating workers to consume measurable CPU (>100ms), got {}us",
        agg_counters.cpu_usage_us
    );
    assert!(
        u128::from(agg_counters.cpu_usage_us) <= envelope_upper_bound_us,
        "aggregate CPU {}us exceeded declared envelope upper bound {}us (4 burners must NOT escape aggregate 5% share!)",
        agg_counters.cpu_usage_us,
        envelope_upper_bound_us
    );
    assert!(
        agg_counters.nr_throttled > 0,
        "kernel cgroup v2 CFS throttle must engage under 4x CPU saturation (nr_throttled=0)"
    );
    assert!(
        max_observed_tree_pids >= 4,
        "expected nested child descendant processes visible in /proc tree, got {max_observed_tree_pids}"
    );
    assert!(
        frozen_drift_us <= 20_000,
        "frozen cgroup must stop consuming CPU (observed drift {frozen_drift_us}us during 150ms freeze)"
    );
    assert!(
        fg_latencies.len() >= 50,
        "foreground service must keep serving smoothly under saturated mining"
    );
    assert!(
        fg_p99_us > 0 && fg_p99_us < 10_000,
        "foreground p99 latency must be real and bounded (got {fg_p99_us}us)"
    );
}

// ===========================================================================
// Test 3: LIVE Mid-Window Restart Persists Charges & Blocks Quota Refill + .cas/ Guard
// ===========================================================================

#[test]
fn live_linux_mid_window_restart_preserves_persistent_charges_and_blocks_refill() {
    let caps = probe_host_capabilities();
    assert!(caps.supports_cgroup_v2_systemd());

    let (_guard, ledger_dir, cas_dir) = fresh_temp_pair("restart_persist");
    let host = healthy_host_context_for_live_linux();

    // 1. Reject any ledger path overlapping .cas/ (direct, child, parent, symlink).
    let policy = live_reserved_policy(
        "restart_owner",
        500,
        100,
        128 * 1024 * 1024,
        250_000, // Tight 250ms total CPU window cap!
    );
    assert!(matches!(
        MiningSupervisor::open(policy.clone(), host, caps, &cas_dir, &cas_dir, None, 1_000),
        Err(MiningError::CasPathOverlap(_))
    ));
    assert!(matches!(
        MiningSupervisor::open(
            policy.clone(),
            host,
            caps,
            cas_dir.join("mining_sub"),
            &cas_dir,
            None,
            1_000
        ),
        Err(MiningError::CasPathOverlap(_))
    ));
    #[cfg(unix)]
    {
        let sym_path = ledger_dir.parent().unwrap().join("symlink_to_cas");
        std::os::unix::fs::symlink(&cas_dir, &sym_path).expect("create symlink to cas");
        assert!(matches!(
            MiningSupervisor::open(policy.clone(), host, caps, &sym_path, &cas_dir, None, 1_000),
            Err(MiningError::CasPathOverlap(_))
        ));
    }

    // 2. Run a real OS worker that consumes ~160ms of the 250ms window cap, then drop supervisor!
    let t_start = 1_700_000_000_000u64;
    let charged_before_restart;
    {
        let mut sup = MiningSupervisor::open(
            policy.clone(),
            host,
            caps,
            &ledger_dir,
            &cas_dir,
            None,
            t_start,
        )
        .expect("open supervisor instance 1");
        let req = JobSliceRequest {
            job_id: "burn_before_restart".into(),
            key: sample_job_key("burn_before_restart", 11),
            category: ChargeCategory::ProofConstruction,
            required_cpu_us: 150_000, // 150ms slice -> budget kill once exceeded!
            required_memory_bytes: 64 * 1024 * 1024,
            required_storage_bytes: 32 * 1024 * 1024,
            required_io_read_bytes: 4 * 1024 * 1024,
            required_io_write_bytes: 4 * 1024 * 1024,
            required_network_bytes: 0,
            required_pids: 8,
            required_accelerator_ms: 0,
            required_external_spend_microcents: 0,
            max_wall_ms: 2_500,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        };
        let burn_cmd = HostCommandSpec::new(
            "python3",
            vec!["-c".into(), "x=0\nwhile True: x=(x+1)&0xffffffff".into()],
        );
        let outcome = sup
            .run_supervised_job_to_completion(&req, &burn_cmd, t_start + 10)
            .expect("run real job before restart");
        assert_eq!(outcome.state, SupervisedJobState::KilledBudget);
        charged_before_restart = sup.ledger().owner_charges.cpu_us;
        assert!(
            charged_before_restart >= 150_000,
            "expected >=150ms charged before restart, got {charged_before_restart}us"
        );
        assert!(
            sup.ledger().owner_charges.failed_work_cpu_us >= 150_000,
            "killed/failed work must be charged permanently"
        );
    }

    // 3. Restart supervisor MID-WINDOW (+10s inside 3600s window): charges MUST persist, NO refill!
    let mut sup2 = MiningSupervisor::open(
        policy,
        host,
        caps,
        &ledger_dir,
        &cas_dir,
        None,
        t_start + 10_000,
    )
    .expect("reopen supervisor mid-window");
    assert_eq!(
        sup2.ledger().owner_charges.cpu_us,
        charged_before_restart,
        "mid-window restart MUST NOT refill or erase prior charges"
    );
    let remaining_after_restart = sup2.remaining_window_cpu_us();
    assert_eq!(
        remaining_after_restart,
        250_000u64.saturating_sub(charged_before_restart)
    );

    // Attempting to allocate a fresh 150ms job after restart MUST fail closed with BudgetExhausted!
    let req2 = JobSliceRequest {
        job_id: "post_restart_should_fail".into(),
        key: sample_job_key("post_restart_should_fail", 12),
        category: ChargeCategory::SearchWorker,
        required_cpu_us: 150_000,
        required_memory_bytes: 64 * 1024 * 1024,
        required_storage_bytes: 32 * 1024 * 1024,
        required_io_read_bytes: 4 * 1024 * 1024,
        required_io_write_bytes: 4 * 1024 * 1024,
        required_network_bytes: 0,
        required_pids: 8,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 2_000,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };
    let err = sup2
        .allocate_root_job_slice(&req2, t_start + 10_500)
        .expect_err("mid-window restart must refuse over-budget allocation");
    assert!(
        matches!(err, MiningError::BudgetExhausted { ref axis, .. } if axis == "window_cpu_us"),
        "unexpected error: {err}"
    );

    // 4. Abrupt crash with an active unsettled root allocation conservatively charges the
    //    unsettled slice on restart (never leaks or refills quota!).
    let (_guard_crash, ledger_crash, cas_crash) = fresh_temp_pair("crash_reconcile");
    let crash_policy = live_reserved_policy("crash_owner", 500, 100, 128 * 1024 * 1024, 500_000);
    {
        let mut sup_c = MiningSupervisor::open(
            crash_policy.clone(),
            host,
            caps,
            &ledger_crash,
            &cas_crash,
            None,
            t_start,
        )
        .expect("open crash supervisor");
        let active_req = JobSliceRequest {
            job_id: "unsettled_before_crash".into(),
            key: sample_job_key("unsettled_before_crash", 91),
            category: ChargeCategory::SearchWorker,
            required_cpu_us: 300_000,
            required_memory_bytes: 64 * 1024 * 1024,
            required_storage_bytes: 32 * 1024 * 1024,
            required_io_read_bytes: 1024,
            required_io_write_bytes: 1024,
            required_network_bytes: 0,
            required_pids: 8,
            required_accelerator_ms: 0,
            required_external_spend_microcents: 0,
            max_wall_ms: 2_000,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        };
        let _tok = sup_c
            .allocate_root_job_slice(&active_req, t_start + 50)
            .expect("allocate active root slice");
        // Drop without settling -> simulates abrupt crash mid-job!
    }
    let sup_recovered = MiningSupervisor::open(
        crash_policy,
        host,
        caps,
        &ledger_crash,
        &cas_crash,
        None,
        t_start + 1_000,
    )
    .expect("recover supervisor after crash");
    assert_eq!(sup_recovered.ledger().crash_reconciliations, 1);
    assert_eq!(sup_recovered.ledger().owner_charges.cpu_us, 300_000);
    assert_eq!(sup_recovered.remaining_window_cpu_us(), 200_000);
    assert_eq!(
        sup_recovered.ledger().job_records["unsettled_before_crash"].state,
        SupervisedJobState::CrashReconciled
    );
}

// ===========================================================================
// Test 4: LIVE Linux Memory Limit Exhaustion -> Kernel OOM Containment & Kill
// ===========================================================================

#[test]
fn live_linux_memory_limit_exhaustion_contained_and_killed() {
    let caps = probe_host_capabilities();
    assert!(caps.supports_cgroup_v2_systemd());

    let (_guard, ledger_dir, cas_dir) = fresh_temp_pair("live_oom");
    let host = healthy_host_context_for_live_linux();
    let mem_cap_bytes = 24 * 1024 * 1024; // 24 MiB hard memory.max + swap=0 + memory.oom.group=1
    let policy = live_reserved_policy("oom_owner", 500, 100, mem_cap_bytes, 5_000_000);

    let mut sup = MiningSupervisor::open(
        policy,
        host,
        caps,
        &ledger_dir,
        &cas_dir,
        None,
        1_700_000_000_000,
    )
    .expect("open supervisor");

    let req = JobSliceRequest {
        job_id: "oom_hog_job".into(),
        key: sample_job_key("oom_hog_job", 77),
        category: ChargeCategory::ModelTraining,
        required_cpu_us: 2_000_000,
        required_memory_bytes: mem_cap_bytes,
        required_storage_bytes: 32 * 1024 * 1024,
        required_io_read_bytes: 8 * 1024 * 1024,
        required_io_write_bytes: 8 * 1024 * 1024,
        required_network_bytes: 0,
        required_pids: 16,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 5_000,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };

    // Real Python child touching 96 MiB of dirty anonymous pages inside a 24 MiB cgroup v2 cap!
    let oom_cmd = HostCommandSpec::new(
        "python3",
        vec![
            "-c".into(),
            "chunks = []\nfor _ in range(96):\n  b = bytearray(1024*1024)\n  for i in range(0, len(b), 4096): b[i] = 1\n  chunks.append(b)\n".into(),
        ],
    );

    let outcome = sup
        .run_supervised_job_to_completion(&req, &oom_cmd, 1_700_000_000_100)
        .expect("supervise OOM hog");

    eprintln!(
        "LIVE_AU_M1_OOM: state={:?} oom_killed={} exit_code={:?} signal={:?} peak_mem_bytes={} cap_bytes={} cpu_us={}",
        outcome.state,
        outcome.termination.oom_killed,
        outcome.termination.exit_code,
        outcome.termination.signal,
        outcome.termination.peak_memory_bytes,
        mem_cap_bytes,
        outcome.termination.final_cpu_us,
    );

    assert_eq!(
        outcome.state,
        SupervisedJobState::KilledOom,
        "memory exhaustion MUST be contained and reported as KilledOom: {outcome:?}"
    );
    assert!(outcome.termination.oom_killed);
    assert_eq!(sup.ledger().owner_charges.jobs_killed_oom, 1);
    assert!(
        sup.ledger()
            .category_charges
            .contains_key(&ChargeCategory::RetryAndFailedWork),
        "OOM-killed attempt must be charged under RetryAndFailedWork"
    );
}

// ===========================================================================
// Test 5: Hierarchical Child Slicing Conservation, Oversized Jobs, & No Quorum Weakening
// ===========================================================================

#[test]
fn hierarchical_child_slice_conservation_and_oversized_job_never_weakens_quorum() {
    let caps = probe_host_capabilities();
    assert!(caps.supports_cgroup_v2_systemd());
    let host = healthy_host_context_for_live_linux();

    // 1. Hierarchical parent -> child slicing conservation.
    let (_guard1, ledger_dir1, cas_dir1) = fresh_temp_pair("hier_slice");
    let policy_q = live_reserved_policy("slice_owner", 500, 100, 128 * 1024 * 1024, 1_000_000);
    let mut sup = MiningSupervisor::open(
        policy_q,
        host,
        caps,
        &ledger_dir1,
        &cas_dir1,
        None,
        1_700_000_000_000,
    )
    .expect("open supervisor");

    let root_req = JobSliceRequest {
        job_id: "root_meta".into(),
        key: sample_job_key("root_meta", 1),
        category: ChargeCategory::MetaSearch,
        required_cpu_us: 500_000,
        required_memory_bytes: 96 * 1024 * 1024,
        required_storage_bytes: 128 * 1024 * 1024,
        required_io_read_bytes: 4 * 1024 * 1024,
        required_io_write_bytes: 4 * 1024 * 1024,
        required_network_bytes: 0,
        required_pids: 16,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 5_000,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };
    let _root_tok = sup
        .allocate_root_job_slice(&root_req, 1_700_000_000_010)
        .expect("allocate root");
    assert_eq!(sup.remaining_window_cpu_us(), 500_000);

    let child1_req = JobSliceRequest {
        job_id: "child_proof_worker".into(),
        key: sample_job_key("child_proof_worker", 2),
        category: ChargeCategory::ProofChecking,
        required_cpu_us: 300_000,
        required_memory_bytes: 48 * 1024 * 1024,
        required_storage_bytes: 64 * 1024 * 1024,
        required_io_read_bytes: 1024 * 1024,
        required_io_write_bytes: 1024 * 1024,
        required_network_bytes: 0,
        required_pids: 8,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 3_000,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };
    let _c1 = sup
        .allocate_child_slice("root_meta", &child1_req, 1_700_000_000_020)
        .expect("allocate child 1");
    assert!(
        sup.ledger().active_allocations["root_meta"].is_cpu_conserved(),
        "root allocation CPU must be conserved after carving child 1"
    );
    assert_eq!(
        sup.ledger().active_allocations["root_meta"].remaining_cpu_us,
        200_000
    );
    // Window remaining MUST NOT double-deduct child from window (child came out of parent!).
    assert_eq!(sup.remaining_window_cpu_us(), 500_000);

    // Child 2 asking for 250,000 us (> parent's 200,000 remaining) MUST fail closed (never fresh quota!).
    let mut child2_too_big = child1_req.clone();
    child2_too_big.job_id = "child_overflow".into();
    child2_too_big.required_cpu_us = 250_000;
    assert!(matches!(
        sup.allocate_child_slice("root_meta", &child2_too_big, 1_700_000_000_030),
        Err(MiningError::InvalidSliceAllocation(_))
    ));

    // Weakening quorum to 4 or unsandboxed MUST fail closed!
    let mut weak_quorum = child1_req.clone();
    weak_quorum.job_id = "child_weak_quorum".into();
    weak_quorum.required_cpu_us = 50_000;
    weak_quorum.checker_quorum = 4;
    assert!(matches!(
        sup.allocate_child_slice("root_meta", &weak_quorum, 1_700_000_000_040),
        Err(MiningError::QuorumWeakeningForbidden(_))
    ));

    // Settle child 1 spending only 120,000 of its 300,000 slice -> 180,000 returns to parent, 120,000 permanently charged!
    sup.settle_job_slice(
        "child_proof_worker",
        SupervisedJobState::Completed,
        ResourceChargeTotals {
            cpu_us: 120_000,
            jobs_completed: 1,
            ..ResourceChargeTotals::default()
        },
        1_700_000_000_100,
    )
    .expect("settle child 1");
    assert!(sup.ledger().active_allocations["root_meta"].is_cpu_conserved());
    assert_eq!(
        sup.ledger().active_allocations["root_meta"].remaining_cpu_us,
        380_000
    );
    assert_eq!(sup.remaining_window_cpu_us(), 500_000);

    // Settle root spending 80,000 -> total owner charge = 120,000 + 80,000 = 200,000 -> window remaining = 800,000!
    sup.settle_job_slice(
        "root_meta",
        SupervisedJobState::Completed,
        ResourceChargeTotals {
            cpu_us: 80_000,
            jobs_completed: 1,
            ..ResourceChargeTotals::default()
        },
        1_700_000_000_200,
    )
    .expect("settle root");
    assert_eq!(sup.ledger().owner_charges.cpu_us, 200_000);
    assert_eq!(sup.remaining_window_cpu_us(), 800_000);

    // 2. Oversized job dispositions: Queue, OffloadToAuthorizedPool, and Refuse (never weakening quorum!).
    let oversized_req = JobSliceRequest {
        job_id: "huge_proof_job".into(),
        key: sample_job_key("huge_proof_job", 99),
        category: ChargeCategory::ProofChecking,
        required_cpu_us: 400_000,
        required_memory_bytes: 512 * 1024 * 1024, // 512 MiB > local 128 MiB limit!
        required_storage_bytes: 64 * 1024 * 1024,
        required_io_read_bytes: 1024,
        required_io_write_bytes: 1024,
        required_network_bytes: 0,
        required_pids: 8,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 5_000,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };
    let q_err = sup
        .allocate_root_job_slice(&oversized_req, 1_700_000_000_300)
        .expect_err("oversized job must queue under Queue policy");
    assert!(matches!(
        q_err,
        MiningError::JobExceedsLocalAllocation {
            disposition: OversizedJobDisposition::Queued,
            ..
        }
    ));
    assert_eq!(sup.ledger().pending_queue.len(), 1);

    // OffloadToAuthorizedPool charges verification pool + transport to owner!
    let (_guard2, ledger_dir2, cas_dir2) = fresh_temp_pair("oversized_pool");
    let mut pool_policy =
        live_reserved_policy("pool_owner", 500, 100, 128 * 1024 * 1024, 1_000_000);
    pool_policy.oversized_job_policy = OversizedJobPolicy::OffloadToAuthorizedPool {
        pool_id: "verify_pool_alpha".into(),
        separate_budget_cpu_us: 10_000_000,
        separate_budget_memory_bytes: 2 * 1024 * 1024 * 1024,
        transport_overhead_cpu_us: 25_000,
    };
    let mut sup_pool = MiningSupervisor::open(
        pool_policy,
        host,
        caps,
        &ledger_dir2,
        &cas_dir2,
        None,
        1_700_000_000_000,
    )
    .expect("open pool supervisor");
    let offload_err = sup_pool
        .allocate_root_job_slice(&oversized_req, 1_700_000_000_400)
        .expect_err("oversized job routes to offload pool");
    assert!(matches!(
        offload_err,
        MiningError::JobExceedsLocalAllocation {
            disposition: OversizedJobDisposition::OffloadedToPool(ref pid),
            ..
        } if pid == "verify_pool_alpha"
    ));
    // Owner total charged 400_000 + 25_000 transport = 425_000 us!
    assert_eq!(sup_pool.ledger().owner_charges.cpu_us, 425_000);
    assert_eq!(sup_pool.ledger().owner_charges.jobs_offloaded, 1);

    // Refuse policy refuses cleanly.
    let (_guard3, ledger_dir3, cas_dir3) = fresh_temp_pair("oversized_refuse");
    let mut refuse_policy =
        live_reserved_policy("refuse_owner", 500, 100, 128 * 1024 * 1024, 1_000_000);
    refuse_policy.oversized_job_policy = OversizedJobPolicy::Refuse;
    let mut sup_refuse = MiningSupervisor::open(
        refuse_policy,
        host,
        caps,
        &ledger_dir3,
        &cas_dir3,
        None,
        1_700_000_000_000,
    )
    .expect("open refuse supervisor");
    let ref_err = sup_refuse
        .allocate_root_job_slice(&oversized_req, 1_700_000_000_500)
        .expect_err("oversized job refused");
    assert!(matches!(
        ref_err,
        MiningError::JobExceedsLocalAllocation {
            disposition: OversizedJobDisposition::Refused,
            ..
        }
    ));
    assert_eq!(sup_refuse.ledger().owner_charges.jobs_refused, 1);
}

// ===========================================================================
// Test 6: Simulated Removal of Host Controls -> ZERO Launch on Unsupported Host
// ===========================================================================

#[test]
fn simulated_host_control_removal_prevents_any_launch() {
    let (_guard, ledger_dir, cas_dir) = fresh_temp_pair("unsupported_host");
    let host = healthy_host_context_for_live_linux();
    let policy = live_reserved_policy("unsupported_owner", 500, 100, 128 * 1024 * 1024, 1_000_000);

    // Simulate removing access to cgroup v2 & systemd user scopes!
    let stripped_caps = HostControlCapabilities {
        os_is_linux: true,
        cgroup_v2_available: false,
        cgroup_cpu_controller: false,
        cgroup_memory_controller: false,
        cgroup_pids_controller: false,
        cgroup_freeze_supported: false,
        cgroup_kill_supported: false,
        systemd_user_scope_available: false,
        prlimit_available: true,
        procfs_available: true,
        signal_control_available: true,
    };

    let mut sup = MiningSupervisor::open(
        policy,
        host,
        stripped_caps,
        &ledger_dir,
        &cas_dir,
        None,
        1_700_000_000_000,
    )
    .expect("open supervisor on unsupported host must succeed with mining OFF");

    assert!(!sup.envelope().mining_enabled);
    assert_eq!(sup.envelope().effective_mode, MiningMode::Disabled);
    assert_eq!(sup.envelope().effective_limits.cpu_ceiling_us_per_period, 0);
    assert!(
        sup.envelope()
            .unavailable_reasons
            .iter()
            .any(|r| r == "cgroup_v2_unavailable")
    );
    assert!(
        sup.envelope()
            .unavailable_reasons
            .iter()
            .any(|r| r == "systemd_user_scope_unavailable")
    );
    assert!(sup.parent_slice().is_none());

    // Prove ZERO child process is launched: sentinel file MUST NOT be created!
    let sentinel = ledger_dir.join("must_never_exist.sentinel");
    let req = JobSliceRequest {
        job_id: "must_not_launch".into(),
        key: sample_job_key("must_not_launch", 1),
        category: ChargeCategory::SearchWorker,
        required_cpu_us: 100_000,
        required_memory_bytes: 32 * 1024 * 1024,
        required_storage_bytes: 16 * 1024 * 1024,
        required_io_read_bytes: 1024,
        required_io_write_bytes: 1024,
        required_network_bytes: 0,
        required_pids: 4,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 1_000,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };
    let sentinel_cmd = HostCommandSpec::new(
        "sh",
        vec![
            "-c".into(),
            format!("echo launched > '{}'", sentinel.display()),
        ],
    );
    let err = sup
        .run_supervised_job_to_completion(&req, &sentinel_cmd, 1_700_000_000_100)
        .expect_err("unsupported host MUST refuse launch");
    assert!(matches!(err, MiningError::HostUnsupported { .. }));
    assert!(
        !sentinel.exists(),
        "zero process may ever launch on an unsupported host!"
    );
}

// ===========================================================================
// Test 7 (AU-M3): Payback Allocator — Hot vs Cold, Workload Shift Reallocation,
// Protected Exploration Reserve, and Return-to-Idle
// ===========================================================================

#[test]
fn payback_allocator_hot_vs_cold_and_workload_shift_reallocation() {
    let operator_key = b"au-m3-operator-secret-key-v1";
    let auth = OperatorAuthority::new("ops_lead", operator_key.to_vec());
    let hc_policy = HealthThresholdPolicy {
        min_samples: 5,
        cooldown_ms: 200,
        ..HealthThresholdPolicy::default()
    };
    let hc = HealthController::new("ctrl_alloc", hc_policy, &auth, 1_000).unwrap();
    hc.record_accounting_heartbeat(1_000);
    for i in 0..10 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: 1_000 + i * 10,
            latency_us: 900,
            memory_pressure_bps: 4_000,
            foreground_cpu_utilization_bps: 3_000,
        });
    }
    assert!(hc.evaluate(1_100).mining_permitted);
    let health_view = hc.miner_view();

    let mut scheduler = PaybackScheduler::new(AllocatorConfig {
        horizon_secs: 604_800,
        reserve: ExplorationReserveConfig {
            exploration_reserve_bps: 2_000, // 20% protected for ReusableKnowledge & MetaSearch
            meta_search_max_bps: 1_500,     // 15% cap on MetaSearch
            min_application_return_bps: 1,
            min_exploration_return_bps: 1,
        },
        backoff: BackoffConfig::default(),
        unit_conversion: None,
    })
    .unwrap();

    let limit = SignedSpendingLimit::issue(
        "booking_owner",
        1,
        1_000_000, // 1,000,000 us total budget per round
        500_000,
        100_000,
        600_000, // single job cap
        2_000,
        1_500,
        1_000,
        9_999_999,
        operator_key,
    )
    .unwrap();

    let hot_bid = BehaviorId::new(sha256(b"op:hot_booking"));
    let cold_bid = BehaviorId::new(sha256(b"op:cold_audit_export"));
    let know_bid = BehaviorId::new(sha256(b"lib:shared_scan_lemma"));
    let meta_bid = BehaviorId::new(sha256(b"miner:search_ordering_m1"));

    let proposals = vec![
        CandidateJobProposal {
            job_id: "job_hot_app".into(),
            behavior_id: hot_bid,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "alg_rewrite".into(),
            useful_lifetime_secs: 604_800,
            prob_qualifying_bps: 5_000,
            incumbent_cost_per_op_us: 400,
            expected_candidate_cost_per_op_us: 200,
            cross_behavior_ops_override: None,
            search_cost_us: 300_000,
            measurement_cost_us: 50_000,
            proof_cost_us: 200_000,
            rollout_cost_us: 30_000,
            interference_cost_us: 20_000, // total = 600,000 us
            required_energy_millijoules: 5_000,
            required_money_microcents: 1_000,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
        CandidateJobProposal {
            job_id: "job_cold_app".into(),
            behavior_id: cold_bid,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "alg_rewrite".into(),
            useful_lifetime_secs: 604_800,
            prob_qualifying_bps: 5_000,
            incumbent_cost_per_op_us: 400,
            expected_candidate_cost_per_op_us: 200,
            cross_behavior_ops_override: None,
            search_cost_us: 300_000,
            measurement_cost_us: 50_000,
            proof_cost_us: 200_000,
            rollout_cost_us: 30_000,
            interference_cost_us: 20_000, // total = 600,000 us
            required_energy_millijoules: 5_000,
            required_money_microcents: 1_000,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
        CandidateJobProposal {
            job_id: "job_reusable_lemma".into(),
            behavior_id: know_bid,
            investment_class: InvestmentClass::ReusableKnowledge,
            search_family: "anti_unify_prooflib".into(),
            useful_lifetime_secs: 604_800,
            prob_qualifying_bps: 4_000,
            incumbent_cost_per_op_us: 100,
            expected_candidate_cost_per_op_us: 60,
            cross_behavior_ops_override: Some(50_000),
            search_cost_us: 50_000,
            measurement_cost_us: 10_000,
            proof_cost_us: 40_000,
            rollout_cost_us: 5_000,
            interference_cost_us: 5_000, // total = 110,000 us (fits in 200,000 exploration reserve!)
            required_energy_millijoules: 1_000,
            required_money_microcents: 200,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
        CandidateJobProposal {
            job_id: "job_meta_search".into(),
            behavior_id: meta_bid,
            investment_class: InvestmentClass::MetaSearch,
            search_family: "search_program_ast".into(),
            useful_lifetime_secs: 604_800,
            prob_qualifying_bps: 3_000,
            incumbent_cost_per_op_us: 80,
            expected_candidate_cost_per_op_us: 50,
            cross_behavior_ops_override: Some(40_000),
            search_cost_us: 40_000,
            measurement_cost_us: 10_000,
            proof_cost_us: 20_000,
            rollout_cost_us: 5_000,
            interference_cost_us: 5_000, // total = 80,000 us (fits inside 200,000 reserve + 150,000 meta cap!)
            required_energy_millijoules: 800,
            required_money_microcents: 150,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
    ];

    // Regime 1: hot_bid = 100,000 ops, cold_bid = 500 ops!
    let mut demand1 = WorkloadDemandMap {
        profile_revision: 1,
        eligible_ops_by_behavior: BTreeMap::new(),
    };
    demand1.eligible_ops_by_behavior.insert(hot_bid, 100_000);
    demand1.eligible_ops_by_behavior.insert(cold_bid, 500);

    let dec1 = scheduler
        .schedule_round(
            "round_regime_1",
            1_000_000,
            500_000,
            100_000,
            &limit,
            operator_key,
            1,
            &health_view,
            &demand1,
            &proposals,
            1_100,
        )
        .expect("schedule round 1");

    assert!(dec1.budget_pool.verify_conserved());
    let granted_ids_1: Vec<&str> = dec1.granted.iter().map(|g| g.job_id.as_str()).collect();
    assert!(
        granted_ids_1.contains(&"job_hot_app"),
        "hot operation MUST receive search budget: {granted_ids_1:?}"
    );
    assert!(
        !granted_ids_1.contains(&"job_cold_app"),
        "cold operation with negative EV MUST NOT receive budget in Regime 1"
    );
    assert!(
        granted_ids_1.contains(&"job_reusable_lemma"),
        "protected exploration reserve MUST fund ReusableKnowledge"
    );
    assert!(
        granted_ids_1.contains(&"job_meta_search"),
        "MetaSearch within cap MUST be scheduled across all 3 investment classes"
    );

    // Regime 2: WORKLOAD SHIFT! cold_bid surges to 250,000 ops, hot_bid drops to 200 ops!
    scheduler.notify_workload_shift(2);
    let mut demand2 = WorkloadDemandMap {
        profile_revision: 2,
        eligible_ops_by_behavior: BTreeMap::new(),
    };
    demand2.eligible_ops_by_behavior.insert(hot_bid, 200);
    demand2.eligible_ops_by_behavior.insert(cold_bid, 250_000);

    // Use distinct job IDs for round 2 forecasts.
    let mut proposals2 = proposals.clone();
    proposals2[0].job_id = "job_hot_app_r2".into();
    proposals2[1].job_id = "job_cold_app_r2".into();
    proposals2[2].job_id = "job_reusable_lemma_r2".into();
    proposals2[3].job_id = "job_meta_search_r2".into();

    let dec2 = scheduler
        .schedule_round(
            "round_regime_2",
            1_000_000,
            500_000,
            100_000,
            &limit,
            operator_key,
            1,
            &health_view,
            &demand2,
            &proposals2,
            1_200,
        )
        .expect("schedule round 2");

    let granted_ids_2: Vec<&str> = dec2.granted.iter().map(|g| g.job_id.as_str()).collect();
    assert!(
        granted_ids_2.contains(&"job_cold_app_r2"),
        "after workload shift, newly hot operation MUST receive budget: {granted_ids_2:?}"
    );
    assert!(
        !granted_ids_2.contains(&"job_hot_app_r2"),
        "formerly hot operation that turned cold MUST lose budget after shift"
    );

    // Regime 3: No positive-EV work remains -> return 100% of capacity to idle!
    let mut demand3 = WorkloadDemandMap {
        profile_revision: 3,
        eligible_ops_by_behavior: BTreeMap::new(),
    };
    demand3.eligible_ops_by_behavior.insert(hot_bid, 10);
    demand3.eligible_ops_by_behavior.insert(cold_bid, 10);
    let cold_only_proposals = vec![proposals2[0].clone(), proposals2[1].clone()];
    let dec3 = scheduler
        .schedule_round(
            "round_idle_return",
            1_000_000,
            500_000,
            100_000,
            &limit,
            operator_key,
            1,
            &health_view,
            &demand3,
            &cold_only_proposals,
            1_300,
        )
        .expect("schedule idle return");
    assert!(dec3.granted.is_empty());
    assert_eq!(
        dec3.returned_to_idle_cpu_us, 1_000_000,
        "when no policy-eligible work remains, all capacity MUST return to idle"
    );
}

// ===========================================================================
// Test 8 (AU-M3): Diminishing Returns, Unaffordable Jobs, No Double-Crediting,
// Signed Limits, Multi-Axis Reporting, Conservation & Predicted vs Realized Payback
// ===========================================================================

#[test]
fn payback_diminishing_returns_unaffordable_no_double_credit_and_signed_limits() {
    let operator_key = b"au-m3-operator-secret-key-v2";
    let auth = OperatorAuthority::new("ops_lead", operator_key.to_vec());
    let hc = HealthController::new(
        "ctrl_backoff",
        HealthThresholdPolicy {
            min_samples: 3,
            cooldown_ms: 100,
            ..HealthThresholdPolicy::default()
        },
        &auth,
        1_000,
    )
    .unwrap();
    hc.record_accounting_heartbeat(1_000);
    for i in 0..5 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: 1_000 + i * 10,
            latency_us: 800,
            memory_pressure_bps: 3_000,
            foreground_cpu_utilization_bps: 2_000,
        });
    }
    assert!(hc.evaluate(1_060).mining_permitted);
    let hv = hc.miner_view();

    let mut scheduler = PaybackScheduler::new(AllocatorConfig {
        horizon_secs: 86_400,
        reserve: ExplorationReserveConfig::default(),
        backoff: BackoffConfig {
            prob_decay_factor_bps: 5_000, // 50% decay per failure
            max_unproductive_streak: 2,
            base_backoff_ms: 10_000,
            max_backoff_ms: 60_000,
        },
        unit_conversion: None,
    })
    .unwrap();

    let limit = SignedSpendingLimit::issue(
        "owner_a",
        1,
        500_000,
        100_000,
        50_000,
        250_000,
        1_500,
        1_000,
        1_000,
        100_000,
        operator_key,
    )
    .unwrap();

    // 1. Forged / tampered / expired signed spending limits fail closed!
    let mut tampered_limit = limit.clone();
    tampered_limit.max_total_cpu_us = 999_999_999;
    assert!(matches!(
        tampered_limit.verify(operator_key, 1, 1_100),
        Err(MiningError::AuthorityViolation(_))
    ));
    assert!(matches!(
        limit.verify(b"wrong-miner-key", 1, 1_100),
        Err(MiningError::AuthorityViolation(_))
    ));
    assert!(matches!(
        limit.verify(operator_key, 1, 100_000),
        Err(MiningError::AuthorityViolation(_))
    ));

    // 2. Diminishing-returns backoff & unaffordable job refusal without weakening quorum!
    let bid = BehaviorId::new(sha256(b"op:hot_loop"));
    let mut demand = WorkloadDemandMap {
        profile_revision: 1,
        eligible_ops_by_behavior: BTreeMap::new(),
    };
    demand.eligible_ops_by_behavior.insert(bid, 50_000);

    // Record 2 unproductive attempts on "peephole_v1" -> enters cooldown until 11_100ms!
    let st1 = scheduler.record_attempt_outcome(
        bid,
        "peephole_v1",
        InvestmentClass::ApplicationExecution,
        false,
        1,
        1_050,
    );
    assert_eq!(
        st1.decayed_probability_bps(8_000, BackoffConfig::default()),
        4_000
    );
    let st2 = scheduler.record_attempt_outcome(
        bid,
        "peephole_v1",
        InvestmentClass::ApplicationExecution,
        false,
        1,
        1_100,
    );
    assert!(st2.is_in_cooldown(1_200));

    let proposals = vec![
        CandidateJobProposal {
            job_id: "backed_off_family".into(),
            behavior_id: bid,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "peephole_v1".into(),
            useful_lifetime_secs: 86_400,
            prob_qualifying_bps: 8_000,
            incumbent_cost_per_op_us: 100,
            expected_candidate_cost_per_op_us: 50,
            cross_behavior_ops_override: None,
            search_cost_us: 60_000,
            measurement_cost_us: 10_000,
            proof_cost_us: 30_000,
            rollout_cost_us: 5_000,
            interference_cost_us: 5_000,
            required_energy_millijoules: 1_000,
            required_money_microcents: 100,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
        CandidateJobProposal {
            job_id: "fresh_family_wins".into(),
            behavior_id: bid,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "algorithm_fusion_v2".into(),
            useful_lifetime_secs: 86_400,
            prob_qualifying_bps: 6_000,
            incumbent_cost_per_op_us: 100,
            expected_candidate_cost_per_op_us: 50,
            cross_behavior_ops_override: None,
            search_cost_us: 60_000,
            measurement_cost_us: 10_000,
            proof_cost_us: 30_000,
            rollout_cost_us: 5_000,
            interference_cost_us: 5_000,
            required_energy_millijoules: 1_000,
            required_money_microcents: 100,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
        CandidateJobProposal {
            job_id: "unaffordable_huge_job".into(),
            behavior_id: bid,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "superopt_heavy".into(),
            useful_lifetime_secs: 86_400,
            prob_qualifying_bps: 9_000,
            incumbent_cost_per_op_us: 500,
            expected_candidate_cost_per_op_us: 100,
            cross_behavior_ops_override: None,
            search_cost_us: 200_000,
            measurement_cost_us: 50_000,
            proof_cost_us: 150_000, // total 410,000 > 250,000 single-job cap!
            rollout_cost_us: 5_000,
            interference_cost_us: 5_000,
            required_energy_millijoules: 2_000,
            required_money_microcents: 200,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
        CandidateJobProposal {
            job_id: "cheat_weak_quorum_job".into(),
            behavior_id: bid,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "shortcut".into(),
            useful_lifetime_secs: 86_400,
            prob_qualifying_bps: 9_000,
            incumbent_cost_per_op_us: 500,
            expected_candidate_cost_per_op_us: 100,
            cross_behavior_ops_override: None,
            search_cost_us: 10_000,
            measurement_cost_us: 5_000,
            proof_cost_us: 5_000,
            rollout_cost_us: 1_000,
            interference_cost_us: 1_000,
            required_energy_millijoules: 100,
            required_money_microcents: 10,
            checker_quorum: 2, // Weakened quorum MUST be rejected!
            sandboxed: true,
        },
    ];

    let dec = scheduler
        .schedule_round(
            "round_backoff_test",
            500_000,
            100_000,
            50_000,
            &limit,
            operator_key,
            1,
            &hv,
            &demand,
            &proposals,
            1_200,
        )
        .unwrap();

    assert_eq!(dec.granted.len(), 1);
    assert_eq!(dec.granted[0].job_id, "fresh_family_wins");
    assert!(dec.skipped.iter().any(|(id, r)| {
        id == "backed_off_family" && matches!(r, SkippedJobReason::BackoffCooldown { .. })
    }));
    assert!(dec.skipped.iter().any(|(id, r)| {
        id == "unaffordable_huge_job"
            && matches!(r, SkippedJobReason::ExceedsSingleJobSignedCap { .. })
    }));
    assert!(dec.skipped.iter().any(|(id, r)| {
        id == "cheat_weak_quorum_job" && matches!(r, SkippedJobReason::QuorumWeakeningForbidden)
    }));

    // 3. No double-crediting across Compiler / Lemma / Miner!
    let mut attr = SavingsAttributionLedger::new();
    let credited = attr
        .attribute_saving(
            "saving_evt_booking_w1",
            1_000_000,
            &[
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Compiler,
                    artifact_id: "pass_fuse_v2".into(),
                    share_bps: 4_000,
                },
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Lemma,
                    artifact_id: "lemma_scan_mono".into(),
                    share_bps: 3_000,
                },
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Miner,
                    artifact_id: "miner_m1".into(),
                    share_bps: 3_000,
                },
            ],
        )
        .expect("valid 100% split succeeds");
    assert_eq!(credited.len(), 3);
    assert_eq!(attr.total_credited_across_all(), 1_000_000);
    assert_eq!(attr.total_realized_savings_recorded(), 1_000_000);

    // Re-crediting the SAME saving event MUST fail closed!
    assert!(matches!(
        attr.attribute_saving(
            "saving_evt_booking_w1",
            1_000_000,
            &[SavingCreditShare {
                beneficiary: SavingBeneficiary::Miner,
                artifact_id: "miner_m1".into(),
                share_bps: 10_000,
            }]
        ),
        Err(MiningError::AccountingError(_))
    ));
    // Splitting > 100% (> 10_000 bps) across compiler + lemma + miner MUST fail closed!
    assert!(matches!(
        attr.attribute_saving(
            "saving_evt_booking_w2",
            1_000_000,
            &[
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Compiler,
                    artifact_id: "c1".into(),
                    share_bps: 6_000,
                },
                SavingCreditShare {
                    beneficiary: SavingBeneficiary::Lemma,
                    artifact_id: "l1".into(),
                    share_bps: 6_000,
                },
            ]
        ),
        Err(MiningError::AccountingError(_))
    ));

    // 4. Separate compute / energy / money reporting (unless policy supplies explicit conversion).
    let sep = MultiAxisCostReport::build(2_000_000, 15_000, 500, None);
    assert!(!sep.conversion_applied);
    assert_eq!(sep.converted_total_microcents, None);
    let conv = MultiAxisCostReport::build(
        2_000_000, // 2 CPU-s * 100 = 200 mc
        15_000,    // 15 J * 10 = 150 mc
        500,       // 500 mc
        Some(ResourceUnitConversion {
            microcents_per_cpu_second: 100,
            microcents_per_joule: 10,
        }),
    );
    assert!(conv.conversion_applied);
    assert_eq!(conv.converted_total_microcents, Some(850));

    // 5. HierarchicalBudgetPool conservation across nested sub-jobs.
    let mut pool = HierarchicalBudgetPool::new("root_pool", 1_000_000);
    {
        let sub = pool.carve_child("sub_a", 600_000).unwrap();
        sub.carve_child("leaf_a1", 250_000).unwrap();
        sub.carve_child("leaf_a2", 350_000).unwrap();
        assert!(sub.carve_child("leaf_overflow", 1).is_err());
    }
    pool.carve_child("sub_b", 400_000).unwrap();
    assert!(pool.verify_conserved());

    // 6. Predicted vs Realized payback (forecast NEVER counted as realized!).
    let pending_report = scheduler
        .payback_ledger()
        .compare_report(PaybackUnit::CpuMicros);
    assert_eq!(pending_report.realized_jobs_count, 0);
    assert_eq!(pending_report.pending_unverified_forecasts_count, 1);
    assert_eq!(pending_report.total_realized_net, 0);
    assert!(!pending_report.forecasts_counted_as_realized);

    // Record realized outcome for "fresh_family_wins" + a failed attempt charged at real cost!
    scheduler
        .payback_ledger_mut()
        .record_realized("fresh_family_wins", true, 900_000, 120_000, sep)
        .unwrap();
    let failed_est = ExpectedPaybackEstimate::compute(
        PaybackUnit::CpuMicros,
        86_400,
        86_400,
        4_000,
        4_000,
        100,
        50,
        20_000,
        50_000,
        10_000,
        20_000,
        0,
        5_000,
    )
    .unwrap();
    scheduler
        .payback_ledger_mut()
        .record_forecast(
            "failed_attempt_1",
            bid,
            InvestmentClass::ApplicationExecution,
            "peephole_v1",
            failed_est,
        )
        .unwrap();
    scheduler
        .payback_ledger_mut()
        .record_realized("failed_attempt_1", false, 0, 85_000, sep)
        .unwrap();

    let final_report = scheduler
        .payback_ledger()
        .compare_report(PaybackUnit::CpuMicros);
    assert_eq!(final_report.realized_jobs_count, 2);
    assert_eq!(final_report.failed_jobs_included_in_realized_cost, 1);
    assert_eq!(final_report.total_realized_savings, 900_000);
    assert_eq!(final_report.total_realized_cost, 205_000);
    assert_eq!(final_report.total_realized_net, 695_000);
    assert!(!final_report.forecasts_counted_as_realized);
    eprintln!(
        "LIVE_AU_M3_PAYBACK: predicted_net={} realized_net={} savings={} cost={} error_signed={} realized_jobs={} failed_jobs={}",
        final_report.total_predicted_net_for_realized_jobs,
        final_report.total_realized_net,
        final_report.total_realized_savings,
        final_report.total_realized_cost,
        final_report.prediction_error_signed,
        final_report.realized_jobs_count,
        final_report.failed_jobs_included_in_realized_cost,
    );
}

// ===========================================================================
// Test 9 (AU-M3 + Live OS Integration): Independent Health Controller Isolation,
// Stale Health/Accounting Pause, Memory Shedding, Hysteresis/Cooldown Anti-Flapping,
// Emergency Stop Latch, and Live OS Child Process Drain
// ===========================================================================

#[test]
fn independent_health_controller_isolation_stale_pause_memory_shed_hysteresis_and_live_drain() {
    let operator_key = b"au-m3-strict-operator-root-key";
    let valid_auth = OperatorAuthority::new("sre_operator", operator_key.to_vec());
    let forged_auth = OperatorAuthority::new("rogue_miner", b"miner-guessed-key".to_vec());

    let hp = HealthThresholdPolicy {
        percentile_bps: 9900,
        window_ms: 2_000,
        min_samples: 10,
        sample_freshness_deadline_ms: 500,
        accounting_freshness_deadline_ms: 500,
        pause_latency_us: 4_000,
        resume_latency_us: 2_000,
        pause_memory_pressure_bps: 8_500,
        resume_memory_pressure_bps: 6_500,
        cooldown_ms: 500,
        max_inflight_drain_ms: 250,
        emergency_stop: false,
    };

    let hc = HealthController::new("fg_guard_prod", hp, &valid_auth, 1_000).unwrap();
    let miner_view = hc.miner_view();

    // 1. Starts fail-closed on missing accounting / insufficient samples.
    let d0 = hc.evaluate(1_000);
    assert!(!d0.mining_permitted);
    assert!(matches!(
        d0.state,
        ControllerState::Paused {
            reason: PauseReason::StaleAccounting { .. },
            ..
        }
    ));

    // Feed accounting heartbeat but only 5 samples (< min_samples=10) -> still Paused!
    hc.record_accounting_heartbeat(1_000);
    for i in 0..5 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: 1_000 + i * 10,
            latency_us: 1_000,
            memory_pressure_bps: 4_000,
            foreground_cpu_utilization_bps: 2_000,
        });
    }
    let d_insuff = hc.evaluate(1_060);
    assert!(!d_insuff.mining_permitted);
    assert!(matches!(
        d_insuff.state,
        ControllerState::Paused {
            reason: PauseReason::InsufficientSamples {
                observed: 5,
                required: 10
            },
            ..
        }
    ));

    // Reach 12 healthy samples and wait past cooldown -> Active!
    for i in 5..12 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: 1_000 + i * 10,
            latency_us: 1_200,
            memory_pressure_bps: 4_000,
            foreground_cpu_utilization_bps: 2_000,
        });
    }
    hc.record_accounting_heartbeat(1_600);
    hc.ingest_foreground_sample(ForegroundHealthSample {
        timestamp_ms: 1_600,
        latency_us: 1_100,
        memory_pressure_bps: 4_000,
        foreground_cpu_utilization_bps: 2_000,
    });
    let d_active = hc.evaluate(1_600);
    assert!(d_active.mining_permitted);
    assert_eq!(d_active.state, ControllerState::Active);
    assert!(miner_view.is_mining_permitted());

    // 2. Stale health samples (>500ms old) -> auto-pause!
    hc.record_accounting_heartbeat(2_200);
    let d_stale_health = hc.evaluate(2_200);
    assert!(!d_stale_health.mining_permitted);
    assert!(matches!(
        d_stale_health.state,
        ControllerState::Paused {
            reason: PauseReason::StaleHealthSamples { .. },
            ..
        }
    ));

    // Refresh health samples, then let accounting go stale (>500ms old) -> auto-pause!
    for i in 0..12 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: 2_800 + i * 5,
            latency_us: 1_100,
            memory_pressure_bps: 4_000,
            foreground_cpu_utilization_bps: 2_000,
        });
    }
    let d_stale_acct = hc.evaluate(2_900);
    assert!(!d_stale_acct.mining_permitted);
    assert!(matches!(
        d_stale_acct.state,
        ControllerState::Paused {
            reason: PauseReason::StaleAccounting { .. },
            ..
        }
    ));

    // Recover cleanly to Active!
    hc.record_accounting_heartbeat(3_500);
    for i in 0..12 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: 3_450 + i * 4,
            latency_us: 1_000,
            memory_pressure_bps: 4_000,
            foreground_cpu_utilization_bps: 2_000,
        });
    }
    assert_eq!(hc.evaluate(3_500).state, ControllerState::Active);

    // 3. Memory pressure warning band (7,500 bps between resume=6,500 and pause=8,500) -> Shedding!
    hc.record_accounting_heartbeat(3_600);
    hc.ingest_foreground_sample(ForegroundHealthSample {
        timestamp_ms: 3_600,
        latency_us: 1_100,
        memory_pressure_bps: 7_500,
        foreground_cpu_utilization_bps: 3_000,
    });
    let d_shed = hc.evaluate(3_600);
    assert!(d_shed.mining_permitted);
    assert!(matches!(d_shed.state, ControllerState::Shedding { .. }));
    assert!(d_shed.shed_fraction_bps >= 4_000 && d_shed.shed_fraction_bps <= 6_000);

    // End-to-end scheduler memory-pressure shedding verification:
    // While controller is Shedding ~50%, PaybackScheduler shrinks effective budget so the top
    // job fits while the lower-priority job is explicitly shed with SkippedJobReason::ShedByMemoryPressure!
    let mut shed_sched = PaybackScheduler::new(AllocatorConfig {
        horizon_secs: 86_400,
        reserve: ExplorationReserveConfig {
            exploration_reserve_bps: 0,
            meta_search_max_bps: 1_000,
            min_application_return_bps: 1,
            min_exploration_return_bps: 1,
        },
        backoff: BackoffConfig::default(),
        unit_conversion: None,
    })
    .unwrap();
    let shed_limit = SignedSpendingLimit::issue(
        "shed_owner",
        1,
        1_000_000,
        500_000,
        100_000,
        600_000,
        0,
        1_000,
        1_000,
        9_999_999,
        operator_key,
    )
    .unwrap();
    let shed_bid = BehaviorId::new(sha256(b"op:shed_test"));
    let mut shed_demand = WorkloadDemandMap {
        profile_revision: 1,
        eligible_ops_by_behavior: BTreeMap::new(),
    };
    shed_demand
        .eligible_ops_by_behavior
        .insert(shed_bid, 100_000);
    let shed_props = vec![
        CandidateJobProposal {
            job_id: "shed_top_priority".into(),
            behavior_id: shed_bid,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "fam_a".into(),
            useful_lifetime_secs: 86_400,
            prob_qualifying_bps: 8_000,
            incumbent_cost_per_op_us: 300,
            expected_candidate_cost_per_op_us: 100,
            cross_behavior_ops_override: None,
            search_cost_us: 200_000,
            measurement_cost_us: 50_000,
            proof_cost_us: 100_000,
            rollout_cost_us: 25_000,
            interference_cost_us: 25_000, // total = 400_000 (fits in ~525_000 shed budget)
            required_energy_millijoules: 1_000,
            required_money_microcents: 100,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
        CandidateJobProposal {
            job_id: "shed_lower_priority".into(),
            behavior_id: shed_bid,
            investment_class: InvestmentClass::ApplicationExecution,
            search_family: "fam_b".into(),
            useful_lifetime_secs: 86_400,
            prob_qualifying_bps: 5_000,
            incumbent_cost_per_op_us: 200,
            expected_candidate_cost_per_op_us: 100,
            cross_behavior_ops_override: None,
            search_cost_us: 200_000,
            measurement_cost_us: 50_000,
            proof_cost_us: 100_000,
            rollout_cost_us: 25_000,
            interference_cost_us: 25_000, // total = 400_000 (would fit in 1_000_000, shed under pressure!)
            required_energy_millijoules: 1_000,
            required_money_microcents: 100,
            checker_quorum: REQUIRED_CHECKER_QUORUM,
            sandboxed: true,
        },
    ];
    let shed_round = shed_sched
        .schedule_round(
            "round_mem_shed",
            1_000_000,
            500_000,
            100_000,
            &shed_limit,
            operator_key,
            1,
            &miner_view,
            &shed_demand,
            &shed_props,
            3_600,
        )
        .expect("schedule under memory shedding");
    assert!(shed_round.shed_budget_cpu_us >= 400_000);
    assert_eq!(shed_round.granted.len(), 1);
    assert_eq!(shed_round.granted[0].job_id, "shed_top_priority");
    assert!(shed_round.skipped.iter().any(|(id, r)| {
        id == "shed_lower_priority" && matches!(r, SkippedJobReason::ShedByMemoryPressure)
    }));

    // Memory pressure exceeds pause threshold (9,000 bps > 8,500) -> Paused!
    hc.ingest_foreground_sample(ForegroundHealthSample {
        timestamp_ms: 3_650,
        latency_us: 1_100,
        memory_pressure_bps: 9_000,
        foreground_cpu_utilization_bps: 3_000,
    });
    let d_mem_pause = hc.evaluate(3_650);
    assert!(!d_mem_pause.mining_permitted);
    assert!(matches!(
        d_mem_pause.state,
        ControllerState::Paused {
            reason: PauseReason::MemoryPressureExceeded { .. },
            ..
        }
    ));

    // Recover cleanly after window clears high-pressure samples + cooldown elapses.
    let t_clear = 6_500u64;
    hc.record_accounting_heartbeat(t_clear);
    for i in 0..15 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: t_clear - 100 + i * 5,
            latency_us: 1_200,
            memory_pressure_bps: 4_000,
            foreground_cpu_utilization_bps: 2_000,
        });
    }
    let d_rec = hc.evaluate(t_clear);
    assert_eq!(d_rec.state, ControllerState::Active);
    let transitions_before_osc = d_rec.transition_count;

    // 4. Repeated noisy threshold crossings around 4.0ms pause / 2.0ms resume:
    //    Hysteresis + cooldown MUST prevent flapping (at most 1 transition Active->Paused)!
    let noisy_latencies_us = [4_500u64, 3_400, 4_200, 2_900, 4_600, 2_500, 4_100, 2_300];
    for (idx, &lat) in noisy_latencies_us.iter().enumerate() {
        let ts = t_clear + 100 + (idx as u64) * 80;
        hc.record_accounting_heartbeat(ts);
        // Push full batch so p99 reflects the oscillating level directly.
        for j in 0..12 {
            hc.ingest_foreground_sample(ForegroundHealthSample {
                timestamp_ms: ts,
                latency_us: if j == 11 {
                    lat
                } else {
                    lat.saturating_sub(200)
                },
                memory_pressure_bps: 4_000,
                foreground_cpu_utilization_bps: 3_000,
            });
        }
        let d = hc.evaluate(ts);
        assert!(
            !d.mining_permitted,
            "during noisy oscillation step {idx} (lat={lat}us), controller MUST NOT flap back to Active!"
        );
    }
    let transitions_after_osc = miner_view.current_decision().transition_count;
    assert_eq!(
        transitions_after_osc - transitions_before_osc,
        1,
        "hysteresis + cooldown MUST limit repeated threshold crossings to exactly ONE Active->Paused transition (zero flapping!)"
    );

    // 5. Emergency stop latch & authority isolation:
    //    Rogue miner CANNOT clear emergency stop or weaken thresholds!
    hc.trigger_emergency_stop("operator_incident_latch", 8_000);
    assert!(!miner_view.is_mining_permitted());
    assert!(matches!(
        hc.clear_emergency_stop(&forged_auth, 9_000),
        Err(MiningError::AuthorityViolation(_))
    ));
    let mut weakened_hp = hp;
    weakened_hp.pause_latency_us = 100_000;
    assert!(matches!(
        hc.update_policy(&forged_auth, weakened_hp, 9_000),
        Err(MiningError::AuthorityViolation(_))
    ));
    // Even with healthy samples + cooldown elapsed, emergency stop NEVER auto-clears!
    hc.record_accounting_heartbeat(12_000);
    for i in 0..15 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: 11_900 + i * 5,
            latency_us: 500,
            memory_pressure_bps: 2_000,
            foreground_cpu_utilization_bps: 1_000,
        });
    }
    assert!(matches!(
        hc.evaluate(12_000).state,
        ControllerState::EmergencyStopped { .. }
    ));
    // Only valid OperatorAuthority clears emergency stop (into Paused + cooldown, then Active)!
    let _ = hc
        .clear_emergency_stop(&valid_auth, 12_000)
        .expect("valid operator clears stop");
    hc.record_accounting_heartbeat(13_000);
    for i in 0..15 {
        hc.ingest_foreground_sample(ForegroundHealthSample {
            timestamp_ms: 12_900 + i * 5,
            latency_us: 500,
            memory_pressure_bps: 2_000,
            foreground_cpu_utilization_bps: 1_000,
        });
    }
    assert_eq!(hc.evaluate(13_000).state, ControllerState::Active);

    // 6. LIVE OS INTEGRATION: Supervisor running real Linux child worker immediately drains
    //    within `max_inflight_drain_ms` when independent HealthController trips!
    let caps = probe_host_capabilities();
    assert!(caps.supports_cgroup_v2_systemd());
    let (_guard, ledger_dir, cas_dir) = fresh_temp_pair("live_health_drain");
    let host = healthy_host_context_for_live_linux();
    let mut policy =
        live_reserved_policy("health_drain_owner", 500, 100, 128 * 1024 * 1024, 5_000_000);
    policy.health_thresholds = hp;

    let mut sup = MiningSupervisor::open(
        policy,
        host,
        caps,
        &ledger_dir,
        &cas_dir,
        Some(miner_view.clone()),
        13_000,
    )
    .expect("open supervisor with independent health view");

    let req = JobSliceRequest {
        job_id: "live_worker_drained_by_health".into(),
        key: sample_job_key("live_worker_drained_by_health", 55),
        category: ChargeCategory::SearchWorker,
        required_cpu_us: 3_000_000,
        required_memory_bytes: 64 * 1024 * 1024,
        required_storage_bytes: 32 * 1024 * 1024,
        required_io_read_bytes: 1024,
        required_io_write_bytes: 1024,
        required_network_bytes: 0,
        required_pids: 16,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 5_000,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };
    let worker_cmd = HostCommandSpec::new(
        "python3",
        vec!["-c".into(), "x=0\nwhile True: x=(x+1)&0xffffffff".into()],
    );

    // Spawn background thread simulating foreground latency spike tripping independent HealthController!
    let hc_arc = Arc::new(hc);
    let hc_trip = Arc::clone(&hc_arc);
    let tripper = thread::spawn(move || {
        thread::sleep(Duration::from_millis(200));
        // Foreground tail latency breaches 4.0ms -> trips EmergencyStop / Pause!
        hc_trip.record_accounting_heartbeat(13_250);
        for _ in 0..15 {
            hc_trip.ingest_foreground_sample(ForegroundHealthSample {
                timestamp_ms: 13_250,
                latency_us: 5_500,
                memory_pressure_bps: 4_000,
                foreground_cpu_utilization_bps: 5_000,
            });
        }
        let dec = hc_trip.evaluate(13_250);
        assert!(!dec.mining_permitted);
    });

    let outcome = sup
        .run_supervised_job_to_completion(&req, &worker_cmd, 13_000)
        .expect("run worker until tripped by health controller");
    tripper.join().expect("join tripper");

    eprintln!(
        "LIVE_AU_M3_HEALTH_DRAIN: state={:?} paused_by_health={} drain_elapsed_us={} pause_latency_us={:?} kill_latency_us={:?} wall_ms={} cpu_us={}",
        outcome.state,
        outcome.paused_by_health_count,
        outcome.termination.drain_elapsed_us,
        outcome.termination.latencies.pause_latency_us,
        outcome.termination.latencies.kill_latency_us,
        outcome.wall_ms,
        outcome.termination.final_cpu_us,
    );

    assert_eq!(outcome.state, SupervisedJobState::KilledHealth);
    assert!(outcome.paused_by_health_count >= 1);
    assert!(
        outcome.termination.drain_elapsed_us <= 600_000,
        "health controller drain must complete within bounded drain window (got {}us)",
        outcome.termination.drain_elapsed_us
    );
    assert_eq!(sup.ledger().owner_charges.jobs_killed_health, 1);
}

// ===========================================================================
// Test 10: LIVE Linux Process-Group Fallback (`setsid` + `prlimit` + `/proc` + signals)
// for Opt-In `IdleOnly` Ceiling Mode
// ===========================================================================

#[test]
fn live_linux_idle_only_procgroup_fallback_enforces_budget_and_signals() {
    let (_guard, ledger_dir, cas_dir) = fresh_temp_pair("procgroup_fallback");
    let host = healthy_host_context_for_live_linux();

    // Force ProcessGroupMetered backend by stripping cgroup v2 while keeping Linux procfs+prlimit+signals,
    // and opting into allow_ceiling_only_fallback under IdleOnly mode.
    let mut policy = live_reserved_policy(
        "idle_procgroup_owner",
        500,
        100,
        128 * 1024 * 1024,
        1_000_000,
    );
    policy.mode = MiningMode::IdleOnly;
    policy.allow_ceiling_only_fallback = true;

    let proc_only_caps = HostControlCapabilities {
        os_is_linux: true,
        cgroup_v2_available: false,
        cgroup_cpu_controller: false,
        cgroup_memory_controller: false,
        cgroup_pids_controller: false,
        cgroup_freeze_supported: false,
        cgroup_kill_supported: false,
        systemd_user_scope_available: false,
        prlimit_available: true,
        procfs_available: true,
        signal_control_available: true,
    };

    let mut sup = MiningSupervisor::open(
        policy,
        host,
        proc_only_caps,
        &ledger_dir,
        &cas_dir,
        None,
        1_700_000_000_000,
    )
    .expect("open IdleOnly proc-group fallback supervisor");
    assert!(sup.envelope().mining_enabled);
    assert_eq!(
        sup.envelope().enforcement_backend,
        Some(EnforcementBackend::ProcessGroupMetered)
    );
    assert_eq!(
        sup.envelope()
            .effective_limits
            .cpu_reservation_us_per_period,
        0
    );

    let req = JobSliceRequest {
        job_id: "procgroup_burner".into(),
        key: sample_job_key("procgroup_burner", 101),
        category: ChargeCategory::DescendantWorker,
        required_cpu_us: 120_000,
        required_memory_bytes: 64 * 1024 * 1024,
        required_storage_bytes: 32 * 1024 * 1024,
        required_io_read_bytes: 4 * 1024 * 1024,
        required_io_write_bytes: 4 * 1024 * 1024,
        required_network_bytes: 0,
        required_pids: 8,
        required_accelerator_ms: 0,
        required_external_spend_microcents: 0,
        max_wall_ms: 2_500,
        checker_quorum: REQUIRED_CHECKER_QUORUM,
        sandboxed: true,
    };
    let burn_cmd = HostCommandSpec::new(
        "python3",
        vec!["-c".into(), "x=0\nwhile True: x=(x+1)&0xffffffff".into()],
    );
    let outcome = sup
        .run_supervised_job_to_completion(&req, &burn_cmd, 1_700_000_000_100)
        .expect("run proc-group fallback job");
    assert_eq!(outcome.state, SupervisedJobState::KilledBudget);
    assert!(outcome.termination.final_cpu_us >= 120_000);
    assert!(sup.ledger().owner_charges.cpu_us >= 120_000);
}
