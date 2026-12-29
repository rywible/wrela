#![forbid(unsafe_code)]

//! Live Repeated Seeded 1,000-Tick Multicore DST Integration Tests.
//!
//! Executes REAL `.cas/`-verified `rv64im`, `wasm_int`, and `wasm_simd128` binaries under:
//! - Worker turnover (`W = 1 -> 2 -> 4 -> 2`, worker crashes/replacements, stale epoch fencing),
//! - Storage faults (pre-fsync, post-fsync, WAL tail truncation, interrupted compaction recovery),
//! - Live target/profile swaps (`rv64im <-> wasm_int <-> wasm_simd128`) via `CanonicalCheckpoint`,
//! - Bounded queues & explicit backpressure rejection (`QueueSaturated`, zero partial commits),
//! - Clock & temporal-monitor checks (`TemporalMonitor` deadlines, identical ticks, epoch reboots),
//! - Hard-minimum worker rejection & unsupported-host scalar selection,
//! - Repeated seeds (`[3601, 3602]` + determinism repeat of `3601`), AND
//! - `W = 1` serial vs `W = 1->2->4->2` multicore deterministic replay equivalence!

use std::path::PathBuf;

use wrela_dst::{MulticoreDstConfig, cmd_dst, run_multicore_dst};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn repeated_seeded_1000_tick_multicore_dst_determinism_and_fault_recovery() {
    let root = repo_root();

    // Seed 3601 (1,000 ticks, full multicore schedule W = 1 -> 2 -> 4 -> 2)
    let cfg_a = MulticoreDstConfig {
        seed: 3601,
        ticks: 1_000,
        ..MulticoreDstConfig::default()
    };
    let rep_a1 = run_multicore_dst(&cfg_a, &root).expect("seed 3601 run 1 must succeed");
    print!("{}", rep_a1.format_summary());

    assert_eq!(rep_a1.ticks_executed, 1_000);
    assert!(
        rep_a1.requests_processed >= 2_000,
        "multi-key partitioned batches must process >= 2 requests/tick, got {}",
        rep_a1.requests_processed
    );
    assert_eq!(
        rep_a1.requests_processed,
        rep_a1.requests_accepted + rep_a1.requests_rejected_business
    );
    assert!(
        rep_a1.concurrent_partitioned_batches > 0,
        "must execute genuine concurrent multi-worker partitioned batches"
    );
    assert!(
        rep_a1.concurrent_pure_batches > 0,
        "must execute genuine concurrent multi-worker pure batches"
    );
    assert_eq!(rep_a1.safety_violations, 0);
    assert_eq!(rep_a1.lost_deltas, 0);
    assert_eq!(rep_a1.clock_safety_violations, 0);
    assert_eq!(rep_a1.clock_verdict, "satisfied");
    assert!(rep_a1.hard_min_worker_rejection_verified);
    assert!(rep_a1.unsupported_host_scalar_selection_verified);
    assert!(rep_a1.rv64_steps > 0, "must execute real rv64im steps");
    assert!(
        rep_a1.wasm_int_steps > 0,
        "must execute real wasm_int steps"
    );
    assert!(
        rep_a1.wasm_simd_steps > 0,
        "must execute real wasm_simd128 steps"
    );
    assert!(rep_a1.worker_turnovers > 0, "must exercise worker turnover");
    assert!(
        rep_a1.worker_crashes_injected > 0,
        "must inject worker crashes"
    );
    assert_eq!(rep_a1.worker_crashes_injected, rep_a1.worker_replacements);
    assert_eq!(rep_a1.worker_turnovers, rep_a1.stale_epoch_rejections);
    assert!(
        rep_a1.storage_pre_fsync_faults > 0
            && rep_a1.storage_post_fsync_faults > 0
            && rep_a1.storage_wal_truncations > 0
            && rep_a1.storage_compaction_faults > 0,
        "must exercise all 4 storage fault classes: pre={}, post={}, wal={}, compact={}",
        rep_a1.storage_pre_fsync_faults,
        rep_a1.storage_post_fsync_faults,
        rep_a1.storage_wal_truncations,
        rep_a1.storage_compaction_faults
    );
    assert!(
        rep_a1.target_profile_swaps >= 10,
        "must execute multiple target/profile swaps"
    );
    assert_eq!(
        rep_a1.target_profile_swaps,
        rep_a1.canonical_checkpoints_verified
    );
    assert!(rep_a1.backpressure_bursts_injected > 0);
    assert_eq!(
        rep_a1.backpressure_bursts_injected,
        rep_a1.backpressure_rejections
    );
    assert!(rep_a1.clock_reboots_revalidated >= 4);
    assert!(rep_a1.clock_max_active_obligations <= 2);

    // Repeat seed 3601 -> MUST produce BIT-IDENTICAL trace_digest, projection_digest,
    // final_key_states, and committed effect count!
    let rep_a2 = run_multicore_dst(&cfg_a, &root).expect("seed 3601 run 2 must succeed");
    assert_eq!(
        rep_a1.trace_digest, rep_a2.trace_digest,
        "repeat run of seed 3601 must produce bit-identical trace_digest"
    );
    assert_eq!(
        rep_a1.projection_digest, rep_a2.projection_digest,
        "repeat run of seed 3601 must produce bit-identical projection_digest"
    );
    assert_eq!(rep_a1.final_key_states, rep_a2.final_key_states);
    assert_eq!(
        rep_a1.total_committed_effects,
        rep_a2.total_committed_effects
    );
    assert_eq!(rep_a2.safety_violations, 0);

    // Independent second seed 3602 (1,000 ticks) -> distinct trace, 0 safety violations!
    let cfg_b = MulticoreDstConfig {
        seed: 3602,
        ticks: 1_000,
        ..MulticoreDstConfig::default()
    };
    let rep_b = run_multicore_dst(&cfg_b, &root).expect("seed 3602 must succeed");
    print!("{}", rep_b.format_summary());
    assert_eq!(rep_b.ticks_executed, 1_000);
    assert!(rep_b.concurrent_partitioned_batches > 0);
    assert!(rep_b.concurrent_pure_batches > 0);
    assert_eq!(rep_b.safety_violations, 0);
    assert_eq!(rep_b.lost_deltas, 0);
    assert_eq!(rep_b.clock_safety_violations, 0);
    assert_eq!(rep_b.clock_verdict, "satisfied");
    assert_ne!(
        rep_a1.trace_digest, rep_b.trace_digest,
        "distinct seeds must produce distinct traces"
    );
}

#[test]
fn multicore_dst_w1_vs_wn_deterministic_replay_equivalence_and_cli_dispatch() {
    let root = repo_root();

    // W = 1 serial baseline (1,000 ticks)
    let cfg_w1 = MulticoreDstConfig {
        seed: 3601,
        ticks: 1_000,
        worker_schedule: vec![1],
        ..MulticoreDstConfig::default()
    };
    let rep_w1 = run_multicore_dst(&cfg_w1, &root).expect("W=1 serial replay must succeed");
    print!("W=1 SERIAL: {}", rep_w1.format_summary());

    // W = 1 -> 2 -> 4 -> 2 multicore schedule (same seed 3601, 1,000 ticks)
    let cfg_wn = MulticoreDstConfig {
        seed: 3601,
        ticks: 1_000,
        worker_schedule: vec![1, 2, 4, 2],
        ..MulticoreDstConfig::default()
    };
    let rep_wn = run_multicore_dst(&cfg_wn, &root).expect("W=N multicore replay must succeed");
    print!("W=N MULTI : {}", rep_wn.format_summary());

    // G2 replacement laws + W=1 vs W=N deterministic replay equivalence:
    // Request IDs, per-key state history, committed effect sequence, and projection digest
    // MUST match identically!
    assert_eq!(rep_w1.safety_violations, 0);
    assert_eq!(rep_wn.safety_violations, 0);
    assert_eq!(rep_w1.lost_deltas, 0);
    assert_eq!(rep_wn.lost_deltas, 0);
    assert_eq!(
        rep_w1.worker_turnovers, 0,
        "W=1 serial schedule must perform 0 worker turnovers"
    );
    assert!(
        rep_wn.worker_turnovers > 0,
        "W=1->2->4->2 schedule must perform real worker turnovers"
    );
    assert_eq!(rep_w1.concurrent_partitioned_batches, 0);
    assert_eq!(rep_w1.concurrent_pure_batches, 0);
    assert!(
        rep_wn.concurrent_partitioned_batches > 0,
        "W=1->2->4->2 schedule must execute concurrent partitioned batches"
    );
    assert!(
        rep_wn.concurrent_pure_batches > 0,
        "W=1->2->4->2 schedule must execute concurrent pure batches"
    );
    assert_eq!(rep_w1.requests_processed, rep_wn.requests_processed);
    assert_eq!(
        rep_w1.projection_digest, rep_wn.projection_digest,
        "W=1 vs W=1->2->4->2 must produce identical G2 projection_digest"
    );
    assert_eq!(
        rep_w1.final_key_states, rep_wn.final_key_states,
        "W=1 vs W=1->2->4->2 must produce identical final public key states"
    );
    assert_eq!(
        rep_w1.total_committed_effects, rep_wn.total_committed_effects,
        "W=1 vs W=1->2->4->2 must produce identical committed effect sequence count"
    );
    assert_eq!(rep_w1.requests_accepted, rep_wn.requests_accepted);
    assert_eq!(
        rep_w1.requests_rejected_business,
        rep_wn.requests_rejected_business
    );

    // Public CLI smoke test: `wrela dst --multicore --seed 3601 --ticks 120 --workers 1,2,4,2 --json`
    let cli_args: Vec<String> = vec![
        "--multicore".into(),
        "--seed".into(),
        "3601".into(),
        "--ticks".into(),
        "120".into(),
        "--workers".into(),
        "1,2,4,2".into(),
        "--root".into(),
        root.to_string_lossy().into_owned(),
        "--json".into(),
    ];
    cmd_dst(&cli_args).expect("wrela dst --multicore CLI entrypoint must succeed");
}
