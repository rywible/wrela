#![forbid(unsafe_code)]

use wrela_serve_core::{
    MemoryModePolicy, SHARED_REGIONS_PAGE_SIZE, SharedRegionsError, SharedRegionsLaunchConfig,
    build_node_shared_regions_seccomp_bpf, compute_checked_matrix_layout, pinned_driver_sha256,
    pinned_worker_sha256,
};

#[test]
fn checked_matrix_layout_handles_uneven_empty_surplus_and_rejects_overflow() {
    // 1. Odd / uneven split (5 hosts across 4 workers -> [2, 1, 1, 1]).
    let lay = compute_checked_matrix_layout(5, 13, 4, 1024).unwrap();
    assert_eq!(lay.slices.len(), 4);
    assert_eq!((lay.slices[0].h_start, lay.slices[0].h_end), (0, 2));
    assert_eq!((lay.slices[1].h_start, lay.slices[1].h_end), (2, 3));
    assert_eq!((lay.slices[2].h_start, lay.slices[2].h_end), (3, 4));
    assert_eq!((lay.slices[3].h_start, lay.slices[3].h_end), (4, 5));

    // 2. Empty surplus workers (3 hosts across 4 workers -> worker 3 has [3, 3) len 0).
    let surplus = compute_checked_matrix_layout(3, 7, 4, 1024).unwrap();
    assert_eq!((surplus.slices[3].h_start, surplus.slices[3].h_end), (3, 3));
    assert_eq!(surplus.slices[3].output_region.len, 0);
    assert_eq!(surplus.slices[3].scratch_region.len, 0);

    // 3. Empty matrix (0 hosts or 0 catalog rows) is well-formed and disjoint.
    let zero_h = compute_checked_matrix_layout(0, 16, 4, 1024).unwrap();
    assert_eq!(zero_h.total_used_bytes, 64);
    let zero_j = compute_checked_matrix_layout(8, 0, 4, 1024).unwrap();
    assert_eq!(zero_j.input_region.len, 32);

    // 4. Reject zero workers, zero/oversize pages, and integer wrap / memory overflow.
    assert!(matches!(
        compute_checked_matrix_layout(4, 16, 0, 1024),
        Err(SharedRegionsError::InvalidLayout(_))
    ));
    assert!(matches!(
        compute_checked_matrix_layout(4, 16, 2, 0),
        Err(SharedRegionsError::InvalidLayout(_))
    ));
    assert!(matches!(
        compute_checked_matrix_layout(4, 16, 2, 1201),
        Err(SharedRegionsError::InvalidLayout(_))
    ));
    assert!(matches!(
        compute_checked_matrix_layout(u32::MAX, 4, 2, 1024),
        Err(SharedRegionsError::InvalidLayout(_))
    ));
    assert!(matches!(
        compute_checked_matrix_layout(1024, 100_000, 4, 1024),
        Err(SharedRegionsError::InvalidLayout(_))
    ));
}

#[test]
fn memory_mode_policy_and_seccomp_bpf_and_pinned_driver_digests() {
    assert_eq!(
        MemoryModePolicy::parse("auto").unwrap(),
        MemoryModePolicy::Auto
    );
    assert_eq!(
        MemoryModePolicy::parse("private").unwrap(),
        MemoryModePolicy::Private
    );
    assert_eq!(
        MemoryModePolicy::parse("shared_regions").unwrap(),
        MemoryModePolicy::SharedRegions
    );
    assert!(MemoryModePolicy::parse("shared_regions_unknown").is_err());
    assert!(MemoryModePolicy::parse("").is_err());

    // Pinned driver & worker digests are deterministic and distinct.
    assert_ne!(pinned_driver_sha256(), pinned_worker_sha256());
    assert_eq!(SHARED_REGIONS_PAGE_SIZE, 65_536);

    // Pure safe Rust seccomp-bpf program builds cleanly on x86_64 Linux with 8-byte instructions.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let bpf = build_node_shared_regions_seccomp_bpf().unwrap();
        assert!(!bpf.is_empty());
        assert_eq!(bpf.len() % 8, 0);
        // Verify ENOSYS return instruction (0x0005_0026) is encoded in the BPF filter!
        let enosys_le = 0x0005_0026u32.to_le_bytes();
        assert!(
            bpf.windows(4).any(|w| w == enosys_le),
            "seccomp-bpf must encode SECCOMP_RET_ERRNO(ENOSYS) for io_uring"
        );
    }

    // Mandatory shared_regions on unsupported host fails closed before touching .cas/.
    let cfg = SharedRegionsLaunchConfig {
        memory_mode: MemoryModePolicy::SharedRegions,
        host_supports_shared_regions: false,
        ..SharedRegionsLaunchConfig::default()
    };
    let tmp_cas = wrela_admit::cas::CasStore::new(std::env::temp_dir().join("nonexistent_sr_cas"));
    let err = wrela_serve_core::SharedRegionsRunner::load_verified(
        &tmp_cas,
        wrela_admit::sha256::BehaviorId::new(wrela_admit::sha256::sha256(b"dummy")),
        &cfg,
        wrela_admit::kernel_id::CoreKernelId::new(wrela_admit::sha256::sha256(b"kid")),
        None,
    )
    .err()
    .expect("mandatory shared_regions on unsupported host must fail closed");
    assert!(matches!(err, SharedRegionsError::HostUnsupported(_)));
}

#[test]
fn live_cas_shared_regions_runner_end_to_end() {
    let Ok(cas_dir) = std::env::var("WRELA_LIVE_SR_CAS") else {
        return;
    };
    let bid_hex = std::env::var("WRELA_LIVE_SR_BID").expect("WRELA_LIVE_SR_BID required");
    let root_dir = std::env::var("WRELA_LIVE_SR_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|_| std::env::current_dir().unwrap());

    let cas = wrela_admit::cas::CasStore::new(std::path::PathBuf::from(&cas_dir));
    let bid = wrela_admit::sha256::BehaviorId::from_hex(&bid_hex).expect("valid BehaviorId hex");
    let kid = wrela_admit::kernel_id::core_kernel_identity_digest(&root_dir)
        .expect("compute core_kernel_id");

    // 1. Mandatory shared_regions on unsupported host fails closed.
    let unsup_mandatory = SharedRegionsLaunchConfig {
        memory_mode: MemoryModePolicy::SharedRegions,
        host_supports_shared_regions: false,
        ..SharedRegionsLaunchConfig::default()
    };
    let err = wrela_serve_core::SharedRegionsRunner::load_verified(
        &cas,
        bid,
        &unsup_mandatory,
        kid,
        Some(&root_dir),
    )
    .err()
    .expect("mandatory shared_regions on unsupported host must fail closed");
    assert!(matches!(err, SharedRegionsError::HostUnsupported(_)));

    // 2. --memory-mode auto on unsupported host cleanly selects verified private candidate.
    let unsup_auto = SharedRegionsLaunchConfig {
        memory_mode: MemoryModePolicy::Auto,
        host_supports_shared_regions: false,
        ..SharedRegionsLaunchConfig::default()
    };
    let priv_runner = wrela_serve_core::SharedRegionsRunner::load_verified(
        &cas,
        bid,
        &unsup_auto,
        kid,
        Some(&root_dir),
    )
    .expect("auto fallback on unsupported host must select verified private candidate");
    assert_eq!(
        priv_runner.selected_memory_mode(),
        wrela_admit::cas::MemoryMode::Private
    );

    // 3. Load verified Level 3 shared_regions candidate from .cas/.
    let sr_cfg = SharedRegionsLaunchConfig {
        memory_mode: MemoryModePolicy::SharedRegions,
        host_supports_shared_regions: true,
        ..SharedRegionsLaunchConfig::default()
    };
    let runner = wrela_serve_core::SharedRegionsRunner::load_verified(
        &cas,
        bid,
        &sr_cfg,
        kid,
        Some(&root_dir),
    )
    .expect("load verified shared_regions candidate from .cas/");
    assert_eq!(
        runner.selected_memory_mode(),
        wrela_admit::cas::MemoryMode::SharedRegions
    );
    assert!(!runner.is_quarantined());

    // Reference oracle in pure Rust.
    let ref_matrix = |avail: &[u32], req: &[u32]| -> (Vec<u8>, u64) {
        let mut out = Vec::with_capacity(avail.len() * req.len());
        let mut matches = 0u64;
        for &a in avail {
            for &r in req {
                let bit = u8::from((r & a) == r);
                matches += u64::from(bit);
                out.push(bit);
            }
        }
        (out, matches)
    };

    // 4. Empty partitions (0x16), surplus empty workers (3x7 at W=4), odd (5x13), tail (7x1031).
    let avail_16: Vec<u32> = (0..16).map(|i| 0x00FF_0000u32 | (i * 0x1111 + 7)).collect();
    let req_1031: Vec<u32> = (0..1031u32)
        .map(|j| j.wrapping_mul(0x0101_0001u32) & 0x000F_0F0F)
        .collect();
    struct MatrixCase<'a> {
        label: &'a str,
        avail: &'a [u32],
        req: &'a [u32],
        workers: u32,
        epoch_gen: u64,
    }
    let cases = [
        MatrixCase {
            label: "empty_0x16",
            avail: &[],
            req: &req_1031[..16],
            workers: 4,
            epoch_gen: 1,
        },
        MatrixCase {
            label: "surplus_3x7",
            avail: &avail_16[..3],
            req: &req_1031[..7],
            workers: 4,
            epoch_gen: 2,
        },
        MatrixCase {
            label: "odd_5x13",
            avail: &avail_16[..5],
            req: &req_1031[..13],
            workers: 4,
            epoch_gen: 3,
        },
        MatrixCase {
            label: "tail_7x1031",
            avail: &avail_16[..7],
            req: &req_1031,
            workers: 4,
            epoch_gen: 4,
        },
    ];
    for c in cases {
        let (label, av, rq, w, epoch_gen) = (c.label, c.avail, c.req, c.workers, c.epoch_gen);
        let rep = runner
            .execute_matrix(av, rq, w, 1, epoch_gen)
            .unwrap_or_else(|e| panic!("shared_regions execute_matrix failed on {label}: {e}"));
        let (exp_out, exp_matches) = ref_matrix(av, rq);
        assert_eq!(rep.output_bytes, exp_out, "{label}: output mismatch");
        assert_eq!(
            rep.total_matches, exp_matches,
            "{label}: match count mismatch"
        );
        assert!(
            rep.backing_identity_all_ok,
            "{label}: backing identity failed"
        );
        assert_eq!(
            rep.scrubbed_bytes,
            64 * 1024 * 1024,
            "{label}: full 64 MiB scrub"
        );
        assert_eq!(
            rep.non_zero_words_after_scrub, 0,
            "{label}: non-zero words after scrub"
        );
        if !av.is_empty() || !rq.is_empty() {
            assert!(
                (rep.input_copy_multiplier - 1.0).abs() < 1e-9,
                "{label}: expected 1x copy"
            );
        }
    }

    // 5. Fault injection: stale generation & failed join must fail closed with zero leaked output.
    let stale_err = runner
        .execute_matrix_with_faults(&avail_16[..5], &req_1031[..13], 4, 5, true, false)
        .expect_err("stale generation must fail closed");
    assert!(
        matches!(
            stale_err,
            SharedRegionsError::StaleGeneration { .. } | SharedRegionsError::JoinRejected(_)
        ),
        "unexpected stale error: {stale_err}"
    );
    let fail_join_err = runner
        .execute_matrix_with_faults(&avail_16[..5], &req_1031[..13], 4, 6, false, true)
        .expect_err("failed join must fail closed");
    assert!(
        matches!(
            fail_join_err,
            SharedRegionsError::JoinRejected(_) | SharedRegionsError::SandboxIo(_)
        ),
        "unexpected failed join error: {fail_join_err}"
    );

    // 6. Forced cancellation: mid-flight terminate + join + zero partial output + 64 MiB zero scrub.
    let cancel_req: Vec<u32> = (0..65_536u32)
        .map(|j| j.wrapping_mul(0x0101_0001u32) & 0x000F_0F0F)
        .collect();
    let cancel_rep = runner
        .execute_matrix_forced_cancel(&avail_16[..8], &cancel_req, 4, 7)
        .expect("forced cancel must complete cleanly");
    assert!(cancel_rep.workers_joined, "all workers must join on cancel");
    assert!(
        !cancel_rep.partial_output_published,
        "zero output may leak before join on cancel"
    );
    assert!(cancel_rep.generation_invalidated);
    assert_eq!(cancel_rep.scrubbed_bytes, 64 * 1024 * 1024);
    assert_eq!(cancel_rep.non_zero_words_after_scrub, 0);

    // 7. Clean restart recovery with fresh generation after forced cancellation.
    let rec = runner
        .execute_matrix(&avail_16[..5], &req_1031[..13], 4, 1, 8)
        .expect("post-cancel restart recovery must succeed");
    let (exp_out, exp_matches) = ref_matrix(&avail_16[..5], &req_1031[..13]);
    assert_eq!(rec.output_bytes, exp_out);
    assert_eq!(rec.total_matches, exp_matches);
    assert!(rec.backing_identity_all_ok);
    assert_eq!(rec.non_zero_words_after_scrub, 0);

    println!(
        "LIVE_TIER1_SHARED_REGIONS_RUNNER_OK receipt={} target={} mode={:?} fallback_mode={:?} cancel_scrub_bytes={}",
        runner.receipt_id().to_hex(),
        runner.target().isa_profile,
        runner.selected_memory_mode(),
        priv_runner.selected_memory_mode(),
        cancel_rep.scrubbed_bytes
    );
}
