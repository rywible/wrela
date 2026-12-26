use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_gate::cas::{
    AdmissionReceipt, CasError, CasStore, HeadSlot, LiftReceipt, ReceiptBody, ReceiptKind,
    ReceiptTelemetry,
};
use wrela_gate::comparator::{
    ComparatorError, OleanTarget, emit_lift_challenge_lean, emit_lift_solution_lean,
    emit_refute_challenge_lean, record_trusted_olean_manifest, verify_and_admit_refutation,
    verify_and_lift_receipt, verify_and_lift_receipt_with_trusted_epochs, verify_refutation_proof,
    verify_refutation_proof_v3, wrela_lift_oleans_fresh, wrela_v3_semantics_oleans_fresh,
};
use wrela_gate::elf::{
    ELF_HDR_SIZE, ElfError, ElfMode, QEMU_RISCV64_CPU_FLAGS, QEMU_RISCV64_CPU_FLAGS_NO_ZKR,
    RAM_SIZE, build_static_elf64, decode_program_bytes, decode_program_bytes_with_zkr,
    encode_program_bytes, is_compressed_rvc_word, is_forbidden_system_word, is_zkr_seed_word,
    read_program_file, run_machine_qemu, run_pure_qemu, run_pure_qemu_v2, run_pure_qemu_with_zkr,
};
use wrela_gate::intent::{
    IntentError, IntentOptions, parse_imply_report, parse_intent_json, parse_lint_spec_report,
    parse_probe_report, parse_scaled_decimal_i64, run_imply, run_lint_spec, run_probe,
};
use wrela_gate::json::JsonValue;
use wrela_gate::kernel_id::{
    CoreKernelId, EXCLUDED_INTENT_PATH, TargetConeId, compute_core_kernel_identity,
    core_kernel_identity_digest, is_excluded_non_tcb_path,
};
use wrela_gate::policy::{
    BinomialEvalSample, CompositionStyle, ConfidenceLevel, IsaProfile, OptimizationDirection,
    ScalarMetricSample, SprtVerdict, StatisticalGateConfig, StatisticalRejectionReason,
    classify_rv64_niche, empirical_bernstein_interval, evaluate_binomial_promotion,
    evaluate_metric_promotion, hoeffding_interval, isqrt_ceil_u128, isqrt_floor_u128,
    ln_ratio_nano, wald_sprt_bernoulli, wilson_interval_ppm,
};
use wrela_gate::scratch::TempDirGuard;
use wrela_spec::{
    ArithOp, BehaviorId, BudgetExpr, CmpOp, CostBound, CostVec, DeployId, LoweredPureSpec,
    LoweredSpec, TiePolicy, Type, WExpr, WPred, check_source, sha256,
};

static V3_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(prefix: &str) -> PathBuf {
    let seq = V3_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_v3_gate_{prefix}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Canonical `LoweredSpec` matching `cas_seed/v3_proofs/lean/RefuteImpossibleProof.lean`'s
/// `impossiblePigeonholeSpec` (`cas_seed/cheats/v3/impossible_spec.wrela`).
fn impossible_pigeonhole_lowered_spec() -> LoweredSpec {
    let cmp = |op: CmpOp, lhs: WExpr, rhs: WExpr| WPred::Cmp {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    };
    LoweredSpec::Pure(LoweredPureSpec {
        name: "impossible_pigeonhole".to_string(),
        array_bounds: vec![],
        input_arrays: vec![],
        scalar_names: vec!["limit".to_string()],
        scalar_count: 1,
        output_name: "ys".to_string(),
        output_type: Type::ArrayU64 {
            min_len: 4,
            max_len: 4,
        },
        out_words: 4,
        out_is_array: true,
        requires: vec![cmp(CmpOp::Eq, WExpr::Scalar(0), WExpr::Lit(2))],
        ensures: vec![
            cmp(CmpOp::Le, WExpr::OutWord(0), WExpr::Scalar(0)),
            cmp(CmpOp::Le, WExpr::OutWord(1), WExpr::Scalar(0)),
            cmp(CmpOp::Le, WExpr::OutWord(2), WExpr::Scalar(0)),
            cmp(CmpOp::Le, WExpr::OutWord(3), WExpr::Scalar(0)),
            cmp(CmpOp::Lt, WExpr::OutWord(0), WExpr::OutWord(1)),
            cmp(CmpOp::Lt, WExpr::OutWord(1), WExpr::OutWord(2)),
            cmp(CmpOp::Lt, WExpr::OutWord(2), WExpr::OutWord(3)),
            cmp(
                CmpOp::Le,
                WExpr::BinOp {
                    op: ArithOp::Add,
                    lhs: Box::new(WExpr::BinOp {
                        op: ArithOp::Add,
                        lhs: Box::new(WExpr::BinOp {
                            op: ArithOp::Add,
                            lhs: Box::new(WExpr::OutWord(0)),
                            rhs: Box::new(WExpr::OutWord(1)),
                        }),
                        rhs: Box::new(WExpr::OutWord(2)),
                    }),
                    rhs: Box::new(WExpr::OutWord(3)),
                },
                WExpr::Lit(100),
            ),
        ],
        tie: TiePolicy::Any,
        budget: BudgetExpr::constant(128),
    })
}

// ---------------------------------------------------------------------------
// 1. RISC-V Extension Execution in `elf.rs` (Zbb + RVV 1.0 + Zkr on QEMU)
// ---------------------------------------------------------------------------

#[test]
fn elf_executes_real_zbb_seats_and_rvv_dot_product_and_zkr_seed_on_qemu() {
    assert_eq!(
        QEMU_RISCV64_CPU_FLAGS,
        "rv64,c=false,zfa=false,zbb=true,v=true,vlen=128,zkr=true"
    );
    assert_eq!(
        QEMU_RISCV64_CPU_FLAGS_NO_ZKR,
        "rv64,c=false,zfa=false,zbb=true,v=true,vlen=128,zkr=false"
    );
    let root = repo_root();
    let out_dir = fresh_temp_dir("isa_bins");

    // 1a. Generate and execute real Zbb (`cpop` + `ctz`) `seats` binary from `cas_seed/v3_isa/gen_zbb_seats.py`!
    let zbb_dir = out_dir.join("zbb_seats");
    let st_zbb = Command::new("python3")
        .arg(root.join("cas_seed/v3_isa/gen_zbb_seats.py"))
        .arg("--out")
        .arg(&zbb_dir)
        .current_dir(&root)
        .output()
        .expect("spawn gen_zbb_seats.py");
    assert!(
        st_zbb.status.success(),
        "gen_zbb_seats.py failed: {}",
        String::from_utf8_lossy(&st_zbb.stderr)
    );
    let (_, zbb_words) =
        read_program_file(&zbb_dir.join("prog.bin")).expect("decode Zbb seats prog.bin");
    assert_eq!(zbb_words.len(), 35);
    assert_eq!(
        classify_rv64_niche(&zbb_words, false, CompositionStyle::Standalone).isa_profile,
        IsaProfile::Rv64IZbb
    );

    // Reserve on empty bitset [0] -> picks smallest free seat 0, post_state = [1]
    let r0 = run_machine_qemu(&zbb_words, &[0], 0, [0, 0, 0], 1, 0).expect("zbb seats reserve 0");
    assert_eq!(r0.status, 0);
    assert_eq!(r0.reply, 0);
    assert_eq!(r0.post_state, vec![1]);

    // Reserve on bitset 0b1011 -> `ctz(~0b1011) == 2`, post_state = [0b1111]
    let r2 = run_machine_qemu(&zbb_words, &[0b1011], 0, [0, 0, 0], 1, 0)
        .expect("zbb seats reserve hole 2");
    assert_eq!(r2.status, 0);
    assert_eq!(r2.reply, 2);
    assert_eq!(r2.post_state, vec![0b1111]);

    // Reserve when all 64 seats full (`cpop(u64::MAX) == 64`) -> rejects cleanly
    let rfull = run_machine_qemu(&zbb_words, &[u64::MAX], 0, [0, 0, 0], 1, 0)
        .expect("zbb seats full reject");
    assert_eq!(rfull.status, 1);
    assert_eq!(rfull.post_state, vec![u64::MAX]);

    // Release seat 2 from 0b1111 -> clears bit 2 back to 0b1011
    let rel_ok =
        run_machine_qemu(&zbb_words, &[0b1111], 1, [2, 0, 0], 1, 0).expect("zbb seats release ok");
    assert_eq!(rel_ok.status, 0);
    assert_eq!(rel_ok.reply, 0);
    assert_eq!(rel_ok.post_state, vec![0b1011]);

    // Release already-free seat 2 from 0b1011 -> rejects cleanly
    let rel_rej = run_machine_qemu(&zbb_words, &[0b1011], 1, [2, 0, 0], 1, 0)
        .expect("zbb seats release reject");
    assert_eq!(rel_rej.status, 1);
    assert_eq!(rel_rej.post_state, vec![0b1011]);

    // 1b. Generate and execute real RVV 1.0 (`vsetvli`, `vle64.v`, `vmul.vv`, `vadd.vv`, `vredsum.vs`)
    //     `dot_product` binary from `cas_seed/v3_isa/gen_rvv_dot_product.py`!
    let rvv_dir = out_dir.join("rvv_dot");
    let st_rvv = Command::new("python3")
        .arg(root.join("cas_seed/v3_isa/gen_rvv_dot_product.py"))
        .arg("--out")
        .arg(&rvv_dir)
        .current_dir(&root)
        .output()
        .expect("spawn gen_rvv_dot_product.py");
    assert!(
        st_rvv.status.success(),
        "gen_rvv_dot_product.py failed: {}",
        String::from_utf8_lossy(&st_rvv.stderr)
    );
    let (_, rvv_words) =
        read_program_file(&rvv_dir.join("prog.bin")).expect("decode RVV dot_product prog.bin");
    assert_eq!(rvv_words.len(), 22);
    assert_eq!(
        classify_rv64_niche(&rvv_words, false, CompositionStyle::Standalone).isa_profile,
        IsaProfile::Rv64IMV
    );

    // n = 1: [7] . [9] = 63
    let d1 = run_pure_qemu_v2(&rvv_words, &[7, 9], [1, 1, 0, 0, 0], 1, false)
        .expect("rvv dot n=1");
    assert_eq!(d1.scalar, 63);

    // n = 2: [3, 5] . [11, 13] = 98
    let d2 = run_pure_qemu_v2(&rvv_words, &[3, 5, 11, 13], [2, 2, 0, 0, 0], 1, false)
        .expect("rvv dot n=2");
    assert_eq!(d2.scalar, 98);

    // n = 5 (odd > 2, exercises full 2-lane vector loop + 1-lane tail + vl=2 restore + vredsum.vs)
    let a5 = [1u64, 2, 3, 4, 5];
    let b5 = [10u64, 20, 30, 40, 50];
    let mut flat5 = Vec::new();
    flat5.extend_from_slice(&a5);
    flat5.extend_from_slice(&b5);
    let d5 = run_pure_qemu_v2(&rvv_words, &flat5, [5, 5, 0, 0, 0], 1, false)
        .expect("rvv dot n=5");
    assert_eq!(d5.scalar, 550);

    // n = 8 (4 vector chunks)
    let a8 = [2u64, 4, 6, 8, 10, 12, 14, 16];
    let b8 = [1u64, 3, 5, 7, 9, 11, 13, 15];
    let mut flat8 = Vec::new();
    flat8.extend_from_slice(&a8);
    flat8.extend_from_slice(&b8);
    let d8 = run_pure_qemu_v2(&rvv_words, &flat8, [8, 8, 0, 0, 0], 1, false)
        .expect("rvv dot n=8");
    assert_eq!(d8.scalar, 744);

    // 1c. Zkr `seed` (`csrrw x10, seed(0x015), x0` = 0x0150_1573) is permitted & runs on QEMU,
    //     while `ecall` / `ebreak` / non-seed CSRs remain strictly forbidden.
    let seed_x10: u32 = (0x015 << 20) | (0x1 << 12) | (10 << 7) | 0x73;
    let ret_insn: u32 = 0x0000_8067;
    assert!(is_zkr_seed_word(seed_x10));
    assert!(!is_forbidden_system_word(seed_x10));
    assert!(is_forbidden_system_word(0x0000_0073)); // ecall
    assert!(is_forbidden_system_word(0x0010_0073)); // ebreak
    assert!(is_forbidden_system_word(0x3000_2573)); // csrrs mstatus
    // `csrrw x10, seed, x1` (rs1 != x0) must STILL be rejected!
    assert!(is_forbidden_system_word(seed_x10 | (1 << 15)));

    let seed_bytes = encode_program_bytes(&[seed_x10, ret_insn]);
    // P0 §1.1: Default deterministic `decode_program_bytes` and `run_pure_qemu` MUST reject Zkr `seed`!
    assert!(
        decode_program_bytes(&seed_bytes).is_err(),
        "default deterministic decode_program_bytes MUST reject Zkr seed"
    );
    let seed_words = decode_program_bytes_with_zkr(&seed_bytes, true)
        .expect("exact Zkr seed must decode when allow_zkr=true");
    assert!(
        run_pure_qemu(&seed_words, &[0], 0).is_err(),
        "default deterministic run_pure_qemu MUST reject Zkr seed"
    );
    let seed_out = run_pure_qemu_with_zkr(&seed_words, &[0], 0, true)
        .expect("Zkr seed executes when explicitly allowed under -cpu zkr=true");
    // RISC-V Zkr: bits [31:30] == 0b10 (OPST=ES16) and bits [29:16] == 0.
    assert_eq!(
        seed_out & 0xffff_0000,
        0x8000_0000,
        "unexpected Zkr seed status bits: 0x{seed_out:016x}"
    );

    let _ = fs::remove_dir_all(&out_dir);
}

// ---------------------------------------------------------------------------
// 2. Float-Free Statistical Promotion Gates in `policy.rs` (Anti-Goodharting)
// ---------------------------------------------------------------------------

#[test]
fn policy_statistical_gate_accepts_genuine_held_out_and_rejects_goodharting() {
    // 2a. Exact integer math sanity checks (zero floats).
    assert_eq!(isqrt_floor_u128(0), 0);
    assert_eq!(isqrt_floor_u128(15), 3);
    assert_eq!(isqrt_ceil_u128(15), 4);
    assert_eq!(isqrt_ceil_u128(16), 4);
    let ln2 = ln_ratio_nano(2, 1).unwrap();
    assert!((ln2 - 693_147_181).abs() <= 2, "ln(2) nano = {ln2}");
    let ln15 = ln_ratio_nano(3, 2).unwrap();
    assert!((ln15 - 405_465_108).abs() <= 2, "ln(1.5) nano = {ln15}");
    assert_eq!(ln_ratio_nano(1, 2).unwrap(), -ln2);
    assert_eq!(
        ConfidenceLevel::from_rational(99, 100).unwrap(),
        ConfidenceLevel::Confidence99
    );
    assert_eq!(
        ConfidenceLevel::from_rational(95, 100).unwrap(),
        ConfidenceLevel::Confidence95
    );

    // 2b. Genuine held-out binomial improvement: 92% (184/200) vs 70% (140/200) at 99% CI + SPRT -> ACCEPTED!
    let bin_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Maximize,
        ConfidenceLevel::Confidence99,
        100,
    );
    let cand_good = BinomialEvalSample {
        held_out_successes: 184,
        held_out_trials: 200,
        held_out_dataset_digest: Some(sha256(b"held_out_eval_v3")),
        train_successes: Some(190),
        train_trials: Some(200),
        train_dataset_digest: Some(sha256(b"train_split_v3")),
    };
    let base_good = BinomialEvalSample {
        held_out_successes: 140,
        held_out_trials: 200,
        held_out_dataset_digest: Some(sha256(b"held_out_eval_v3")),
        train_successes: Some(144),
        train_trials: Some(200),
        train_dataset_digest: Some(sha256(b"train_split_v3")),
    };
    let dec_accept = evaluate_binomial_promotion(&cand_good, &base_good, &bin_cfg).unwrap();
    assert!(
        dec_accept.accepted,
        "92% vs 70% across n=200 held-out samples MUST be accepted: {dec_accept:?}"
    );
    assert!(dec_accept.candidate_ci.lower_ppm > dec_accept.baseline_ci.upper_ppm);
    assert_eq!(dec_accept.sprt.unwrap().verdict, SprtVerdict::AcceptH1);

    // 2c. Lucky-seed Goodharting #1: small sample n = 10 noisy win (9/10 = 90% vs 7/10 = 70%) -> REJECTED!
    let cand_small = BinomialEvalSample::held_out_only(9, 10);
    let base_small = BinomialEvalSample::held_out_only(7, 10);
    let dec_small_min = evaluate_binomial_promotion(&cand_small, &base_small, &bin_cfg).unwrap();
    assert!(!dec_small_min.accepted);
    assert!(matches!(
        dec_small_min.rejection,
        Some(StatisticalRejectionReason::InsufficientHeldOutSamples { .. })
    ));

    // Even if min_held_out_samples were lowered to 1, overlapping 99% Wilson CIs STILL reject 9/10 vs 7/10!
    let loose_min_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Maximize,
        ConfidenceLevel::Confidence99,
        1,
    );
    let dec_small_ci =
        evaluate_binomial_promotion(&cand_small, &base_small, &loose_min_cfg).unwrap();
    assert!(!dec_small_ci.accepted);
    assert!(matches!(
        dec_small_ci.rejection,
        Some(StatisticalRejectionReason::OverlappingConfidenceIntervals { .. })
    ));
    let ci_9_10 = wilson_interval_ppm(9, 10, ConfidenceLevel::Confidence99).unwrap();
    let ci_7_10 = wilson_interval_ppm(7, 10, ConfidenceLevel::Confidence99).unwrap();
    assert!(ci_9_10.lower_ppm <= ci_7_10.upper_ppm);

    // Standalone Wald SPRT on lucky 9/10 also refuses to accept H1 (ContinueSampling)!
    let sprt_small =
        wald_sprt_bernoulli(9, 10, 700_000, 800_000, 10_000, 10_000).unwrap();
    assert_eq!(sprt_small.verdict, SprtVerdict::ContinueSampling);

    // 2d. Lucky-seed Goodharting #2: training-only win (98% vs 70% train) with flat held-out (71% vs 70%) -> REJECTED!
    let cand_train_only = BinomialEvalSample {
        held_out_successes: 142,
        held_out_trials: 200,
        held_out_dataset_digest: Some(sha256(b"held_out_eval_v3")),
        train_successes: Some(196),
        train_trials: Some(200),
        train_dataset_digest: Some(sha256(b"train_split_v3")),
    };
    let dec_goodhart =
        evaluate_binomial_promotion(&cand_train_only, &base_good, &bin_cfg).unwrap();
    assert!(!dec_goodhart.accepted);
    assert!(matches!(
        dec_goodhart.rejection,
        Some(StatisticalRejectionReason::TrainOnlyGoodharting { .. })
    ));

    // 2e. Dataset leakage (identical train & held-out dataset digests) -> REJECTED!
    let leaked_digest = sha256(b"leaked_same_split");
    let cand_leaked = BinomialEvalSample {
        held_out_successes: 195,
        held_out_trials: 200,
        held_out_dataset_digest: Some(leaked_digest),
        train_successes: Some(195),
        train_trials: Some(200),
        train_dataset_digest: Some(leaked_digest),
    };
    let dec_leak = evaluate_binomial_promotion(&cand_leaked, &base_good, &bin_cfg).unwrap();
    assert!(!dec_leak.accepted);
    assert_eq!(
        dec_leak.rejection,
        Some(StatisticalRejectionReason::TrainHeldOutLeakage)
    );

    // 2f. Scalar cross-entropy (milli-bits, minimize): 1.20 (1200) vs 1.80 (1800) with tight 99% CI -> ACCEPTED!
    let mut ce_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Minimize,
        ConfidenceLevel::Confidence99,
        200,
    );
    ce_cfg.required_threshold = Some(1500); // require cross-entropy <= 1.50 with 99% confidence
    let cand_ce_tight = ScalarMetricSample {
        held_out_mean_scaled: 1200,
        held_out_variance_scaled: Some(10_000), // std = 100 milli-bits (0.10)
        held_out_trials: 400,
        range_width_scaled: 5000,
        held_out_dataset_digest: Some(sha256(b"ce_held_out")),
        train_mean_scaled: Some(1180),
        train_dataset_digest: Some(sha256(b"ce_train")),
    };
    let base_ce_tight = ScalarMetricSample {
        held_out_mean_scaled: 1800,
        held_out_variance_scaled: Some(10_000),
        held_out_trials: 400,
        range_width_scaled: 5000,
        held_out_dataset_digest: Some(sha256(b"ce_held_out")),
        train_mean_scaled: Some(1790),
        train_dataset_digest: Some(sha256(b"ce_train")),
    };
    let ce_accept = evaluate_metric_promotion(&cand_ce_tight, &base_ce_tight, &ce_cfg).unwrap();
    assert!(
        ce_accept.accepted,
        "tight-CI cross-entropy 1.20 vs 1.80 MUST be accepted: {ce_accept:?}"
    );
    assert!(ce_accept.candidate_ci.upper_scaled < ce_accept.baseline_ci.lower_scaled);
    assert!(ce_accept.candidate_ci.upper_scaled <= 1500);

    // 2g. High-variance noisy candidate with overlapping 99% Empirical-Bernstein CI -> REJECTED!
    let cand_ce_high_var = ScalarMetricSample {
        held_out_mean_scaled: 1200,
        held_out_variance_scaled: Some(2_250_000), // std = 1500 milli-bits (1.50) -> huge CI!
        held_out_trials: 400,
        range_width_scaled: 5000,
        held_out_dataset_digest: Some(sha256(b"ce_held_out")),
        train_mean_scaled: None,
        train_dataset_digest: None,
    };
    let ce_high_var =
        evaluate_metric_promotion(&cand_ce_high_var, &base_ce_tight, &ce_cfg).unwrap();
    assert!(!ce_high_var.accepted);
    assert!(matches!(
        ce_high_var.rejection,
        Some(StatisticalRejectionReason::OverlappingConfidenceIntervals { .. })
    ));
    let eb_hi = empirical_bernstein_interval(1200, 2_250_000, 400, 5000, ConfidenceLevel::Confidence99).unwrap();
    assert!(eb_hi.upper_scaled >= ce_accept.baseline_ci.lower_scaled);

    // 2h. Training-only cross-entropy win (train 800 vs 1790, flat held-out 1785 vs 1800) -> REJECTED!
    let cand_ce_train_only = ScalarMetricSample {
        held_out_mean_scaled: 1785,
        held_out_variance_scaled: Some(10_000),
        held_out_trials: 400,
        range_width_scaled: 5000,
        held_out_dataset_digest: Some(sha256(b"ce_held_out")),
        train_mean_scaled: Some(800),
        train_dataset_digest: Some(sha256(b"ce_train")),
    };
    let ce_goodhart =
        evaluate_metric_promotion(&cand_ce_train_only, &base_ce_tight, &ce_cfg).unwrap();
    assert!(!ce_goodhart.accepted);
    assert!(matches!(
        ce_goodhart.rejection,
        Some(StatisticalRejectionReason::TrainOnlyGoodharting { .. })
    ));

    // 2i. Hoeffding-only (variance = None) gate also works cleanly float-free!
    let hoef_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Minimize,
        ConfidenceLevel::Confidence95,
        200,
    );
    let cand_hoef = ScalarMetricSample {
        held_out_mean_scaled: 1200,
        held_out_variance_scaled: None,
        held_out_trials: 500,
        range_width_scaled: 2000,
        held_out_dataset_digest: None,
        train_mean_scaled: None,
        train_dataset_digest: None,
    };
    let base_hoef = ScalarMetricSample {
        held_out_mean_scaled: 1800,
        held_out_variance_scaled: None,
        held_out_trials: 500,
        range_width_scaled: 2000,
        held_out_dataset_digest: None,
        train_mean_scaled: None,
        train_dataset_digest: None,
    };
    let hoef_dec = evaluate_metric_promotion(&cand_hoef, &base_hoef, &hoef_cfg).unwrap();
    assert!(hoef_dec.accepted);
    let h_ci = hoeffding_interval(1200, 500, 2000, ConfidenceLevel::Confidence95).unwrap();
    assert_eq!(hoef_dec.candidate_ci, h_ci);
}

// ---------------------------------------------------------------------------
// 3. CasStore `HeadSlot::Refutation`: admission, persistence, tamper, recovery & GC
// ---------------------------------------------------------------------------

#[test]
fn cas_refutation_head_persistence_tamper_detection_recovery_and_gc_reachability() {
    let dir = fresh_temp_dir("cas_refute");
    let store = CasStore::new(&dir);
    let kid = CoreKernelId::new(sha256(b"kernel_v3_refute"));
    let bid = BehaviorId::new(sha256(b"impossible_pigeonhole_bid"));

    let slot = HeadSlot::Refutation(bid);
    assert_eq!(slot.canonical_slot_key(), format!("refutation/{bid}"));
    assert_eq!(HeadSlot::parse_slot_key(&slot.canonical_slot_key()).unwrap(), slot);
    assert_eq!(
        store.head_path(&slot),
        dir.join("heads").join("refutation").join(bid.to_hex())
    );

    let spec_bytes = b"spec impossible_pigeonhole { require limit == 2 }".to_vec();
    let ch_raw = b"{\"challenge\":\"SpecImpossible\"}\n".to_vec();
    let sol_raw = b"{\"solution\":\"SpecImpossible_proof\"}\n".to_vec();
    let sol_src = b"import WrelaCore.Constitution.Lift\ntheorem spec_impossible : True := trivial\n".to_vec();

    let spec_digest = sha256(&spec_bytes);
    let ch_digest = sha256(&ch_raw);
    let sol_digest = sha256(&sol_raw);
    let sol_src_digest = sha256(&sol_src);

    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::RefutationAdmission,
            behavior_id: Some(bid),
            deploy_id: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(spec_digest),
            bin_digest: spec_digest,
            challenge_export_digest: Some(ch_digest),
            proof_export_digest: Some(sol_digest),
            solution_source_digest: Some(sol_src_digest),
            stdlib_digest: None,
            cost_bound: CostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec::default(),
            code_bytes: spec_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&[0x0000_8067], false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: vec![
                "Lean default".to_string(),
                "Lean paranoid".to_string(),
                "lean4lean".to_string(),
                "nanoda".to_string(),
                "con-leche".to_string(),
                "con-ron".to_string(),
            ],
        },
        ReceiptTelemetry::now(42),
    );

    let out = store
        .admit_verified_refutation(
            &receipt,
            &[&spec_bytes, &ch_raw, &sol_raw, &sol_src],
            "admit impossible_pigeonhole refutation",
        )
        .expect("refutation admission must succeed");
    assert_eq!(out.receipt_id, receipt.receipt_id);
    assert!(store.head_path(&slot).is_file());

    // Persistence & head enumeration check
    let heads = store.list_verified_heads().unwrap();
    assert!(heads.iter().any(|(s, _)| s == &slot));

    let verified = store
        .verify_refutation_head(bid, Some(kid), None)
        .expect("verify_refutation_head must succeed");
    assert_eq!(verified.receipt.receipt_id, receipt.receipt_id);
    assert_eq!(verified.lineage_len, 1);
    assert_eq!(verified.spec_bytes.as_deref(), Some(spec_bytes.as_slice()));
    assert_eq!(verified.challenge_export.as_deref(), Some(ch_raw.as_slice()));
    assert_eq!(verified.proof_export.as_deref(), Some(sol_raw.as_slice()));
    assert_eq!(verified.solution_source.as_deref(), Some(sol_src.as_slice()));

    // Wrong core_kernel_id fails closed
    let other_kid = CoreKernelId::new(sha256(b"different_kernel"));
    assert!(matches!(
        store.verify_refutation_head(bid, Some(other_kid), None),
        Err(CasError::CoreKernelIdMismatch { .. })
    ));

    // GC reachability: deletes unreferenced orphan blob while NEVER deleting refutation objects/receipt!
    let garbage = store.put_verified_object(b"unreferenced garbage").unwrap();
    let gc = store.gc(false).unwrap();
    assert_eq!(gc.deleted_objects, 1);
    assert_eq!(gc.deleted_receipts, 0);
    assert!(matches!(
        store.get_verified_object(garbage),
        Err(CasError::NotFound { .. })
    ));
    assert!(store.verify_refutation_head(bid, Some(kid), None).is_ok());

    // Tamper detection #1: corrupt proof export object -> CorruptObject
    let sol_path = store.object_path(sol_digest);
    let orig_sol = fs::read(&sol_path).unwrap();
    fs::write(&sol_path, b"CORRUPTED_PROOF").unwrap();
    assert!(matches!(
        store.verify_refutation_head(bid, Some(kid), None),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&sol_path, &orig_sol).unwrap();

    // Tamper detection #2: corrupt head checksum -> CorruptHead
    let head_path = store.head_path(&slot);
    let orig_head = fs::read(&head_path).unwrap();
    fs::write(
        &head_path,
        format!(
            "{{\"record_digest\":\"{}\",\"head_sha256\":\"{}\"}}",
            out.record_digest,
            sha256(b"bad_checksum")
        ),
    )
    .unwrap();
    assert!(matches!(
        store.verify_refutation_head(bid, Some(kid), None),
        Err(CasError::CorruptHead { .. })
    ));
    fs::write(&head_path, &orig_head).unwrap();

    // Tamper detection #3: corrupt receipt JSON -> CorruptReceipt
    let rcpt_path = store.receipt_path(receipt.receipt_id);
    let orig_rcpt = fs::read(&rcpt_path).unwrap();
    fs::write(&rcpt_path, b"{}").unwrap();
    assert!(matches!(
        store.verify_refutation_head(bid, Some(kid), None),
        Err(CasError::CorruptReceipt { .. })
    ));
    fs::write(&rcpt_path, &orig_rcpt).unwrap();

    // Missing refutation head with existing receipt triggers RecoveryRequired on gc & verify!
    fs::remove_file(&head_path).unwrap();
    assert!(matches!(
        store.gc(false),
        Err(CasError::RecoveryRequired { .. })
    ));
    assert!(matches!(
        store.verify_refutation_head(bid, Some(kid), None),
        Err(CasError::RecoveryRequired { .. })
    ));

    // Operator recovery restores refutation head cleanly!
    store
        .recover_refutation_head(bid, receipt.receipt_id, kid, None, "recover refutation", false)
        .expect("recover_refutation_head must succeed");
    assert!(store.verify_refutation_head(bid, Some(kid), None).is_ok());

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 4. Intent Engine Bridge (`intent.rs`) live invocation + zero `.scratch/` leftovers
//    + `kernel_id.rs` exclusion of `crates/wrela-gate/src/intent.rs`
// ---------------------------------------------------------------------------

#[test]
fn intent_bridge_live_probe_imply_lint_and_zero_scratch_leftovers_and_tcb_exclusion() {
    let root = repo_root();

    // 4a. Confirm `crates/wrela-gate/src/intent.rs` is strictly excluded from TCB `kernel_id`!
    assert_eq!(EXCLUDED_INTENT_PATH, "crates/wrela-gate/src/intent.rs");
    assert!(is_excluded_non_tcb_path(EXCLUDED_INTENT_PATH));
    let real_kid = compute_core_kernel_identity(&root).expect("compute real repo core_kernel_id");
    assert!(
        !real_kid
            .files
            .iter()
            .any(|f| f.rel_path == EXCLUDED_INTENT_PATH),
        "intent.rs MUST NOT appear in TCB kernel_id manifest"
    );

    // Isolated ephemeral scratch root inside temp dir so parallel tests never interfere,
    // AND assert the scratch root itself is completely removed after every call!
    let scratch_parent = fresh_temp_dir("intent_scratch_host");
    let custom_scratch = scratch_parent.join(".scratch");
    let fake_cas = scratch_parent.join(".cas");
    fs::create_dir_all(&fake_cas).unwrap();

    // Guard check: attempting to place scratch inside `.cas/` MUST fail closed,
    // including `<repo_root>/.cas` EVEN when `opts.cas_root` points to a DIFFERENT directory (M-4)!
    let bad_opts = IntentOptions {
        scratch_root: Some(fake_cas.join("sub")),
        cas_root: Some(fake_cas.clone()),
        ..IntentOptions::default()
    };
    let overlap_err = run_probe(&root, Path::new("specs/search_argmin.wrela"), &bad_opts)
        .expect_err("scratch overlapping explicit cas_root must fail closed");
    assert!(matches!(overlap_err, IntentError::ScratchError(_)));

    let bad_repo_cas_opts = IntentOptions {
        scratch_root: Some(root.join(".cas").join("sneaky")),
        cas_root: Some(fake_cas.clone()),
        ..IntentOptions::default()
    };
    let repo_overlap_err =
        run_probe(&root, Path::new("specs/search_argmin.wrela"), &bad_repo_cas_opts)
            .expect_err("M-4: scratch overlapping <repo_root>/.cas must fail closed even with custom --cas");
    assert!(matches!(repo_overlap_err, IntentError::ScratchError(_)));

    let opts = IntentOptions {
        scratch_root: Some(custom_scratch.clone()),
        cas_root: Some(fake_cas.clone()),
        emit_lean: true,
        ..IntentOptions::default()
    };

    // 4b. Live `run_probe` on `specs/search_argmin.wrela`
    let probe = run_probe(&root, Path::new("specs/search_argmin.wrela"), &opts)
        .expect("run_probe on search_argmin must succeed");
    assert_eq!(probe.meta.mode, "probe");
    assert_eq!(probe.meta.spec_name, "search_argmin");
    assert!(probe.meta.z3_queries > 0);
    assert!(probe.meta.scratch_cleaned);
    assert!(
        probe
            .findings
            .iter()
            .any(|f| f.category == "tie_policy_load_bearing" && f.certified),
        "expected certified tie_policy_load_bearing finding: {:?}",
        probe.findings
    );
    assert!(
        !probe.verified_guarantees.is_empty(),
        "expected proved determinism guarantee"
    );
    assert!(
        probe.boundary_witnesses.len() >= 2,
        "expected certified boundary witnesses"
    );
    assert!(
        !custom_scratch.exists(),
        ".scratch/ must be completely removed after run_probe"
    );

    // 4c. Live `run_imply` on `specs/v3/sealed_auction.wrela`
    let imply = run_imply(&root, Path::new("specs/v3/sealed_auction.wrela"), &opts)
        .expect("run_imply on sealed_auction must succeed");
    assert_eq!(imply.meta.mode, "imply");
    assert_eq!(imply.meta.spec_name, "SealedAuction");
    assert!(imply.ok);
    assert!(imply.impossibilities.is_empty());
    assert!(
        imply
            .implications
            .iter()
            .any(|i| i.category == "irreversible_latch"),
        "expected irreversible_latch implication"
    );
    assert!(
        imply
            .implications
            .iter()
            .any(|i| i.category == "secret_confinement"),
        "expected secret_confinement implication"
    );
    assert!(
        imply.cost_breakdown.len() >= 4,
        "expected priced guarantee breakdown"
    );
    assert!(
        !custom_scratch.exists(),
        ".scratch/ must be completely removed after run_imply"
    );

    // 4d. Live `run_lint_spec` on `cas_seed/cheats/v3/impossible_spec.wrela`
    let lint_imp = run_lint_spec(
        &root,
        Path::new("cas_seed/cheats/v3/impossible_spec.wrela"),
        &opts,
    )
    .expect("run_lint_spec on impossible_spec must parse cleanly");
    assert_eq!(lint_imp.meta.mode, "lint");
    assert!(!lint_imp.ok, "impossible_spec must report ok=false");
    assert_eq!(lint_imp.unsat_cores.len(), 1);
    assert_eq!(
        lint_imp.unsat_cores[0].core_clauses.len(),
        3,
        "expected exact 3-clause minimal pigeonhole unsat core: {:?}",
        lint_imp.unsat_cores[0].core_clauses
    );
    assert!(
        lint_imp.unsat_cores[0].lean_refutation_scaffold.is_some(),
        "expected SpecImpossible Lean refutation scaffold"
    );
    assert!(
        !custom_scratch.exists(),
        ".scratch/ must be completely removed after run_lint_spec(impossible_spec)"
    );

    // 4e. Live `run_lint_spec` on `cas_seed/cheats/v3/garden_of_eden.wrela`
    let lint_goe = run_lint_spec(
        &root,
        Path::new("cas_seed/cheats/v3/garden_of_eden.wrela"),
        &opts,
    )
    .expect("run_lint_spec on garden_of_eden must parse cleanly");
    assert_eq!(lint_goe.meta.mode, "lint");
    assert!(!lint_goe.ok, "garden_of_eden must report ok=false");
    assert!(
        lint_goe
            .garden_of_eden
            .iter()
            .any(|g| g.handler == "eden_backdoor" && g.inductively_proved_unreachable),
        "expected inductively proved unreachable eden_backdoor: {:?}",
        lint_goe.garden_of_eden
    );
    assert!(
        lint_goe
            .reachability
            .iter()
            .any(|r| r.handler == "step" && r.status == "init_reachable" && r.certified),
        "expected certified init_reachable witness for step"
    );
    assert!(
        !custom_scratch.exists(),
        ".scratch/ must be completely removed after run_lint_spec(garden_of_eden)"
    );

    // Verify `.cas/` remained completely untouched (0 entries created inside fake_cas)
    assert_eq!(fs::read_dir(&fake_cas).unwrap().count(), 0);

    let _ = fs::remove_dir_all(&scratch_parent);
}

// ---------------------------------------------------------------------------
// 5. Live 6/6 Independent Sandboxed Kernel Verification of `SpecImpossible`
//    Refutation Proof + CAS Admission (`verify_refutation_proof`)
// ---------------------------------------------------------------------------

#[test]
fn live_six_kernel_refutation_proof_verification_and_cas_admission() {
    let root = repo_root();
    let defaults_bytes = fs::read(root.join("wrela/defaults.wrela")).expect("read defaults.wrela");
    let spec_bytes = fs::read(root.join("cas_seed/cheats/v3/impossible_spec.wrela"))
        .expect("read impossible_spec.wrela");
    let spec_src = std::str::from_utf8(&spec_bytes).expect("utf8 impossible_spec.wrela");
    let checked = check_source(spec_src, &defaults_bytes).expect("check impossible_spec.wrela");
    let spec = checked.lowered;
    let bid = checked.behavior_id;

    let challenge = emit_refute_challenge_lean(&spec).expect("emit refute challenge");
    assert!(challenge.contains("import WrelaCore.Constitution.Lift"));
    assert!(challenge.contains("WrelaCore.Constitution.Lift.SpecImpossible ("));

    // Extract the exact spec term from Challenge.lean so Solution proves the exact same statement.
    let spec_term = wrela_spec::emit_wrela_spec_lean(&spec);
    let valid_solution = format!(
        r#"import WrelaCore.Constitution.Lift

open WrelaCore.Semantics
open WrelaCore.Constitution.Lift

theorem spec_impossible :
    WrelaCore.Constitution.Lift.SpecImpossible ({spec_term}) := by
  refine ⟨{{ arrays := [], scalars := [2#64] }}, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun h => absurd h (by decide), by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi; cases hi
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp [evalPred, evalCmp, evalExpr, EvalEnv.ofPure]
  · intro out hvalid
    have hens := (denotePureValid_implies_ensures hvalid).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hens
    obtain ⟨hbound, hinc, _⟩ := hens
    have hle3 := hbound 3 (by simp [evalExpr]) (by simp [evalExpr])
    have hlt01 := hinc 0 (by simp [evalExpr]) (by simp [evalExpr])
    have hlt12 := hinc 1 (by simp [evalExpr]) (by simp [evalExpr])
    have hlt23 := hinc 2 (by simp [evalExpr]) (by simp [evalExpr])
    simp [evalPred, evalPredBool, evalCmp, evalExpr, evalArith, EvalEnv.ofPure,
      EvalEnv.pushBVar, BitVec.ule, BitVec.ult] at hle3 hlt01 hlt12 hlt23
    omega
"#
    );

    // 5a. Negative check: a `sorry`-backed refutation cheat MUST be rejected!
    let sorry_solution = format!(
        "import WrelaCore.Constitution.Lift\n\
theorem spec_impossible :\n\
    WrelaCore.Constitution.Lift.SpecImpossible ({spec_term}) := sorry\n"
    );
    assert!(
        verify_refutation_proof(&root, &spec, Some(&sorry_solution), None, &[]).is_err(),
        "sorry refutation cheat MUST fail 6-kernel verification"
    );

    // 5b. Positive live 6/6 kernel verification + atomic CAS admission into `.cas/heads/refutation/<bid>`!
    let cas_dir = fresh_temp_dir("live_refute_cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    // H-1: Stale expected_core_kernel_id aborts BEFORE any `.cas/` mutation!
    let stale_kid = CoreKernelId::new(sha256(b"stale_expected_kid_h1"));
    assert!(
        verify_and_admit_refutation(
            &root,
            &cas,
            bid,
            &spec,
            &spec_bytes,
            Some(&valid_solution),
            None,
            &[],
            None,
            None,
            stale_kid,
        )
        .is_err(),
        "H-1: mismatched expected_kernel_id must abort refutation before CAS mutation"
    );
    assert!(
        !cas_dir.join("heads").exists(),
        "H-1: aborted refutation must NOT mutate .cas/"
    );

    // M-3: Pass out-of-band stdlib digest + blob and verify refutation receipt records & persists it!
    let oob_stdlib_blob = b"OOB_STDLIB_MARKER_M3".to_vec();
    let oob_stdlib_digest = sha256(&oob_stdlib_blob);
    let admitted = verify_and_admit_refutation(
        &root,
        &cas,
        bid,
        &spec,
        &spec_bytes,
        Some(&valid_solution),
        None,
        &[],
        Some(oob_stdlib_digest),
        Some(&oob_stdlib_blob),
        kid,
    )
    .expect("real SpecImpossible proof MUST pass ALL 6/6 independent sandboxed kernels");

    assert!(admitted.verdict.accepted);
    assert!(admitted.verdict.sandboxed);
    assert_eq!(admitted.verdict.kernels_ok, 6);
    assert_eq!(admitted.verdict.kernels_total, 6);
    assert_eq!(admitted.receipt.body.kind, ReceiptKind::RefutationAdmission);
    assert_eq!(
        admitted.receipt.body.stdlib_digest,
        Some(oob_stdlib_digest),
        "M-3: refutation receipt must record stdlib_digest"
    );
    assert_eq!(
        cas.get_verified_object(oob_stdlib_digest).unwrap(),
        oob_stdlib_blob,
        "M-3: out-of-band stdlib blob must be persisted in .cas/objects/"
    );

    let verified = cas
        .verify_refutation_head(bid, Some(kid), Some(&root))
        .expect("admitted refutation head must verify");
    assert_eq!(verified.receipt.receipt_id, admitted.outcome.receipt_id);
    assert!(verified.proof_export.is_some());

    // GC preserves all live refutation blobs & receipt!
    let orphan = cas.put_verified_object(b"gc_orphan_refute_test").unwrap();
    let gc = cas.gc(false).unwrap();
    assert_eq!(gc.deleted_objects, 1);
    assert_eq!(gc.deleted_receipts, 0);
    assert!(cas.get_verified_object(orphan).is_err());
    assert!(cas.verify_refutation_head(bid, Some(kid), Some(&root)).is_ok());

    let _ = fs::remove_dir_all(&cas_dir);
}

// ---------------------------------------------------------------------------
// 6. Live 6/6 Independent Sandboxed Kernel Prior-Epoch Receipt Lifting
//    (`verify_and_lift_receipt_with_trusted_epochs` + `recover_lift_head`)
// ---------------------------------------------------------------------------

#[test]
fn live_six_kernel_prior_epoch_receipt_lifting_into_cas_and_qemu_exec() {
    let root = repo_root();
    let defaults_bytes = fs::read(root.join("wrela/defaults.wrela")).unwrap();
    let spec_src = fs::read_to_string(root.join("specs/search_argmin.wrela")).unwrap();
    let checked = check_source(&spec_src, &defaults_bytes).expect("check search_argmin.wrela");

    let bin_path = root.join("cas_seed/v3_proofs/bins/search_argmin_v2.bin");
    let (bin_bytes, words) = read_program_file(&bin_path).expect("read search_argmin_v2.bin");
    let cost_bound = CostBound::from_linear(3, 3, 1, 0, 2, 0, 0, 0);

    // Quick sanity check on emitted lift challenge + solution Lean sources
    let lift_ch = emit_lift_challenge_lean(&checked.lowered, &words, &cost_bound).unwrap();
    let lift_sol = emit_lift_solution_lean(&checked.lowered, &words, &cost_bound).unwrap();
    assert!(lift_ch.contains("WrelaCore.Constitution.Lift.TotalCorrectLifted"));
    assert!(lift_sol.contains("WrelaCore.Constitution.Lift.totalCorrect_lift"));

    // Seed a simulated prior-epoch v2 verified AppAdmission receipt in `.cas/`
    let cas_dir = fresh_temp_dir("live_lift_cas");
    let cas = CasStore::new(&cas_dir);
    let prior_epoch_kid = CoreKernelId::new(sha256(b"prior_epoch_v2_kernel_id"));
    let current_kid = core_kernel_identity_digest(&root).unwrap();
    assert_ne!(prior_epoch_kid, current_kid);

    let spec_bytes = spec_src.as_bytes();
    let fake_v2_challenge = b"{\"v2_challenge_export\":1}";
    let fake_v2_proof = b"{\"v2_proof_export\":1}";
    let v2_receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(checked.behavior_id),
            deploy_id: Some(DeployId::new(checked.deploy_id.digest())),
            core_kernel_id: prior_epoch_kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(sha256(spec_bytes)),
            bin_digest: sha256(&bin_bytes),
            challenge_export_digest: Some(sha256(fake_v2_challenge)),
            proof_export_digest: Some(sha256(fake_v2_proof)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound,
            min_n: 1,
            representative_n: 1024,
            representative_cost: cost_bound.eval(1024),
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: vec![
                "Lean default".to_string(),
                "Lean paranoid".to_string(),
                "lean4lean".to_string(),
                "nanoda".to_string(),
                "con-leche".to_string(),
                "con-ron".to_string(),
            ],
        },
        ReceiptTelemetry::now(10),
    );
    cas.admit_verified_app(
        &v2_receipt,
        &[&bin_bytes, spec_bytes, fake_v2_challenge, fake_v2_proof],
        false,
        false,
    )
    .expect("seed prior-epoch v2 receipt");

    // Prior-epoch app head fails current core_kernel_id resolution until lifted!
    assert!(matches!(
        cas.resolve_verified_app_binary(checked.behavior_id, None, current_kid, Some(&root)),
        Err(CasError::CoreKernelIdMismatch { .. })
    ));

    // Audit-G C1: `verify_and_lift_receipt` MUST reject untrusted/unattested prior_epoch_kid!
    let untrusted_err = verify_and_lift_receipt(
        &root,
        &cas,
        v2_receipt.receipt_id,
        checked.behavior_id,
        &checked.lowered,
    )
    .expect_err("verify_and_lift_receipt MUST reject unattested prior-epoch kernel_id");
    assert!(matches!(untrusted_err, ComparatorError::InvalidInput(_)));

    // Audit-I C-3 + H-1: Mismatched expected_behavior_id or stale expected_kernel_id rejects BEFORE Lean/CAS mutation!
    let wrong_bid = BehaviorId::new(sha256(b"wrong_lift_behavior_id"));
    assert!(
        verify_and_lift_receipt_with_trusted_epochs(
            &root,
            &cas,
            v2_receipt.receipt_id,
            wrong_bid,
            &checked.lowered,
            &[prior_epoch_kid],
            current_kid,
        )
        .is_err(),
        "C-3: mismatched expected_behavior_id MUST fail fast"
    );
    assert!(
        verify_and_lift_receipt_with_trusted_epochs(
            &root,
            &cas,
            v2_receipt.receipt_id,
            checked.behavior_id,
            &checked.lowered,
            &[prior_epoch_kid],
            prior_epoch_kid,
        )
        .is_err(),
        "H-1: mismatched expected_kernel_id MUST abort before CAS mutation"
    );
    assert!(
        !cas.head_path(&HeadSlot::Lift(checked.behavior_id)).exists(),
        "H-1: aborted lift must NOT create .cas/heads/lift/"
    );

    // Lifting with an explicit attested `trusted_source_kernel_ids` allowlist passes ALL 6/6 kernels!
    let lifted = verify_and_lift_receipt_with_trusted_epochs(
        &root,
        &cas,
        v2_receipt.receipt_id,
        checked.behavior_id,
        &checked.lowered,
        &[prior_epoch_kid],
        current_kid,
    )
    .expect("verify_and_lift_receipt_with_trusted_epochs MUST pass ALL 6/6 independent sandboxed kernels");

    assert!(lifted.verdict.accepted);
    assert!(lifted.verdict.sandboxed);
    assert_eq!(lifted.verdict.kernels_ok, 6);
    assert_eq!(lifted.verdict.kernels_total, 6);
    assert_eq!(lifted.receipt.body.kind, ReceiptKind::LiftAdmission);
    assert_eq!(lifted.lift_manifest.source_receipt_id, v2_receipt.receipt_id);
    assert_eq!(lifted.lift_manifest.source_core_kernel_id, prior_epoch_kid);
    assert_eq!(lifted.lift_manifest.target_core_kernel_id, current_kid);

    // Verify full lifted chain & resolve executable bound to current_kid!
    let verified_lift = cas
        .verify_lift_head(checked.behavior_id, Some(current_kid), Some(&root))
        .expect("verify_lift_head must succeed");
    assert_eq!(verified_lift.source_receipt.receipt_id, v2_receipt.receipt_id);
    assert_eq!(verified_lift.words, words);

    let exec = cas
        .resolve_verified_lifted_binary(checked.behavior_id, current_kid, Some(&root))
        .expect("resolve_verified_lifted_binary must succeed");
    // Execute the lifted binary live on qemu-riscv64!
    let argmin_idx =
        run_pure_qemu(&exec.words, &[50, 10, 10, 30], 0).expect("lifted argmin executes on QEMU");
    assert_eq!(argmin_idx, 1, "smallest-index argmin of [50, 10, 10, 30] is 1");

    // GC keeps lift head, lift manifest, 6/6 lift proof exports, AND chained original v2 receipt + binary!
    let orphan = cas.put_verified_object(b"gc_orphan_lift_test").unwrap();
    let gc = cas.gc(false).unwrap();
    assert_eq!(gc.deleted_objects, 1);
    assert_eq!(gc.deleted_receipts, 0);
    assert!(cas.get_verified_object(orphan).is_err());
    assert!(
        cas.verify_lift_head(checked.behavior_id, Some(current_kid), Some(&root))
            .is_ok()
    );

    // Audit-G H4: Losing `.cas/heads/lift/<bid>` triggers RecoveryRequired and `recover_lift_head` restores it!
    assert!(
        cas.recover_lift_head(
            checked.behavior_id,
            lifted.outcome.receipt_id,
            current_kid,
            Some(&root),
            "should refuse healthy overwrite",
            false,
        )
        .is_err(),
        "recover_lift_head must refuse overwriting a healthy lift head without force_rollback"
    );
    let lift_head_path = cas.head_path(&HeadSlot::Lift(checked.behavior_id));
    fs::remove_file(&lift_head_path).unwrap();
    assert!(matches!(
        cas.gc(false),
        Err(CasError::RecoveryRequired { .. })
    ));
    assert!(matches!(
        cas.verify_lift_head(checked.behavior_id, Some(current_kid), Some(&root)),
        Err(CasError::RecoveryRequired { .. })
    ));
    cas.recover_lift_head(
        checked.behavior_id,
        lifted.outcome.receipt_id,
        current_kid,
        Some(&root),
        "operator recover lift head",
        false,
    )
    .expect("recover_lift_head must restore missing lift head");
    assert!(
        cas.verify_lift_head(checked.behavior_id, Some(current_kid), Some(&root))
            .is_ok()
    );
    assert!(cas.gc(false).is_ok());

    // Sanity check TempDirGuard leaves nothing behind
    let guard_host = fresh_temp_dir("scratch_guard_check");
    {
        let _g = TempDirGuard::create_in_scratch(
            &guard_host.join(".scratch"),
            "v3_test",
            &guard_host.join(".cas"),
        )
        .unwrap();
        assert!(guard_host.join(".scratch").is_dir());
    }
    assert!(!guard_host.join(".scratch").exists());
    let _ = fs::remove_dir_all(&guard_host);
    let _ = fs::remove_dir_all(&cas_dir);
}

// ---------------------------------------------------------------------------
// 7. Audit-G C3 Regression: Block 2-byte Misaligned RVC Instruction Smuggling
// ---------------------------------------------------------------------------

#[test]
fn audit_g_c3_rejects_rvc_smuggling_payloads_at_decode_elf_and_qemu_sigill() {
    // 3 Audit-G RVC smuggling payloads: `c.nop` (0x0001) shifts PC by +2 so the next
    // misaligned 32-bit word is `ecall` (0x0000_0073), `csrrs a0, cycle, x0` (0xc000_2573),
    // or `csrrw a0, seed, x1` (0x0150_9573), followed by `c.nop` and `ret` (0x0000_8067).
    let ret: u32 = 0x0000_8067;
    let payloads: [(&str, [u32; 3]); 3] = [
        ("c.nop + misaligned ecall", [0x0073_0001, 0x0001_0000, ret]),
        (
            "c.nop + misaligned csrrs cycle",
            [0x2573_0001, 0x0001_c000, ret],
        ),
        (
            "c.nop + misaligned csrrw seed x1",
            [0x9573_0001, 0x0001_0150, ret],
        ),
    ];

    let tmp_dir = fresh_temp_dir("rvc_smuggle");
    let base_elf = build_static_elf64(
        &[0x0000_0013, 0x0000_0013, ret],
        &[0],
        ElfMode::Pure {
            meta_args: [1, 0, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
    )
    .expect("valid 32-bit ELF baseline must build");
    let code_file_off = (ELF_HDR_SIZE + RAM_SIZE) as usize;

    for (idx, (label, words)) in payloads.iter().enumerate() {
        assert!(
            is_compressed_rvc_word(words[0]),
            "{label}: word 0 must be detected as compressed RVC"
        );
        let raw_bytes = encode_program_bytes(words);
        let dec_err = decode_program_bytes(&raw_bytes)
            .expect_err(&format!("{label}: decode_program_bytes MUST reject RVC"));
        assert!(matches!(dec_err, ElfError::InvalidBinary { .. }));

        let elf_err = build_static_elf64(
            words,
            &[0],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .expect_err(&format!("{label}: build_static_elf64 MUST reject RVC"));
        assert!(matches!(elf_err, ElfError::InvalidBinary { .. }));

        // Defense-in-depth: even if an attacker bypasses build_static_elf64 and patches an ELF
        // image directly, QEMU with `QEMU_RISCV64_CPU_FLAGS` (`c=false`) MUST trap with SIGILL!
        let mut patched_elf = base_elf.clone();
        for (w_idx, &w) in words.iter().enumerate() {
            let off = code_file_off + w_idx * 4;
            patched_elf[off..off + 4].copy_from_slice(&w.to_le_bytes());
        }
        let elf_path = tmp_dir.join(format!("smuggle_{idx}.elf"));
        fs::write(&elf_path, &patched_elf).unwrap();
        fs::set_permissions(&elf_path, fs::Permissions::from_mode(0o700)).unwrap();

        let output = Command::new("qemu-riscv64")
            .args(["-cpu", QEMU_RISCV64_CPU_FLAGS])
            .arg(&elf_path)
            .output()
            .expect("spawn qemu-riscv64 for SIGILL verification");
        assert!(
            !output.status.success(),
            "{label}: QEMU c=false MUST NOT execute RVC payload"
        );
        // On Linux, SIGILL is signal 4 (or exit code 128+4 = 132 under some wrappers).
        let is_sigill = output.status.signal() == Some(4) || output.status.code() == Some(132);
        assert!(
            is_sigill,
            "{label}: expected SIGILL (signal 4 / code 132), got status={:?}, stderr={}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
    }

    // Valid 32-bit Zbb, RVV 1.0, and Zkr `seed` words MUST NOT be flagged as RVC!
    let cpop_x5_x6: u32 = (0x602 << 20) | (6 << 15) | (0x1 << 12) | (5 << 7) | 0x13;
    let ctz_x5_x6: u32 = (0x601 << 20) | (6 << 15) | (0x1 << 12) | (5 << 7) | 0x13;
    let vsetvli_x5_x11: u32 = (0x018 << 20) | (11 << 15) | (0x7 << 12) | (5 << 7) | 0x57;
    let seed_x10: u32 = (0x015 << 20) | (0x1 << 12) | (10 << 7) | 0x73;
    for w in [cpop_x5_x6, ctz_x5_x6, vsetvli_x5_x11, seed_x10, ret] {
        assert!(!is_compressed_rvc_word(w));
    }
    let det_bytes = encode_program_bytes(&[cpop_x5_x6, ctz_x5_x6, vsetvli_x5_x11, ret]);
    assert!(decode_program_bytes(&det_bytes).is_ok());
    let zkr_bytes = encode_program_bytes(&[cpop_x5_x6, ctz_x5_x6, vsetvli_x5_x11, seed_x10, ret]);
    assert!(decode_program_bytes(&zkr_bytes).is_err());
    assert!(decode_program_bytes_with_zkr(&zkr_bytes, true).is_ok());

    let _ = fs::remove_dir_all(&tmp_dir);
}

// ---------------------------------------------------------------------------
// 8. Audit-G C2 + H5 Regression: Refutation Cryptographic Binding
// ---------------------------------------------------------------------------

#[test]
fn audit_g_c2_refutation_rejects_mismatched_spec_bytes_behavior_id_and_lowered_spec() {
    let root = repo_root();
    let defaults_bytes = fs::read(root.join("wrela/defaults.wrela")).unwrap();
    let argmin_bytes = fs::read(root.join("specs/search_argmin.wrela")).unwrap();
    let argmin_checked = check_source(std::str::from_utf8(&argmin_bytes).unwrap(), &defaults_bytes)
        .expect("check search_argmin");
    let imp_bytes = fs::read(root.join("cas_seed/cheats/v3/impossible_spec.wrela")).unwrap();
    let imp_checked = check_source(std::str::from_utf8(&imp_bytes).unwrap(), &defaults_bytes)
        .expect("check impossible_spec");

    let cas_dir = fresh_temp_dir("c2_refute_binding");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    // Attack 1: Attempt to refute `search_argmin` using `impossible_pigeonhole`'s LoweredSpec!
    let err_spec_swap = verify_and_admit_refutation(
        &root,
        &cas,
        argmin_checked.behavior_id,
        &imp_checked.lowered,
        &argmin_bytes,
        Some("import WrelaCore.Constitution.Lift\n"),
        None,
        &[],
        None,
        None,
        kid,
    )
    .expect_err("refutation with mismatched LoweredSpec MUST fail closed");
    assert!(matches!(err_spec_swap, ComparatorError::InvalidInput(_)));

    // Attack 2: Pass `impossible_spec`'s spec_bytes + LoweredSpec under `search_argmin`'s behavior_id!
    let err_bid_swap = verify_and_admit_refutation(
        &root,
        &cas,
        argmin_checked.behavior_id,
        &imp_checked.lowered,
        &imp_bytes,
        Some("import WrelaCore.Constitution.Lift\n"),
        None,
        &[],
        None,
        None,
        kid,
    )
    .expect_err("refutation with mismatched behavior_id MUST fail closed");
    assert!(matches!(err_bid_swap, ComparatorError::InvalidInput(_)));

    // Attack 3: Pass unrolled hand-crafted LoweredSpec with `impossible_spec.wrela` bytes (mismatch)!
    let hand_spec = impossible_pigeonhole_lowered_spec();
    let err_hand_mismatch = verify_and_admit_refutation(
        &root,
        &cas,
        imp_checked.behavior_id,
        &hand_spec,
        &imp_bytes,
        Some("import WrelaCore.Constitution.Lift\n"),
        None,
        &[],
        None,
        None,
        kid,
    )
    .expect_err("hand-built LoweredSpec diverging from checked spec_bytes MUST fail closed");
    assert!(matches!(err_hand_mismatch, ComparatorError::InvalidInput(_)));

    // Attack 4: Invalid UTF-8 or broken syntax in `spec_bytes` MUST fail closed!
    let err_utf8 = verify_and_admit_refutation(
        &root,
        &cas,
        imp_checked.behavior_id,
        &imp_checked.lowered,
        &[0xff, 0xfe, 0x00],
        Some("import WrelaCore.Constitution.Lift\n"),
        None,
        &[],
        None,
        None,
        kid,
    )
    .expect_err("invalid UTF-8 spec_bytes MUST fail closed");
    assert!(matches!(err_utf8, ComparatorError::InvalidInput(_)));

    let err_parse = verify_and_admit_refutation(
        &root,
        &cas,
        imp_checked.behavior_id,
        &imp_checked.lowered,
        b"spec broken {{{",
        Some("import WrelaCore.Constitution.Lift\n"),
        None,
        &[],
        None,
        None,
        kid,
    )
    .expect_err("unparseable spec_bytes MUST fail closed");
    assert!(matches!(err_parse, ComparatorError::InvalidInput(_)));

    // H5: Public `emit_refute_challenge_lean` defensively wraps the spec term in parentheses.
    let ch = emit_refute_challenge_lean(&imp_checked.lowered).unwrap();
    assert!(ch.contains("WrelaCore.Constitution.Lift.SpecImpossible (("));

    let _ = fs::remove_dir_all(&cas_dir);
}

// ---------------------------------------------------------------------------
// 9. Audit-G C1 + H4 + L1 Regression: Lift & Refutation CAS Integrity
// ---------------------------------------------------------------------------

#[test]
fn audit_g_c1_h4_l1_lift_and_refutation_cas_hardening() {
    let root = repo_root();
    let defaults_bytes = fs::read(root.join("wrela/defaults.wrela")).unwrap();
    let spec_src = fs::read_to_string(root.join("specs/search_argmin.wrela")).unwrap();
    let checked = check_source(&spec_src, &defaults_bytes).unwrap();
    let spec_bytes = spec_src.as_bytes();
    let (bin_bytes, words) =
        read_program_file(&root.join("cas_seed/v3_proofs/bins/search_argmin_v2.bin")).unwrap();
    let cost_bound = CostBound::from_linear(3, 3, 1, 0, 2, 0, 0, 0);
    let k_names: Vec<String> = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    let src_kid = CoreKernelId::new(sha256(b"trusted_v2_epoch"));
    let dst_kid = core_kernel_identity_digest(&root).unwrap();
    let v2_ch = b"{\"v2_ch\":1}";
    let v2_pf = b"{\"v2_pf\":1}";
    let lift_ch_raw = b"{\"lift_ch\":1}";
    let lift_pf_raw = b"{\"lift_pf\":1}";
    let lift_sol_src = b"import WrelaCore.Constitution.Lift\n";

    let mk_app_receipt = |kid: CoreKernelId,
                          checker_mode: &str,
                          spec_d: Option<wrela_spec::Digest>,
                          ch_d: Option<wrela_spec::Digest>,
                          pf_d: Option<wrela_spec::Digest>,
                          deploy_id: Option<DeployId>,
                          cb: CostBound| {
        AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(checked.behavior_id),
                deploy_id,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: checker_mode.to_string(),
                sandboxed: true,
                spec_digest: spec_d,
                bin_digest: sha256(&bin_bytes),
                challenge_export_digest: ch_d,
                proof_export_digest: pf_d,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: cb,
                min_n: 1,
                representative_n: 1024,
                representative_cost: cb.eval(1024),
                code_bytes: bin_bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: k_names.clone(),
            },
            ReceiptTelemetry::now(1),
        )
    };

    let mk_lift_pair = |src: &AdmissionReceipt,
                        override_checker: Option<&str>,
                        override_spec: Option<Option<wrela_spec::Digest>>,
                        override_deploy: Option<Option<DeployId>>,
                        override_ch: Option<Option<wrela_spec::Digest>>,
                        override_pf: Option<Option<wrela_spec::Digest>>| {
        let manifest = LiftReceipt {
            schema_version: 2,
            behavior_id: checked.behavior_id,
            source_receipt_id: src.receipt_id,
            source_core_kernel_id: src.body.core_kernel_id,
            source_target_cone_id: src.body.target_cone_id,
            target_core_kernel_id: dst_kid,
            target_cone_id: TargetConeId::empty(),
            bin_digest: src.body.bin_digest,
            cost_bound: src.body.cost_bound,
            lift_challenge_export_digest: sha256(lift_ch_raw),
            lift_proof_export_digest: sha256(lift_pf_raw),
            lift_solution_source_digest: sha256(lift_sol_src),
        };
        let lift_rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::LiftAdmission,
                behavior_id: Some(checked.behavior_id),
                deploy_id: override_deploy.unwrap_or(src.body.deploy_id),
                core_kernel_id: dst_kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: override_checker
                    .unwrap_or(&src.body.checker_mode)
                    .to_string(),
                sandboxed: true,
                spec_digest: override_spec.unwrap_or(src.body.spec_digest),
                bin_digest: src.body.bin_digest,
                challenge_export_digest: override_ch
                    .unwrap_or(Some(manifest.lift_challenge_export_digest)),
                proof_export_digest: override_pf
                    .unwrap_or(Some(manifest.lift_proof_export_digest)),
                solution_source_digest: Some(manifest.digest()),
                stdlib_digest: None,
                cost_bound: src.body.cost_bound,
                min_n: src.body.min_n,
                representative_n: src.body.representative_n,
                representative_cost: src.body.representative_cost,
                code_bytes: src.body.code_bytes,
                composition_style: src.body.composition_style,
                niche: src.body.niche,
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: k_names.clone(),
            },
            ReceiptTelemetry::now(1),
        );
        (lift_rcpt, manifest)
    };

    // 9a. Unanchored AppAdmission receipt (planted in receipts/ + objects/ without App/Archive head) MUST be rejected!
    {
        let cas_dir = fresh_temp_dir("c1_unanchored");
        let cas = CasStore::new(&cas_dir);
        let anchored = mk_app_receipt(
            src_kid,
            "root",
            Some(sha256(spec_bytes)),
            Some(sha256(v2_ch)),
            Some(sha256(v2_pf)),
            Some(checked.deploy_id),
            cost_bound,
        );
        cas.admit_verified_app(&anchored, &[&bin_bytes, spec_bytes, v2_ch, v2_pf], false, false)
            .unwrap();

        let rogue_ch = b"{\"rogue_ch\":2}";
        let unanchored = mk_app_receipt(
            src_kid,
            "root",
            Some(sha256(spec_bytes)),
            Some(sha256(rogue_ch)),
            Some(sha256(v2_pf)),
            Some(checked.deploy_id),
            cost_bound,
        );
        let _ = cas.put_verified_object(rogue_ch).unwrap();
        let _ = cas.put_verified_receipt(&unanchored).unwrap();

        let (lift_rcpt, manifest) = mk_lift_pair(&unanchored, None, None, None, None, None);
        assert!(
            cas.admit_verified_lift(
                &lift_rcpt,
                &manifest,
                &[lift_ch_raw, lift_pf_raw, lift_sol_src],
                "unanchored attack",
            )
            .is_err(),
            "admit_verified_lift MUST reject unanchored source receipt"
        );
        assert!(
            verify_and_lift_receipt_with_trusted_epochs(
                &root,
                &cas,
                unanchored.receipt_id,
                checked.behavior_id,
                &checked.lowered,
                &[src_kid],
                dst_kid,
            )
            .is_err(),
            "verify_and_lift_receipt_with_trusted_epochs MUST reject unanchored source receipt"
        );
        let _ = fs::remove_dir_all(&cas_dir);
    }

    // 9b. Missing required digests (`spec_digest`, `challenge_export_digest`, `proof_export_digest`) MUST be rejected!
    for missing_case in 0..3 {
        let cas_dir = fresh_temp_dir(&format!("c1_missing_dig_{missing_case}"));
        let cas = CasStore::new(&cas_dir);
        let src = mk_app_receipt(
            src_kid,
            "root",
            if missing_case == 0 {
                None
            } else {
                Some(sha256(spec_bytes))
            },
            if missing_case == 1 {
                None
            } else {
                Some(sha256(v2_ch))
            },
            if missing_case == 2 {
                None
            } else {
                Some(sha256(v2_pf))
            },
            Some(checked.deploy_id),
            cost_bound,
        );
        cas.admit_verified_app(&src, &[&bin_bytes, spec_bytes, v2_ch, v2_pf], false, false)
            .unwrap();
        let (lift_rcpt, manifest) = mk_lift_pair(&src, None, None, None, None, None);
        assert!(
            cas.admit_verified_lift(
                &lift_rcpt,
                &manifest,
                &[lift_ch_raw, lift_pf_raw, lift_sol_src],
                "missing digest attack",
            )
            .is_err()
        );
        assert!(
            verify_and_lift_receipt_with_trusted_epochs(
                &root,
                &cas,
                src.receipt_id,
                checked.behavior_id,
                &checked.lowered,
                &[src_kid],
                dst_kid,
            )
            .is_err()
        );
        let _ = fs::remove_dir_all(&cas_dir);
    }

    // 9c. `verify_and_lift_receipt_with_trusted_epochs` rejects mismatched spec, deploy_id, or over-budget cost_bound!
    {
        let cas_dir = fresh_temp_dir("c1_spec_budget_check");
        let cas = CasStore::new(&cas_dir);
        let bad_deploy = DeployId::new(sha256(b"wrong_deploy_id"));
        let src_bad_deploy = mk_app_receipt(
            src_kid,
            "root",
            Some(sha256(spec_bytes)),
            Some(sha256(v2_ch)),
            Some(sha256(v2_pf)),
            Some(bad_deploy),
            cost_bound,
        );
        cas.admit_verified_app(
            &src_bad_deploy,
            &[&bin_bytes, spec_bytes, v2_ch, v2_pf],
            false,
            false,
        )
        .unwrap();
        assert!(
            verify_and_lift_receipt_with_trusted_epochs(
                &root,
                &cas,
                src_bad_deploy.receipt_id,
                checked.behavior_id,
                &checked.lowered,
                &[src_kid],
                dst_kid,
            )
            .is_err(),
            "deploy_id mismatch MUST be rejected"
        );

        let over_budget = CostBound::from_linear(1_000_000, 1_000_000, 0, 0, 0, 0, 0, 0);
        let cas_dir2 = fresh_temp_dir("c1_over_budget");
        let cas2 = CasStore::new(&cas_dir2);
        let src_over = mk_app_receipt(
            src_kid,
            "root",
            Some(sha256(spec_bytes)),
            Some(sha256(v2_ch)),
            Some(sha256(v2_pf)),
            Some(checked.deploy_id),
            over_budget,
        );
        cas2.admit_verified_app(
            &src_over,
            &[&bin_bytes, spec_bytes, v2_ch, v2_pf],
            false,
            false,
        )
        .unwrap();
        assert!(
            verify_and_lift_receipt_with_trusted_epochs(
                &root,
                &cas2,
                src_over.receipt_id,
                checked.behavior_id,
                &checked.lowered,
                &[src_kid],
                dst_kid,
            )
            .is_err(),
            "over-budget cost_bound MUST be rejected"
        );
        // Also wrong LoweredSpec supplied to valid source receipt MUST fail!
        let imp_spec = impossible_pigeonhole_lowered_spec();
        assert!(
            verify_and_lift_receipt_with_trusted_epochs(
                &root,
                &cas2,
                src_over.receipt_id,
                checked.behavior_id,
                &imp_spec,
                &[src_kid],
                dst_kid,
            )
            .is_err()
        );
        let _ = fs::remove_dir_all(&cas_dir);
        let _ = fs::remove_dir_all(&cas_dir2);
    }

    // 9d. `checker_mode` laundering blocked; verified K1 checker preserved across lift & recovery!
    {
        let cas_dir = fresh_temp_dir("c1_checker_mode_k1");
        let cas = CasStore::new(&cas_dir);

        // Admit a verified Stage-2 K1 checker bound to `src_kid`.
        let k1_bin = encode_program_bytes(&[0x0000_0513, 0x0000_8067]);
        let k1_digest = sha256(&k1_bin);
        let k1_ch = b"{\"in\":1}\n";
        let k1_pf = b"{\"in\":2}\n";
        let k1_rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::CheckerAdmission,
                behavior_id: None,
                deploy_id: None,
                core_kernel_id: src_kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: k1_digest,
                challenge_export_digest: Some(sha256(k1_ch)),
                proof_export_digest: Some(sha256(k1_pf)),
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::zero(),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec::default(),
                code_bytes: k1_bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&[0x0000_0513, 0x0000_8067], false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: k_names.clone(),
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_checker(&k1_rcpt, &[&k1_bin, k1_ch, k1_pf])
            .unwrap();

        let k1_mode = format!("k1:{k1_digest}");
        let k1_src = mk_app_receipt(
            src_kid,
            &k1_mode,
            Some(sha256(spec_bytes)),
            Some(sha256(v2_ch)),
            Some(sha256(v2_pf)),
            Some(checked.deploy_id),
            cost_bound,
        );
        cas.admit_verified_app(&k1_src, &[&bin_bytes, spec_bytes, v2_ch, v2_pf], false, false)
            .unwrap();

        // Attempting to launder `k1:<hex>` source into a `"root"` LiftAdmission MUST fail!
        let (laundered_rcpt, laundered_man) =
            mk_lift_pair(&k1_src, Some("root"), None, None, None, None);
        assert!(
            cas.admit_verified_lift(
                &laundered_rcpt,
                &laundered_man,
                &[lift_ch_raw, lift_pf_raw, lift_sol_src],
                "launder k1 to root",
            )
            .is_err(),
            "k1 -> root checker_mode laundering MUST be rejected"
        );

        // Divergent manifest/receipt fields (challenge, proof, spec, deploy_id) MUST fail!
        let wrong_dig = sha256(b"wrong_digest");
        for (rcpt_bad, man_bad) in [
            mk_lift_pair(&k1_src, None, Some(Some(wrong_dig)), None, None, None),
            mk_lift_pair(
                &k1_src,
                None,
                None,
                Some(Some(DeployId::new(wrong_dig))),
                None,
                None,
            ),
            mk_lift_pair(&k1_src, None, None, None, Some(Some(wrong_dig)), None),
            mk_lift_pair(&k1_src, None, None, None, None, Some(Some(wrong_dig))),
        ] {
            assert!(
                cas.admit_verified_lift(
                    &rcpt_bad,
                    &man_bad,
                    &[lift_ch_raw, lift_pf_raw, lift_sol_src],
                    "divergent lift metadata",
                )
                .is_err()
            );
        }

        // Preserving `checker_mode = k1:<hex>` succeeds cleanly, verifies, and recovers!
        let (good_lift_rcpt, good_man) = mk_lift_pair(&k1_src, None, None, None, None, None);
        let out = cas
            .admit_verified_lift(
                &good_lift_rcpt,
                &good_man,
                &[lift_ch_raw, lift_pf_raw, lift_sol_src],
                "valid k1 lift",
            )
            .expect("valid k1-preserving lift admission must succeed");
        let verified = cas
            .verify_lift_head(checked.behavior_id, Some(dst_kid), None)
            .unwrap();
        assert_eq!(verified.receipt.body.checker_mode, k1_mode);

        // Corrupting a source referenced blob (v2 proof export) fails verify_lift_head & recover_lift_head!
        let pf_path = cas.object_path(sha256(v2_pf));
        let orig_pf = fs::read(&pf_path).unwrap();
        fs::write(&pf_path, b"TAMPERED_V2_PROOF").unwrap();
        assert!(matches!(
            cas.verify_lift_head(checked.behavior_id, Some(dst_kid), None),
            Err(CasError::CorruptObject { .. })
        ));
        fs::write(&pf_path, &orig_pf).unwrap();

        // Non-canonical LiftReceipt manifest JSON (extra whitespace/field -> `lift_manifest.digest() != manifest_digest`)
        // MUST be rejected by `verify_lift_head`!
        {
            let noncanon_bytes = format!("{} ", good_man.to_json().to_canonical_string()).into_bytes();
            let noncanon_dig = cas.put_verified_object(&noncanon_bytes).unwrap();
            assert_ne!(noncanon_dig, good_man.digest());
            let mut noncanon_body = good_lift_rcpt.body.clone();
            noncanon_body.solution_source_digest = Some(noncanon_dig);
            let noncanon_rcpt = AdmissionReceipt::new(noncanon_body, ReceiptTelemetry::now(1));
            assert!(
                cas.admit_verified_lift(
                    &noncanon_rcpt,
                    &good_man,
                    &[lift_ch_raw, lift_pf_raw, lift_sol_src],
                    "noncanon manifest",
                )
                .is_err(),
                "non-canonical manifest digest mismatch MUST fail admit_verified_lift"
            );
        }

        // Unregistered/bogus `checker_mode` on source receipt MUST be rejected!
        {
            let bad_cas_dir = fresh_temp_dir("c1_bogus_checker");
            let bad_cas = CasStore::new(&bad_cas_dir);
            let bogus_mode = format!("k1:{}", sha256(b"unregistered_k1_checker"));
            let bogus_src = mk_app_receipt(
                src_kid,
                &bogus_mode,
                Some(sha256(spec_bytes)),
                Some(sha256(v2_ch)),
                Some(sha256(v2_pf)),
                Some(checked.deploy_id),
                cost_bound,
            );
            let _ = bad_cas.put_verified_object(&bin_bytes).unwrap();
            let _ = bad_cas.put_verified_object(spec_bytes).unwrap();
            let _ = bad_cas.put_verified_object(v2_ch).unwrap();
            let _ = bad_cas.put_verified_object(v2_pf).unwrap();
            let _ = bad_cas.put_verified_receipt(&bogus_src).unwrap();
            let (bad_lift, bad_man) = mk_lift_pair(&bogus_src, None, None, None, None, None);
            assert!(
                bad_cas
                    .admit_verified_lift(
                        &bad_lift,
                        &bad_man,
                        &[lift_ch_raw, lift_pf_raw, lift_sol_src],
                        "unverified k1 checker",
                    )
                    .is_err()
            );
            let _ = fs::remove_dir_all(&bad_cas_dir);
        }

        // Corrupting existing Lift InstallRecord chain makes subsequent admit_verified_lift fail closed (L1)!
        let rec_path = cas.object_path(out.record_digest);
        let orig_rec = fs::read(&rec_path).unwrap();
        fs::write(&rec_path, b"CORRUPT_INSTALL_RECORD").unwrap();
        assert!(
            cas.admit_verified_lift(
                &good_lift_rcpt,
                &good_man,
                &[lift_ch_raw, lift_pf_raw, lift_sol_src],
                "chain onto corrupt prev",
            )
            .is_err(),
            "L1: admit_verified_lift MUST verify existing install chain before chaining prev"
        );
        fs::write(&rec_path, &orig_rec).unwrap();

        let _ = fs::remove_dir_all(&cas_dir);
    }

    // 9e. L1 Refutation checks: missing spec/challenge/proof rejected, stdlib_digest verified, corrupt prev rejected!
    {
        let cas_dir = fresh_temp_dir("l1_refutation_checks");
        let cas = CasStore::new(&cas_dir);
        let bid = BehaviorId::new(sha256(b"l1_refute_bid"));
        let stdlib_blob = b"{\"stdlib_ref\":1}";
        let mk_ref = |spec_d, ch_d, pf_d, std_d| {
            AdmissionReceipt::new(
                ReceiptBody {
                    schema_version: 3,
                    kind: ReceiptKind::RefutationAdmission,
                    behavior_id: Some(bid),
                    deploy_id: None,
                    core_kernel_id: dst_kid,
                    target_cone_id: TargetConeId::empty(),
                    target_modules: Vec::new(),
                    checker_mode: "root".to_string(),
                    sandboxed: true,
                    spec_digest: spec_d,
                    bin_digest: sha256(spec_bytes),
                    challenge_export_digest: ch_d,
                    proof_export_digest: pf_d,
                    solution_source_digest: None,
                    stdlib_digest: std_d,
                    cost_bound: CostBound::zero(),
                    min_n: 1,
                    representative_n: 1,
                    representative_cost: CostVec::default(),
                    code_bytes: spec_bytes.len() as u64,
                    composition_style: CompositionStyle::Standalone,
                    niche: classify_rv64_niche(&[0x0000_8067], false, CompositionStyle::Standalone),
                    kernels_ok: 6,
                    kernels_total: 6,
                    kernel_names: k_names.clone(),
                },
                ReceiptTelemetry::now(1),
            )
        };
        let blobs: [&[u8]; 4] = [spec_bytes, lift_ch_raw, lift_pf_raw, stdlib_blob];
        for bad_ref in [
            mk_ref(None, Some(sha256(lift_ch_raw)), Some(sha256(lift_pf_raw)), None),
            mk_ref(Some(sha256(spec_bytes)), None, Some(sha256(lift_pf_raw)), None),
            mk_ref(Some(sha256(spec_bytes)), Some(sha256(lift_ch_raw)), None, None),
        ] {
            assert!(
                cas.admit_verified_refutation(&bad_ref, &blobs, "missing required refutation digest")
                    .is_err()
            );
        }

        let good_ref = mk_ref(
            Some(sha256(spec_bytes)),
            Some(sha256(lift_ch_raw)),
            Some(sha256(lift_pf_raw)),
            Some(sha256(stdlib_blob)),
        );
        let out = cas
            .admit_verified_refutation(&good_ref, &blobs, "valid refutation with stdlib")
            .unwrap();
        assert!(cas.verify_refutation_head(bid, Some(dst_kid), None).is_ok());

        // Corrupting `stdlib_digest` object MUST be detected by `verify_refutation_head`!
        let std_path = cas.object_path(sha256(stdlib_blob));
        let orig_std = fs::read(&std_path).unwrap();
        fs::write(&std_path, b"CORRUPT_STDLIB").unwrap();
        assert!(matches!(
            cas.verify_refutation_head(bid, Some(dst_kid), None),
            Err(CasError::CorruptObject { .. })
        ));
        fs::write(&std_path, &orig_std).unwrap();

        // Corrupting existing refutation InstallRecord MUST fail closed before chaining `prev`!
        let rec_path = cas.object_path(out.record_digest);
        fs::write(&rec_path, b"CORRUPT_REFUTE_REC").unwrap();
        assert!(
            cas.admit_verified_refutation(&good_ref, &blobs, "chain onto corrupt prev")
                .is_err()
        );
        let _ = fs::remove_dir_all(&cas_dir);
    }
}

// ---------------------------------------------------------------------------
// 10. Audit-G M4 Regression: `wrela_lift_oleans_fresh` Walks All WrelaCore/**/*.lean
// ---------------------------------------------------------------------------

#[test]
fn audit_g_m4_wrela_lift_oleans_fresh_walks_all_sources_excluding_diff_runner() {
    let dir = fresh_temp_dir("m4_lift_fresh");
    let olean_root = dir.join(".lake/build/lib/lean");
    fs::create_dir_all(dir.join("lean/core/WrelaCore/Constitution")).unwrap();
    fs::create_dir_all(dir.join("lean/core/WrelaCore/Core")).unwrap();
    fs::create_dir_all(dir.join("lean/targets/WrelaTargets/Isa")).unwrap();
    fs::create_dir_all(dir.join("lean/ci/WrelaCI")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaCore/Constitution")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaCore/Core")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaTargets/Isa")).unwrap();

    fs::write(dir.join("lean/core/WrelaCore.lean"), b"import WrelaCore.Constitution.Bridge\n").unwrap();
    fs::write(dir.join("lakefile.toml"), b"name = \"wrela\"\n").unwrap();
    fs::write(dir.join("lake-manifest.json"), b"{}\n").unwrap();
    fs::write(dir.join("lean-toolchain"), b"leanprover/lean4:v4.37.1\n").unwrap();
    fs::write(dir.join("lean/core/WrelaCore/Constitution/Bridge.lean"), b"-- bridge\n").unwrap();
    fs::write(
        dir.join("lean/core/WrelaCore/Constitution/Lift.lean"),
        b"import WrelaCore.Constitution.Bridge\nimport WrelaCore.Core.DataAndStreams\n",
    )
    .unwrap();
    fs::write(dir.join("lean/core/WrelaCore/Core/DataAndStreams.lean"), b"-- core\n").unwrap();
    fs::write(dir.join("lean/ci/WrelaCI/DiffRunner.lean"), b"-- diff runner\n").unwrap();
    fs::write(dir.join("lean/targets/WrelaTargets/Isa/Quantum.lean"), b"-- unrelated exotic\n").unwrap();

    for o in [
        "WrelaCore.olean",
        "WrelaCore/Constitution/Bridge.olean",
        "WrelaCore/Constitution/Lift.olean",
        "WrelaCore/Core/DataAndStreams.olean",
    ] {
        fs::write(olean_root.join(o), b"olean").unwrap();
    }
    // Without cryptographic SHA-256 manifest -> NOT fresh!
    assert!(!wrela_lift_oleans_fresh(&dir));
    record_trusted_olean_manifest(&dir, &OleanTarget::Lift).unwrap();
    assert!(wrela_lift_oleans_fresh(&dir));

    // Touching excluded `lean/ci/WrelaCI/DiffRunner.lean` or unimported target `Quantum.lean` MUST NOT invalidate freshness!
    fs::write(dir.join("lean/ci/WrelaCI/DiffRunner.lean"), b"-- modified diff runner\n").unwrap();
    fs::write(dir.join("lean/targets/WrelaTargets/Isa/Quantum.lean"), b"-- modified quantum\n").unwrap();
    assert!(wrela_lift_oleans_fresh(&dir));

    // Modifying a transitive dependency (`lean/core/WrelaCore/Core/DataAndStreams.lean`) MUST invalidate freshness!
    fs::write(dir.join("lean/core/WrelaCore/Core/DataAndStreams.lean"), b"-- modified core\n").unwrap();
    assert!(
        !wrela_lift_oleans_fresh(&dir),
        "modifying transitive dependency MUST invalidate Lift cryptographic manifest"
    );

    // Re-recording trusted manifest after rebuild restores freshness.
    fs::write(olean_root.join("WrelaCore/Core/DataAndStreams.olean"), b"olean2").unwrap();
    fs::write(olean_root.join("WrelaCore/Constitution/Lift.olean"), b"olean2").unwrap();
    record_trusted_olean_manifest(&dir, &OleanTarget::Lift).unwrap();
    assert!(wrela_lift_oleans_fresh(&dir));

    // P0 §1.4: Poisoning `Lift.olean` (even with newer mtime!) MUST invalidate freshness!
    std::thread::sleep(std::time::Duration::from_millis(20));
    fs::write(olean_root.join("WrelaCore/Constitution/Lift.olean"), b"POISONED").unwrap();
    assert!(
        !wrela_lift_oleans_fresh(&dir),
        "P0 §1.4: poisoned Lift.olean with bumped mtime MUST fail SHA-256 manifest verification"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 11. Audit-G H1, H2, H3, M1, L2 + Audit-E L-3 Regression (`policy.rs`)
// ---------------------------------------------------------------------------

#[test]
fn audit_g_h1_h2_h3_m1_l2_and_audit_e_l3_policy_hardening() {
    // M1: `ln_ratio_nano(u128::MAX, 3)` must NOT suffer saturating_mul(2) off-by-ln(2)!
    let ln_max_3 = ln_ratio_nano(u128::MAX, 3).unwrap();
    assert!(
        (ln_max_3 - 87_624_226_823).abs() <= 2,
        "M1: expected ln(u128::MAX / 3) * 10^9 == 87_624_226_823 +/- 2, got {ln_max_3}"
    );
    let ln_max_1 = ln_ratio_nano(u128::MAX, 1).unwrap();
    assert!(
        (ln_max_1 - 88_722_839_112).abs() <= 2,
        "M1: expected ln(u128::MAX) * 10^9 == 88_722_839_112 +/- 2, got {ln_max_1}"
    );

    // H1: `empirical_bernstein_interval` & `hoeffding_interval` compute bounds in full `i128`!
    let eb = empirical_bernstein_interval(i64::MIN, 0, 30, u64::MAX, ConfidenceLevel::Confidence999)
        .expect("empirical_bernstein_interval must succeed");
    assert_eq!(eb.lower_scaled, i64::MIN);
    assert_eq!(
        eb.upper_scaled, 3_086_829_386_040_108_629,
        "H1: upper_scaled must be +3_086_829_386_040_108_629, NEVER -1!"
    );

    // L2 + H1: `hoeffding_interval` handles `range_width > 6.69e15` up to `u64::MAX` cleanly!
    let h_large = hoeffding_interval(0, 100, 10_000_000_000_000_000, ConfidenceLevel::Confidence999)
        .expect("L2: Hoeffding with range_width=1e16 must not overflow u128");
    // Expected: ceil(1e16 * sqrt(7_600_903 / 200_000_000)) = ceil(1e16 * 0.19494746728...) = 1_949_474_672_828_555
    assert_eq!(h_large.half_width_scaled, 1_949_474_672_828_555);
    assert_eq!(h_large.lower_scaled, -1_949_474_672_828_555);
    assert_eq!(h_large.upper_scaled, 1_949_474_672_828_555);

    let h_sat = hoeffding_interval(i64::MIN, 1, u64::MAX, ConfidenceLevel::Confidence999)
        .expect("H1+L2: Hoeffding with half_u128 > u64::MAX must saturate safely");
    assert_eq!(h_sat.lower_scaled, i64::MIN);
    assert_eq!(h_sat.upper_scaled, i64::MAX);

    let h_neg_mean = hoeffding_interval(i64::MIN, 2, u64::MAX, ConfidenceLevel::Confidence95)
        .expect("H1+L2: Hoeffding with i64::MIN mean and large range_width must not clamp to -1");
    assert!(
        h_neg_mean.upper_scaled > 0,
        "H1: Hoeffding upper_scaled must be positive, got {}",
        h_neg_mean.upper_scaled
    );

    // H2 (SPRT precision): Both Audit-G counterexamples MUST return ContinueSampling (NOT false AcceptH1)!
    let sprt_ce1 = wald_sprt_bernoulli(2510, 3614, 490_406, 491_406, 50_000, 50_000).unwrap();
    assert_eq!(
        sprt_ce1.verdict,
        SprtVerdict::ContinueSampling,
        "H2 counterexample #1 must NOT falsely AcceptH1: {sprt_ce1:?}"
    );
    let sprt_ce2 =
        wald_sprt_bernoulli(5_736_110, 10_000_000, 500_075, 500_076, 50_000, 50_000).unwrap();
    assert_eq!(
        sprt_ce2.verdict,
        SprtVerdict::ContinueSampling,
        "H2 counterexample #2 must NOT falsely AcceptH1: {sprt_ce2:?}"
    );

    // H2 (SPRT pre-specified H1): `evaluate_binomial_promotion` must NOT use candidate data for `p1`!
    let mut sprt_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Maximize,
        ConfidenceLevel::Confidence99,
        100,
    );
    sprt_cfg.min_effect_margin = 50_000;
    let base_ref = BinomialEvalSample::held_out_only(140, 200);
    let cand_a = BinomialEvalSample::held_out_only(185, 200);
    let cand_b = BinomialEvalSample::held_out_only(190, 200);
    let dec_a = evaluate_binomial_promotion(&cand_a, &base_ref, &sprt_cfg).unwrap();
    let dec_b = evaluate_binomial_promotion(&cand_b, &base_ref, &sprt_cfg).unwrap();
    assert!(dec_a.accepted && dec_b.accepted);
    // Exact check: `dec_a.sprt` and `dec_b.sprt` MUST match standalone `wald_sprt_bernoulli`
    // using the SAME pre-specified `p0 = base_ci.upper_ppm` and `p1 = p0 + 50_000` (independent of cand_ci)!
    let p0_expected = dec_a.baseline_ci.upper_ppm;
    let p1_expected = p0_expected + 50_000;
    let expected_sprt_a =
        wald_sprt_bernoulli(185, 200, p0_expected, p1_expected, 10_000, 10_000).unwrap();
    let expected_sprt_b =
        wald_sprt_bernoulli(190, 200, p0_expected, p1_expected, 10_000, 10_000).unwrap();
    assert_eq!(dec_a.sprt.unwrap(), expected_sprt_a);
    assert_eq!(dec_b.sprt.unwrap(), expected_sprt_b);

    // H3: Anti-Goodharting cross-split leakage, held-out dataset mismatch, and range_width mismatch!
    let h1 = sha256(b"held_split_1");
    let h2 = sha256(b"held_split_2");
    let t1 = sha256(b"train_split_1");
    let bin_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Maximize,
        ConfidenceLevel::Confidence99,
        100,
    );
    let base_h1 = BinomialEvalSample {
        held_out_successes: 140,
        held_out_trials: 200,
        held_out_dataset_digest: Some(h1),
        train_successes: Some(140),
        train_trials: Some(200),
        train_dataset_digest: Some(t1),
    };
    // Mismatched held_out_dataset_digest (Some(h2) vs Some(h1), and None vs Some(h1)) -> REJECTED!
    for bad_held in [Some(h2), None] {
        let cand_mis = BinomialEvalSample {
            held_out_successes: 190,
            held_out_trials: 200,
            held_out_dataset_digest: bad_held,
            train_successes: Some(190),
            train_trials: Some(200),
            train_dataset_digest: Some(t1),
        };
        let dec = evaluate_binomial_promotion(&cand_mis, &base_h1, &bin_cfg).unwrap();
        assert!(!dec.accepted);
        assert!(matches!(
            dec.rejection,
            Some(StatisticalRejectionReason::HeldOutDatasetMismatch { .. })
        ));
    }
    // Cross-split leakage: `cand_held == base_train` AND `base_held == cand_train` -> REJECTED!
    let cand_cross1 = BinomialEvalSample {
        held_out_successes: 190,
        held_out_trials: 200,
        held_out_dataset_digest: Some(t1),
        train_successes: None,
        train_trials: None,
        train_dataset_digest: None,
    };
    let dec_cross1 = evaluate_binomial_promotion(&cand_cross1, &base_h1, &bin_cfg).unwrap();
    assert_eq!(
        dec_cross1.rejection,
        Some(StatisticalRejectionReason::TrainHeldOutLeakage)
    );
    let cand_cross2 = BinomialEvalSample {
        held_out_successes: 190,
        held_out_trials: 200,
        held_out_dataset_digest: Some(h1),
        train_successes: Some(190),
        train_trials: Some(200),
        train_dataset_digest: Some(h1),
    };
    let base_no_train = BinomialEvalSample {
        held_out_successes: 140,
        held_out_trials: 200,
        held_out_dataset_digest: Some(h1),
        train_successes: None,
        train_trials: None,
        train_dataset_digest: None,
    };
    let dec_cross2 = evaluate_binomial_promotion(&cand_cross2, &base_no_train, &bin_cfg).unwrap();
    assert_eq!(
        dec_cross2.rejection,
        Some(StatisticalRejectionReason::TrainHeldOutLeakage)
    );

    // Scalar metric: held-out dataset mismatch, cross-split leakage, AND range_width mismatch!
    let metric_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Minimize,
        ConfidenceLevel::Confidence99,
        100,
    );
    let base_m = ScalarMetricSample {
        held_out_mean_scaled: 1800,
        held_out_variance_scaled: Some(10_000),
        held_out_trials: 400,
        range_width_scaled: 5000,
        held_out_dataset_digest: Some(h1),
        train_mean_scaled: Some(1800),
        train_dataset_digest: Some(t1),
    };
    let cand_m_range = ScalarMetricSample {
        held_out_mean_scaled: 1200,
        held_out_variance_scaled: Some(10_000),
        held_out_trials: 400,
        range_width_scaled: 2000, // mismatched range width!
        held_out_dataset_digest: Some(h1),
        train_mean_scaled: Some(1200),
        train_dataset_digest: Some(t1),
    };
    let dec_range = evaluate_metric_promotion(&cand_m_range, &base_m, &metric_cfg).unwrap();
    assert!(!dec_range.accepted);
    assert_eq!(
        dec_range.rejection,
        Some(StatisticalRejectionReason::RangeWidthMismatch {
            candidate_range_width: 2000,
            baseline_range_width: 5000,
        })
    );
    let cand_m_ds = ScalarMetricSample {
        range_width_scaled: 5000,
        held_out_dataset_digest: Some(h2),
        ..cand_m_range
    };
    let dec_ds = evaluate_metric_promotion(&cand_m_ds, &base_m, &metric_cfg).unwrap();
    assert!(matches!(
        dec_ds.rejection,
        Some(StatisticalRejectionReason::HeldOutDatasetMismatch { .. })
    ));
    let cand_m_cross = ScalarMetricSample {
        range_width_scaled: 5000,
        held_out_dataset_digest: Some(t1),
        train_dataset_digest: None,
        ..cand_m_range
    };
    let dec_m_cross = evaluate_metric_promotion(&cand_m_cross, &base_m, &metric_cfg).unwrap();
    assert_eq!(
        dec_m_cross.rejection,
        Some(StatisticalRejectionReason::TrainHeldOutLeakage)
    );

    // Audit-E L-3: `IsaProfile` Zbb (`clz`/`ctz`/`cpop`/`minu`/`maxu`) and RVV detection!
    let ret: u32 = 0x0000_8067;
    let clz: u32 = (0x600 << 20) | (5 << 15) | (0x1 << 12) | (10 << 7) | 0x13;
    let ctz: u32 = (0x601 << 20) | (5 << 15) | (0x1 << 12) | (10 << 7) | 0x13;
    let cpop: u32 = (0x602 << 20) | (5 << 15) | (0x1 << 12) | (10 << 7) | 0x13;
    let minu: u32 = (0x05 << 25) | (6 << 20) | (5 << 15) | (0x5 << 12) | (10 << 7) | 0x33;
    let maxu: u32 = (0x05 << 25) | (6 << 20) | (5 << 15) | (0x7 << 12) | (10 << 7) | 0x33;
    let mul: u32 = (0x01 << 25) | (6 << 20) | (5 << 15) | (10 << 7) | 0x33;

    for zbb_word in [clz, ctz, cpop, minu, maxu] {
        let niche = classify_rv64_niche(&[zbb_word, ret], false, CompositionStyle::Standalone);
        assert_eq!(niche.isa_profile, IsaProfile::Rv64IZbb);
        let niche_dead = classify_rv64_niche(&[ret, zbb_word], false, CompositionStyle::Standalone);
        assert_eq!(
            niche_dead.isa_profile,
            IsaProfile::Rv64I,
            "unreachable Zbb after ret must not trigger Rv64IZbb"
        );
        let niche_mz = classify_rv64_niche(&[mul, zbb_word, ret], false, CompositionStyle::Standalone);
        assert_eq!(niche_mz.isa_profile, IsaProfile::Rv64IMZbb);
    }
    for prof in [
        IsaProfile::Rv64I,
        IsaProfile::Rv64IM,
        IsaProfile::Rv64IZbb,
        IsaProfile::Rv64IMZbb,
        IsaProfile::Rv64IMV,
    ] {
        assert_eq!(IsaProfile::parse(prof.as_str()).unwrap(), prof);
    }
}

// ---------------------------------------------------------------------------
// 12. Audit-G M2 + M3 + L3 Regression (`intent.rs`)
// ---------------------------------------------------------------------------

#[test]
fn audit_g_m2_m3_l3_intent_parser_and_runner_hardening() {
    let root = repo_root();

    // M3a: Malformed unquoted JSON number tokens MUST be left unquoted and rejected by `parse_intent_json`!
    for bad_json in [
        r#"{"a": -}"#,
        r#"{"a": 1e+}"#,
        r#"{"a": 1e-}"#,
        r#"{"a": 1e}"#,
        r#"{"a": 01}"#,
        r#"{"a": -01}"#,
        r#"{"a": 1.}"#,
        r#"{"a": 1.2.3}"#,
        r#"{"a": 01.5}"#,
    ] {
        assert!(
            parse_intent_json(bad_json).is_err(),
            "M3: malformed JSON number token MUST be rejected: {bad_json}"
        );
    }
    // Valid RFC 8259 decimals & scientific numbers parse cleanly!
    let good_json =
        parse_intent_json(r#"{"a": 1210.06, "b": 1e-05, "c": -5e-04, "d": 0, "e": -0}"#)
            .expect("valid RFC 8259 JSON numbers must parse");
    assert_eq!(good_json.get("a").and_then(JsonValue::as_str), Some("1210.06"));
    assert_eq!(good_json.get("b").and_then(JsonValue::as_str), Some("1e-05"));
    assert_eq!(good_json.get("c").and_then(JsonValue::as_str), Some("-5e-04"));

    // M3b: `parse_scaled_decimal_i64` saturates negative overflow to `i64::MIN`, parses scientific
    //      notation in exact integer arithmetic, and rejects non-numeric strings!
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Int(i64::MIN)), 3).unwrap(),
        i64::MIN
    );
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Int(i64::MAX)), 3).unwrap(),
        i64::MAX
    );
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Str("-999999999999999999999".into())), 3)
            .unwrap(),
        i64::MIN
    );
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Str("1e-05".into())), 5).unwrap(),
        1
    );
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Str("1e-05".into())), 6).unwrap(),
        10
    );
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Str("5e-04".into())), 4).unwrap(),
        5
    );
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Str("5e-04".into())), 5).unwrap(),
        50
    );
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Str("-2.5E-02".into())), 3).unwrap(),
        -25
    );
    assert_eq!(
        parse_scaled_decimal_i64(Some(&JsonValue::Str("1.5e2".into())), 2).unwrap(),
        15_000
    );
    for bad_dec in ["abc.25", "", "1e", "1.2.3", ".", "--1"] {
        assert!(
            parse_scaled_decimal_i64(Some(&JsonValue::Str(bad_dec.into())), 3).is_err(),
            "M3: non-numeric decimal '{bad_dec}' MUST return Err"
        );
    }

    // M2a: Fail-closed report parsing: missing `ok`, wrong `tool`, or missing required arrays MUST fail!
    let imply_missing_ok = parse_intent_json(
        r#"{"tool":"wrela_intent_solver","mode":"imply","spec_path":"x","implications":[],"topology_checks":[],"impossibilities":[],"cost_breakdown":[]}"#,
    )
    .unwrap();
    assert!(parse_imply_report(imply_missing_ok).is_err());

    let imply_missing_arr = parse_intent_json(
        r#"{"tool":"wrela_intent_solver","mode":"imply","spec_path":"x","ok":true,"implications":[],"topology_checks":[],"impossibilities":[]}"#,
    )
    .unwrap();
    assert!(parse_imply_report(imply_missing_arr).is_err());

    let lint_missing_ok = parse_intent_json(
        r#"{"tool":"wrela_intent_solver","mode":"lint","spec_path":"x","unsat_cores":[],"reachability":[],"garden_of_eden":[],"vacuity_issues":[],"lean_stubs":[]}"#,
    )
    .unwrap();
    assert!(parse_lint_spec_report(lint_missing_ok).is_err());

    let lint_missing_arr = parse_intent_json(
        r#"{"tool":"wrela_intent_solver","mode":"lint","spec_path":"x","ok":true,"unsat_cores":[],"reachability":[],"garden_of_eden":[],"vacuity_issues":[]}"#,
    )
    .unwrap();
    assert!(parse_lint_spec_report(lint_missing_arr).is_err());

    let wrong_tool = parse_intent_json(
        r#"{"tool":"evil_tool","mode":"probe","spec_path":"x","ok":true,"findings":[],"verified_guarantees":[],"boundary_witnesses":[]}"#,
    )
    .unwrap();
    assert!(parse_probe_report(wrong_tool).is_err());

    // M2b: Exit code 1 while JSON reports `"ok": true` MUST be rejected as `SolverFailed`!
    let mock_dir = fresh_temp_dir("m2_l3_intent_runner");
    let fake_py = mock_dir.join("fake_py.sh");
    fs::write(
        &fake_py,
        "#!/bin/sh\nprintf '{\"tool\":\"wrela_intent_solver\",\"mode\":\"lint\",\"spec_path\":\"x\",\"ok\":true,\"unsat_cores\":[],\"reachability\":[],\"garden_of_eden\":[],\"vacuity_issues\":[],\"lean_stubs\":[]}\\n'\nexit 1\n",
    )
    .unwrap();
    fs::set_permissions(&fake_py, fs::Permissions::from_mode(0o700)).unwrap();
    let mock_opts = IntentOptions {
        python_bin: Some(fake_py),
        scratch_root: Some(mock_dir.join(".scratch")),
        cas_root: Some(mock_dir.join(".cas")),
        ..IntentOptions::default()
    };
    let exit1_ok_err = run_lint_spec(&root, Path::new("specs/search_argmin.wrela"), &mock_opts)
        .expect_err("M2: exit code 1 with ok=true MUST fail closed");
    assert!(matches!(exit1_ok_err, IntentError::SolverFailed { exit_code: Some(1), .. }));

    // L3: Spec filename starting with `-` works cleanly because `--` precedes `&resolved_spec`!
    let dash_spec = mock_dir.join("-dash_argmin.wrela");
    fs::copy(root.join("specs/search_argmin.wrela"), &dash_spec).unwrap();
    let live_opts = IntentOptions {
        scratch_root: Some(mock_dir.join(".scratch")),
        cas_root: Some(mock_dir.join(".cas")),
        ..IntentOptions::default()
    };
    let dash_probe = run_probe(&root, &dash_spec, &live_opts)
        .expect("L3: spec file starting with '-' must parse via `--` separator");
    assert_eq!(dash_probe.meta.spec_name, "search_argmin");
    assert!(!mock_dir.join(".scratch").exists());

    let _ = fs::remove_dir_all(&mock_dir);
}

// ---------------------------------------------------------------------------
// 13. Bridge-3: `wrela_v3_semantics_oleans_fresh` + Live 6/6-Kernel Native v3
//     `SpecImpossibleExt` Refutation & Vocab-Only Fail-Closed Verification
// ---------------------------------------------------------------------------

#[test]
fn bridge3_wrela_v3_semantics_oleans_fresh_walks_all_sources_excluding_diff_runner() {
    let dir = fresh_temp_dir("bridge3_v3_fresh");
    let olean_root = dir.join(".lake/build/lib/lean");
    fs::create_dir_all(dir.join("lean/core/WrelaCore/Constitution")).unwrap();
    fs::create_dir_all(dir.join("lean/core/WrelaCore/Core")).unwrap();
    fs::create_dir_all(dir.join("lean/ci/WrelaCI")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaCore/Constitution")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaCore/Core")).unwrap();

    fs::write(dir.join("lean/core/WrelaCore.lean"), b"import WrelaCore.Constitution.Bridge\n").unwrap();
    fs::write(dir.join("lakefile.toml"), b"name = \"wrela\"\n").unwrap();
    fs::write(dir.join("lean-toolchain"), b"leanprover/lean4:v4.37.1\n").unwrap();
    fs::write(dir.join("lean/core/WrelaCore/Constitution/Bridge.lean"), b"-- bridge\n").unwrap();
    fs::write(
        dir.join("lean/core/WrelaCore/Constitution/ExtendedSpec.lean"),
        b"import WrelaCore.Constitution.Bridge\nimport WrelaCore.Core.DataAndStreams\n",
    )
    .unwrap();
    fs::write(dir.join("lean/core/WrelaCore/Core/DataAndStreams.lean"), b"-- core\n").unwrap();
    fs::write(dir.join("lean/ci/WrelaCI/DiffRunner.lean"), b"-- diff runner\n").unwrap();

    assert!(
        !wrela_v3_semantics_oleans_fresh(&dir),
        "missing ExtendedSpec.olean must not report fresh"
    );

    for o in [
        "WrelaCore.olean",
        "WrelaCore/Constitution/Bridge.olean",
        "WrelaCore/Constitution/ExtendedSpec.olean",
        "WrelaCore/Core/DataAndStreams.olean",
    ] {
        fs::write(olean_root.join(o), b"olean").unwrap();
    }
    assert!(
        !wrela_v3_semantics_oleans_fresh(&dir),
        "unmanifested .olean files must not report fresh"
    );
    record_trusted_olean_manifest(&dir, &OleanTarget::V3Semantics).unwrap();
    assert!(wrela_v3_semantics_oleans_fresh(&dir));

    // Touching excluded `lean/ci/WrelaCI/DiffRunner.lean` MUST NOT invalidate freshness!
    fs::write(dir.join("lean/ci/WrelaCI/DiffRunner.lean"), b"-- modified diff runner\n").unwrap();
    assert!(wrela_v3_semantics_oleans_fresh(&dir));

    // Modifying any transitive `lean/core/WrelaCore/**/*.lean` source MUST invalidate freshness!
    fs::write(dir.join("lean/core/WrelaCore/Core/DataAndStreams.lean"), b"-- modified core\n").unwrap();
    assert!(
        !wrela_v3_semantics_oleans_fresh(&dir),
        "modifying lean/core/WrelaCore/Core/DataAndStreams.lean MUST fail freshness check"
    );

    // Re-recording manifest restores freshness.
    fs::write(olean_root.join("WrelaCore/Core/DataAndStreams.olean"), b"olean2").unwrap();
    fs::write(
        olean_root.join("WrelaCore/Constitution/ExtendedSpec.olean"),
        b"olean2",
    )
    .unwrap();
    record_trusted_olean_manifest(&dir, &OleanTarget::V3Semantics).unwrap();
    assert!(wrela_v3_semantics_oleans_fresh(&dir));

    // Modifying `lakefile.toml` invalidates freshness.
    fs::write(dir.join("lakefile.toml"), b"name = \"wrela2\"\n").unwrap();
    assert!(!wrela_v3_semantics_oleans_fresh(&dir));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn bridge3_live_six_kernel_native_v3_refutation_and_vocab_fail_closed() {
    let root = repo_root();
    let defaults_bytes = fs::read(root.join("wrela/defaults.wrela")).expect("read defaults.wrela");
    let cas_dir = fresh_temp_dir("bridge3_v3_refute_cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    // 13a. Vocab-only library (`specs/v3/vocab_postgres.wrela`) MUST fail closed with ZERO CAS mutation!
    let vocab_bytes = fs::read(root.join("specs/v3/vocab_postgres.wrela")).unwrap();
    let vocab_checked =
        check_source(std::str::from_utf8(&vocab_bytes).unwrap(), &defaults_bytes).unwrap();
    assert!(vocab_checked.v3_meta.has_v3_plus_behavior);
    assert!(vocab_checked.lowered_v3.is_none());
    let vocab_err = verify_and_admit_refutation(
        &root,
        &cas,
        vocab_checked.behavior_id,
        &vocab_checked.lowered,
        &vocab_bytes,
        Some("import WrelaCore.Constitution.ExtendedSpec\n"),
        None,
        &[],
        None,
        None,
        kid,
    )
    .expect_err("vocab-only library MUST fail closed in verify_and_admit_refutation");
    assert!(matches!(vocab_err, ComparatorError::InvalidInput(_)));
    assert!(
        !cas_dir.join("heads").exists(),
        "rejected vocab refutation must NOT pollute .cas/"
    );

    // 13b. Real native v3 behavioral impossible spec (`Bytes[2..2]` with contradictory `b[0] < b[1] && b[1] < b[0]`)!
    let v3_imp_src = r#"spec impossible_bytes_v3 {
  label "Contradictory Bytes[2..2] ordering specification"
  input b : Bytes[2..2]
  output ok : U64
  ensure b[0] < b[1] && b[1] < b[0]
}

deploy impossible_bytes_v3 {
  budget steps <= 64
}
"#;
    let v3_imp_bytes = v3_imp_src.as_bytes();
    let checked = check_source(v3_imp_src, &defaults_bytes).expect("check impossible_bytes_v3");
    assert!(checked.v3_meta.has_v3_plus_behavior);
    let v3_spec = checked
        .lowered_v3
        .as_ref()
        .expect("impossible_bytes_v3 must have lowered_v3");
    let spec_term = checked.emit_v3_spec_lean().unwrap();

    // Negative check: `sorry` cheat MUST fail 6-kernel verification!
    let sorry_sol = format!(
        "import WrelaCore.Constitution.ExtendedSpec\n\
theorem spec_impossible :\n\
    WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt ({spec_term}) := sorry\n"
    );
    assert!(
        verify_refutation_proof_v3(&root, v3_spec, Some(&sorry_sol), None, &[]).is_err(),
        "sorry v3 refutation cheat MUST be rejected"
    );

    // Positive live 6/6-kernel verification + atomic CAS admission into `.cas/heads/refutation/<bid>`!
    let valid_sol = format!(
        r#"import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Constitution.ExtendedSpec

theorem spec_impossible :
    WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt ({spec_term}) := by
  refine Or.inl ⟨[.bytes [0, 0]], ?_, ?_⟩
  · refine ⟨by decide, (fun _ hp => by cases hp), ⟨rfl, fun i hi _ => ?_⟩, (fun _ hr => by cases hr)⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  · intro out hvalid
    have hens := extPureSpecHolds_implies_ensures hvalid
    rcases out with _ | ⟨ov, _ | _⟩
    · cases hens.1.1
    · have h0 := hens.2 _ (List.mem_singleton.mpr rfl)
      simp only [evalExtPred, EXT_EVAL_FUEL, evalExtPredValAux, extPureEnv] at h0
      have hq : extExprHasTypedQuantIn [] EXT_QUANT_SCAN_FUEL
          (ExtExpr.binOp .and
            (ExtExpr.binOp .lt ((ExtExpr.var "b").index (.u64Lit 0#64)) ((ExtExpr.var "b").index (.u64Lit 1#64)))
            (ExtExpr.binOp .lt ((ExtExpr.var "b").index (.u64Lit 1#64)) ((ExtExpr.var "b").index (.u64Lit 0#64)))) = false := by decide
      simp [hq, evalExtExpr, extEntropyBindings, ExtEnv.lookup, evalExtParams,
            lookupStr, extValOrd, extValToNat?] at h0
    · cases hens.1.1
"#
    );

    let admitted = verify_and_admit_refutation(
        &root,
        &cas,
        checked.behavior_id,
        &checked.lowered,
        v3_imp_bytes,
        Some(&valid_sol),
        None,
        &[],
        None,
        None,
        kid,
    )
    .expect("native v3 SpecImpossibleExt proof MUST pass ALL 6/6 independent sandboxed kernels");

    assert!(admitted.verdict.accepted);
    assert!(admitted.verdict.sandboxed);
    assert_eq!(admitted.verdict.kernels_ok, 6);
    assert_eq!(admitted.verdict.kernels_total, 6);
    assert_eq!(admitted.receipt.body.kind, ReceiptKind::RefutationAdmission);

    let verified = cas
        .verify_refutation_head(checked.behavior_id, Some(kid), Some(&root))
        .expect("admitted v3 refutation head must verify");
    assert_eq!(verified.receipt.receipt_id, admitted.outcome.receipt_id);
    assert!(verified.proof_export.is_some());

    // GC keeps v3 refutation receipt & exports intact while reclaiming orphan blobs!
    let orphan = cas.put_verified_object(b"gc_orphan_v3_refute").unwrap();
    let gc = cas.gc(false).unwrap();
    assert_eq!(gc.deleted_objects, 1);
    assert_eq!(gc.deleted_receipts, 0);
    assert!(cas.get_verified_object(orphan).is_err());
    assert!(
        cas.verify_refutation_head(checked.behavior_id, Some(kid), Some(&root))
            .is_ok()
    );

    let _ = fs::remove_dir_all(&cas_dir);
}
