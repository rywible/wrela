use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_gate::cas::{
    AdmissionReceipt, CasError, CasStore, HeadSlot, ReceiptBody, ReceiptKind, ReceiptTelemetry,
};
use wrela_gate::comparator::{
    emit_lift_challenge_lean, emit_lift_solution_lean, emit_refute_challenge_lean,
    verify_and_admit_refutation, verify_and_lift_receipt, verify_refutation_proof,
};
use wrela_gate::elf::{
    QEMU_RISCV64_CPU_FLAGS, decode_program_bytes, encode_program_bytes, is_forbidden_system_word,
    is_zkr_seed_word, read_program_file, run_machine_qemu, run_pure_qemu, run_pure_qemu_v2,
};
use wrela_gate::intent::{IntentError, IntentOptions, run_imply, run_lint_spec, run_probe};
use wrela_gate::kernel_id::{
    EXCLUDED_INTENT_PATH, KernelId, compute_kernel_identity, is_excluded_non_tcb_path,
    kernel_identity_digest,
};
use wrela_gate::policy::{
    BinomialEvalSample, CompositionStyle, ConfidenceLevel, OptimizationDirection,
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
        "rv64,zbb=true,v=true,vlen=128,zkr=true"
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
    let seed_words = decode_program_bytes(&seed_bytes).expect("exact Zkr seed must decode");
    let seed_out = run_pure_qemu(&seed_words, &[0], 0).expect("Zkr seed executes under -cpu zkr=true");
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
    let kid = KernelId::new(sha256(b"kernel_v3_refute"));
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
    let ch_zst = CasStore::encode_export_for_storage(&ch_raw).unwrap();
    let sol_zst = CasStore::encode_export_for_storage(&sol_raw).unwrap();
    let sol_src = b"import Wrela.Constitution.Lift\ntheorem spec_impossible : True := trivial\n".to_vec();

    let spec_digest = sha256(&spec_bytes);
    let ch_digest = sha256(&ch_zst);
    let sol_digest = sha256(&sol_zst);
    let sol_src_digest = sha256(&sol_src);

    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::RefutationAdmission,
            behavior_id: Some(bid),
            deploy_id: None,
            kernel_id: kid,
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
            &[&spec_bytes, &ch_zst, &sol_zst, &sol_src],
            "admit impossible_pigeonhole refutation",
        )
        .expect("refutation admission must succeed");
    assert_eq!(out.receipt_id, receipt.receipt_id);
    assert!(store.head_path(&slot).is_file());

    // Persistence & head enumeration check
    let heads = store.list_verified_heads().unwrap();
    assert!(heads.iter().any(|(s, _)| s == &slot));

    let verified = store
        .verify_refutation_head(bid, Some(kid))
        .expect("verify_refutation_head must succeed");
    assert_eq!(verified.receipt.receipt_id, receipt.receipt_id);
    assert_eq!(verified.lineage_len, 1);
    assert_eq!(verified.spec_bytes.as_deref(), Some(spec_bytes.as_slice()));
    assert_eq!(verified.challenge_export.as_deref(), Some(ch_raw.as_slice()));
    assert_eq!(verified.proof_export.as_deref(), Some(sol_raw.as_slice()));
    assert_eq!(verified.solution_source.as_deref(), Some(sol_src.as_slice()));

    // Wrong kernel_id fails closed
    let other_kid = KernelId::new(sha256(b"different_kernel"));
    assert!(matches!(
        store.verify_refutation_head(bid, Some(other_kid)),
        Err(CasError::KernelIdMismatch { .. })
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
    assert!(store.verify_refutation_head(bid, Some(kid)).is_ok());

    // Tamper detection #1: corrupt proof export object -> CorruptObject
    let sol_path = store.object_path(sol_digest);
    let orig_sol = fs::read(&sol_path).unwrap();
    fs::write(&sol_path, b"CORRUPTED_PROOF").unwrap();
    assert!(matches!(
        store.verify_refutation_head(bid, Some(kid)),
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
        store.verify_refutation_head(bid, Some(kid)),
        Err(CasError::CorruptHead { .. })
    ));
    fs::write(&head_path, &orig_head).unwrap();

    // Tamper detection #3: corrupt receipt JSON -> CorruptReceipt
    let rcpt_path = store.receipt_path(receipt.receipt_id);
    let orig_rcpt = fs::read(&rcpt_path).unwrap();
    fs::write(&rcpt_path, b"{}").unwrap();
    assert!(matches!(
        store.verify_refutation_head(bid, Some(kid)),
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
        store.verify_refutation_head(bid, Some(kid)),
        Err(CasError::RecoveryRequired { .. })
    ));

    // Operator recovery restores refutation head cleanly!
    store
        .recover_refutation_head(bid, receipt.receipt_id, kid, "recover refutation", false)
        .expect("recover_refutation_head must succeed");
    assert!(store.verify_refutation_head(bid, Some(kid)).is_ok());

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
    let real_kid = compute_kernel_identity(&root).expect("compute real repo kernel_id");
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

    // Guard check: attempting to place scratch inside `.cas/` MUST fail closed!
    let bad_opts = IntentOptions {
        scratch_root: Some(fake_cas.join("sub")),
        cas_root: Some(fake_cas.clone()),
        ..IntentOptions::default()
    };
    let overlap_err = run_probe(&root, Path::new("specs/search_argmin.wrela"), &bad_opts)
        .expect_err("scratch overlapping .cas/ must fail closed");
    assert!(matches!(overlap_err, IntentError::ScratchError(_)));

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
    let spec = impossible_pigeonhole_lowered_spec();
    let spec_bytes = fs::read(root.join("cas_seed/cheats/v3/impossible_spec.wrela"))
        .expect("read impossible_spec.wrela");
    let bid = BehaviorId::new(sha256(&spec_bytes));

    let challenge = emit_refute_challenge_lean(&spec).expect("emit refute challenge");
    assert!(challenge.contains("import Wrela.Constitution.Lift"));
    assert!(challenge.contains("Wrela.Constitution.Lift.SpecImpossible"));

    // Extract the exact spec term from Challenge.lean so Solution proves the exact same statement.
    let spec_term = wrela_spec::emit_wrela_spec_lean(&spec);
    let valid_solution = format!(
        r#"import Wrela.Constitution.Lift

open Wrela.Semantics
open Wrela.Constitution.Lift

theorem spec_impossible :
    Wrela.Constitution.Lift.SpecImpossible {spec_term} := by
  refine ⟨{{ arrays := [], scalars := [2#64] }}, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun h => absurd h (by decide), by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi; cases hi
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp [evalPred, evalCmp, evalExpr, EvalEnv.ofPure]
  · intro out hvalid
    have hens := denotePureValid_implies_ensures hvalid
    have hle3 : evalPred (EvalEnv.ofPure {{ arrays := [], scalars := [2#64] }} out)
        (.cmp .le (.outWord 3) (.scalar 0)) :=
      hens.2 _ (by simp)
    have hlt01 : evalPred (EvalEnv.ofPure {{ arrays := [], scalars := [2#64] }} out)
        (.cmp .lt (.outWord 0) (.outWord 1)) :=
      hens.2 _ (by simp)
    have hlt12 : evalPred (EvalEnv.ofPure {{ arrays := [], scalars := [2#64] }} out)
        (.cmp .lt (.outWord 1) (.outWord 2)) :=
      hens.2 _ (by simp)
    have hlt23 : evalPred (EvalEnv.ofPure {{ arrays := [], scalars := [2#64] }} out)
        (.cmp .lt (.outWord 2) (.outWord 3)) :=
      hens.2 _ (by simp)
    simp only [evalPred, evalCmp, evalExpr, EvalEnv.ofPure, List.getD_cons_zero] at hle3 hlt01 hlt12 hlt23
    have hle3' : (out.getD 3 0#64).toNat ≤ 2 := by
      simp only [BitVec.ule, decide_eq_true_eq] at hle3; exact hle3
    have hlt01' : (out.getD 0 0#64).toNat < (out.getD 1 0#64).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt01; exact hlt01
    have hlt12' : (out.getD 1 0#64).toNat < (out.getD 2 0#64).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt12; exact hlt12
    have hlt23' : (out.getD 2 0#64).toNat < (out.getD 3 0#64).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt23; exact hlt23
    omega
"#
    );

    // 5a. Negative check: a `sorry`-backed refutation cheat MUST be rejected!
    let sorry_solution = format!(
        "import Wrela.Constitution.Lift\n\
theorem spec_impossible :\n\
    Wrela.Constitution.Lift.SpecImpossible {spec_term} := sorry\n"
    );
    assert!(
        verify_refutation_proof(&root, &spec, Some(&sorry_solution), None, &[]).is_err(),
        "sorry refutation cheat MUST fail 6-kernel verification"
    );

    // 5b. Positive live 6/6 kernel verification + atomic CAS admission into `.cas/heads/refutation/<bid>`!
    let cas_dir = fresh_temp_dir("live_refute_cas");
    let cas = CasStore::new(&cas_dir);
    let admitted = verify_and_admit_refutation(
        &root,
        &cas,
        bid,
        &spec,
        &spec_bytes,
        Some(&valid_solution),
        None,
        &[],
    )
    .expect("real SpecImpossible proof MUST pass ALL 6/6 independent sandboxed kernels");

    assert!(admitted.verdict.accepted);
    assert!(admitted.verdict.sandboxed);
    assert_eq!(admitted.verdict.kernels_ok, 6);
    assert_eq!(admitted.verdict.kernels_total, 6);
    assert_eq!(admitted.receipt.body.kind, ReceiptKind::RefutationAdmission);

    let kid = kernel_identity_digest(&root).unwrap();
    let verified = cas
        .verify_refutation_head(bid, Some(kid))
        .expect("admitted refutation head must verify");
    assert_eq!(verified.receipt.receipt_id, admitted.outcome.receipt_id);
    assert!(verified.proof_export.is_some());

    // GC preserves all live refutation blobs & receipt!
    let orphan = cas.put_verified_object(b"gc_orphan_refute_test").unwrap();
    let gc = cas.gc(false).unwrap();
    assert_eq!(gc.deleted_objects, 1);
    assert_eq!(gc.deleted_receipts, 0);
    assert!(cas.get_verified_object(orphan).is_err());
    assert!(cas.verify_refutation_head(bid, Some(kid)).is_ok());

    let _ = fs::remove_dir_all(&cas_dir);
}

// ---------------------------------------------------------------------------
// 6. Live 6/6 Independent Sandboxed Kernel Prior-Epoch Receipt Lifting
//    (`verify_and_lift_receipt` invoking `Wrela.Constitution.Lift.totalCorrect_v2_to_v3`)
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
    assert!(lift_ch.contains("Wrela.Constitution.Lift.TotalCorrectV3"));
    assert!(lift_sol.contains("Wrela.Constitution.Lift.totalCorrect_v2_to_v3"));

    // Seed a simulated prior-epoch v2 verified AppAdmission receipt in `.cas/`
    let cas_dir = fresh_temp_dir("live_lift_cas");
    let cas = CasStore::new(&cas_dir);
    let prior_epoch_kid = KernelId::new(sha256(b"prior_epoch_v2_kernel_id"));
    let current_kid = kernel_identity_digest(&root).unwrap();
    assert_ne!(prior_epoch_kid, current_kid);

    let spec_bytes = spec_src.as_bytes();
    let fake_v2_proof = b"{\"v2_proof_export\":1}";
    let v2_receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(checked.behavior_id),
            deploy_id: Some(DeployId::new(checked.deploy_id.digest())),
            kernel_id: prior_epoch_kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(sha256(spec_bytes)),
            bin_digest: sha256(&bin_bytes),
            challenge_export_digest: None,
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
        &[&bin_bytes, spec_bytes, fake_v2_proof],
        false,
        false,
    )
    .expect("seed prior-epoch v2 receipt");

    // Prior-epoch app head fails current kernel_id resolution until lifted!
    assert!(matches!(
        cas.resolve_verified_app_binary(checked.behavior_id, None, current_kid),
        Err(CasError::KernelIdMismatch { .. })
    ));

    // Lift the prior-epoch v2 receipt across ALL 6/6 independent parallel sandboxed kernels!
    let lifted = verify_and_lift_receipt(&root, &cas, v2_receipt.receipt_id, &checked.lowered)
        .expect("verify_and_lift_receipt MUST pass ALL 6/6 independent sandboxed kernels");

    assert!(lifted.verdict.accepted);
    assert!(lifted.verdict.sandboxed);
    assert_eq!(lifted.verdict.kernels_ok, 6);
    assert_eq!(lifted.verdict.kernels_total, 6);
    assert_eq!(lifted.receipt.body.kind, ReceiptKind::LiftAdmission);
    assert_eq!(lifted.lift_manifest.source_receipt_id, v2_receipt.receipt_id);
    assert_eq!(lifted.lift_manifest.source_kernel_id, prior_epoch_kid);
    assert_eq!(lifted.lift_manifest.target_kernel_id, current_kid);

    // Verify full lifted chain & resolve executable bound to current_kid!
    let verified_lift = cas
        .verify_lift_head(checked.behavior_id, Some(current_kid))
        .expect("verify_lift_head must succeed");
    assert_eq!(verified_lift.source_receipt.receipt_id, v2_receipt.receipt_id);
    assert_eq!(verified_lift.words, words);

    let exec = cas
        .resolve_verified_lifted_binary(checked.behavior_id, current_kid)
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
    assert!(cas.verify_lift_head(checked.behavior_id, Some(current_kid)).is_ok());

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
