use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_dst::*;
use wrela_gate::cas::{AdmissionReceipt, CasStore, ReceiptBody, ReceiptKind, ReceiptTelemetry};
use wrela_gate::elf::{encode_program_bytes, read_program_file};
use wrela_gate::kernel_id::{KernelId, kernel_identity_digest};
use wrela_gate::policy::{CompositionStyle, DominanceVerdict, classify_rv64_niche};
use wrela_spec::{CheckedSpec, CostBound, check_bytes, sha256};

static V3_V4_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = V3_V4_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_dst_v3v4_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

// ---------------------------------------------------------------------------
// Minimal RV64IM instruction encoders for test binaries
// ---------------------------------------------------------------------------

const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_slli(rd: u32, rs1: u32, shamt: u32) -> u32 {
    ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((rd & 0x1f) << 7)
        | 0x03
}
const fn enc_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
    let u = (imm12 as u32) & 0x0fff;
    ((u >> 5) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((u & 0x1f) << 7)
        | 0x23
}
const fn enc_r(funct7: u32, rs2: u32, rs1: u32, funct3: u32, rd: u32) -> u32 {
    ((funct7 & 0x7f) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1f) << 7)
        | 0x33
}
const fn enc_b(funct3: u32, rs1: u32, rs2: u32, imm13: i32) -> u32 {
    let u = (imm13 as u32) & 0x1fff;
    let b12 = (u >> 12) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0x0f;
    let b11 = (u >> 11) & 1;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}
const RET: u32 = 0x0000_8067;

fn admit_test_binary(
    cas: &CasStore,
    checked: &CheckedSpec,
    spec_bytes: &[u8],
    words: &[u32],
    kid: KernelId,
) {
    let bin_bytes = encode_program_bytes(words);
    let rep_cost = static_rv64_cost(words);
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(checked.behavior_id),
            deploy_id: Some(checked.deploy_id),
            kernel_id: kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(sha256(spec_bytes)),
            bin_digest: sha256(&bin_bytes),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(16, 64, 8, 16, 8, 16, 0, 0),
            min_n: checked.size_range().0,
            representative_n: checked.representative_n(),
            representative_cost: rep_cost,
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: vec![
                "Lean default".into(),
                "Lean paranoid".into(),
                "lean4lean".into(),
                "nanoda".into(),
                "con-leche".into(),
                "con-ron".into(),
            ],
        },
        ReceiptTelemetry::now(1),
    );
    cas.admit_verified_app(
        &receipt,
        &[bin_bytes.as_slice(), spec_bytes],
        false,
        false,
    )
    .unwrap();
}

/// Real RV64IM argmin binary over `IN_BASE[0..n-1]` (x10 = IN_BASE, x11 = n):
/// - `tie_largest == false`: returns smallest index of minimum (`v < best_val`).
/// - `tie_largest == true`:  returns largest index of minimum (`v <= best_val`, plus extra NOP ALU).
fn build_argmin_words(tie_largest: bool) -> Vec<u32> {
    let add = |rd, rs1, rs2| enc_r(0x00, rs2, rs1, 0x0, rd);
    let bgeu = |rs1, rs2, off| enc_b(0x7, rs1, rs2, off);
    let bltu = |rs1, rs2, off| enc_b(0x6, rs1, rs2, off);

    // 0: x5 = best_val = arr[0]
    // 1: x6 = best_idx = 0
    // 2: x7 = i = 1
    // loop (idx 3):
    // 3: if i >= n goto done
    // 4: x28 = i << 3
    // 5: x28 = IN_BASE + x28
    // 6: x29 = arr[i]
    // 7: branch skip:
    //      if tie_largest:  if best_val < v  (BLTU x5, x29) -> skip (updates when v <= best_val!)
    //      else:            if v >= best_val (BGEU x29, x5) -> skip (updates when v < best_val!)
    // 8: x5 = v
    // 9: x6 = i
    // [optional extra ALU if tie_largest]
    // skip:
    // i += 1
    // if i < n goto loop
    // done:
    // x10 = best_idx
    // ret
    let mut p = Vec::new();
    p.push(enc_ld(5, 10, 0)); // 0
    p.push(enc_addi(6, 0, 0)); // 1
    p.push(enc_addi(7, 0, 1)); // 2
    if tie_largest {
        p.push(bgeu(7, 11, 10 * 4)); // 3 -> 13 (done)
        p.push(enc_slli(28, 7, 3)); // 4
        p.push(add(28, 10, 28)); // 5
        p.push(enc_ld(29, 28, 0)); // 6
        p.push(bltu(5, 29, 4 * 4)); // 7 -> 11 (skip)
        p.push(enc_addi(5, 29, 0)); // 8
        p.push(enc_addi(6, 7, 0)); // 9
        p.push(enc_addi(30, 30, 0)); // 10: extra ALU op to differentiate CostVec
        p.push(enc_addi(7, 7, 1)); // 11 (skip)
        p.push(bltu(7, 11, -9 * 4)); // 12 -> 3 (loop)
        p.push(enc_addi(10, 6, 0)); // 13 (done)
        p.push(RET); // 14
    } else {
        p.push(bgeu(7, 11, 9 * 4)); // 3 -> 12 (done)
        p.push(enc_slli(28, 7, 3)); // 4
        p.push(add(28, 10, 28)); // 5
        p.push(enc_ld(29, 28, 0)); // 6
        p.push(bgeu(29, 5, 3 * 4)); // 7 -> 10 (skip)
        p.push(enc_addi(5, 29, 0)); // 8
        p.push(enc_addi(6, 7, 0)); // 9
        p.push(enc_addi(7, 7, 1)); // 10 (skip)
        p.push(bltu(7, 11, -8 * 4)); // 11 -> 3 (loop)
        p.push(enc_addi(10, 6, 0)); // 12 (done)
        p.push(RET); // 13
    }
    p
}

const CLUSTER_LEDGER_SPEC: &str = r#"
    machine cluster_echo_ledger {
      param accounts : U64 = 4
      state durable bal : Array<U64>[4]
      effect audit(src : U64, dst : U64, amt : U64)
      invariant sum(bal) == sum(bal)

      on transfer(src : U64, dst : U64, amt : U64) -> Result<Unit, Reject> {
        require src < accounts
        require dst < accounts
        require src != dst
        require amt <= bal[src]
        require bal[dst] + amt >= bal[dst]
        next bal[src] = bal[src] - amt
        next bal[dst] = bal[dst] + amt
        emit audit(src, dst, amt)
        reply ok(())
      }

      budget steps <= 256
      budget effects <= 4
    }
"#;

fn echo_ledger_words(emit_audit: bool) -> Vec<u32> {
    let add = |rd, rs1, rs2| enc_r(0x00, rs2, rs1, 0x0, rd);
    let sub = |rd, rs1, rs2| enc_r(0x20, rs2, rs1, 0x0, rd);
    let beq = |rs1, rs2, off| enc_b(0x0, rs1, rs2, off);
    let bne = |rs1, rs2, off| enc_b(0x1, rs1, rs2, off);
    let bltu = |rs1, rs2, off| enc_b(0x6, rs1, rs2, off);
    let bgeu = |rs1, rs2, off| enc_b(0x7, rs1, rs2, off);

    let mut p = Vec::new();
    for k in 0..4 {
        p.push(enc_ld(5, 10, k * 8));
        p.push(enc_sd(16, 5, k * 8));
    }
    let reject_idx: i32 = if emit_audit { 33 } else { 29 };
    p.push(bne(12, 0, (reject_idx - 8) * 4));
    p.push(enc_addi(5, 0, 4));
    p.push(bgeu(13, 5, (reject_idx - 10) * 4));
    p.push(bgeu(14, 5, (reject_idx - 11) * 4));
    p.push(beq(13, 14, (reject_idx - 12) * 4));
    p.push(enc_slli(7, 13, 3));
    p.push(add(7, 16, 7));
    p.push(enc_ld(6, 7, 0));
    p.push(bltu(6, 15, (reject_idx - 16) * 4));
    p.push(enc_slli(29, 14, 3));
    p.push(add(29, 16, 29));
    p.push(enc_ld(28, 29, 0));
    p.push(add(30, 28, 15));
    p.push(bltu(30, 28, (reject_idx - 21) * 4));
    p.push(sub(6, 6, 15));
    p.push(enc_sd(7, 6, 0));
    p.push(enc_sd(29, 30, 0));
    if emit_audit {
        p.push(enc_sd(17, 0, 0));
        p.push(enc_sd(17, 13, 8));
        p.push(enc_sd(17, 14, 16));
        p.push(enc_sd(17, 15, 24));
        p.push(enc_addi(10, 0, 0));
        p.push(enc_addi(11, 0, 0));
        p.push(enc_addi(12, 0, 1));
    } else {
        p.push(enc_addi(10, 0, 0));
        p.push(enc_addi(11, 0, 1)); // distinct reply + 0 effects
        p.push(enc_addi(12, 0, 0));
    }
    p.push(RET);
    // reject_idx:
    p.push(enc_addi(10, 0, 1));
    p.push(enc_addi(11, 0, 0));
    p.push(enc_addi(12, 0, 0));
    p.push(RET);
    p
}

// ===========================================================================
// 1. v3 Fault-Injecting External Service Simulators (Postgres & RabbitMQ)
// ===========================================================================

#[test]
fn extern_sim_real_rmq_pg_worker_200_steps_zero_double_writes_and_exact_ordering() {
    let bin_path = repo_root().join("cas_seed/v3_proofs/bins/rmq_pg_worker.bin");
    assert!(
        bin_path.is_file(),
        "expected verified rmq_pg_worker.bin at {}",
        bin_path.display()
    );

    let cfg = ExternFaultSimConfig {
        seed: 0x2026_0003,
        steps: 200,
        max_msg_id: 64,
        deadlock_rate: 18,
        ambiguous_commit_timeout_rate: 18,
        duplicate_delivery_rate: 35,
        reorder_rate: 30,
        invalid_call_rate: 5,
        pre_fsync_crash_rate: 10,
    };

    let r1 = ExternFaultSim::run_binary_file(cfg.clone(), &bin_path)
        .expect("real rmq_pg_worker.bin must pass 200 fault-injected steps with zero violations");
    let r2 = ExternFaultSim::run_binary_file(cfg.clone(), &bin_path)
        .expect("second run with identical seed must succeed");

    // Bit-exact deterministic replay!
    assert_eq!(r1.trace_digest, r2.trace_digest);
    assert_eq!(r1, r2);

    // Hard safety guarantees: ZERO double-writes, ZERO ACK-before-commit violations!
    assert_eq!(r1.double_write_violations, 0);
    assert_eq!(r1.ack_before_commit_violations, 0);

    // Every fault class was genuinely injected and survived!
    assert!(r1.deliveries_processed >= 150);
    assert!(r1.fresh_commits > 0);
    assert!(r1.pg_unique_rows_committed > 0);
    assert!(r1.pg_deadlocks_injected > 0);
    assert!(r1.pg_ambiguous_timeouts_injected > 0);
    assert!(r1.pg_idempotent_upsert_dedups > 0);
    assert!(r1.rmq_duplicates_injected > 0);
    assert!(r1.rmq_reorders_injected > 0);
    assert!(r1.duplicate_dedups > 0);
    assert!(r1.rmq_acked > 0);
    assert!(r1.rmq_nacked_requeued > 0);
    assert!(r1.rejected_calls > 0);
    assert!(r1.pre_fsync_crashes > 0);
    assert_eq!(
        u64::from(r1.final_state[0].count_ones()),
        r1.final_state[1]
    );

    // JSON serialization check
    let j = r1.to_json();
    assert_eq!(j.req_u64("double_write_violations").unwrap(), 0);
    assert_eq!(j.req_u64("ack_before_commit_violations").unwrap(), 0);
    assert_eq!(j.req_str("trace_digest").unwrap(), r1.trace_digest.to_hex());

    // Different seed produces distinct deterministic trace digest and still 0 violations!
    let cfg_other = ExternFaultSimConfig {
        seed: 0x9999_7777,
        steps: 100,
        ..cfg
    };
    let r3 = ExternFaultSim::run_binary_file(cfg_other, &bin_path)
        .expect("different seed must also pass with zero violations");
    assert_ne!(r1.trace_digest, r3.trace_digest);
    assert_eq!(r3.double_write_violations, 0);
    assert_eq!(r3.ack_before_commit_violations, 0);
}

#[test]
fn extern_sim_catches_adversarial_ack_before_commit_and_double_write_binaries() {
    let bin_path = repo_root().join("cas_seed/v3_proofs/bins/rmq_pg_worker.bin");
    let (_, orig_words) = read_program_file(&bin_path).unwrap();

    // Adversarial binary 1: flips emitted effect tags so EFFECT[0]=RMQ_ACK(2) BEFORE EFFECT[1]=PG_COMMIT(1)!
    // In rmq_pg_worker.bin: word 14 is `addi x30, x0, 1` (PG_COMMIT) and word 19 is `addi x30, x0, 2` (RMQ_ACK).
    let mut bad_order_words = orig_words.clone();
    assert_eq!(bad_order_words[14], enc_addi(30, 0, 1));
    assert_eq!(bad_order_words[19], enc_addi(30, 0, 2));
    bad_order_words[14] = enc_addi(30, 0, 2);
    bad_order_words[19] = enc_addi(30, 0, 1);

    let cfg_clean = ExternFaultSimConfig {
        seed: 7,
        steps: 30,
        deadlock_rate: 0,
        ambiguous_commit_timeout_rate: 0,
        duplicate_delivery_rate: 50,
        reorder_rate: 0,
        invalid_call_rate: 0,
        pre_fsync_crash_rate: 0,
        ..ExternFaultSimConfig::default()
    };
    let mut sim_bad_order = ExternFaultSim::new(cfg_clean.clone()).unwrap();
    let err_order = sim_bad_order
        .run_binary(&bad_order_words)
        .expect_err("ACK-before-PG_COMMIT binary must be caught as a hard ordering violation");
    assert!(
        err_order.contains("ACK-BEFORE-COMMIT"),
        "expected ACK-BEFORE-COMMIT violation, got: {err_order}"
    );
    assert_eq!(sim_bad_order.rabbitmq().ack_before_commit_violations, 1);

    // Adversarial binary 2: disables duplicate-check branch (word 9: `bne x29, x0, dup` -> NOP `addi x0, x0, 0`)
    // so duplicate deliveries emit PG_COMMIT a second time!
    let mut bad_dup_words = orig_words;
    bad_dup_words[9] = enc_addi(0, 0, 0);
    let mut sim_bad_dup = ExternFaultSim::new(cfg_clean).unwrap();
    let err_dup = sim_bad_dup
        .run_binary(&bad_dup_words)
        .expect_err("non-deduplicating worker must be caught as a hard double-write violation");
    assert!(
        err_dup.contains("DOUBLE-WRITE"),
        "expected DOUBLE-WRITE violation, got: {err_dup}"
    );
    assert_eq!(sim_bad_dup.postgres().double_write_violations, 1);
}

// ===========================================================================
// 2. v3 Side-by-Side Compiled Spec Comparison (`compare_specs` / `cmd_compare_specs`)
// ===========================================================================

#[test]
fn compare_specs_identical_and_diverging_tie_policy_with_costvec_comparison() {
    let dir = temp_dir("compare_pure");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = kernel_identity_digest(&root).unwrap();

    let spec_smallest = r#"
        spec argmin_small {
          input xs : Array<U64>[1..16]
          output idx : U64
          ensure idx < len(xs)
          ensure forall j in 0..len(xs): xs[idx] <= xs[j]
          tie smallest_index
          budget steps <= 2048
        }
    "#;
    let spec_largest = r#"
        spec argmin_large {
          input xs : Array<U64>[1..16]
          output idx : U64
          ensure idx < len(xs)
          ensure forall j in 0..len(xs): xs[idx] <= xs[j]
          tie largest_index
          budget steps <= 2048
        }
    "#;

    let checked_small = check_bytes(spec_smallest.as_bytes(), DEFAULTS).unwrap();
    let checked_large = check_bytes(spec_largest.as_bytes(), DEFAULTS).unwrap();
    let words_small = build_argmin_words(false);
    let words_large = build_argmin_words(true);

    admit_test_binary(
        &cas,
        &checked_small,
        spec_smallest.as_bytes(),
        &words_small,
        kid,
    );
    admit_test_binary(
        &cas,
        &checked_large,
        spec_largest.as_bytes(),
        &words_large,
        kid,
    );

    let cfg = CompareSpecsConfig {
        seed: 1337,
        steps: 20,
        ..CompareSpecsConfig::default()
    };

    // Identical pair -> 0 diffs, Equal CostVec, deterministic trace digest!
    let eq1 = run_compare_specs(&checked_small, &checked_small, &cas, kid, &cfg)
        .expect("identical spec comparison must succeed");
    let eq2 = run_compare_specs(&checked_small, &checked_small, &cas, kid, &cfg)
        .expect("repeat comparison must succeed");
    assert!(eq1.is_behaviorally_equivalent());
    assert_eq!(eq1.diverging_steps, 0);
    assert_eq!(eq1.equivalent_steps, 20);
    assert_eq!(eq1.cost.dynamic_verdict, DominanceVerdict::Equal);
    assert_eq!(eq1.cost.cost_source, "rv64im_dynamic");
    assert_eq!(eq1.trace_digest, eq2.trace_digest);
    assert_eq!(eq1, eq2);

    // Differing tie-policy pair -> surfaces concrete diverging tie array + CostVec comparison!
    let diff = run_compare_specs(&checked_small, &checked_large, &cas, kid, &cfg)
        .expect("diverging tie-policy comparison must succeed");
    assert!(!diff.is_behaviorally_equivalent());
    assert!(diff.diverging_steps > 0);
    assert!(diff.reply_diffs > 0);
    assert!(!diff.divergences.is_empty());

    let first = &diff.divergences[0];
    assert!(first.diff_fields.contains(&"reply".to_string()));
    assert!(
        first.left.reply < first.right.reply,
        "smallest_index ({}) must be < largest_index ({}) on tie input {:?}",
        first.left.reply,
        first.right.reply,
        first.input
    );
    assert_eq!(diff.cost.cost_source, "rv64im_dynamic");
    assert!(diff.cost.left_total_cost.total() > 0);
    assert!(diff.cost.right_total_cost.total() > 0);
    assert!(diff.cost.left_code_bytes < diff.cost.right_code_bytes);
    assert_eq!(diff.cost.static_verdict, DominanceVerdict::Dominates);

    let summary = diff.format_summary();
    assert!(summary.contains("DIVERGED"));
    assert!(summary.contains("CostVec"));
    let json = diff.to_json();
    assert!(!json.req_bool("equivalent").unwrap());
    assert!(json.req_u64("diverging_steps").unwrap() > 0);

    // Exercise `cmd_compare_specs` CLI end-to-end with `--spec-a` / `--spec-b` against `.cas/`!
    let spec_a_file = dir.join("argmin_small.wrela");
    let spec_b_file = dir.join("argmin_large.wrela");
    fs::write(&spec_a_file, spec_smallest).unwrap();
    fs::write(&spec_b_file, spec_largest).unwrap();
    let cli_spec_args: Vec<String> = vec![
        "--spec-a",
        spec_a_file.to_str().unwrap(),
        "--spec-b",
        spec_b_file.to_str().unwrap(),
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--seed",
        "1337",
        "--steps",
        "10",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_compare_specs(&cli_spec_args)
        .expect("cmd_compare_specs with --spec-a/--spec-b from .cas/ must succeed");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn compare_binaries_machine_identical_diverging_and_cli_entrypoint() {
    let dir = temp_dir("compare_machine");

    // 1. Real verified `sealed_auction.bin` compared with itself -> 0 diffs!
    let auction_path = repo_root().join("cas_seed/v3_proofs/bins/sealed_auction.bin");
    let (_, auction_words) = read_program_file(&auction_path).unwrap();
    let eq_rep = run_compare_binaries(
        "sealed_auction_a",
        &auction_words,
        "sealed_auction_b",
        &auction_words,
        &CompareBinaryMode::Machine {
            state_words: 6,
            max_effects: 0,
            cmd_count: 3,
            arg_upper_bound: 50,
        },
        &CompareSpecsConfig {
            seed: 42,
            steps: 15,
            ..CompareSpecsConfig::default()
        },
    )
    .expect("sealed_auction self-comparison must succeed");
    assert!(eq_rep.is_behaviorally_equivalent());
    assert_eq!(eq_rep.diverging_steps, 0);
    assert_eq!(eq_rep.cost.dynamic_verdict, DominanceVerdict::Equal);

    // 2. Diverging stateful machine binaries (different reply + effects + CostVec!)
    let bin_a_words = echo_ledger_words(true);
    let bin_b_words = echo_ledger_words(false);
    let bin_a_path = dir.join("ledger_audit.bin");
    let bin_b_path = dir.join("ledger_noaudit.bin");
    fs::write(&bin_a_path, encode_program_bytes(&bin_a_words)).unwrap();
    fs::write(&bin_b_path, encode_program_bytes(&bin_b_words)).unwrap();

    let diff_rep = run_compare_binaries(
        "ledger_audit",
        &bin_a_words,
        "ledger_noaudit",
        &bin_b_words,
        &CompareBinaryMode::Machine {
            state_words: 4,
            max_effects: 4,
            cmd_count: 1,
            arg_upper_bound: 4,
        },
        &CompareSpecsConfig {
            seed: 55,
            steps: 18,
            init_state: Some(vec![100, 100, 100, 100]),
            ..CompareSpecsConfig::default()
        },
    )
    .expect("machine comparison must succeed");
    assert!(diff_rep.diverging_steps > 0);
    assert!(diff_rep.effect_diffs > 0);
    assert!(diff_rep.reply_diffs > 0);
    // ledger_audit emits 4 extra SD stores for the audit effect -> Dominated on CostVec by ledger_noaudit!
    assert_eq!(diff_rep.cost.static_verdict, DominanceVerdict::Dominated);

    // 3. CLI entrypoint `cmd_compare_specs` with `--bin-a` / `--bin-b` and `--json`.
    let cli_args: Vec<String> = vec![
        "--bin-a",
        bin_a_path.to_str().unwrap(),
        "--bin-b",
        bin_b_path.to_str().unwrap(),
        "--mode",
        "machine",
        "--state-words",
        "4",
        "--max-effects",
        "4",
        "--cmds",
        "1",
        "--arg-max",
        "4",
        "--init-state",
        "100,100,100,100",
        "--seed",
        "55",
        "--steps",
        "10",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_compare_specs(&cli_args).expect("cmd_compare_specs CLI must succeed");

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 3. v4 Multi-Node Cluster DST (1,000+ ticks, linearizable & causal, real RV64IM)
// ===========================================================================

#[test]
fn cluster_dst_1200_ticks_linearizable_and_causal_zero_violations_blame_and_determinism() {
    // --- A. Linearizable BFT mode (nodes=4, f=1, 1,200 ticks, ALL faults active!) ---
    let lin_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 1200,
        seed: 0x4b46_5400_0001,
        partition_rate: 20,
        drop_rate: 10,
        dup_rate: 15,
        reorder_rate: 25,
        crash_rate: 12,
        clock_skew_ms: 75,
        byzantine_rate: 45,
        consistency: ConsistencyModel::Linearizable,
        backend: ClusterNodeBackend::BftPaymentLedger,
    };

    let r1 = run_cluster_dst(&lin_cfg)
        .expect("1,200-tick Linearizable Cluster DST must pass with 0 safety violations");
    let r2 = run_cluster_dst(&lin_cfg)
        .expect("second identical-seed Linearizable Cluster DST run must succeed");

    // Bit-for-bit identical deterministic trace digest!
    assert_eq!(r1.trace_digest, r2.trace_digest);
    assert_eq!(r1, r2);

    assert_eq!(r1.safety_violations, 0);
    assert_eq!(r1.safety_checks_passed, 1200);
    assert_eq!(r1.quorum_size, 3);
    assert!(
        r1.min_honest_committed >= 10,
        "expected substantial honest commit progress, got min_honest_committed={}",
        r1.min_honest_committed
    );
    assert!(
        r1.blame_proofs_collected > 0,
        "expected Byzantine equivocation blame proofs to be collected"
    );
    assert!(
        r1.blame_proofs.iter().all(|bp| bp.culprit == 3),
        "every blame proof must target only the Byzantine peer (node 3)"
    );
    assert!(r1.partition_events > 0);
    assert!(r1.packets_dropped > 0);
    assert!(r1.packets_duplicated > 0);
    assert!(r1.packets_reordered > 0);
    assert!(r1.clock_skew_events > 0);
    assert!(r1.pre_fsync_crashes > 0);
    assert!(r1.post_fsync_crashes > 0);
    assert!(r1.byzantine_equivocations_injected > 0);

    // Every honest node conserves INITIAL_SUPPLY = 1_000_000!
    for summary in &r1.node_summaries {
        if !summary.is_byzantine {
            let sum: u64 = summary.final_state.iter().sum();
            assert_eq!(sum, 1_000_000);
            assert_ne!(summary.slashed_mask & (1u64 << 3), 0);
        }
    }

    // Distinct seed yields distinct trace digest and still 0 violations.
    let lin_other = ClusterDstConfig {
        seed: 0x4b46_5400_9999,
        ..lin_cfg
    };
    let r3 = run_cluster_dst(&lin_other).expect("different seed must also pass");
    assert_ne!(r1.trace_digest, r3.trace_digest);
    assert_eq!(r3.safety_violations, 0);

    // --- B. Causal mode (nodes=4, f=1, 1,200 ticks, ALL faults active!) ---
    let causal_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 1200,
        seed: 0xCA05_A100_0002,
        partition_rate: 20,
        drop_rate: 10,
        dup_rate: 15,
        reorder_rate: 25,
        crash_rate: 12,
        clock_skew_ms: 75,
        byzantine_rate: 45,
        consistency: ConsistencyModel::Causal,
        backend: ClusterNodeBackend::BftPaymentLedger,
    };

    let c1 = run_cluster_dst(&causal_cfg)
        .expect("1,200-tick Causal Cluster DST must pass with 0 safety violations");
    let c2 = run_cluster_dst(&causal_cfg)
        .expect("second identical-seed Causal Cluster DST run must succeed");

    assert_eq!(c1.trace_digest, c2.trace_digest);
    assert_eq!(c1, c2);
    assert_eq!(c1.safety_violations, 0);
    assert_eq!(c1.safety_checks_passed, 1200);
    assert!(
        c1.min_honest_committed >= 10,
        "expected substantial causal commit progress, got min_honest_committed={}",
        c1.min_honest_committed
    );
    assert!(
        c1.causal_edges_verified > 0,
        "expected non-zero causal happens-before edges verified"
    );
    assert!(c1.blame_proofs_collected > 0);
    assert!(c1.blame_proofs.iter().all(|bp| bp.culprit == 3));
    assert!(c1.partition_events > 0);
    assert!(c1.pre_fsync_crashes > 0);
    assert!(c1.post_fsync_crashes > 0);

    // --- C. Invalid BFT threshold (`nodes = 3, f = 1` violates `3f + 1`) ---
    let bad_bft = ClusterDstConfig {
        nodes: 3,
        faulty: 1,
        ticks: 100,
        ..ClusterDstConfig::default()
    };
    let err = run_cluster_dst(&bad_bft).expect_err("nodes=3, f=1 must be rejected for BFT");
    assert!(err.contains("3*faulty + 1"), "unexpected error: {err}");
}

#[test]
fn cluster_dst_1000_ticks_real_verified_rv64_binary_and_cmd_dst_wiring() {
    let checked = check_bytes(CLUSTER_LEDGER_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = echo_ledger_words(true);

    let cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 1000,
        seed: 0x5256_3634_0001,
        partition_rate: 15,
        drop_rate: 10,
        dup_rate: 10,
        reorder_rate: 20,
        crash_rate: 10,
        clock_skew_ms: 40,
        byzantine_rate: 40,
        consistency: ConsistencyModel::Linearizable,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "cluster_echo_ledger.bin".to_string(),
            words,
            init_state: vec![100, 100, 100, 100],
            max_effects: 4,
            durable_mask: vec![true, true, true, true],
            checked: Some(Box::new(checked)),
            conserved_slice: Some((0, 4)),
        },
    };

    let rep1 = run_cluster_dst(&cfg)
        .expect("1,000-tick Cluster DST with REAL verified RV64IM binary must pass");
    let rep2 = run_cluster_dst(&cfg)
        .expect("second identical-seed RV64IM Cluster DST run must succeed");

    assert_eq!(rep1.trace_digest, rep2.trace_digest);
    assert_eq!(rep1, rep2);
    assert_eq!(rep1.safety_violations, 0);
    assert_eq!(rep1.safety_checks_passed, 1000);
    assert!(
        rep1.binary_executions >= 30,
        "expected real QEMU RV64IM executions across honest nodes, got {}",
        rep1.binary_executions
    );
    assert!(rep1.blame_proofs_collected > 0);
    assert!(rep1.blame_proofs.iter().all(|bp| bp.culprit == 3));
    for s in &rep1.node_summaries {
        if !s.is_byzantine {
            let sum: u64 = s.final_state.iter().sum();
            assert_eq!(sum, 400);
        }
    }

    // Verify `cmd_dst --cluster` CLI wiring for BOTH linearizable & causal modes!
    let cli_lin: Vec<String> = vec![
        "--cluster",
        "--nodes",
        "4",
        "--faulty",
        "1",
        "--ticks",
        "1000",
        "--seed",
        "2026",
        "--partition-rate",
        "15",
        "--drop-rate",
        "10",
        "--dup-rate",
        "10",
        "--reorder-rate",
        "20",
        "--crash-rate",
        "10",
        "--clock-skew-ms",
        "50",
        "--byzantine-rate",
        "35",
        "--consistency",
        "linearizable",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_dst(&cli_lin).expect("cmd_dst --cluster linearizable must succeed");

    let cli_causal: Vec<String> = vec![
        "--cluster",
        "--nodes",
        "4",
        "--faulty",
        "1",
        "--ticks",
        "1000",
        "--seed",
        "2026",
        "--consistency",
        "causal",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_dst(&cli_causal).expect("cmd_dst --cluster causal must succeed");

    // Verify `cmd_dst --extern-sim` CLI wiring against real rmq_pg_worker.bin!
    let rmq_bin = repo_root().join("cas_seed/v3_proofs/bins/rmq_pg_worker.bin");
    let cli_ext: Vec<String> = vec![
        "--extern-sim",
        "--bin",
        rmq_bin.to_str().unwrap(),
        "--seed",
        "77",
        "--steps",
        "60",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_dst(&cli_ext).expect("cmd_dst --extern-sim must succeed");
}
