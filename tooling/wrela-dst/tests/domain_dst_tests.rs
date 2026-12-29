use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound, DominanceVerdict,
    ReceiptBody, ReceiptKind, ReceiptTelemetry, classify_rv64_niche,
};
use wrela_admit::elf::{encode_program_bytes, read_program_file};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::sha256 as admit_sha256;
use wrela_dst::*;
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_cost_vec, to_admit_deploy_id};
use wrela_spec::{CheckedSpec, check_bytes};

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
    let d = std::env::temp_dir().join(format!("wrela_dst_v3v4_{tag}_{}_{seq}", std::process::id()));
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
    kid: CoreKernelId,
) {
    let bin_bytes = encode_program_bytes(words);
    let rep_cost = static_rv64_cost(words);
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(to_admit_behavior_id(checked.behavior_id)),
            deploy_id: Some(to_admit_deploy_id(checked.deploy_id)),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(admit_sha256(spec_bytes)),
            bin_digest: admit_sha256(&bin_bytes),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::from_linear(16, 64, 8, 16, 8, 16, 0, 0),
            min_n: checked.size_range().0,
            representative_n: checked.representative_n(),
            representative_cost: to_admit_cost_vec(rep_cost),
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
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    let write_obj = |b: &[u8]| {
        let d = admit_sha256(b);
        wrela_admit::cas::atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let write_head =
        |slot: &wrela_admit::cas::HeadSlot, target: wrela_admit::sha256::Digest, reason: &str| {
            let rec = wrela_admit::cas::InstallRecord {
                schema_version: 1,
                kind: slot.kind(),
                slot: slot.canonical_slot_key(),
                target_digest: target,
                prev_record_digest: None,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                reason: reason.into(),
            };
            let rd = write_obj(&rec.to_json().to_canonical_string().into_bytes());
            wrela_admit::cas::atomic_write(
                &cas.head_path(slot),
                wrela_admit::cas::ChecksummedHead::new(&slot.canonical_slot_key(), rd)
                    .to_json()
                    .to_pretty_string()
                    .as_bytes(),
            )
            .unwrap();
        };
    write_obj(bin_bytes.as_slice());
    write_obj(spec_bytes);
    write_obj(&receipt.body.canonical_json_bytes());
    wrela_admit::cas::atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let bid = receipt.body.behavior_id.unwrap();
    let mut arch = wrela_admit::cas::MapElitesArchive::new();
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    write_head(
        &wrela_admit::cas::HeadSlot::Archive(bid),
        ab,
        "fixture archive",
    );
    write_head(
        &wrela_admit::cas::HeadSlot::App(bid),
        receipt.receipt_id,
        "fixture app",
    );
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
    let bin_path = repo_root().join("cas_seed/extended_proofs/bins/rmq_pg_worker.bin");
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
    assert_eq!(u64::from(r1.final_state[0].count_ones()), r1.final_state[1]);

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
    let bin_path = repo_root().join("cas_seed/extended_proofs/bins/rmq_pg_worker.bin");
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
    let kid = core_kernel_identity_digest(&root).unwrap();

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
    assert_eq!(eq1.cost.cost_source, "dynamic");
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
    assert_eq!(diff.cost.cost_source, "dynamic");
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
    let auction_path = repo_root().join("cas_seed/extended_proofs/bins/sealed_auction.bin");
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
    let rep2 =
        run_cluster_dst(&cfg).expect("second identical-seed RV64IM Cluster DST run must succeed");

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
    let rmq_bin = repo_root().join("cas_seed/extended_proofs/bins/rmq_pg_worker.bin");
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

// ===========================================================================
// 4. Audit-F Root-Cause Closure Verification Tests (H4, H5, H6, L1, L4)
// ===========================================================================

/// RV64IM binary with mixed durable/ephemeral 4-word state:
///   word 0 (durable)   : bal_a
///   word 1 (ephemeral) : local_ops_since_crash  (increments on every tx!)
///   word 2 (durable)   : bal_b
///   word 3 (ephemeral) : last_amt               (records tx.args[2]!)
/// Conserves `bal_a + bal_b` deterministically using ONLY durable words + tx args, while
/// updating ephemeral words `in[1] + 1` and `args[2]` from the live input state.
fn build_mixed_durable_ephemeral_words() -> Vec<u32> {
    let add = |rd, rs1, rs2| enc_r(0x00, rs2, rs1, 0x0, rd);
    let sub = |rd, rs1, rs2| enc_r(0x20, rs2, rs1, 0x0, rd);
    let andi = |rd: u32, rs1: u32, imm: i32| -> u32 {
        (((imm as u32) & 0x0fff) << 20)
            | ((rs1 & 0x1f) << 15)
            | (0x7 << 12)
            | ((rd & 0x1f) << 7)
            | 0x13
    };
    let beq = |rs1, rs2, off| enc_b(0x0, rs1, rs2, off);
    let bltu = |rs1, rs2, off| enc_b(0x6, rs1, rs2, off);

    // x5 = in[0] (bal_a), x6 = in[1] (eph_ops), x7 = in[2] (bal_b), x15 = amt, x13 = src
    vec![
        enc_ld(5, 10, 0),  // 0: bal_a
        enc_ld(6, 10, 8),  // 1: eph_ops
        enc_ld(7, 10, 16), // 2: bal_b
        andi(28, 13, 1),   // 3: dir = src & 1
        beq(28, 0, 5 * 4), // 4 -> 9: if dir == 0 transfer bal_b -> bal_a
        // dir == 1: transfer bal_a -> bal_b if bal_a >= amt
        bltu(5, 15, 7 * 4), // 5 -> 12 (done_xfer)
        sub(5, 5, 15),      // 6
        add(7, 7, 15),      // 7
        beq(0, 0, 4 * 4),   // 8 -> 12 (done_xfer)
        // 9: dir == 0: transfer bal_b -> bal_a if bal_b >= amt
        bltu(7, 15, 3 * 4), // 9 -> 12 (done_xfer)
        sub(7, 7, 15),      // 10
        add(5, 5, 15),      // 11
        // 12 (done_xfer): update ephemeral words from live_state!
        enc_addi(6, 6, 1),  // 12: eph_ops = live[1] + 1
        enc_sd(16, 5, 0),   // 13: out[0] = bal_a
        enc_sd(16, 6, 8),   // 14: out[1] = eph_ops
        enc_sd(16, 7, 16),  // 15: out[2] = bal_b
        enc_sd(16, 15, 24), // 16: out[3] = last_amt
        enc_addi(10, 0, 0), // 17: status = 0
        enc_addi(11, 6, 0), // 18: reply = eph_ops
        enc_addi(12, 0, 0), // 19: effects = 0
        RET,                // 20
    ]
}

#[test]
fn audit_f_h4_cluster_wal_monotonicity_replay_state_and_causal_cert_probes() {
    let base_lin = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 400,
        seed: 0xF001_0001,
        partition_rate: 15,
        drop_rate: 5,
        dup_rate: 5,
        reorder_rate: 15,
        crash_rate: 10,
        clock_skew_ms: 40,
        byzantine_rate: 30,
        consistency: ConsistencyModel::Linearizable,
        backend: ClusterNodeBackend::BftPaymentLedger,
    };

    // 1. Simulated committed-WAL drop in Linearizable mode -> caught as hard WAL violation!
    let err_drop_lin =
        run_cluster_dst_with_probe(&base_lin, ClusterSafetyProbe::DropCommittedWalEntry)
            .expect_err("dropping a previously committed linear WAL entry must be caught");
    assert!(
        err_drop_lin.contains("CLUSTER WAL MONOTONICITY VIOLATION"),
        "expected WAL monotonicity violation, got: {err_drop_lin}"
    );

    // 2. Simulated committed-WAL mutation in Linearizable mode -> caught!
    let err_mut_lin =
        run_cluster_dst_with_probe(&base_lin, ClusterSafetyProbe::MutateCommittedWalEntry)
            .expect_err("mutating a previously committed linear WAL entry must be caught");
    assert!(
        err_mut_lin.contains("CLUSTER WAL MONOTONICITY VIOLATION"),
        "expected WAL mutation violation, got: {err_mut_lin}"
    );

    // 3. Lagging/honest replica durable_state corruption (sum-preserving!) -> caught by replay!
    let err_corrupt =
        run_cluster_dst_with_probe(&base_lin, ClusterSafetyProbe::CorruptDurableState).expect_err(
            "sum-preserving durable_state corruption must be caught by canonical replay",
        );
    assert!(
        err_corrupt.contains("CLUSTER REPLAY STATE VIOLATION"),
        "expected replay state violation, got: {err_corrupt}"
    );

    let base_causal = ClusterDstConfig {
        consistency: ConsistencyModel::Causal,
        ..base_lin
    };

    // 4. Simulated committed-WAL drop in Causal mode -> caught!
    let err_drop_causal =
        run_cluster_dst_with_probe(&base_causal, ClusterSafetyProbe::DropCommittedWalEntry)
            .expect_err("dropping a previously committed causal WAL entry must be caught");
    assert!(
        err_drop_causal.contains("CLUSTER WAL MONOTONICITY VIOLATION"),
        "expected causal WAL monotonicity violation, got: {err_drop_causal}"
    );

    // 5. Simulated committed-WAL mutation in Causal mode -> caught!
    let err_mut_causal =
        run_cluster_dst_with_probe(&base_causal, ClusterSafetyProbe::MutateCommittedWalEntry)
            .expect_err("mutating a previously committed causal WAL entry must be caught");
    assert!(
        err_mut_causal.contains("CLUSTER WAL MONOTONICITY VIOLATION"),
        "expected causal WAL mutation violation, got: {err_mut_causal}"
    );

    // 6. Forged/under-quorum CausalCert on a committed causal entry -> caught!
    let err_cert = run_cluster_dst_with_probe(&base_causal, ClusterSafetyProbe::ForgeCausalCert)
        .expect_err("under-quorum CausalCert in durable_causal_log must be caught");
    assert!(
        err_cert.contains("CLUSTER CAUSAL CERT VIOLATION"),
        "expected causal cert violation, got: {err_cert}"
    );
}

#[test]
fn audit_f_h4_cluster_mixed_durable_mask_wipes_ephemeral_words_on_crash() {
    let words = build_mixed_durable_ephemeral_words();
    let backend = ClusterNodeBackend::VerifiedRv64Binary {
        label: "mixed_durable_ephemeral.bin".to_string(),
        words,
        init_state: vec![100, 0, 100, 0],
        max_effects: 0,
        durable_mask: vec![true, false, true, false],
        checked: None,
        conserved_slice: None,
    };

    // A. Without crashes: ephemeral live counter equals committed_len, while durable_state
    //    ALWAYS keeps ephemeral slots at init_state (0)!
    let no_crash_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 250,
        seed: 0xE9E0_0001,
        partition_rate: 0,
        drop_rate: 0,
        dup_rate: 0,
        reorder_rate: 0,
        crash_rate: 0,
        clock_skew_ms: 0,
        byzantine_rate: 25,
        consistency: ConsistencyModel::Linearizable,
        backend: backend.clone(),
    };
    let rep_clean = run_cluster_dst(&no_crash_cfg)
        .expect("mixed durable_mask cluster DST without crashes must pass");
    assert!(rep_clean.min_honest_committed >= 5);
    for s in &rep_clean.node_summaries {
        if !s.is_byzantine {
            assert_eq!(s.final_state[0] + s.final_state[2], 200);
            assert_eq!(
                s.final_state[1], 0,
                "ephemeral word 1 must stay reset in durable_state"
            );
            assert_eq!(
                s.final_state[3], 0,
                "ephemeral word 3 must stay reset in durable_state"
            );
            assert_eq!(
                s.final_live_state[1], s.committed_len as u64,
                "without crashes, live_state ephemeral counter must track every committed tx"
            );
            assert_ne!(
                s.final_live_state[3], 0,
                "without crashes, live_state ephemeral last_amt must be non-zero"
            );
        }
    }

    // B. With high crash rate: ephemeral words MUST genuinely wipe on crash and NEVER be
    //    resurrected from durable_state on subsequent binary executions!
    let crash_cfg = ClusterDstConfig {
        ticks: 450,
        seed: 0xE9E0_0002,
        crash_rate: 35,
        backend,
        ..no_crash_cfg
    };
    let rep_crash =
        run_cluster_dst(&crash_cfg).expect("mixed durable_mask cluster DST with crashes must pass");
    assert!(rep_crash.min_honest_committed >= 5);
    assert!(rep_crash.pre_fsync_crashes + rep_crash.post_fsync_crashes > 0);
    let mut observed_ephemeral_wipe = false;
    for s in &rep_crash.node_summaries {
        if !s.is_byzantine {
            assert_eq!(s.final_state[0] + s.final_state[2], 200);
            assert_eq!(
                s.final_state[1], 0,
                "durable_state[1] must never hold ephemeral counter"
            );
            assert_eq!(
                s.final_state[3], 0,
                "durable_state[3] must never hold ephemeral amt"
            );
            assert_eq!(s.final_live_state[0], s.final_state[0]);
            assert_eq!(s.final_live_state[2], s.final_state[2]);
            if s.final_live_state[1] < s.committed_len as u64 {
                observed_ephemeral_wipe = true;
            }
        }
    }
    assert!(
        observed_ephemeral_wipe,
        "expected at least one honest node's live ephemeral counter to be strictly < committed_len after crash wipes"
    );
}

#[test]
fn audit_f_h4_l4_cluster_skewed_clocks_clamp_and_split_brain_byzantine() {
    let base = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 700,
        seed: 0x5C3E_0007,
        partition_rate: 10,
        drop_rate: 5,
        dup_rate: 10,
        reorder_rate: 20,
        crash_rate: 5,
        clock_skew_ms: 0,
        byzantine_rate: 80,
        consistency: ConsistencyModel::Linearizable,
        backend: ClusterNodeBackend::BftPaymentLedger,
    };

    let rep_zero_skew = run_cluster_dst(&base).expect("0-skew split-brain cluster DST must pass");
    let rep_skew = run_cluster_dst(&ClusterDstConfig {
        clock_skew_ms: 85,
        ..base.clone()
    })
    .expect("85ms-skew split-brain cluster DST must pass");

    // Skewed clocks genuinely alter protocol timing, expire skewed proposals/heartbeats,
    // and trigger view changes while preserving linearizable safety (0 forks)!
    assert_eq!(rep_skew.safety_violations, 0);
    assert!(
        rep_skew.clock_expired_messages > 0,
        "expected skewed clocks to expire proposals/heartbeats, got 0"
    );
    assert!(
        rep_skew.view_changes > 0,
        "expected skewed clocks and Byzantine leader timeouts to fire real view changes"
    );
    assert_ne!(
        rep_zero_skew.trace_digest, rep_skew.trace_digest,
        "clock skew must genuinely affect protocol execution trace"
    );
    assert!(
        rep_skew.byzantine_equivocations_injected > 0,
        "expected split-brain Byzantine leader/voter attacks"
    );
    assert!(
        rep_skew.blame_proofs_collected > 0,
        "expected peer VoteEvidence gossip to gather blame proofs from split-brain attacks"
    );
    assert!(rep_skew.blame_proofs.iter().all(|bp| bp.culprit == 3));
    assert!(rep_skew.min_honest_committed >= 10);

    // L4 clamp test: extreme `clock_skew_ms = u64::MAX` must NOT overflow or panic!
    let rep_huge_skew = run_cluster_dst(&ClusterDstConfig {
        ticks: 100,
        clock_skew_ms: u64::MAX,
        ..base
    })
    .expect("extreme clock_skew_ms = u64::MAX must clamp cleanly without overflow");
    assert_eq!(rep_huge_skew.safety_violations, 0);
    for s in &rep_huge_skew.node_summaries {
        assert!(
            s.clock_offset_ms.unsigned_abs() <= (i64::MAX as u64) / 2,
            "clock_offset_ms {} exceeded i64::MAX/2 clamp",
            s.clock_offset_ms
        );
    }
}

#[test]
fn audit_f_h5_l1_extern_sim_rejects_intra_batch_double_commit_arg_mismatch_empty_and_missing_ack() {
    let bin_path = repo_root().join("cas_seed/extended_proofs/bins/rmq_pg_worker.bin");
    let (_, orig_words) = read_program_file(&bin_path).unwrap();

    let cfg_clean = ExternFaultSimConfig {
        seed: 19,
        steps: 20,
        max_msg_id: 64,
        deadlock_rate: 0,
        ambiguous_commit_timeout_rate: 0,
        duplicate_delivery_rate: 0,
        reorder_rate: 0,
        invalid_call_rate: 0,
        pre_fsync_crash_rate: 0,
    };

    // 1. Direct MockPostgres test: clean Committed does NOT mark msg ambiguous, so a second
    //    execute_commit immediately flags DoubleWrite AND increments write_count to 2 so
    //    `verify_no_double_writes` (`row.write_count != 1`) is non-vacuous (L1)!
    let mut pg = MockPostgres::new(0, 0).unwrap();
    let mut rng = SplitMix64::new(1);
    assert_eq!(
        pg.execute_commit(0, 10, 5, 500, 1, &mut rng).unwrap(),
        PgCommitOutcome::Committed
    );
    let err_pg = pg
        .execute_commit(0, 10, 5, 500, 2, &mut rng)
        .expect_err("second commit after clean Committed must fail as DoubleWrite");
    assert!(matches!(err_pg, ExternViolation::DoubleWrite { .. }));
    assert_eq!(pg.committed_rows().get(&5).unwrap().write_count, 2);
    let err_verify = pg
        .verify_no_double_writes(0)
        .expect_err("verify_no_double_writes must catch write_count == 2");
    assert!(
        err_verify.to_string().contains("write_count=2 != 1"),
        "expected non-vacuous write_count check, got: {err_verify}"
    );

    // 2. Intra-batch duplicate PG_COMMIT: patch EFFECT[1] in rmq_pg_worker.bin to be a second
    //    TAG_PG_COMMIT(1, tag, msg_id, payload) instead of RMQ_ACK(2)!
    let mut dup_pg_batch = orig_words.clone();
    // word 19: `addi x30, x0, 2` -> `addi x30, x0, 1` (second PG_COMMIT!)
    // word 23: `sd x0, 56(x17)` -> `sd x14, 56(x17)` (payload as arg2 so arg binding passes!)
    assert_eq!(dup_pg_batch[19], enc_addi(30, 0, 2));
    dup_pg_batch[19] = enc_addi(30, 0, 1);
    dup_pg_batch[23] = enc_sd(17, 14, 56);
    let mut sim_dup_batch = ExternFaultSim::new(cfg_clean.clone()).unwrap();
    let err_dup_batch = sim_dup_batch
        .run_binary(&dup_pg_batch)
        .expect_err("intra-batch duplicate TAG_PG_COMMIT must fail as DOUBLE-WRITE");
    assert!(
        err_dup_batch.contains("DOUBLE-WRITE"),
        "expected DOUBLE-WRITE violation, got: {err_dup_batch}"
    );
    assert!(
        sim_dup_batch
            .postgres()
            .committed_rows()
            .values()
            .any(|r| r.write_count == 2),
        "expected write_count == 2 on intra-batch double PG_COMMIT"
    );

    // 3. Wrong msg_id in PG_COMMIT (word 17: `sd x13, 16(x17)` -> `sd x15, 16(x17)`)
    let mut bad_pg_msg = orig_words.clone();
    bad_pg_msg[17] = enc_sd(17, 15, 16);
    let mut sim_bad_msg = ExternFaultSim::new(cfg_clean.clone()).unwrap();
    let err_bad_msg = sim_bad_msg
        .run_binary(&bad_pg_msg)
        .expect_err("PG_COMMIT with wrong msg_id must be rejected");
    assert!(
        err_bad_msg.contains("PG_COMMIT argument binding mismatch"),
        "got: {err_bad_msg}"
    );

    // 4. Wrong payload in PG_COMMIT (word 18: `sd x14, 24(x17)` -> `sd x0, 24(x17)`)
    let mut bad_pg_payload = orig_words.clone();
    bad_pg_payload[18] = enc_sd(17, 0, 24);
    let mut sim_bad_payload = ExternFaultSim::new(cfg_clean.clone()).unwrap();
    let err_bad_payload = sim_bad_payload
        .run_binary(&bad_pg_payload)
        .expect_err("PG_COMMIT with wrong payload must be rejected");
    assert!(
        err_bad_payload.contains("PG_COMMIT argument binding mismatch"),
        "got: {err_bad_payload}"
    );

    // 5. Wrong delivery_tag in RMQ_ACK (word 21: `sd x15, 40(x17)` -> `sd x0, 40(x17)`)
    let mut bad_ack_tag = orig_words.clone();
    bad_ack_tag[21] = enc_sd(17, 0, 40);
    let mut sim_bad_ack = ExternFaultSim::new(cfg_clean.clone()).unwrap();
    let err_bad_ack = sim_bad_ack
        .run_binary(&bad_ack_tag)
        .expect_err("RMQ_ACK with wrong delivery_tag must be rejected");
    assert!(
        err_bad_ack.contains("RMQ_ACK argument binding mismatch"),
        "got: {err_bad_ack}"
    );

    // 6. Empty effects on an UNPROCESSED message (binary immediately returns status=0, reply=0,
    //    effects=0 with unchanged state) -> must NOT synthesize record_ack!
    let silent_drop_words = vec![
        enc_ld(5, 10, 0),
        enc_ld(6, 10, 8),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_addi(10, 0, 0),
        enc_addi(11, 0, 0),
        enc_addi(12, 0, 0),
        RET,
    ];
    let mut sim_empty = ExternFaultSim::new(cfg_clean.clone()).unwrap();
    let err_empty = sim_empty
        .run_binary(&silent_drop_words)
        .expect_err("empty effects on unprocessed message must be rejected");
    assert!(
        err_empty.contains("empty effects for non-dedup/unprocessed delivery"),
        "got: {err_empty}"
    );
    assert_eq!(sim_empty.rabbitmq().acked, 0);

    // 7. Missing RMQ_ACK after clean PG_COMMIT (word 26: numEffects = 2 -> numEffects = 1)
    let mut missing_ack = orig_words.clone();
    assert_eq!(missing_ack[26], enc_addi(12, 0, 2));
    missing_ack[26] = enc_addi(12, 0, 1);
    let mut sim_missing_ack = ExternFaultSim::new(cfg_clean.clone()).unwrap();
    let err_missing_ack = sim_missing_ack
        .run_binary(&missing_ack)
        .expect_err("clean PG_COMMIT missing RMQ_ACK must be flagged");
    assert!(
        err_missing_ack.contains("missing RMQ_ACK after clean non-ambiguous PG_COMMIT"),
        "got: {err_missing_ack}"
    );

    // 8. Even when RMQ_ACK is missing, pre_fsync_crash_rate=100 fires BEFORE committing worker_state!
    let mut sim_missing_ack_crash = ExternFaultSim::new(ExternFaultSimConfig {
        steps: 5,
        pre_fsync_crash_rate: 100,
        ..cfg_clean
    })
    .unwrap();
    let rep_crash = sim_missing_ack_crash
        .run_binary(&missing_ack)
        .expect("100% pre-fsync crash must roll back worker_state before missing-ACK check");
    assert_eq!(rep_crash.pre_fsync_crashes, 5);
    assert_eq!(rep_crash.final_state, vec![0, 0]);

    // 9. L1 fix: `--max-msg-id 16` (< 64) works cleanly with high `invalid_call_rate`!
    let rep_small = ExternFaultSim::run_binary_file(
        ExternFaultSimConfig {
            seed: 404,
            steps: 120,
            max_msg_id: 16,
            deadlock_rate: 10,
            ambiguous_commit_timeout_rate: 10,
            duplicate_delivery_rate: 25,
            reorder_rate: 20,
            invalid_call_rate: 30,
            pre_fsync_crash_rate: 10,
        },
        &bin_path,
    )
    .expect("ExternFaultSim with max_msg_id=16 must pass without false invalid-call rejection");
    assert!(rep_small.rejected_calls > 0);
    assert_eq!(rep_small.double_write_violations, 0);
    assert_eq!(rep_small.ack_before_commit_violations, 0);
}

#[test]
fn audit_f_h6_l4_rv64_cost_all_88_instructions_and_real_zbb_rvv_dynamic_measurement() {
    use wrela_admit::elf::ElfMode;
    use wrela_spec::CostVec;

    let alu = Some(CostVec {
        alu: 1,
        mem: 0,
        branch: 0,
        mul_div: 0,
    });
    let mem = Some(CostVec {
        alu: 0,
        mem: 1,
        branch: 0,
        mul_div: 0,
    });
    let br = Some(CostVec {
        alu: 0,
        mem: 0,
        branch: 1,
        mul_div: 0,
    });
    let md = Some(CostVec {
        alu: 0,
        mem: 0,
        branch: 0,
        mul_div: 1,
    });

    let enc_i_op = |imm: u32, rs1: u32, f3: u32, rd: u32, op: u32| -> u32 {
        ((imm & 0xfff) << 20)
            | ((rs1 & 0x1f) << 15)
            | ((f3 & 0x7) << 12)
            | ((rd & 0x1f) << 7)
            | (op & 0x7f)
    };
    let enc_r_op = |f7: u32, rs2: u32, rs1: u32, f3: u32, rd: u32, op: u32| -> u32 {
        ((f7 & 0x7f) << 25)
            | ((rs2 & 0x1f) << 20)
            | ((rs1 & 0x1f) << 15)
            | ((f3 & 0x7) << 12)
            | ((rd & 0x1f) << 7)
            | (op & 0x7f)
    };
    let enc_opv = |f6: u32, vm: u32, vs2: u32, vs1: u32, f3: u32, vd: u32| -> u32 {
        ((f6 & 0x3f) << 26)
            | ((vm & 1) << 25)
            | ((vs2 & 0x1f) << 20)
            | ((vs1 & 0x1f) << 15)
            | ((f3 & 0x7) << 12)
            | ((vd & 0x1f) << 7)
            | 0x57
    };
    let enc_vmem = |vm: u32, rs1: u32, vreg: u32, op: u32| -> u32 {
        ((vm & 1) << 25) | ((rs1 & 0x1f) << 15) | (0x7 << 12) | ((vreg & 0x1f) << 7) | (op & 0x7f)
    };
    let enc_amo = |f5: u32, rs2: u32, rs1: u32, rd: u32| -> u32 {
        enc_r_op(f5 << 2, rs2, rs1, 0x3, rd, 0x2f)
    };

    // --- 1. Exhaustively verify ALL 88 instructions match WrelaCore.Isa.Rv64.instrCost + instrCostExt ---
    // Zbb (5): clz, ctz, cpop, minu, maxu -> alu = 1
    assert_eq!(
        classify_rv64_word_cost(enc_i_op(0x600, 5, 0x1, 6, 0x13)),
        alu
    );
    assert_eq!(
        classify_rv64_word_cost(enc_i_op(0x601, 5, 0x1, 6, 0x13)),
        alu
    );
    assert_eq!(
        classify_rv64_word_cost(enc_i_op(0x602, 5, 0x1, 6, 0x13)),
        alu
    );
    assert_eq!(
        classify_rv64_word_cost(enc_r_op(0x05, 7, 5, 0x5, 6, 0x33)),
        alu
    );
    assert_eq!(
        classify_rv64_word_cost(enc_r_op(0x05, 7, 5, 0x7, 6, 0x33)),
        alu
    );

    // RVV 1.0 (10): vle64/vse64 -> mem, vmul_vv -> mul_div, other 7 -> alu
    let vsetvli_w = (0x018u32 << 20) | (11 << 15) | (0x7 << 12) | (5 << 7) | 0x57;
    assert_eq!(classify_rv64_word_cost(vsetvli_w), alu);
    assert_eq!(classify_rv64_word_cost(enc_vmem(1, 10, 1, 0x07)), mem); // vle64
    assert_eq!(classify_rv64_word_cost(enc_vmem(1, 10, 1, 0x27)), mem); // vse64
    assert_eq!(classify_rv64_word_cost(enc_opv(0x00, 1, 2, 1, 0x0, 3)), alu); // vadd.vv
    assert_eq!(classify_rv64_word_cost(enc_opv(0x02, 1, 2, 1, 0x0, 3)), alu); // vsub.vv
    assert_eq!(classify_rv64_word_cost(enc_opv(0x25, 1, 2, 1, 0x2, 3)), md); // vmul.vv
    assert_eq!(classify_rv64_word_cost(enc_opv(0x00, 1, 2, 1, 0x2, 3)), alu); // vredsum.vs
    assert_eq!(
        classify_rv64_word_cost(enc_opv(0x10, 1, 4, 0, 0x2, 10)),
        alu
    ); // vmv.x.s
    assert_eq!(
        classify_rv64_word_cost(enc_opv(0x17, 1, 0, 10, 0x4, 4)),
        alu
    ); // vmv.v.x
    assert_eq!(classify_rv64_word_cost(enc_opv(0x17, 1, 0, 3, 0x3, 4)), alu); // vmv.v.i

    // RV64A (9) + FENCE (1) -> mem, Zkr SEED (1) -> alu
    for f5 in [0x02u32, 0x03, 0x01, 0x00, 0x0c, 0x08, 0x04, 0x18, 0x1c] {
        let rs2 = if f5 == 0x02 { 0 } else { 6 };
        assert_eq!(classify_rv64_word_cost(enc_amo(f5, rs2, 10, 5)), mem);
    }
    let fence_w = 0x0f | (0xf << 20) | (0xf << 24);
    assert_eq!(classify_rv64_word_cost(fence_w), mem);
    let seed_w = enc_i_op(0x015, 0, 0x1, 5, 0x73);
    assert_eq!(classify_rv64_word_cost(seed_w), alu);

    // Base RV64IM spot checks + illegal 0x3b, f7=0x01, f3 in {1, 2, 3} -> None!
    assert_eq!(
        classify_rv64_word_cost(enc_r_op(0x01, 6, 5, 0x0, 7, 0x3b)),
        md
    ); // MULW
    assert_eq!(
        classify_rv64_word_cost(enc_r_op(0x01, 6, 5, 0x4, 7, 0x3b)),
        md
    ); // DIVW
    assert_eq!(
        classify_rv64_word_cost(enc_r_op(0x01, 6, 5, 0x1, 7, 0x3b)),
        None
    );
    assert_eq!(
        classify_rv64_word_cost(enc_r_op(0x01, 6, 5, 0x2, 7, 0x3b)),
        None
    );
    assert_eq!(
        classify_rv64_word_cost(enc_r_op(0x01, 6, 5, 0x3, 7, 0x3b)),
        None
    );
    assert_eq!(classify_rv64_word_cost(RET), br);
    assert_eq!(classify_rv64_word_cost(0x0000_0000), None);
    assert_eq!(
        try_static_rv64_cost(&[enc_r_op(0x01, 6, 5, 0x1, 7, 0x3b)]),
        None
    );

    // --- 2. Measure REAL `gen_zbb_seats.py` & `gen_rvv_dot_product.py` binaries dynamically! ---
    let dir = temp_dir("zbb_rvv_dynamic");
    let zbb_dir = dir.join("zbb");
    let rvv_dir = dir.join("rvv");
    let root = repo_root();

    let st_zbb = std::process::Command::new("python3")
        .arg(root.join("cas_seed/isa_ext/gen_zbb_seats.py"))
        .arg("--out")
        .arg(&zbb_dir)
        .status()
        .expect("python3 must run gen_zbb_seats.py");
    assert!(st_zbb.success());
    let (_, zbb_words) = read_program_file(&zbb_dir.join("prog.bin")).unwrap();
    assert!(try_static_rv64_cost(&zbb_words).is_some());

    // Zbb seats reserve (cmd=0, taken=0) -> exact proved dynamic cost: alu=9, mem=2, branch=3, mul_div=0
    let zbb_res_cost = measure_rv64im_dynamic_cost(
        &zbb_words,
        &[0],
        ElfMode::Machine {
            cmd: 0,
            args: [0, 0, 0],
            out_words: 1,
            max_effects: 0,
        },
        1000,
    )
    .expect("Zbb seats reserve must measure dynamically");
    assert_eq!(
        zbb_res_cost,
        CostVec {
            alu: 9,
            mem: 2,
            branch: 3,
            mul_div: 0
        }
    );

    // Zbb seats release-ok (cmd=1, taken=1, seat=0) -> exact worst-case bound: alu=11, mem=2, branch=5, mul_div=0
    let zbb_rel_cost = measure_rv64im_dynamic_cost(
        &zbb_words,
        &[1],
        ElfMode::Machine {
            cmd: 1,
            args: [0, 0, 0],
            out_words: 1,
            max_effects: 0,
        },
        1000,
    )
    .expect("Zbb seats release must measure dynamically");
    assert_eq!(
        zbb_rel_cost,
        CostVec {
            alu: 11,
            mem: 2,
            branch: 5,
            mul_div: 0
        }
    );

    let st_rvv = std::process::Command::new("python3")
        .arg(root.join("cas_seed/isa_ext/gen_rvv_dot_product.py"))
        .arg("--out")
        .arg(&rvv_dir)
        .status()
        .expect("python3 must run gen_rvv_dot_product.py");
    assert!(st_rvv.success());
    let (_, rvv_words) = read_program_file(&rvv_dir.join("prog.bin")).unwrap();
    assert!(try_static_rv64_cost(&rvv_words).is_some());

    // RVV dot_product n=2 (single 2-lane chunk): alu=7, mem=2, branch=2, mul_div=1 (total=12)
    let rvv_n2_cost = measure_rv64im_dynamic_cost(
        &rvv_words,
        &[3, 4, 5, 6],
        ElfMode::Pure {
            meta_args: [2, 2, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
        1000,
    )
    .expect("RVV dot_product n=2 must measure dynamically");
    assert_eq!(
        rvv_n2_cost,
        CostVec {
            alu: 7,
            mem: 2,
            branch: 2,
            mul_div: 1
        }
    );

    // RVV dot_product n=6 (prologue + 2 vector loop chunks + vsetvli + epilogue):
    // alu = 4 + 2*5 + 1 + 3 = 18, mem = 2 + 2*2 = 6, branch = 1 + 2*1 + 1 = 4, mul_div = 1 + 2*1 = 3
    let rvv_n6_cost = measure_rv64im_dynamic_cost(
        &rvv_words,
        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        ElfMode::Pure {
            meta_args: [6, 6, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
        1000,
    )
    .expect("RVV dot_product n=6 must measure dynamically");
    assert_eq!(
        rvv_n6_cost,
        CostVec {
            alu: 18,
            mem: 6,
            branch: 4,
            mul_div: 3
        }
    );

    // --- 3. RV64A + FENCE dynamic measurement AND unaligned load/store rejection (L4)! ---
    let atomic_prog = vec![
        enc_amo(0x02, 0, 10, 5), // lr.d x5, (x10)         [mem]
        enc_addi(6, 5, 7),       // addi x6, x5, 7         [alu]
        enc_amo(0x03, 6, 10, 7), // sc.d x7, x6, (x10)     [mem]
        enc_amo(0x00, 6, 10, 5), // amoadd.d x5, x6, (x10) [mem]
        fence_w,                 // fence                  [mem]
        enc_addi(10, 5, 0),      // mv x10, x5             [alu]
        RET,                     // ret                    [branch]
    ];
    let atomic_cost = measure_rv64im_dynamic_cost(
        &atomic_prog,
        &[10],
        ElfMode::Pure {
            meta_args: [1, 0, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
        100,
    )
    .expect("RV64A + FENCE binary must measure dynamically");
    assert_eq!(
        atomic_cost,
        CostVec {
            alu: 2,
            mem: 4,
            branch: 1,
            mul_div: 0
        }
    );

    // Unaligned LD (offset +1 from 8-byte aligned IN_BASE) must return None (L4)!
    let unaligned_ld_prog = vec![enc_ld(10, 10, 1), RET];
    assert_eq!(
        measure_rv64im_dynamic_cost(
            &unaligned_ld_prog,
            &[42, 99],
            ElfMode::Pure {
                meta_args: [2, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
            100,
        ),
        None,
        "unaligned LD must be rejected by measure_rv64im_dynamic_cost"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_f_h6_l4_compare_consistent_fallback_and_both_sides_init_state_validation() {
    // --- 1. Never mix one side's dynamic loop cost against the other side's static fallback! ---
    // Left: fast binary returning arr[0] in 25 instructions (easily measured dynamically).
    let mut fast_prog = vec![enc_ld(10, 10, 0)];
    for _ in 0..24 {
        fast_prog.push(enc_addi(30, 30, 0));
    }
    fast_prog.push(RET);

    // Right: tiny 7-word binary that loops 110,000 times (> MAX_DYNAMIC_COST_STEPS = 200,000),
    // so QEMU executes it cleanly in ~1ms while dynamic cost returns None!
    // LUI x5, 0x1b (0x1b000 = 110,592) -> loop: addi x5, x5, -1; bne x5, x0, -4 -> ld x10, 0(x10); ret
    let enc_lui =
        |rd: u32, imm20: u32| -> u32 { ((imm20 & 0xf_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37 };
    let bne = |rs1, rs2, off| enc_b(0x1, rs1, rs2, off);
    let slow_fallback_prog = vec![
        enc_lui(5, 0x1b),   // x5 = 110,592
        enc_addi(5, 5, -1), // loop: x5 -= 1
        bne(5, 0, -4),      // if x5 != 0 goto loop (221,184 dynamic steps!)
        enc_ld(10, 10, 0),  // x10 = arr[0]
        RET,
    ];

    let rep = run_compare_binaries(
        "fast_26_steps",
        &fast_prog,
        "slow_221k_fallback",
        &slow_fallback_prog,
        &CompareBinaryMode::Pure {
            array_len_min: 1,
            array_len_max: 4,
            extra_scalars: 0,
            out_words: 1,
            out_is_array: false,
        },
        &CompareSpecsConfig {
            seed: 9,
            steps: 3,
            ..CompareSpecsConfig::default()
        },
    )
    .expect("compare_binaries must succeed when one side degrades to fallback");
    assert!(rep.is_behaviorally_equivalent());
    assert!(
        !rep.cost.dynamic_comparable,
        "dynamic_comparable must be false when either side lacks dynamic measurement"
    );
    assert_eq!(
        rep.cost.dynamic_verdict,
        DominanceVerdict::Incomparable,
        "must NEVER emit a bogus DominanceVerdict by mixing dynamic cost against static fallback"
    );
    assert_eq!(rep.cost.cost_source, "static_bound");
    assert!(!rep.cost.to_json().req_bool("dynamic_comparable").unwrap());

    // --- 2. L4: validate init_state against BOTH left.lowered and right.lowered! ---
    let dir = temp_dir("compare_both_init_state");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();

    let spec_wide = r#"
        machine cap_wide {
          state durable x : U64 = 10
          invariant x <= 100
          on noop() -> Result<Unit, Reject> {
            reply ok(())
          }
          budget steps <= 64
        }
    "#;
    let spec_narrow = r#"
        machine cap_narrow {
          state durable x : U64 = 10
          invariant x <= 50
          on noop() -> Result<Unit, Reject> {
            reply ok(())
          }
          budget steps <= 64
        }
    "#;
    let checked_wide = check_bytes(spec_wide.as_bytes(), DEFAULTS).unwrap();
    let checked_narrow = check_bytes(spec_narrow.as_bytes(), DEFAULTS).unwrap();
    let noop_words = vec![
        enc_ld(5, 10, 0),
        enc_sd(16, 5, 0),
        enc_addi(10, 0, 0),
        enc_addi(11, 0, 0),
        enc_addi(12, 0, 0),
        RET,
    ];
    admit_test_binary(&cas, &checked_wide, spec_wide.as_bytes(), &noop_words, kid);
    admit_test_binary(
        &cas,
        &checked_narrow,
        spec_narrow.as_bytes(),
        &noop_words,
        kid,
    );

    // init_state = [75] satisfies left (<= 100) but VIOLATES right (<= 50) -> MUST be rejected!
    let err_init = run_compare_specs(
        &checked_wide,
        &checked_narrow,
        &cas,
        kid,
        &CompareSpecsConfig {
            seed: 1,
            steps: 5,
            init_state: Some(vec![75]),
            ..CompareSpecsConfig::default()
        },
    )
    .expect_err("init_state violating right.lowered domain must be rejected");
    assert!(
        err_init.contains("right spec") && err_init.contains("domain"),
        "expected right spec domain error, got: {err_init}"
    );

    // init_state = [25] satisfies BOTH -> succeeds!
    let ok_cmp = run_compare_specs(
        &checked_wide,
        &checked_narrow,
        &cas,
        kid,
        &CompareSpecsConfig {
            seed: 1,
            steps: 5,
            init_state: Some(vec![25]),
            ..CompareSpecsConfig::default()
        },
    )
    .expect("in-domain init_state for both specs must succeed");
    assert!(ok_cmp.is_behaviorally_equivalent());
    assert!(ok_cmp.cost.dynamic_comparable);

    let _ = fs::remove_dir_all(&dir);
}
