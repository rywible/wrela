use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound,
    CostVec as AdmitCostVec, ReceiptBody, ReceiptKind, ReceiptTelemetry, classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::sha256 as admit_sha256;
use wrela_dst::*;
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_sidecars::validate_state_domain;
use wrela_spec::{CheckedSpec, check_bytes};

static DST_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn temp_dir(tag: &str) -> PathBuf {
    let seq = DST_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_dst_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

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

const ECHO_LEDGER_SPEC: &str = r#"
        machine echo_ledger_dst {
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

fn echo_ledger_words() -> Vec<u32> {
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
    p.push(bne(12, 0, (33 - 8) * 4));
    p.push(enc_addi(5, 0, 4));
    p.push(bgeu(13, 5, (33 - 10) * 4));
    p.push(bgeu(14, 5, (33 - 11) * 4));
    p.push(beq(13, 14, (33 - 12) * 4));
    p.push(enc_slli(7, 13, 3));
    p.push(add(7, 16, 7));
    p.push(enc_ld(6, 7, 0));
    p.push(bltu(6, 15, (33 - 16) * 4));
    p.push(enc_slli(29, 14, 3));
    p.push(add(29, 16, 29));
    p.push(enc_ld(28, 29, 0));
    p.push(add(30, 28, 15));
    p.push(bltu(30, 28, (33 - 21) * 4));
    p.push(sub(6, 6, 15));
    p.push(enc_sd(7, 6, 0));
    p.push(enc_sd(29, 30, 0));
    p.push(enc_sd(17, 0, 0));
    p.push(enc_sd(17, 13, 8));
    p.push(enc_sd(17, 14, 16));
    p.push(enc_sd(17, 15, 24));
    p.push(enc_addi(10, 0, 0));
    p.push(enc_addi(11, 0, 0));
    p.push(enc_addi(12, 0, 1));
    p.push(RET);
    p.push(enc_addi(10, 0, 1));
    p.push(enc_addi(11, 0, 0));
    p.push(enc_addi(12, 0, 0));
    p.push(RET);
    p
}

fn admit_binary(
    cas: &CasStore,
    checked: &CheckedSpec,
    spec_bytes: &[u8],
    words: &[u32],
    kid: CoreKernelId,
) {
    let bin_bytes = encode_program_bytes(words);
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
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
            cost_bound: AdmitCostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
            min_n: checked.size_range().0,
            representative_n: checked.representative_n(),
            representative_cost: AdmitCostVec {
                alu: 64,
                mem: 16,
                branch: 8,
                mul_div: 0,
            },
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
                schema_version: 2,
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

#[test]
fn dst_reproducible_seeded_replay_with_faults_and_crash_recovery() {
    let dir = temp_dir("replay");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"dst_test_kid"));
    let checked = check_bytes(ECHO_LEDGER_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = echo_ledger_words();
    admit_binary(&cas, &checked, ECHO_LEDGER_SPEC.as_bytes(), &words, kid);

    let cfg = DstConfig {
        seed: 4242,
        steps: 35,
        drop_rate: 20,
        dup_rate: 25,
        reorder_rate: 30,
        crash_rate: 35,
        init_state: Some(vec![100, 100, 100, 100]),
        allow_budget_mismatch: false,
    };

    let r1 = run_dst(&checked, &cas, kid, &cfg).expect("first DST run must succeed");
    let r2 = run_dst(&checked, &cas, kid, &cfg).expect("second DST run must succeed");
    assert_eq!(r1.trace_digest, r2.trace_digest);
    assert_eq!(r1.final_state, r2.final_state);
    assert_eq!(r1, r2);

    let sum: u64 = r1.final_state.iter().fold(0u64, |a, &x| a.wrapping_add(x));
    assert_eq!(sum, 400);

    assert!(r1.executed > 0);
    assert!(r1.accepted > 0);
    assert!(r1.rejected > 0);
    assert!(r1.dropped > 0);
    assert!(r1.duplicated > 0);
    assert!(r1.reordered > 0);
    assert!(r1.pre_fsync_crashes + r1.post_fsync_crashes > 0);
    assert!(r1.invariants_checked >= r1.executed);

    let cfg_other = DstConfig { seed: 9999, ..cfg };
    let r3 = run_dst(&checked, &cas, kid, &cfg_other).expect("different-seed DST must succeed");
    assert_ne!(r1.trace_digest, r3.trace_digest);
    assert_eq!(
        r3.final_state.iter().fold(0u64, |a, &x| a.wrapping_add(x)),
        400
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_m7_l10_real_lowered_invariants_ephemeral_bal_and_splitmix_u64_max() {
    let mut rng = SplitMix64::new(777);
    for _ in 0..32 {
        let _ = rng.gen_range(0, u64::MAX);
        let v = rng.gen_range(1, u64::MAX);
        assert!(v >= 1);
        assert_eq!(rng.gen_range(u64::MAX, u64::MAX), u64::MAX);
    }

    let dir = temp_dir("audit_m7_invariants");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"dst_m7_kid"));

    let eph_bal_spec = r#"
            machine eph_bal_limiter {
              param cap : U64 = 10
              state durable tokens : U64 = 10
              state ephemeral bal : Array<U64>[2]
              invariant tokens <= cap
              on spend(amt : U64) -> Result<U64, Reject> {
                require amt <= tokens
                next tokens = tokens - amt
                next bal[0] = bal[0] + amt
                reply ok(tokens)
              }
              budget steps <= 64
            }
        "#;
    let checked = check_bytes(eph_bal_spec.as_bytes(), DEFAULTS).unwrap();
    let good_words = vec![
        enc_addi(5, 0, 5),
        enc_ld(6, 10, 8),
        enc_addi(6, 6, 1),
        enc_ld(7, 10, 16),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_sd(16, 7, 16),
        enc_addi(10, 0, 0),
        enc_addi(11, 5, 0),
        enc_addi(12, 0, 0),
        RET,
    ];
    admit_binary(&cas, &checked, eph_bal_spec.as_bytes(), &good_words, kid);
    let rep = run_dst(
        &checked,
        &cas,
        kid,
        &DstConfig {
            seed: 101,
            steps: 20,
            drop_rate: 0,
            dup_rate: 0,
            reorder_rate: 0,
            crash_rate: 80,
            init_state: None,
            allow_budget_mismatch: false,
        },
    )
    .expect("ephemeral bal resetting on crash must NOT cause false-positive sum drift");
    assert!(rep.pre_fsync_crashes + rep.post_fsync_crashes > 0);

    let cas_bad = CasStore::new(dir.join(".cas_bad"));
    let bad_words = vec![
        enc_addi(5, 0, 11),
        enc_sd(16, 5, 0),
        enc_sd(16, 0, 8),
        enc_sd(16, 0, 16),
        enc_addi(10, 0, 0),
        enc_addi(11, 5, 0),
        enc_addi(12, 0, 0),
        RET,
    ];
    admit_binary(&cas_bad, &checked, eph_bal_spec.as_bytes(), &bad_words, kid);
    let err_inv = run_dst(
        &checked,
        &cas_bad,
        kid,
        &DstConfig {
            seed: 101,
            steps: 10,
            drop_rate: 0,
            dup_rate: 0,
            reorder_rate: 0,
            crash_rate: 0,
            init_state: None,
            allow_budget_mismatch: false,
        },
    )
    .expect_err("DST must catch real lowered invariant violation tokens=11 > 10");
    assert!(
        err_inv.contains("DST invariant violation") && err_inv.contains("invariant"),
        "got: {err_inv}"
    );

    let capped_bal_spec = r#"
            machine capped_bal {
              state durable bal : Array<U64>[2]
              invariant bal[0] <= 50 && bal[1] <= 50
              on noop() -> Result<Unit, Reject> {
                reply ok(())
              }
              budget steps <= 64
            }
        "#;
    let capped_checked = check_bytes(capped_bal_spec.as_bytes(), DEFAULTS).unwrap();
    let derived = derive_dst_init_state(&capped_checked.lowered, capped_checked.state_fields());
    validate_state_domain(&capped_checked.lowered, &derived)
        .expect("derive_dst_init_state must generate an in-domain state");

    let custom_comp = r#"
            machine c_s {
              state durable taken : Bitset<4> = 0
              on noop() -> Result<Unit, Reject> {
                reply ok(())
              }
            }
            machine c_b {
              state durable bal : Array<U64>[2]
              invariant bal[1] == 500
              on noop() -> Result<Unit, Reject> {
                reply ok(())
              }
            }
            compose custom_gw {
              use s : c_s
              use b : c_b
              expose on noop() -> s.noop()
              invariant popcount(s.taken) <= 4
              budget steps <= 64
            }
        "#;
    let comp_checked = check_bytes(custom_comp.as_bytes(), DEFAULTS).unwrap();
    let cas_comp = CasStore::new(dir.join(".cas_comp"));
    let id_words = vec![
        enc_ld(5, 10, 0),
        enc_sd(16, 5, 0),
        enc_ld(5, 10, 8),
        enc_sd(16, 5, 8),
        enc_ld(5, 10, 16),
        enc_sd(16, 5, 16),
        enc_addi(10, 0, 0),
        enc_addi(11, 0, 0),
        enc_addi(12, 0, 0),
        RET,
    ];
    admit_binary(
        &cas_comp,
        &comp_checked,
        custom_comp.as_bytes(),
        &id_words,
        kid,
    );
    run_dst(
        &comp_checked,
        &cas_comp,
        kid,
        &DstConfig {
            seed: 7,
            steps: 8,
            drop_rate: 0,
            dup_rate: 0,
            reorder_rate: 0,
            crash_rate: 50,
            init_state: Some(vec![0, 100, 500]),
            allow_budget_mismatch: false,
        },
    )
    .expect("compose with bal[1]==500 must NOT trip hardcoded gateway invariant");

    let _ = fs::remove_dir_all(&dir);
}
