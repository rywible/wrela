#![forbid(unsafe_code)]

//! Comprehensive P2 regression test suite for `crates/wrela-dst/` closing every finding
//! from Section 6.2 of the Wrela audit report:
//! 1. All 5 `rv64_cost.rs` ISA divergences (`FENCE.TSO`, `lrReservation` clearing, `vta`/`vma`
//!    `vtype` encodings, non-trapping unsupported `vsetvli` -> `vill=true`, Zkr `SEED` + `rd=x0`).
//! 2. Cluster DST: `.cas/`-verified `--spec` loading + `deploy_topology` `N`/`f` validation +
//!    `--allow-unverified-bin` enforcement, emitted effect count/domain validation, non-resetting
//!    ephemeral canonical replay across non-crash ticks, genuine Causal mode state convergence
//!    (including non-commutative RV64IM binaries + negative divergence probe), and incremental
//!    O(quorum) verification per newly committed entry + full final audit.
//! 3. `ExternFaultSim`: `.cas/`-verified `--spec` loading + real 133-word 3-handler
//!    `specs/machines/rmq_pg_worker.wrela` protocol (`begin_delivery`, `ack_duplicate`,
//!    `on_pg_commit_result` with worker-driven rollback/nack + adversarial mutants).
//! 4. `compare-specs` & single-node `run_dst`: pure `require` preconditions (`binary_search`),
//!    both-side handler comparison, differing `state_word_count` public-IO comparison,
//!    array-output pure specs ignoring `x10`, non-mixed `"dynamic" | "static_bound"` cost units,
//!    and removing hardcoded `"bal"` sum-conservation & `payment_gateway` `price=10` constants.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound, DominanceVerdict,
    ReceiptBody, ReceiptKind, ReceiptTelemetry, classify_rv64_niche,
};
use wrela_admit::elf::{ElfMode, encode_program_bytes};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::sha256 as admit_sha256;
use wrela_dst::*;
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_cost_vec, to_admit_deploy_id};
use wrela_spec::{CheckedSpec, CostVec, check_bytes};

static P2_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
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
    let seq = P2_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_dst_p2_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

// ---------------------------------------------------------------------------
// Minimal label-resolving RV64IM / Zbb / RVV / A / Zkr assembler for tests
// ---------------------------------------------------------------------------

const fn enc_i(imm12: i32, rs1: u32, f3: u32, rd: u32, op: u32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((f3 & 0x7) << 12)
        | ((rd & 0x1f) << 7)
        | (op & 0x7f)
}
const fn enc_r(f7: u32, rs2: u32, rs1: u32, f3: u32, rd: u32, op: u32) -> u32 {
    ((f7 & 0x7f) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((f3 & 0x7) << 12)
        | ((rd & 0x1f) << 7)
        | (op & 0x7f)
}
const fn enc_s(rs1: u32, rs2: u32, f3: u32, imm12: i32) -> u32 {
    let u = (imm12 as u32) & 0x0fff;
    ((u >> 5) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((f3 & 0x7) << 12)
        | ((u & 0x1f) << 7)
        | 0x23
}
const fn enc_b(f3: u32, rs1: u32, rs2: u32, imm13: i32) -> u32 {
    let u = (imm13 as u32) & 0x1fff;
    let b12 = (u >> 12) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0x0f;
    let b11 = (u >> 11) & 1;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((f3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}
const fn enc_jal(rd: u32, imm21: i32) -> u32 {
    let u = (imm21 as u32) & 0x1f_ffff;
    let b20 = (u >> 20) & 1;
    let b10_1 = (u >> 1) & 0x3ff;
    let b11 = (u >> 11) & 1;
    let b19_12 = (u >> 12) & 0xff;
    (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 0x1f) << 7) | 0x6f
}
const fn enc_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0xf_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}
const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    enc_i(imm12, rs1, 0x0, rd, 0x13)
}
const fn enc_slli(rd: u32, rs1: u32, shamt: u32) -> u32 {
    ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_srli(rd: u32, rs1: u32, shamt: u32) -> u32 {
    ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x5 << 12) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    enc_i(imm12, rs1, 0x3, rd, 0x03)
}
const fn enc_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
    enc_s(rs1, rs2, 0x3, imm12)
}
const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
}
const fn enc_sub(rd: u32, rs1: u32, rs2: u32) -> u32 {
    enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
}
const fn enc_sll(rd: u32, rs1: u32, rs2: u32) -> u32 {
    enc_r(0x00, rs2, rs1, 0x1, rd, 0x33)
}
const fn enc_and(rd: u32, rs1: u32, rs2: u32) -> u32 {
    enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)
}
const fn enc_or(rd: u32, rs1: u32, rs2: u32) -> u32 {
    enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
}
const fn enc_vsetvli(rd: u32, rs1: u32, vtypei: u32) -> u32 {
    ((vtypei & 0x7ff) << 20) | ((rs1 & 0x1f) << 15) | (0x7 << 12) | ((rd & 0x1f) << 7) | 0x57
}
const fn enc_vmem(vm: u32, rs1: u32, vreg: u32, op: u32) -> u32 {
    ((vm & 1) << 25) | ((rs1 & 0x1f) << 15) | (0x7 << 12) | ((vreg & 0x1f) << 7) | (op & 0x7f)
}
const fn enc_opv(f6: u32, vm: u32, vs2: u32, vs1: u32, f3: u32, vd: u32) -> u32 {
    ((f6 & 0x3f) << 26)
        | ((vm & 1) << 25)
        | ((vs2 & 0x1f) << 20)
        | ((vs1 & 0x1f) << 15)
        | ((f3 & 0x7) << 12)
        | ((vd & 0x1f) << 7)
        | 0x57
}
const fn enc_amo(f5: u32, rs2: u32, rs1: u32, rd: u32) -> u32 {
    enc_r(f5 << 2, rs2, rs1, 0x3, rd, 0x2f)
}
const fn enc_seed(rd: u32) -> u32 {
    enc_i(0x015, 0, 0x1, rd, 0x73)
}
const FENCE_RW_RW: u32 = 0x0330_000f;
const FENCE_TSO: u32 = 0x8330_000f;
const RET: u32 = 0x0000_8067;

enum AsmItem {
    Word(u32),
    Branch {
        f3: u32,
        rs1: u32,
        rs2: u32,
        label: &'static str,
    },
    Jump {
        rd: u32,
        label: &'static str,
    },
}

struct MiniAsm {
    items: Vec<AsmItem>,
    labels: BTreeMap<&'static str, usize>,
}

impl MiniAsm {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            labels: BTreeMap::new(),
        }
    }
    fn label(&mut self, name: &'static str) {
        self.labels.insert(name, self.items.len());
    }
    fn emit(&mut self, w: u32) {
        self.items.push(AsmItem::Word(w));
    }
    fn beq(&mut self, rs1: u32, rs2: u32, label: &'static str) {
        self.items.push(AsmItem::Branch {
            f3: 0x0,
            rs1,
            rs2,
            label,
        });
    }
    fn bne(&mut self, rs1: u32, rs2: u32, label: &'static str) {
        self.items.push(AsmItem::Branch {
            f3: 0x1,
            rs1,
            rs2,
            label,
        });
    }
    fn bltu(&mut self, rs1: u32, rs2: u32, label: &'static str) {
        self.items.push(AsmItem::Branch {
            f3: 0x6,
            rs1,
            rs2,
            label,
        });
    }
    fn bgeu(&mut self, rs1: u32, rs2: u32, label: &'static str) {
        self.items.push(AsmItem::Branch {
            f3: 0x7,
            rs1,
            rs2,
            label,
        });
    }
    fn j(&mut self, label: &'static str) {
        self.items.push(AsmItem::Jump { rd: 0, label });
    }
    fn assemble(self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.items.len());
        for (idx, item) in self.items.into_iter().enumerate() {
            match item {
                AsmItem::Word(w) => out.push(w),
                AsmItem::Branch {
                    f3,
                    rs1,
                    rs2,
                    label,
                } => {
                    let target = *self.labels.get(label).expect("missing branch label");
                    let off = ((target as i32) - (idx as i32)) * 4;
                    out.push(enc_b(f3, rs1, rs2, off));
                }
                AsmItem::Jump { rd, label } => {
                    let target = *self.labels.get(label).expect("missing jump label");
                    let off = ((target as i32) - (idx as i32)) * 4;
                    out.push(enc_jal(rd, off));
                }
            }
        }
        out
    }
}

fn admit_binary(
    cas: &CasStore,
    checked: &CheckedSpec,
    spec_bytes: &[u8],
    words: &[u32],
    kid: CoreKernelId,
) {
    let bin_bytes = encode_program_bytes(words);
    let rep_cost = static_rv64_cost(words);
    let mut body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(to_admit_behavior_id(checked.behavior_id)),
        Some(to_admit_deploy_id(checked.deploy_id)),
        wrela_admit::cas::TargetDescriptor::rv64im_default(),
        admit_sha256(&bin_bytes),
        bin_bytes.len() as u64,
        checked.max_effects(),
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "root".to_string(),
        true,
        Some(admit_sha256(spec_bytes)),
        None,
        None,
        None,
        Vec::new(),
        AdmitCostBound::from_linear(16, 128, 8, 64, 8, 32, 0, 8),
        checked.size_range().0,
        checked.representative_n(),
        CompositionStyle::Standalone,
        classify_rv64_niche(words, false, CompositionStyle::Standalone),
        6,
        6,
        vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ],
        None,
        None,
        None,
    );
    body.representative_cost = to_admit_cost_vec(rep_cost);
    let receipt = AdmissionReceipt::new(body, ReceiptTelemetry::now(1));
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
    let mut idx = wrela_admit::cas::CandidateIndex::new(bid);
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_obj(&idx.to_json().to_canonical_string().into_bytes());
    write_head(
        &wrela_admit::cas::HeadSlot::Candidates(bid),
        ib,
        "fixture candidates",
    );
}

// ===========================================================================
// 1. ALL 5 `rv64_cost.rs` ISA Divergences vs `lean/core/WrelaCore/Isa/Rv64.lean`
// ===========================================================================

#[test]
fn p2_rv64_cost_all_5_divergences_fence_tso_lr_clear_vtype_vill_and_zkr_seed() {
    let pure_mode = ElfMode::Pure {
        meta_args: [2, 0, 0, 0, 0],
        out_words: 1,
        out_is_array: false,
    };

    // --- Divergence 1: `FENCE.TSO` (`0x8330_000f`) ---
    assert_eq!(
        classify_rv64_word_cost(FENCE_TSO),
        Some(CostVec {
            alu: 0,
            mem: 1,
            branch: 0,
            mul_div: 0
        })
    );
    // Malformed fm != 0 non-TSO fence must still be rejected.
    assert_eq!(classify_rv64_word_cost(0x8320_000f), None);
    let tso_prog = vec![FENCE_TSO, enc_addi(10, 0, 7), RET];
    assert_eq!(
        measure_rv64im_dynamic_cost(&tso_prog, &[1, 2], pure_mode, 100),
        Some(CostVec {
            alu: 1,
            mem: 1,
            branch: 1,
            mul_div: 0
        })
    );

    // --- Divergence 2: `lrReservation` cleared on loads, stores, branches, jumps, FENCE/TSO,
    //     MUL/DIV/REM, Zbb, RVV, and Zkr SEED (preserved ONLY on base RV64I ALU) ---
    let check_lr_cleared = |setup: &[u32], intervening: &[u32], expected_cleared: bool| {
        let mut a = MiniAsm::new();
        for &w in setup {
            a.emit(w);
        }
        a.emit(enc_amo(0x02, 0, 10, 5)); // lr.d x5, (x10)
        for &w in intervening {
            a.emit(w);
        }
        a.emit(enc_amo(0x03, 5, 10, 7)); // sc.d x7, x5, (x10) -> x7=0 if kept, 1 if cleared!
        a.bne(7, 0, "cleared");
        // Marker: 10 extra ALU ops executed ONLY if reservation survived!
        for _ in 0..10 {
            a.emit(enc_addi(30, 30, 0));
        }
        a.label("cleared");
        a.emit(RET);
        let words = a.assemble();
        let cost = measure_rv64im_dynamic_cost(&words, &[42, 99], pure_mode, 200)
            .expect("lr/sc probe must execute cleanly");
        if expected_cleared {
            assert!(
                cost.alu < 10,
                "expected lrReservation to be CLEARED (alu < 10), got {cost:?}"
            );
        } else {
            assert!(
                cost.alu >= 10,
                "expected lrReservation to be PRESERVED (alu >= 10), got {cost:?}"
            );
        }
    };

    // Base RV64I ALU preserves lrReservation:
    check_lr_cleared(&[], &[enc_addi(6, 5, 1)], false);
    // Load clears lrReservation:
    check_lr_cleared(&[], &[enc_ld(6, 10, 8)], true);
    // Store clears lrReservation:
    check_lr_cleared(&[], &[enc_sd(10, 5, 8)], true);
    // Branch (not-taken!) clears lrReservation:
    check_lr_cleared(&[], &[enc_b(0x1, 0, 0, 4)], true);
    // Jump (JAL +4) clears lrReservation:
    check_lr_cleared(&[], &[enc_jal(6, 4)], true);
    // FENCE & FENCE.TSO clear lrReservation:
    check_lr_cleared(&[], &[FENCE_RW_RW], true);
    check_lr_cleared(&[], &[FENCE_TSO], true);
    // RV64M MUL / DIVU / REMU / MULW clear lrReservation:
    check_lr_cleared(&[], &[enc_r(0x01, 5, 5, 0x0, 6, 0x33)], true); // MUL
    check_lr_cleared(&[], &[enc_r(0x01, 5, 5, 0x5, 6, 0x33)], true); // DIVU
    check_lr_cleared(&[], &[enc_r(0x01, 5, 5, 0x7, 6, 0x33)], true); // REMU
    check_lr_cleared(&[], &[enc_r(0x01, 5, 5, 0x0, 6, 0x3b)], true); // MULW
    // Zbb CLZ / MINU clear lrReservation:
    check_lr_cleared(&[], &[enc_i(0x600, 5, 0x1, 6, 0x13)], true); // CLZ
    check_lr_cleared(&[], &[enc_r(0x05, 5, 5, 0x5, 6, 0x33)], true); // MINU
    // RVV vsetvli / vadd.vv clear lrReservation:
    check_lr_cleared(&[], &[enc_vsetvli(6, 11, 0x018)], true);
    check_lr_cleared(
        &[enc_vsetvli(6, 11, 0x018)],
        &[enc_opv(0x00, 1, 2, 1, 0x0, 3)],
        true,
    );
    // Zkr SEED (both rd != x0 and rd == x0!) clears lrReservation:
    check_lr_cleared(&[], &[enc_seed(6)], true);
    check_lr_cleared(&[], &[enc_seed(0)], true);

    // --- Divergence 3: `vta`/`vma` bits in `vtype` (`0x018`, `0x058`, `0x098`, `0x0d8`) ---
    for valid_vt in [0x018u32, 0x058, 0x098, 0x0d8] {
        assert!(
            is_valid_vtype_e64_m1(valid_vt),
            "expected valid e64,m1 vtype 0x{valid_vt:03x}"
        );
        let rvv_prog = vec![
            enc_vsetvli(5, 11, valid_vt),    // alu
            enc_vmem(1, 10, 1, 0x07),        // vle64 v1, (x10) [mem]
            enc_opv(0x00, 1, 1, 1, 0x0, 2),  // vadd.vv v2, v1, v1 [alu]
            enc_opv(0x10, 1, 2, 0, 0x2, 10), // vmv.x.s x10, v2 [alu]
            RET,                             // branch
        ];
        assert_eq!(
            measure_rv64im_dynamic_cost(&rvv_prog, &[11, 22], pure_mode, 100),
            Some(CostVec {
                alu: 3,
                mem: 1,
                branch: 1,
                mul_div: 0
            }),
            "RVV execution must succeed for vtypei=0x{valid_vt:03x}"
        );
    }
    assert!(!is_valid_vtype_e64_m1(0x010)); // e32, m1
    assert!(!is_valid_vtype_e64_m1(0x019)); // e64, m2
    assert!(!is_valid_vtype_e64_m1(0x118)); // reserved bit set

    // --- Divergence 4: Unsupported `vsetvli` sets `vill=true, vl=0, rd=0` instead of trapping ---
    let mut a_vill = MiniAsm::new();
    a_vill.emit(enc_addi(5, 0, 99)); // x5 = 99 (non-zero before vsetvli)
    a_vill.emit(enc_vsetvli(5, 11, 0x010)); // unsupported e32 -> MUST NOT trap, sets x5 = 0, vill = true!
    a_vill.beq(5, 0, "rd_was_zero");
    // Only reached if rd was NOT zeroed:
    for _ in 0..10 {
        a_vill.emit(enc_addi(30, 30, 0));
    }
    a_vill.label("rd_was_zero");
    a_vill.emit(RET);
    let vill_cost = measure_rv64im_dynamic_cost(&a_vill.assemble(), &[1, 2], pure_mode, 100)
        .expect("unsupported vsetvli must set vill=true, vl=0, rd=0 without trapping");
    assert_eq!(
        vill_cost,
        CostVec {
            alu: 2,
            mem: 0,
            branch: 2,
            mul_div: 0
        }
    );

    // Executing a vector op while `vill=true` traps (`None`):
    let vill_trap_prog = vec![
        enc_vsetvli(5, 11, 0x010),      // sets vill=true
        enc_opv(0x00, 1, 1, 1, 0x0, 2), // vadd.vv while vill=true -> traps!
        RET,
    ];
    assert_eq!(
        measure_rv64im_dynamic_cost(&vill_trap_prog, &[1, 2], pure_mode, 100),
        None
    );

    // Reconfiguring with a valid `vsetvli` clears `vill=false` and allows vector ops again:
    let vill_recover_prog = vec![
        enc_vsetvli(5, 11, 0x010),      // unsupported -> vill=true
        enc_vsetvli(5, 11, 0x0d8),      // valid e64,m1,ta,ma -> vill=false
        enc_opv(0x00, 1, 1, 1, 0x0, 2), // succeeds!
        RET,
    ];
    assert_eq!(
        measure_rv64im_dynamic_cost(&vill_recover_prog, &[1, 2], pure_mode, 100),
        Some(CostVec {
            alu: 3,
            mem: 0,
            branch: 1,
            mul_div: 0
        })
    );

    // --- Divergence 5: Zkr `SEED` (`csrrw rd, 0x015, x0`) deterministic OPST=ES16 & `rd=x0` suppression ---
    let seed_val = 0x1234_5678_9abc_def0u64;
    let mut ref_rng = SplitMix64::new(seed_val);
    let exp_w0 = format_zkr_seed_es16(ref_rng.next_u64());
    let exp_w1 = format_zkr_seed_es16(ref_rng.next_u64());
    assert_eq!(exp_w0 >> 30, 2, "OPST must be ES16 (0b10)");
    assert_eq!(exp_w0 & 0xffff_ffff_3fff_0000, 0);

    // Program checks:
    //  1) `seed x5` produces OPST == ES16 (`(x5 >> 30) == 2`)
    //  2) `seed x0` DOES NOT advance entropy index
    //  3) next `seed x6` receives `exp_w1` (low 16 bits match `exp_w1 & 0xffff` via input_words[0]!)
    let mut a_seed = MiniAsm::new();
    a_seed.emit(enc_seed(5)); // draws exp_w0
    a_seed.emit(enc_srli(28, 5, 30)); // x28 = OPST bits
    a_seed.emit(enc_addi(29, 0, 2)); // x29 = 2 (ES16)
    a_seed.bne(28, 29, "bad");
    a_seed.emit(enc_seed(0)); // rd == x0 MUST suppress entropy advancement!
    a_seed.emit(enc_seed(6)); // must draw exp_w1 (NOT exp_w2!)
    a_seed.emit(enc_ld(7, 10, 0)); // x7 = input_words[0] = exp_w1
    a_seed.bne(6, 7, "bad");
    a_seed.emit(RET);
    a_seed.label("bad");
    for _ in 0..10 {
        a_seed.emit(enc_addi(30, 30, 0));
    }
    a_seed.emit(RET);

    let seed_prog = a_seed.assemble();
    let seed_cost =
        measure_rv64im_dynamic_cost_seeded(&seed_prog, &[exp_w1, 0], pure_mode, 100, seed_val)
            .expect("Zkr SEED program must execute cleanly");
    assert!(
        seed_cost.alu < 10,
        "SEED OPST=ES16 and rd=x0 suppression check failed (took 'bad' branch): {seed_cost:?}"
    );
    assert_eq!(
        seed_cost,
        CostVec {
            alu: 5,    // 3x seed + srli + addi
            mem: 1,    // ld
            branch: 3, // 2x bne + ret
            mul_div: 0
        }
    );
}

// ===========================================================================
// 2. Cluster DST: `.cas/` --spec, deploy_topology N/f, --allow-unverified-bin,
//    effects validation, non-resetting ephemeral replay, Causal convergence, O(quorum)
// ===========================================================================

#[test]
fn p2_cluster_dst_cas_spec_topology_validation_unverified_bin_rejection_and_effects() {
    let dir = temp_dir("cluster_spec_effects");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();

    // 1. Raw unverified `--bin` MUST be rejected without `--allow-unverified-bin`!
    let ledger_spec = r#"
        machine cluster_p2_ledger {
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
    let checked = check_bytes(ledger_spec.as_bytes(), DEFAULTS).unwrap();

    // Build ledger binary parameterized by emitted effect tag (0 = declared `audit`, 9 = undeclared!).
    let build_ledger_bin = |effect_tag: i32, emit_on_reject: bool| -> Vec<u32> {
        let mut a = MiniAsm::new();
        for k in 0..4i32 {
            a.emit(enc_ld(5, 10, k * 8));
            a.emit(enc_sd(16, 5, k * 8));
        }
        a.bne(12, 0, "reject");
        a.emit(enc_addi(5, 0, 4));
        a.bgeu(13, 5, "reject");
        a.bgeu(14, 5, "reject");
        a.beq(13, 14, "reject");
        a.emit(enc_slli(7, 13, 3));
        a.emit(enc_add(7, 16, 7));
        a.emit(enc_ld(6, 7, 0));
        a.bltu(6, 15, "reject");
        a.emit(enc_slli(29, 14, 3));
        a.emit(enc_add(29, 16, 29));
        a.emit(enc_ld(28, 29, 0));
        a.emit(enc_add(30, 28, 15));
        a.bltu(30, 28, "reject");
        a.emit(enc_sub(6, 6, 15));
        a.emit(enc_sd(7, 6, 0));
        a.emit(enc_sd(29, 30, 0));
        a.emit(enc_addi(31, 0, effect_tag));
        a.emit(enc_sd(17, 31, 0));
        a.emit(enc_sd(17, 13, 8));
        a.emit(enc_sd(17, 14, 16));
        a.emit(enc_sd(17, 15, 24));
        a.emit(enc_addi(10, 0, 0));
        a.emit(enc_addi(11, 0, 0));
        a.emit(enc_addi(12, 0, 1));
        a.emit(RET);
        a.label("reject");
        a.emit(enc_addi(10, 0, 1));
        a.emit(enc_addi(11, 0, 0));
        if emit_on_reject {
            a.emit(enc_sd(17, 0, 0));
            a.emit(enc_addi(12, 0, 1));
        } else {
            a.emit(enc_addi(12, 0, 0));
        }
        a.emit(RET);
        a.assemble()
    };

    let good_words = build_ledger_bin(0, false);
    let raw_bin_path = dir.join("raw_ledger.bin");
    fs::write(&raw_bin_path, encode_program_bytes(&good_words)).unwrap();

    let reject_raw_args: Vec<String> = vec![
        "--cluster",
        "--bin",
        raw_bin_path.to_str().unwrap(),
        "--ticks",
        "100",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let err_raw = cmd_dst(&reject_raw_args)
        .expect_err("`wrela dst --cluster --bin` must reject raw unverified binary without flag");
    assert!(
        err_raw.contains("--allow-unverified-bin"),
        "expected --allow-unverified-bin hint, got: {err_raw}"
    );

    // Explicit `--allow-unverified-bin` works cleanly:
    let allow_raw_args: Vec<String> = vec![
        "--cluster",
        "--bin",
        raw_bin_path.to_str().unwrap(),
        "--allow-unverified-bin",
        "--ticks",
        "120",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_dst(&allow_raw_args).expect("explicit --allow-unverified-bin must succeed");

    // 2. Real `.cas/`-verified `--spec` execution via `cmd_dst` AND `build_verified_cluster_backend`!
    admit_binary(&cas, &checked, ledger_spec.as_bytes(), &good_words, kid);
    let spec_file = dir.join("cluster_p2_ledger.wrela");
    fs::write(&spec_file, ledger_spec).unwrap();
    let spec_cli_args: Vec<String> = vec![
        "--cluster",
        "--spec",
        spec_file.to_str().unwrap(),
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--nodes",
        "4",
        "--faulty",
        "1",
        "--ticks",
        "200",
        "--seed",
        "2026",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_dst(&spec_cli_args).expect("`wrela dst --cluster --spec` loading from .cas/ must succeed");

    let verified_backend =
        build_verified_cluster_backend(checked.clone(), &cas, kid, false, Some(vec![100; 4]))
            .unwrap();
    let rep_ok = run_cluster_dst(&ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 220,
        seed: 77,
        backend: verified_backend,
        ..ClusterDstConfig::default()
    })
    .expect("verified CAS binary cluster DST must pass");
    assert!(
        rep_ok.effects_validated > 0,
        "emitted effects must be validated and counted, not discarded"
    );
    // Incremental O(quorum) verification: cert verifications must match total commits (~O(commits)),
    // NOT O(ticks * commits)!
    assert_eq!(
        rep_ok.incremental_cert_verifications, rep_ok.total_commits,
        "incremental per-tick verification must verify each newly committed entry once (O(commits)), not every tick"
    );

    // 3. Undeclared effect tag emitted by binary MUST fail with CLUSTER EFFECT VIOLATION!
    let bad_tag_words = build_ledger_bin(9, false);
    let err_tag = run_cluster_dst(&ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 200,
        seed: 77,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "bad_tag.bin".to_string(),
            words: bad_tag_words,
            init_state: vec![100, 100, 100, 100],
            max_effects: 4,
            durable_mask: vec![true; 4],
            checked: Some(Box::new(checked.clone())),
            conserved_slice: None,
        },
        ..ClusterDstConfig::default()
    })
    .expect_err("undeclared effect tag 9 must be caught as CLUSTER EFFECT VIOLATION");
    assert!(
        err_tag.contains("CLUSTER EFFECT VIOLATION") && err_tag.contains("undeclared effect tag 9"),
        "got: {err_tag}"
    );

    // 4. Emitting an effect on a rejected step MUST fail with CLUSTER EFFECT VIOLATION!
    let bad_rej_words = build_ledger_bin(0, true);
    let err_rej = run_cluster_dst(&ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 200,
        seed: 77,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "bad_rej_eff.bin".to_string(),
            words: bad_rej_words,
            init_state: vec![0, 0, 0, 0], // forces every transfer to reject!
            max_effects: 4,
            durable_mask: vec![true; 4],
            checked: Some(Box::new(checked)),
            conserved_slice: None,
        },
        ..ClusterDstConfig::default()
    })
    .expect_err("effect emitted on rejected step must be caught as CLUSTER EFFECT VIOLATION");
    assert!(
        err_rej.contains("CLUSTER EFFECT VIOLATION") && err_rej.contains("rejected"),
        "got: {err_rej}"
    );

    // 5. Validate `deploy_topology` node count `N` and `at_most f of N` from `bft_payment_cluster.wrela`!
    let bft_spec_bytes = fs::read(root.join("specs/machines/bft_payment_cluster.wrela")).unwrap();
    let bft_checked = check_bytes(&bft_spec_bytes, DEFAULTS).unwrap();
    let topo = extract_spec_cluster_topology(&bft_checked);
    assert_eq!(topo.topology_nodes, Some(4));
    assert_eq!(topo.at_most_faulty, Some(1));
    assert_eq!(topo.at_most_total, Some(4));

    let dummy_noop = vec![
        enc_addi(10, 0, 0),
        enc_addi(11, 0, 0),
        enc_addi(12, 0, 0),
        RET,
    ];
    let n_words = bft_checked.lowered.state_word_count();
    let bft_backend = ClusterNodeBackend::VerifiedRv64Binary {
        label: "bft_topo_check".to_string(),
        words: dummy_noop,
        init_state: vec![0; n_words],
        max_effects: 8,
        durable_mask: vec![true; n_words],
        checked: Some(Box::new(bft_checked)),
        conserved_slice: None,
    };

    // Wrong node count N=7 (spec declares deploy topology nodes=4 & at_most 1 of 4):
    let err_n = run_cluster_dst(&ClusterDstConfig {
        nodes: 7,
        faulty: 1,
        ticks: 10,
        backend: bft_backend.clone(),
        ..ClusterDstConfig::default()
    })
    .expect_err("mismatched deploy_topology nodes=7 vs spec nodes=4 must fail");
    assert!(err_n.contains("deploy topology nodes (4)"), "got: {err_n}");

    // Excessive faulty count f=2 on N=4 (exceeds both 3f+1 and at_most 1 of 4):
    let err_f = run_cluster_dst(&ClusterDstConfig {
        nodes: 4,
        faulty: 2,
        ticks: 10,
        backend: bft_backend,
        ..ClusterDstConfig::default()
    })
    .expect_err("excessive faulty=2 must fail");
    assert!(
        err_f.contains("3*faulty + 1") || err_f.contains("at_most 1 of 4"),
        "got: {err_f}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p2_cluster_dst_ephemeral_preserved_across_non_crash_replay_and_causal_convergence() {
    // --- A. Ephemeral-dependent durable transition across non-crash ticks ---
    // State: word 0 (durable `acc`), word 1 (ephemeral `streak`).
    // Every tx computes:
    //   acc'    = acc + streak + 1
    //   streak' = streak + 1
    // If `replay_tx_canonical` falsely reset ephemeral `streak` to 0 on every tx, it would compute
    // `acc' = acc + 1` instead of `acc + streak + 1` and falsely fail with REPLAY STATE VIOLATION!
    let eph_dep_words = vec![
        enc_ld(5, 10, 0),   // x5 = acc (durable)
        enc_ld(6, 10, 8),   // x6 = streak (ephemeral)
        enc_addi(6, 6, 1),  // streak' = streak + 1
        enc_add(5, 5, 6),   // acc' = acc + streak'
        enc_sd(16, 5, 0),   // out[0] = acc'
        enc_sd(16, 6, 8),   // out[1] = streak'
        enc_addi(10, 0, 0), // status = 0
        enc_addi(11, 5, 0), // reply = acc'
        enc_addi(12, 0, 0), // effects = 0
        RET,
    ];
    let rep_eph = run_cluster_dst(&ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 260,
        seed: 0xE9E0_9999,
        partition_rate: 10,
        drop_rate: 5,
        dup_rate: 5,
        reorder_rate: 15,
        crash_rate: 0, // zero crashes: ephemeral streak MUST survive across every tx!
        clock_skew_ms: 25,
        byzantine_rate: 30,
        consistency: ConsistencyModel::Linearizable,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "eph_preserved_non_crash.bin".to_string(),
            words: eph_dep_words,
            init_state: vec![0, 0],
            max_effects: 0,
            durable_mask: vec![true, false],
            checked: None,
            conserved_slice: None,
        },
    })
    .expect("replay_tx_canonical must preserve ephemeral words across non-crash ticks");
    assert!(rep_eph.min_honest_committed >= 4);
    for s in &rep_eph.node_summaries {
        if !s.is_byzantine {
            let k = s.committed_len as u64;
            // Triangular number: sum_{j=1..=k} j = k*(k+1)/2
            assert_eq!(s.final_state[0], k * (k + 1) / 2);
            assert_eq!(s.final_state[1], 0);
            assert_eq!(s.final_live_state[1], k);
        }
    }

    // --- B. Genuine Causal State Convergence on a NON-COMMUTATIVE RV64IM binary! ---
    // Non-commutative affine step: `state[0]' = state[0] * 3 + (src + 1) * 7 + amt`
    // Applying concurrent ops `(opA, opB)` vs `(opB, opA)` yields completely different states
    // unless Causal mode heals partitions, drains quiescence, and converges deterministically!
    let noncomm_words = vec![
        enc_ld(5, 10, 0),                 // x5 = state[0]
        enc_addi(6, 0, 3),                // x6 = 3
        enc_r(0x01, 6, 5, 0x0, 5, 0x33),  // x5 = x5 * 3
        enc_addi(7, 13, 1),               // x7 = src + 1
        enc_addi(28, 0, 7),               // x28 = 7
        enc_r(0x01, 28, 7, 0x0, 7, 0x33), // x7 = (src + 1) * 7
        enc_add(5, 5, 7),                 // x5 += (src + 1) * 7
        enc_add(5, 5, 15),                // x5 += amt
        enc_sd(16, 5, 0),                 // out[0] = state[0]'
        enc_addi(10, 0, 0),               // status = 0
        enc_addi(11, 5, 0),               // reply = state[0]'
        enc_addi(12, 0, 0),               // effects = 0
        RET,
    ];
    let causal_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 450,
        seed: 0xCA05_C001,
        partition_rate: 30,
        drop_rate: 15,
        dup_rate: 15,
        reorder_rate: 35,
        crash_rate: 15,
        clock_skew_ms: 50,
        byzantine_rate: 40,
        consistency: ConsistencyModel::Causal,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "noncomm_causal.bin".to_string(),
            words: noncomm_words,
            init_state: vec![1],
            max_effects: 0,
            durable_mask: vec![true],
            checked: None,
            conserved_slice: None,
        },
    };
    let rep_causal = run_cluster_dst(&causal_cfg)
        .expect("Causal mode with non-commutative RV64IM binary must converge after quiescence");
    assert!(rep_causal.causal_converged);
    assert!(rep_causal.quiescence_ticks > 0);
    assert_eq!(
        rep_causal.min_honest_committed, rep_causal.max_honest_committed,
        "after quiescence all non-faulty nodes must have converged to identical committed op counts"
    );
    assert!(rep_causal.min_honest_committed >= 5);
    let expected_state = &rep_causal.node_summaries[0].final_state;
    for s in &rep_causal.node_summaries {
        if !s.is_byzantine {
            assert_eq!(
                &s.final_state, expected_state,
                "honest node {} failed to converge to identical durable state",
                s.node_id
            );
        }
    }
    // Verify incremental cert verification complexity: O(commits), never O(ticks * commits)!
    assert_eq!(
        rep_causal.incremental_cert_verifications,
        rep_causal.total_commits
    );

    // --- C. Negative probe: DivergeCausalState MUST be caught as CAUSAL CONVERGENCE VIOLATION ---
    let err_div = run_cluster_dst_with_probe(&causal_cfg, ClusterSafetyProbe::DivergeCausalState)
        .expect_err("non-convergent honest durable state after quiescence must be caught");
    assert!(
        err_div.contains("CLUSTER CAUSAL CONVERGENCE VIOLATION"),
        "expected CLUSTER CAUSAL CONVERGENCE VIOLATION, got: {err_div}"
    );
}

// ===========================================================================
// 3. `ExternFaultSim`: `.cas/` --spec + REAL 133-word 3-handler `rmq_pg_worker`
// ===========================================================================

/// Real 133-word 3-handler RV64IM binary faithfully implementing `specs/machines/rmq_pg_worker.wrela`:
/// - `cmd=0`: `begin_delivery(delivery_tag, msg_id, payload)`
/// - `cmd=1`: `ack_duplicate(delivery_tag, msg_id)`
/// - `cmd=2`: `on_pg_commit_result(tx_id, outcome)` (`0=Committed`, `1=Deadlocked`, `2=TimeoutAmbiguous`)
///
/// Optional fault injection flags construct adversarial binaries to verify simulator detection!
fn build_three_handler_rmq_pg_worker_words(
    bug_ack_on_rollback: bool,
    bug_skip_dup_guard: bool,
) -> Vec<u32> {
    let mut a = MiniAsm::new();

    // Copy all 133 words (`133 * 8 = 1064` bytes) from IN_BASE (x10) to OUT_BASE (x16).
    a.emit(enc_addi(5, 0, 0)); // offset = 0
    a.emit(enc_addi(6, 0, 1064)); // limit = 133 * 8
    a.label("copy_loop");
    a.emit(enc_add(7, 10, 5));
    a.emit(enc_ld(28, 7, 0));
    a.emit(enc_add(29, 16, 5));
    a.emit(enc_sd(29, 28, 0));
    a.emit(enc_addi(5, 5, 8));
    a.bltu(5, 6, "copy_loop");

    // Dispatch on cmd (x12): 0=begin_delivery, 1=ack_duplicate, 2=on_pg_commit_result
    a.beq(12, 0, "h_begin");
    a.emit(enc_addi(5, 0, 1));
    a.beq(12, 5, "h_ack_dup");
    a.emit(enc_addi(5, 0, 2));
    a.beq(12, 5, "h_commit_res");
    a.j("reject");

    // --- cmd=0: begin_delivery(x13=delivery_tag, x14=msg_id, x15=payload) ---
    a.label("h_begin");
    a.emit(enc_ld(5, 16, 1032)); // has_inflight
    a.bne(5, 0, "reject");
    a.beq(13, 0, "reject"); // delivery_tag > 0
    a.emit(enc_addi(6, 0, 64));
    a.bgeu(14, 6, "reject"); // msg_id < 64
    if !bug_skip_dup_guard {
        a.emit(enc_ld(7, 16, 0)); // processed_ids
        a.emit(enc_addi(28, 0, 1));
        a.emit(enc_sll(28, 28, 14));
        a.emit(enc_and(29, 7, 28));
        a.bne(29, 0, "reject"); // !bit(processed_ids, msg_id)
    }
    a.emit(enc_addi(5, 0, 1));
    a.emit(enc_sd(16, 5, 1032)); // has_inflight = true
    a.emit(enc_sd(16, 13, 1040)); // inflight_tag = delivery_tag
    a.emit(enc_sd(16, 14, 1048)); // inflight_msg = msg_id
    a.emit(enc_sd(16, 15, 1056)); // inflight_payload = payload
    // Effect 0: pg_begin(tag=0, delivery_tag, 0, 0)
    a.emit(enc_addi(30, 0, TAG_EXT_PG_BEGIN as i32));
    a.emit(enc_sd(17, 30, 0));
    a.emit(enc_sd(17, 13, 8));
    a.emit(enc_sd(17, 0, 16));
    a.emit(enc_sd(17, 0, 24));
    // Effect 1: pg_upsert_if_absent(tag=1, delivery_tag, msg_id, payload)
    a.emit(enc_addi(30, 0, TAG_EXT_PG_UPSERT_IF_ABSENT as i32));
    a.emit(enc_sd(17, 30, 32));
    a.emit(enc_sd(17, 13, 40));
    a.emit(enc_sd(17, 14, 48));
    a.emit(enc_sd(17, 15, 56));
    // Effect 2: pg_commit(tag=2, delivery_tag, 0, 0)
    a.emit(enc_addi(30, 0, TAG_EXT_PG_COMMIT as i32));
    a.emit(enc_sd(17, 30, 64));
    a.emit(enc_sd(17, 13, 72));
    a.emit(enc_sd(17, 0, 80));
    a.emit(enc_sd(17, 0, 88));
    a.emit(enc_addi(10, 0, 0));
    a.emit(enc_addi(11, 0, 0));
    a.emit(enc_addi(12, 0, 3));
    a.emit(RET);

    // --- cmd=1: ack_duplicate(x13=delivery_tag, x14=msg_id) ---
    a.label("h_ack_dup");
    a.beq(13, 0, "reject");
    a.emit(enc_addi(6, 0, 64));
    a.bgeu(14, 6, "reject");
    a.emit(enc_ld(7, 16, 0));
    a.emit(enc_addi(28, 0, 1));
    a.emit(enc_sll(28, 28, 14));
    a.emit(enc_and(29, 7, 28));
    a.beq(29, 0, "reject"); // require bit(processed_ids, msg_id)
    a.emit(enc_addi(30, 0, TAG_EXT_RMQ_ACK as i32));
    a.emit(enc_sd(17, 30, 0));
    a.emit(enc_sd(17, 13, 8));
    a.emit(enc_sd(17, 0, 16));
    a.emit(enc_sd(17, 0, 24));
    a.emit(enc_addi(10, 0, 0));
    a.emit(enc_addi(11, 0, 0));
    a.emit(enc_addi(12, 0, 1));
    a.emit(RET);

    // --- cmd=2: on_pg_commit_result(x13=tx_id, x14=outcome) ---
    a.label("h_commit_res");
    a.emit(enc_ld(5, 16, 1032)); // has_inflight
    a.beq(5, 0, "reject");
    a.emit(enc_ld(6, 16, 1040)); // inflight_tag
    a.bne(13, 6, "reject");
    a.bne(14, 0, "h_rollback");
    // Committed (outcome == 0):
    a.emit(enc_ld(7, 16, 1048)); // inflight_msg
    a.emit(enc_ld(28, 16, 1056)); // inflight_payload
    a.emit(enc_ld(29, 16, 0)); // processed_ids
    a.emit(enc_addi(30, 0, 1));
    a.emit(enc_sll(30, 30, 7));
    a.emit(enc_or(29, 29, 30));
    a.emit(enc_sd(16, 29, 0)); // processed_ids |= 1 << inflight_msg
    a.emit(enc_slli(30, 7, 3)); // msg * 8
    a.emit(enc_add(31, 16, 30)); // OUT_BASE + msg * 8
    a.emit(enc_sd(31, 28, 8)); // committed_val[msg] = payload
    a.emit(enc_ld(29, 31, 520)); // write_count[msg]
    a.emit(enc_addi(29, 29, 1));
    a.emit(enc_sd(31, 29, 520)); // write_count[msg] += 1
    a.emit(enc_sd(16, 0, 1032)); // has_inflight = false
    a.emit(enc_sd(16, 0, 1040)); // inflight_tag = 0
    a.emit(enc_addi(30, 0, TAG_EXT_RMQ_ACK as i32));
    a.emit(enc_sd(17, 30, 0));
    a.emit(enc_sd(17, 13, 8));
    a.emit(enc_sd(17, 0, 16));
    a.emit(enc_sd(17, 0, 24));
    a.emit(enc_addi(10, 0, 0));
    a.emit(enc_addi(11, 0, 0));
    a.emit(enc_addi(12, 0, 1));
    a.emit(RET);

    // Deadlocked / TimeoutAmbiguous (outcome != 0): worker ITSELF clears inflight & emits rollback+nack!
    a.label("h_rollback");
    a.emit(enc_sd(16, 0, 1032)); // has_inflight = false
    a.emit(enc_sd(16, 0, 1040)); // inflight_tag = 0
    if bug_ack_on_rollback {
        a.emit(enc_addi(30, 0, TAG_EXT_RMQ_ACK as i32));
        a.emit(enc_sd(17, 30, 0));
        a.emit(enc_sd(17, 13, 8));
        a.emit(enc_sd(17, 0, 16));
        a.emit(enc_sd(17, 0, 24));
        a.emit(enc_addi(10, 0, 0));
        a.emit(enc_addi(11, 0, 0));
        a.emit(enc_addi(12, 0, 1));
    } else {
        a.emit(enc_addi(30, 0, TAG_EXT_PG_ROLLBACK as i32));
        a.emit(enc_sd(17, 30, 0));
        a.emit(enc_sd(17, 13, 8));
        a.emit(enc_sd(17, 0, 16));
        a.emit(enc_sd(17, 0, 24));
        a.emit(enc_addi(30, 0, TAG_EXT_RMQ_NACK_REQUEUE as i32));
        a.emit(enc_sd(17, 30, 32));
        a.emit(enc_sd(17, 13, 40));
        a.emit(enc_sd(17, 0, 48));
        a.emit(enc_sd(17, 0, 56));
        a.emit(enc_addi(10, 0, 0));
        a.emit(enc_addi(11, 0, 0));
        a.emit(enc_addi(12, 0, 2));
    }
    a.emit(RET);

    // --- Reject ---
    a.label("reject");
    a.emit(enc_addi(10, 0, 1));
    a.emit(enc_addi(11, 0, 0));
    a.emit(enc_addi(12, 0, 0));
    a.emit(RET);

    a.assemble()
}

#[test]
fn p2_extern_sim_real_3_handler_rmq_pg_worker_from_cas_spec_and_adversarial_mutants() {
    let dir = temp_dir("extern_sim_3h");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();

    let spec_bytes = br#"
import Postgres
import RabbitMQ

machine rmq_pg_worker {
  use vocab Postgres
  use vocab RabbitMQ

  param max_msg_id : U64 = 64

  state durable processed_ids : Bitset<64> = 0
  state durable committed_val : Array<U64>[64]
  state durable write_count : Array<U64>[64]

  state ephemeral has_inflight : Bool = false
  state ephemeral inflight_tag : U64 = 0
  state ephemeral inflight_msg : U64 = 0
  state ephemeral inflight_payload : U64 = 0

  invariant forall m in 0..max_msg_id: write_count[m] <= 1
  invariant forall m in 0..max_msg_id: (write_count[m] == 1) <-> bit(processed_ids, m)
  invariant !has_inflight -> (inflight_tag == 0)
  invariant has_inflight -> (inflight_tag > 0 && inflight_msg < max_msg_id && !bit(processed_ids, inflight_msg))

  on begin_delivery(delivery_tag : U64, msg_id : U64, payload : U64) -> Result<Unit, Reject> {
    require !has_inflight
    require delivery_tag > 0
    require msg_id < max_msg_id
    require !bit(processed_ids, msg_id)
    next has_inflight = true
    next inflight_tag = delivery_tag
    next inflight_msg = msg_id
    next inflight_payload = payload
    emit pg_begin(delivery_tag)
    emit pg_upsert_if_absent(delivery_tag, msg_id, payload)
    emit pg_commit(delivery_tag)
    reply ok(())
  }

  on ack_duplicate(delivery_tag : U64, msg_id : U64) -> Result<Unit, Reject> {
    require delivery_tag > 0
    require msg_id < max_msg_id
    require bit(processed_ids, msg_id)
    emit rmq_ack(delivery_tag)
    reply ok(())
  }

  on on_pg_commit_result(tx_id : U64, outcome : PgCommitOutcome) -> Result<Unit, Reject> {
    require has_inflight
    require tx_id == inflight_tag
    if outcome == PgCommitOutcome::Committed {
      next processed_ids = set_bit(processed_ids, inflight_msg)
      next committed_val[inflight_msg] = inflight_payload
      next write_count[inflight_msg] = write_count[inflight_msg] + 1
      next has_inflight = false
      next inflight_tag = 0
      emit rmq_ack(tx_id)
      reply ok(())
    } else {
      next has_inflight = false
      next inflight_tag = 0
      emit pg_rollback(tx_id)
      emit rmq_nack_requeue(tx_id)
      reply ok(())
    }
  }
}

deploy rmq_pg_worker {
  budget steps <= 512
  budget effects <= 4
  target(rv64im_zbb)
}
"#;
    let spec_path = dir.join("rmq_pg_worker_3h.wrela");
    fs::write(&spec_path, spec_bytes).unwrap();
    let checked = check_bytes(spec_bytes, DEFAULTS).unwrap();
    assert_eq!(checked.lowered.state_word_count(), RMQ_PG_STATE_WORDS);

    let words = build_three_handler_rmq_pg_worker_words(false, false);
    admit_binary(&cas, &checked, spec_bytes, &words, kid);

    let cfg = ExternFaultSimConfig {
        seed: 0x3A_0001,
        steps: 160,
        max_msg_id: 32,
        deadlock_rate: 20,
        ambiguous_commit_timeout_rate: 20,
        duplicate_delivery_rate: 35,
        reorder_rate: 25,
        invalid_call_rate: 8,
        pre_fsync_crash_rate: 12,
    };

    // 1. Run via `.cas/` verified spec (`ExternFaultSim::run_verified_spec`)!
    let r1 = ExternFaultSim::run_verified_spec(cfg.clone(), &checked, &cas, kid, false)
        .expect("verified 3-handler rmq_pg_worker from .cas/ must pass 160 steps");
    let r2 = ExternFaultSim::run_verified_spec(cfg.clone(), &checked, &cas, kid, false)
        .expect("repeat seeded run must pass");
    assert_eq!(r1.trace_digest, r2.trace_digest);
    assert_eq!(r1, r2);
    assert_eq!(r1.protocol, "three_handler_rmq_pg");
    assert_eq!(r1.final_state.len(), RMQ_PG_STATE_WORDS);
    assert_eq!(r1.double_write_violations, 0);
    assert_eq!(r1.ack_before_commit_violations, 0);
    assert!(r1.fresh_commits > 0);
    assert!(r1.duplicate_dedups > 0);
    assert!(
        r1.worker_rollbacks > 0,
        "worker binary itself must perform rollback/nack on PG deadlock/timeout"
    );
    assert!(r1.pg_deadlocks_injected > 0);
    assert!(r1.pg_ambiguous_timeouts_injected > 0);
    assert!(r1.pg_idempotent_upsert_dedups > 0);
    assert!(r1.pre_fsync_crashes > 0);
    assert!(r1.rejected_calls > 0);

    // 2. CLI `--extern-sim --spec` loads directly from `.cas/`!
    let cli_args: Vec<String> = vec![
        "--extern-sim",
        "--spec",
        spec_path.to_str().unwrap(),
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--seed",
        "123",
        "--steps",
        "50",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_dst(&cli_args).expect("`wrela dst --extern-sim --spec` from .cas/ must succeed");

    // 3. Auto-detection also recognizes raw 133-word 3-handler binary cleanly!
    let mut sim_auto = ExternFaultSim::new(ExternFaultSimConfig {
        steps: 40,
        ..cfg.clone()
    })
    .unwrap();
    let rep_auto = sim_auto.run_binary(&words).unwrap();
    assert_eq!(rep_auto.protocol, "three_handler_rmq_pg");
    assert!(rep_auto.worker_rollbacks > 0);

    // 4. Adversarial mutant A: worker ACKs instead of rolling back/nacking on deadlock/timeout!
    let bad_ack_words = build_three_handler_rmq_pg_worker_words(true, false);
    let mut sim_bad_ack = ExternFaultSim::new(ExternFaultSimConfig {
        seed: 7,
        steps: 40,
        deadlock_rate: 50,
        ambiguous_commit_timeout_rate: 0,
        duplicate_delivery_rate: 0,
        reorder_rate: 0,
        invalid_call_rate: 0,
        pre_fsync_crash_rate: 0,
        max_msg_id: 16,
    })
    .unwrap();
    let err_ack = sim_bad_ack
        .run_binary_with_protocol(
            &bad_ack_words,
            ExternWorkerProtocol::ThreeHandlerRmqPg,
            ThreeHandlerEffectTags::default(),
        )
        .expect_err("3-handler worker emitting RMQ_ACK on Deadlocked must be caught");
    assert!(
        err_ack.contains("ACK-BEFORE-COMMIT"),
        "expected ACK-BEFORE-COMMIT violation, got: {err_ack}"
    );

    // 5. Adversarial mutant B: worker skips `!bit(processed_ids, msg_id)` guard in begin_delivery!
    let bad_dup_words = build_three_handler_rmq_pg_worker_words(false, true);
    let mut sim_bad_dup = ExternFaultSim::new(ExternFaultSimConfig {
        seed: 9,
        steps: 50,
        deadlock_rate: 0,
        ambiguous_commit_timeout_rate: 0,
        duplicate_delivery_rate: 60,
        reorder_rate: 0,
        invalid_call_rate: 0,
        pre_fsync_crash_rate: 0,
        max_msg_id: 8,
    })
    .unwrap();
    let err_dup = sim_bad_dup
        .run_binary_with_protocol(
            &bad_dup_words,
            ExternWorkerProtocol::ThreeHandlerRmqPg,
            ThreeHandlerEffectTags::default(),
        )
        .expect_err(
            "3-handler worker accepting duplicate begin_delivery must be caught as DOUBLE-WRITE",
        );
    assert!(
        err_dup.contains("DOUBLE-WRITE"),
        "expected DOUBLE-WRITE violation, got: {err_dup}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 4. `compare-specs` & single-node `run_dst` P2 Fixes
// ===========================================================================

/// Real RV64IM binary search (`x10 = IN_BASE`, `x11 = len`, `x12 = target`):
/// Returns index `i` where `xs[i] == target`, or `len` if absent.
/// ONLY produces the right answer on SORTED arrays (breaks on unsorted inputs!).
fn build_binary_search_words() -> Vec<u32> {
    let mut a = MiniAsm::new();
    // x5 = lo = 0, x6 = hi = len (x11)
    a.emit(enc_addi(5, 0, 0));
    a.emit(enc_addi(6, 11, 0));
    a.label("loop");
    a.bgeu(5, 6, "not_found");
    // mid = lo + ((hi - lo) >> 1)
    a.emit(enc_sub(7, 6, 5));
    a.emit(enc_srli(7, 7, 1));
    a.emit(enc_add(7, 5, 7)); // x7 = mid
    a.emit(enc_slli(28, 7, 3));
    a.emit(enc_add(28, 10, 28));
    a.emit(enc_ld(29, 28, 0)); // x29 = xs[mid]
    a.beq(29, 12, "found");
    a.bltu(29, 12, "go_right");
    // xs[mid] > target -> hi = mid
    a.emit(enc_addi(6, 7, 0));
    a.j("loop");
    a.label("go_right");
    // xs[mid] < target -> lo = mid + 1
    a.emit(enc_addi(5, 7, 1));
    a.j("loop");
    a.label("found");
    a.emit(enc_addi(10, 7, 0));
    a.emit(RET);
    a.label("not_found");
    a.emit(enc_addi(10, 11, 0));
    a.emit(RET);
    a.assemble()
}

/// Linear scan returning an index matching `target` (or `len`) — agrees with `binary_search`
/// on sorted arrays with distinct hits, and explicitly checks sortedness first (returning `0xdead`
/// if an unsorted out-of-domain array were ever fed!).
fn build_sorted_checked_binary_search_words() -> Vec<u32> {
    let mut a = MiniAsm::new();
    // First assert `xs` is sorted ascending: if `xs[i] > xs[i+1]`, return 0xdead!
    a.emit(enc_addi(5, 0, 1)); // i = 1
    a.label("chk_loop");
    a.bgeu(5, 11, "sorted_ok");
    a.emit(enc_slli(28, 5, 3));
    a.emit(enc_add(28, 10, 28));
    a.emit(enc_ld(29, 28, -8)); // xs[i-1]
    a.emit(enc_ld(30, 28, 0)); // xs[i]
    a.bltu(30, 29, "unsorted_fail");
    a.emit(enc_addi(5, 5, 1));
    a.j("chk_loop");
    a.label("unsorted_fail");
    a.emit(enc_addi(10, 0, 0x7ff)); // sentinel mismatch if ever fed unsorted input!
    a.emit(RET);

    a.label("sorted_ok");
    // Same binary search logic:
    a.emit(enc_addi(5, 0, 0));
    a.emit(enc_addi(6, 11, 0));
    a.label("bs_loop");
    a.bgeu(5, 6, "not_found");
    a.emit(enc_sub(7, 6, 5));
    a.emit(enc_srli(7, 7, 1));
    a.emit(enc_add(7, 5, 7));
    a.emit(enc_slli(28, 7, 3));
    a.emit(enc_add(28, 10, 28));
    a.emit(enc_ld(29, 28, 0));
    a.beq(29, 12, "found");
    a.bltu(29, 12, "go_right");
    a.emit(enc_addi(6, 7, 0));
    a.j("bs_loop");
    a.label("go_right");
    a.emit(enc_addi(5, 7, 1));
    a.j("bs_loop");
    a.label("found");
    a.emit(enc_addi(10, 7, 0));
    a.emit(RET);
    a.label("not_found");
    a.emit(enc_addi(10, 11, 0));
    a.emit(RET);
    a.assemble()
}

#[test]
fn p2_compare_specs_preconditions_handlers_state_width_array_x10_and_cost_units() {
    let dir = temp_dir("compare_p2");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();

    // --- 1. Pure `require` preconditions (`specs/algorithms/binary_search.wrela`) ---
    let bs_bytes = fs::read(root.join("specs/algorithms/binary_search.wrela")).unwrap();
    let bs_checked = check_bytes(&bs_bytes, DEFAULTS).unwrap();
    let bs_a = build_binary_search_words();
    let bs_b = build_sorted_checked_binary_search_words();

    // Admit two distinct specs with the same sortedness precondition to compare through `.cas/`.
    let bs_b_src = String::from_utf8(bs_bytes.clone())
        .unwrap()
        .replace("spec binary_search", "spec binary_search_checked");
    let bs_b_checked = check_bytes(bs_b_src.as_bytes(), DEFAULTS).unwrap();
    admit_binary(&cas, &bs_checked, &bs_bytes, &bs_a, kid);
    admit_binary(&cas, &bs_b_checked, bs_b_src.as_bytes(), &bs_b, kid);

    let bs_rep = run_compare_specs(
        &bs_checked,
        &bs_b_checked,
        &cas,
        kid,
        &CompareSpecsConfig {
            seed: 42,
            steps: 25,
            ..CompareSpecsConfig::default()
        },
    )
    .expect("compare-specs must generate strictly sorted arrays satisfying binary_search require");
    assert!(
        bs_rep.is_behaviorally_equivalent(),
        "unsorted input would have caused bs_b to return sentinel 0x7ff: {:?}",
        bs_rep.divergences.first()
    );
    assert_eq!(bs_rep.diverging_steps, 0);
    assert_eq!(bs_rep.cost.cost_source, "dynamic");

    // --- 2. Compare BOTH `left.handlers()` AND `right.handlers()` (missing/extra handlers!) ---
    let spec_1h = r#"
        machine counter_1h {
          state durable v : U64 = 0
          on inc(delta : U64) -> Result<U64, Reject> {
            require delta <= 10
            require v + delta >= v
            next v = v + delta
            reply ok(v)
          }
          budget steps <= 64
        }
    "#;
    let spec_2h = r#"
        machine counter_2h {
          state durable v : U64 = 0
          on inc(delta : U64) -> Result<U64, Reject> {
            require delta <= 10
            require v + delta >= v
            next v = v + delta
            reply ok(v)
          }
          on dec(delta : U64) -> Result<U64, Reject> {
            require delta <= v
            next v = v - delta
            reply ok(v)
          }
          budget steps <= 64
        }
    "#;
    let c1 = check_bytes(spec_1h.as_bytes(), DEFAULTS).unwrap();
    let c2 = check_bytes(spec_2h.as_bytes(), DEFAULTS).unwrap();

    // 1-handler binary (accepts cmd=0, rejects cmd!=0)
    let mut a1 = MiniAsm::new();
    a1.emit(enc_ld(5, 10, 0));
    a1.emit(enc_sd(16, 5, 0));
    a1.bne(12, 0, "rej");
    a1.emit(enc_addi(6, 0, 11));
    a1.bgeu(13, 6, "rej");
    a1.emit(enc_add(7, 5, 13));
    a1.bltu(7, 5, "rej");
    a1.emit(enc_sd(16, 7, 0));
    a1.emit(enc_addi(10, 0, 0));
    a1.emit(enc_addi(11, 7, 0));
    a1.emit(enc_addi(12, 0, 0));
    a1.emit(RET);
    a1.label("rej");
    a1.emit(enc_addi(10, 0, 1));
    a1.emit(enc_addi(11, 0, 0));
    a1.emit(enc_addi(12, 0, 0));
    a1.emit(RET);
    let w1 = a1.assemble();

    // 2-handler binary (accepts cmd=0 inc AND cmd=1 dec)
    let mut a2 = MiniAsm::new();
    a2.emit(enc_ld(5, 10, 0));
    a2.emit(enc_sd(16, 5, 0));
    a2.beq(12, 0, "inc");
    a2.emit(enc_addi(6, 0, 1));
    a2.beq(12, 6, "dec");
    a2.j("rej");
    a2.label("inc");
    a2.emit(enc_addi(6, 0, 11));
    a2.bgeu(13, 6, "rej");
    a2.emit(enc_add(7, 5, 13));
    a2.bltu(7, 5, "rej");
    a2.emit(enc_sd(16, 7, 0));
    a2.emit(enc_addi(10, 0, 0));
    a2.emit(enc_addi(11, 7, 0));
    a2.emit(enc_addi(12, 0, 0));
    a2.emit(RET);
    a2.label("dec");
    a2.bltu(5, 13, "rej");
    a2.emit(enc_sub(7, 5, 13));
    a2.emit(enc_sd(16, 7, 0));
    a2.emit(enc_addi(10, 0, 0));
    a2.emit(enc_addi(11, 7, 0));
    a2.emit(enc_addi(12, 0, 0));
    a2.emit(RET);
    a2.label("rej");
    a2.emit(enc_addi(10, 0, 1));
    a2.emit(enc_addi(11, 0, 0));
    a2.emit(enc_addi(12, 0, 0));
    a2.emit(RET);
    let w2 = a2.assemble();

    admit_binary(&cas, &c1, spec_1h.as_bytes(), &w1, kid);
    admit_binary(&cas, &c2, spec_2h.as_bytes(), &w2, kid);

    let h_rep = run_compare_specs(
        &c1,
        &c2,
        &cas,
        kid,
        &CompareSpecsConfig {
            seed: 5,
            steps: 25,
            ..CompareSpecsConfig::default()
        },
    )
    .expect("comparing 1-handler vs 2-handler specs must succeed and report extra handler");
    assert_eq!(h_rep.left_only_handlers, Vec::<String>::new());
    assert_eq!(h_rep.right_only_handlers, vec!["dec".to_string()]);
    assert!(!h_rep.is_behaviorally_equivalent());
    assert!(
        h_rep.diverging_steps > 0,
        "right's extra `dec` handler (cmd=1) must actually be exercised and diverge from left"
    );

    // --- 3. Differing `state_word_count` allowed via explicit public-IO comparison! ---
    let spec_2w = r#"
        machine counter_cached_2w {
          state durable v : U64 = 0
          state ephemeral ops : U64 = 0
          on inc(delta : U64) -> Result<U64, Reject> {
            require delta <= 10
            require v + delta >= v
            next v = v + delta
            next ops = ops + 1
            reply ok(v)
          }
          budget steps <= 64
        }
    "#;
    let c2w = check_bytes(spec_2w.as_bytes(), DEFAULTS).unwrap();
    let mut a2w = MiniAsm::new();
    a2w.emit(enc_ld(5, 10, 0));
    a2w.emit(enc_ld(28, 10, 8));
    a2w.emit(enc_sd(16, 5, 0));
    a2w.emit(enc_sd(16, 28, 8));
    a2w.bne(12, 0, "rej");
    a2w.emit(enc_addi(6, 0, 11));
    a2w.bgeu(13, 6, "rej");
    a2w.emit(enc_add(7, 5, 13));
    a2w.bltu(7, 5, "rej");
    a2w.emit(enc_addi(28, 28, 1));
    a2w.emit(enc_sd(16, 7, 0));
    a2w.emit(enc_sd(16, 28, 8));
    a2w.emit(enc_addi(10, 0, 0));
    a2w.emit(enc_addi(11, 7, 0));
    a2w.emit(enc_addi(12, 0, 0));
    a2w.emit(RET);
    a2w.label("rej");
    a2w.emit(enc_addi(10, 0, 1));
    a2w.emit(enc_addi(11, 0, 0));
    a2w.emit(enc_addi(12, 0, 0));
    a2w.emit(RET);
    let w2w = a2w.assemble();
    admit_binary(&cas, &c2w, spec_2w.as_bytes(), &w2w, kid);

    let width_rep = run_compare_specs(
        &c1,
        &c2w,
        &cas,
        kid,
        &CompareSpecsConfig {
            seed: 99,
            steps: 20,
            ..CompareSpecsConfig::default()
        },
    )
    .expect("differing state_word_count (1 vs 2) must compare via public reply/effects without hard failing");
    assert_eq!(width_rep.comparison_mode, "public_io_only");
    assert!(width_rep.is_behaviorally_equivalent());
    assert_eq!(width_rep.diverging_steps, 0);
    assert_eq!(width_rep.post_state_diffs, 0);

    // --- 4. Array-output pure specs (`out_is_array == true`) MUST NOT diff `x10`! ---
    // Both write identical `OUT_BASE[0] = xs[0]`, `OUT_BASE[1] = xs[0] + 1`,
    // while Left returns x10 = 111 and Right returns x10 = 222!
    let arr_out_left = vec![
        enc_ld(5, 10, 0),
        enc_sd(16, 5, 0),
        enc_addi(6, 5, 1),
        enc_sd(16, 6, 8),
        enc_addi(10, 0, 111), // arbitrary scratch x10
        RET,
    ];
    let arr_out_right = vec![
        enc_ld(5, 10, 0),
        enc_sd(16, 5, 0),
        enc_addi(6, 5, 1),
        enc_sd(16, 6, 8),
        enc_addi(10, 0, 222), // different scratch x10!
        RET,
    ];
    let arr_rep = run_compare_binaries(
        "arr_left",
        &arr_out_left,
        "arr_right",
        &arr_out_right,
        &CompareBinaryMode::Pure {
            array_len_min: 1,
            array_len_max: 4,
            extra_scalars: 0,
            out_words: 2,
            out_is_array: true,
        },
        &CompareSpecsConfig {
            seed: 7,
            steps: 8,
            ..CompareSpecsConfig::default()
        },
    )
    .expect("array-output pure comparison must succeed");
    assert!(
        arr_rep.is_behaviorally_equivalent(),
        "array-output pure specs must ignore scratch x10 and compare out_words only"
    );
    assert_eq!(arr_rep.reply_diffs, 0);
    assert_eq!(arr_rep.post_state_diffs, 0);

    // --- 5. Never mix dynamic step counts on earlier steps with static_bound on later fallback! ---
    // Left: fast binary returning 1 on all steps.
    let fast_div = vec![enc_addi(10, 0, 1), RET];
    // Right: returns 2 (diverges!) quickly when len <= 4 (step 0 has len=4 -> dynamic succeeds!),
    // but loops 221k steps when len != 4 (step 1+ triggers static_bound fallback!).
    let mut a_mixed = MiniAsm::new();
    a_mixed.emit(enc_addi(5, 0, 4));
    a_mixed.beq(11, 5, "fast_ret"); // step 0 has len==4 -> fast dynamic!
    a_mixed.emit(enc_lui(5, 0x1b)); // > 110k iterations -> > 200k steps -> fallback!
    a_mixed.label("spin");
    a_mixed.emit(enc_addi(5, 5, -1));
    a_mixed.bne(5, 0, "spin");
    a_mixed.label("fast_ret");
    a_mixed.emit(enc_addi(10, 0, 2)); // always diverges from Left's 1!
    a_mixed.emit(RET);
    let mixed_fallback = a_mixed.assemble();

    let mix_rep = run_compare_binaries(
        "fast_div",
        &fast_div,
        "mixed_fallback",
        &mixed_fallback,
        &CompareBinaryMode::Pure {
            array_len_min: 1,
            array_len_max: 8,
            extra_scalars: 0,
            out_words: 1,
            out_is_array: false,
        },
        &CompareSpecsConfig {
            seed: 11,
            steps: 5,
            ..CompareSpecsConfig::default()
        },
    )
    .expect("mixed dynamic/fallback comparison must succeed cleanly");
    assert_eq!(mix_rep.cost.cost_source, "static_bound");
    assert!(!mix_rep.cost.dynamic_comparable);
    assert_eq!(mix_rep.cost.dynamic_verdict, DominanceVerdict::Incomparable);
    assert_eq!(mix_rep.cost.left_total_cost, mix_rep.cost.left_static_cost);
    assert_eq!(
        mix_rep.cost.right_total_cost,
        mix_rep.cost.right_static_cost
    );
    assert!(!mix_rep.divergences.is_empty());
    for div in &mix_rep.divergences {
        assert_eq!(
            div.left.cost, mix_rep.cost.left_static_cost,
            "step {} must NOT retain dynamic cost after fallback to static_bound",
            div.step
        );
        assert_eq!(
            div.right.cost, mix_rep.cost.right_static_cost,
            "step {} must NOT retain dynamic cost after fallback to static_bound",
            div.step
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p2_run_dst_no_bogus_bal_sum_conservation_and_no_hardcoded_gateway_price_10() {
    let dir = temp_dir("run_dst_p2");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"p2_run_dst_kid"));

    // --- 1. Deposit/withdraw machine with durable field named `bal`! ---
    // `sum(bal)` legitimately changes on every deposit/withdraw; only `bal[i] <= 1000` is an invariant.
    let bank_spec = r#"
        machine deposit_withdraw_bank {
          param accounts : U64 = 4
          state durable bal : Array<U64>[4]
          invariant forall i in 0..4: bal[i] <= 1000

          on deposit(acct : U64, amt : U64) -> Result<U64, Reject> {
            require acct < accounts
            require amt > 0
            require amt <= 50
            require bal[acct] + amt <= 1000
            next bal[acct] = bal[acct] + amt
            reply ok(bal[acct])
          }

          on withdraw(acct : U64, amt : U64) -> Result<U64, Reject> {
            require acct < accounts
            require amt > 0
            require amt <= bal[acct]
            next bal[acct] = bal[acct] - amt
            reply ok(bal[acct])
          }

          budget steps <= 128
        }
    "#;
    let bank_checked = check_bytes(bank_spec.as_bytes(), DEFAULTS).unwrap();
    let mut a_bank = MiniAsm::new();
    for k in 0..4i32 {
        a_bank.emit(enc_ld(5, 10, k * 8));
        a_bank.emit(enc_sd(16, 5, k * 8));
    }
    a_bank.emit(enc_addi(5, 0, 4));
    a_bank.bgeu(13, 5, "rej"); // acct < 4
    a_bank.beq(14, 0, "rej"); // amt > 0
    a_bank.emit(enc_slli(7, 13, 3));
    a_bank.emit(enc_add(7, 16, 7));
    a_bank.emit(enc_ld(6, 7, 0)); // bal[acct]
    a_bank.beq(12, 0, "deposit");
    a_bank.emit(enc_addi(5, 0, 1));
    a_bank.beq(12, 5, "withdraw");
    a_bank.j("rej");

    a_bank.label("deposit");
    a_bank.emit(enc_addi(5, 0, 51));
    a_bank.bgeu(14, 5, "rej"); // amt <= 50
    a_bank.emit(enc_add(28, 6, 14));
    a_bank.emit(enc_addi(5, 0, 1001));
    a_bank.bgeu(28, 5, "rej"); // bal[acct] + amt <= 1000
    a_bank.emit(enc_sd(7, 28, 0));
    a_bank.emit(enc_addi(10, 0, 0));
    a_bank.emit(enc_addi(11, 28, 0));
    a_bank.emit(enc_addi(12, 0, 0));
    a_bank.emit(RET);

    a_bank.label("withdraw");
    a_bank.bltu(6, 14, "rej"); // amt <= bal[acct]
    a_bank.emit(enc_sub(28, 6, 14));
    a_bank.emit(enc_sd(7, 28, 0));
    a_bank.emit(enc_addi(10, 0, 0));
    a_bank.emit(enc_addi(11, 28, 0));
    a_bank.emit(enc_addi(12, 0, 0));
    a_bank.emit(RET);

    a_bank.label("rej");
    a_bank.emit(enc_addi(10, 0, 1));
    a_bank.emit(enc_addi(11, 0, 0));
    a_bank.emit(enc_addi(12, 0, 0));
    a_bank.emit(RET);

    let bank_words = a_bank.assemble();
    admit_binary(&cas, &bank_checked, bank_spec.as_bytes(), &bank_words, kid);

    let bank_rep = run_dst(
        &bank_checked,
        &cas,
        kid,
        &DstConfig {
            seed: 2026,
            steps: 40,
            drop_rate: 5,
            dup_rate: 5,
            reorder_rate: 10,
            crash_rate: 15,
            init_state: Some(vec![100, 100, 100, 100]),
            allow_budget_mismatch: false,
            ..DstConfig::default()
        },
    )
    .expect("deposit/withdraw machine with durable `bal` must NOT trip bogus hardcoded sum-conservation");
    assert!(bank_rep.accepted > 0);
    let final_sum: u64 = bank_rep.final_state.iter().sum();
    assert_ne!(
        final_sum, 400,
        "expected deposits/withdrawals to genuinely change total sum(bal)"
    );

    // --- 2. Compose gateway with price = 25 (NOT hardcoded 10!): DST derives 25 from spec! ---
    let custom_price_spec = r#"
        machine s25 {
          state durable taken : Bitset<4> = 0
          effect charge(buyer : U64, price : U64)
          on reserve(buyer : U64, price : U64) -> Result<U64, Reject> {
            require price == 25
            pick s in 0..4 where !bit(taken, s) tie smallest
            next taken = set_bit(taken, s)
            emit charge(buyer, price)
            reply ok(s)
          }
        }
        machine l25 {
          state durable bal : Array<U64>[2]
          on debit(buyer : U64, amt : U64) -> Result<U64, Reject> {
            require buyer == 0
            require amt <= bal[0]
            next bal[0] = bal[0] - amt
            next bal[1] = bal[1] + amt
            reply ok(bal[0])
          }
        }
        compose gw_price_25 {
          use seats : s25
          use ledger : l25
          route seats.charge(buyer, price) -> ledger.debit(buyer, price)
          expose on book(buyer : U64, price : U64) -> seats.reserve(buyer, price)
          invariant ledger.bal[1] == popcount(seats.taken) * 25
          max_hops 4
          budget steps <= 128
        }
    "#;
    let gw_checked = check_bytes(custom_price_spec.as_bytes(), DEFAULTS).unwrap();
    // State: [0]=taken, [1]=bal[0], [2]=bal[1]; cmd=0: book(x13=buyer, x14=price)
    let mut a_gw = MiniAsm::new();
    a_gw.emit(enc_ld(5, 10, 0)); // taken
    a_gw.emit(enc_ld(6, 10, 8)); // bal[0]
    a_gw.emit(enc_ld(7, 10, 16)); // bal[1]
    a_gw.emit(enc_sd(16, 5, 0));
    a_gw.emit(enc_sd(16, 6, 8));
    a_gw.emit(enc_sd(16, 7, 16));
    a_gw.bne(12, 0, "rej");
    a_gw.bne(13, 0, "rej"); // buyer == 0
    a_gw.emit(enc_addi(28, 0, 25));
    a_gw.bne(14, 28, "rej"); // price == 25!
    a_gw.bltu(6, 28, "rej"); // bal[0] >= 25
    // Find smallest free bit in 0..4:
    a_gw.emit(enc_addi(29, 0, 0)); // s = 0
    a_gw.emit(enc_addi(31, 0, 4));
    a_gw.label("find_seat");
    a_gw.bgeu(29, 31, "rej");
    a_gw.emit(enc_addi(30, 0, 1));
    a_gw.emit(enc_sll(30, 30, 29));
    a_gw.emit(enc_and(28, 5, 30));
    a_gw.beq(28, 0, "got_seat");
    a_gw.emit(enc_addi(29, 29, 1));
    a_gw.j("find_seat");
    a_gw.label("got_seat");
    a_gw.emit(enc_or(5, 5, 30));
    a_gw.emit(enc_addi(28, 0, 25));
    a_gw.emit(enc_sub(6, 6, 28));
    a_gw.emit(enc_add(7, 7, 28));
    a_gw.emit(enc_sd(16, 5, 0));
    a_gw.emit(enc_sd(16, 6, 8));
    a_gw.emit(enc_sd(16, 7, 16));
    a_gw.emit(enc_addi(10, 0, 0));
    a_gw.emit(enc_addi(11, 29, 0));
    a_gw.emit(enc_addi(12, 0, 0));
    a_gw.emit(RET);
    a_gw.label("rej");
    a_gw.emit(enc_addi(10, 0, 1));
    a_gw.emit(enc_addi(11, 0, 0));
    a_gw.emit(enc_addi(12, 0, 0));
    a_gw.emit(RET);

    let gw_words = a_gw.assemble();
    admit_binary(
        &cas,
        &gw_checked,
        custom_price_spec.as_bytes(),
        &gw_words,
        kid,
    );

    let gw_rep = run_dst(
        &gw_checked,
        &cas,
        kid,
        &DstConfig {
            seed: 42,
            steps: 50,
            drop_rate: 0,
            dup_rate: 0,
            reorder_rate: 0,
            crash_rate: 10,
            init_state: Some(vec![0, 500, 0]),
            allow_budget_mismatch: false,
            ..DstConfig::default()
        },
    )
    .expect("compose gateway with price=25 must succeed using spec-derived literal hints");
    assert!(
        gw_rep.accepted > 0,
        "expected DST to sample spec-derived price=25 (not hardcoded 10) and accept bookings!"
    );
    assert_eq!(
        gw_rep.final_state[2],
        u64::from(gw_rep.final_state[0].count_ones()) * 25
    );

    let _ = fs::remove_dir_all(&dir);
}
