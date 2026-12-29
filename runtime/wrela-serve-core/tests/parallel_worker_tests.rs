use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, ComponentBinding, ComponentRole,
    CompositionStyle, CostBound, ExecutionPlanDescriptor, HeadSlot, InstallRecord,
    ParallelBudgetBounds, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    atomic_write, classify_rv64_niche, classify_wasm_adapter_niche, classify_wasm_niche,
    classify_wasm_simd_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_serve_core::*;

static PAR_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = PAR_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_parallel_workers_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn kernel_names_6() -> Vec<String> {
    vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ]
}

fn wasm_scalar_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
    ]
}

fn wasm_simd_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
        "WrelaTargets.Isa.WasmSeqTarget".into(),
        "WrelaTargets.Isa.WasmSimd".into(),
        "WrelaTargets.Isa.WasmSimdTarget".into(),
    ]
}

fn write_cas_obj(cas: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&cas.object_path(d), bytes).unwrap();
    d
}

fn write_cas_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target_digest: Digest,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) {
    let prev = cas.read_head(slot).unwrap().map(|h| h.record_digest);
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: reason.into(),
    };
    let rd = write_cas_obj(cas, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
}

fn real_adapter_bytes() -> Vec<u8> {
    fs::read(repo_root().join("cas_seed/targets/wasm/adapter/frame_adapter.wasm"))
        .expect("frame_adapter.wasm must exist")
}

fn real_dot_scalar_wasm() -> Vec<u8> {
    fs::read(repo_root().join("cas_seed/targets/wasm/simd_workloads/dot_product_u16_scalar.wasm"))
        .expect("dot_product_u16_scalar.wasm must exist")
}

fn real_dot_simd_wasm() -> Vec<u8> {
    fs::read(repo_root().join("cas_seed/targets/wasm/simd_workloads/dot_product_u16_simd.wasm"))
        .expect("dot_product_u16_simd.wasm must exist")
}

fn real_mask_scalar_wasm() -> Vec<u8> {
    fs::read(
        repo_root().join("cas_seed/targets/wasm/simd_workloads/feature_mask_batch_u32_scalar.wasm"),
    )
    .expect("feature_mask_batch_u32_scalar.wasm must exist")
}

fn real_mask_simd_wasm() -> Vec<u8> {
    fs::read(
        repo_root().join("cas_seed/targets/wasm/simd_workloads/feature_mask_batch_u32_simd.wasm"),
    )
    .expect("feature_mask_batch_u32_simd.wasm must exist")
}

/// Import-free 36-page Wasm vault machine (identical ABI to `wasm_runtime_tests.rs`):
/// - `stateRegion` (`0x001000`): `[secret_blob: u64, pub_count: u64]`
/// - `cmd == 0`: `pub_count += a0`, `secret_blob = a1`, emits `audit(a1, pub_count)`, reply = `a1`
/// - `cmd == 1`: returns `-3` (clean reject)
/// - `cmd == 7`: reads `pub_count` without mutating state
const WASM_KEYED_VAULT_BYTES: &[u8] = &[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01,
    0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d,
    0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66,
    0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0xfa, 0x01, 0x01, 0xf7, 0x01, 0x01, 0x04, 0x7e, 0x20,
    0x00, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x20, 0x47, 0x04,
    0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x02, 0x41, 0x88,
    0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04,
    0x20, 0x02, 0x42, 0x00, 0x51, 0x04, 0x40, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x7c,
    0x21, 0x05, 0x41, 0x80, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x20, 0x05, 0x37,
    0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81,
    0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00,
    0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42,
    0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x01,
    0x51, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x02, 0x51, 0x04, 0x40, 0x00, 0x0b,
    0x20, 0x02, 0x42, 0x03, 0x51, 0x04, 0x40, 0x03, 0x40, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x02, 0x42,
    0x04, 0x51, 0x04, 0x40, 0x41, 0x81, 0x80, 0xc0, 0x00, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x05, 0x51,
    0x04, 0x40, 0x41, 0x03, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x06, 0x51, 0x04, 0x40, 0x42, 0x01, 0x42,
    0x00, 0x80, 0x1a, 0x41, 0x00, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x07, 0x51, 0x04, 0x40, 0x41, 0x80,
    0x80, 0xc1, 0x00, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0f, 0x0b,
    0x41, 0x7c, 0x0b,
];

// Minimal RV64IM encoder helpers for verified RV64 workloads.
const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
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
const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_and(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x7 << 12) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_mul(rd: u32, rs1: u32, rs2: u32) -> u32 {
    (0x01 << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_bgeu(rs1: u32, rs2: u32, imm_bytes: i32) -> u32 {
    let u = imm_bytes as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x7 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}
const fn enc_bne(rs1: u32, rs2: u32, imm_bytes: i32) -> u32 {
    let u = imm_bytes as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x1 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}
const fn enc_jal(rd: u32, imm_bytes: i32) -> u32 {
    let u = imm_bytes as u32;
    let b20 = (u >> 20) & 1;
    let b10_1 = (u >> 1) & 0x3ff;
    let b11 = (u >> 11) & 1;
    let b19_12 = (u >> 12) & 0xff;
    (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 0x1f) << 7) | 0x6f
}
const RET: u32 = 0x0000_8067;

/// Pure RV64IM dot product over interleaved `[a0, b0, a1, b1, ...]` pairs in `input_words`.
/// Entry: `x10 = in_ptr`, `x11 = input_words.len() == 2 * n`. Returns exact `sum(a[i]*b[i])` in `x10`.
fn rv64_dot_u16_words() -> Vec<u32> {
    vec![
        enc_addi(5, 0, 0), // 0: acc = 0
        enc_addi(6, 0, 0), // 4: idx = 0
        // loop (pc = 8):
        enc_bgeu(6, 11, 32),  // 8: if idx >= len -> done (pc=40)
        enc_ld(7, 10, 0),     // 12: a_i = *ptr
        enc_ld(28, 10, 8),    // 16: b_i = *(ptr+8)
        enc_mul(29, 7, 28),   // 20: prod = a_i * b_i
        enc_add(5, 5, 29),    // 24: acc += prod
        enc_addi(10, 10, 16), // 28: ptr += 16
        enc_addi(6, 6, 2),    // 32: idx += 2
        enc_jal(0, -28),      // 36: j loop (pc=8)
        // done (pc = 40):
        enc_addi(10, 5, 0), // 40: a0 = acc
        RET,                // 44: ret
    ]
}

/// Pure RV64IM ordered feature-mask batch:
/// Entry: `x10 = in_ptr` (`req[0..n]`), `x11 = n`, `x12 = avail` (`meta_args[0]`), `x16 = OUT_BASE`.
/// Writes `OUT_BASE[j] = ((req[j] & avail) == req[j]) ? 1 : 0` in exact index order `0..n`,
/// and returns total match count in `x10`.
fn rv64_feature_mask_words() -> Vec<u32> {
    vec![
        enc_addi(5, 0, 0), // 0: count = 0
        enc_addi(6, 0, 0), // 4: j = 0
        // loop (pc = 8):
        enc_bgeu(6, 11, 48), // 8: if j >= n -> done (pc=56)
        enc_ld(7, 10, 0),    // 12: req = *in_ptr
        enc_and(28, 7, 12),  // 16: masked = req & avail
        enc_addi(29, 0, 0),  // 20: bit = 0
        enc_bne(28, 7, 12),  // 24: if masked != req -> store (pc=36)
        enc_addi(29, 0, 1),  // 28: bit = 1
        enc_addi(5, 5, 1),   // 32: count += 1
        // store (pc = 36):
        enc_sd(16, 29, 0),   // 36: *out_ptr = bit
        enc_addi(10, 10, 8), // 40: in_ptr += 8
        enc_addi(16, 16, 8), // 44: out_ptr += 8
        enc_addi(6, 6, 1),   // 48: j += 1
        enc_jal(0, -44),     // 52: j loop (pc=8)
        // done (pc = 56):
        enc_addi(10, 5, 0), // 56: a0 = count
        RET,                // 60: ret
    ]
}

/// Stateful RV64IM keyed counter machine (`ElfMode::Machine`):
/// `state = [secret_blob, pub_count]`, `x10 = state_ptr`, `x12 = cmd`, `x13 = a0`, `x14 = a1`,
/// `x16 = OUT_BASE` (post_state), `x17 = EFFECT_BASE`.
/// - `cmd == 0`: `pub_count += a0`, `secret_blob = a1`, emits `audit(a1, pub_count)`, reply = `pub_count`
/// - `cmd == 1`: reject (`status = 1`)
fn rv64_keyed_counter_words() -> Vec<u32> {
    vec![
        enc_ld(5, 10, 0),   // 0: secret_blob
        enc_ld(6, 10, 8),   // 4: pub_count
        enc_bne(12, 0, 48), // 8: if cmd != 0 -> reject (pc=56)
        enc_add(6, 6, 13),  // 12: pub_count += a0
        enc_sd(16, 14, 0),  // 16: post[0] = a1 (secret)
        enc_sd(16, 6, 8),   // 20: post[1] = pub_count
        enc_sd(17, 0, 0),   // 24: eff0.tag = 0
        enc_sd(17, 14, 8),  // 28: eff0.arg0 = a1
        enc_sd(17, 6, 16),  // 32: eff0.arg1 = pub_count
        enc_sd(17, 0, 24),  // 36: eff0.arg2 = 0
        enc_addi(10, 0, 0), // 40: status = 0
        enc_addi(11, 6, 0), // 44: reply = pub_count
        enc_addi(12, 0, 1), // 48: effect_count = 1
        RET,                // 52: ret
        // reject (pc = 56):
        enc_sd(16, 5, 0),   // 56: preserve secret
        enc_sd(16, 6, 8),   // 60: preserve pub_count
        enc_addi(10, 0, 1), // 64: status = 1 (reject)
        enc_addi(11, 0, 0), // 68: reply = 0
        enc_addi(12, 0, 0), // 72: effect_count = 0
        RET,                // 76: ret
    ]
}

fn install_verified_adapter(cas: &CasStore, root: &Path, kid: CoreKernelId) -> Digest {
    let adapter_bytes = real_adapter_bytes();
    let mods = wasm_scalar_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();
    let ch_d = write_cas_obj(cas, b"adapter_challenge_export");
    let pr_d = write_cas_obj(cas, b"adapter_proof_export");
    let bin_d = write_cas_obj(cas, &adapter_bytes);
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AdapterAdmission,
            None,
            None,
            TargetDescriptor::wasm_frame_adapter(),
            bin_d,
            adapter_bytes.len() as u64,
            0,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            None,
            Some(ch_d),
            Some(pr_d),
            None,
            Vec::new(),
            CostBound::from_linear(0, 1, 0, 0, 0, 0, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_adapter_niche(&adapter_bytes),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, &receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    write_cas_head(
        cas,
        &HeadSlot::Adapter(bin_d),
        receipt.receipt_id,
        kid,
        cone,
        "install verified frame adapter",
    );
    receipt.receipt_id
}

#[allow(clippy::too_many_arguments)]
fn install_component_receipt(
    cas: &CasStore,
    root: &Path,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    target_name: &str,
    bin_bytes: &[u8],
    max_effects: u64,
) -> (Digest, TargetDescriptor) {
    let td = TargetDescriptor::for_registered_target(target_name).unwrap();
    let (mods, cone, niche) = match target_name {
        "wasm_int" => {
            let m = wasm_scalar_modules();
            let c = target_cone_identity_digest(root, &m).unwrap();
            (
                m,
                c,
                classify_wasm_niche(bin_bytes, false, CompositionStyle::Standalone),
            )
        }
        "wasm_simd128" => {
            let m = wasm_simd_modules();
            let c = target_cone_identity_digest(root, &m).unwrap();
            (
                m,
                c,
                classify_wasm_simd_niche(bin_bytes, false, CompositionStyle::Standalone),
            )
        }
        _ => {
            let words: Vec<u32> = bin_bytes
                .as_chunks::<4>()
                .0
                .iter()
                .map(|c| u32::from_le_bytes(*c))
                .collect();
            (
                Vec::new(),
                TargetConeId::empty(),
                classify_rv64_niche(&words, false, CompositionStyle::Standalone),
            )
        }
    };
    write_cas_obj(cas, bin_bytes);
    write_cas_obj(cas, b"parallel_worker_spec_fixture");
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            td.clone(),
            sha256(bin_bytes),
            bin_bytes.len() as u64,
            max_effects,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            Some(sha256(b"parallel_worker_spec_fixture")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
            1,
            64,
            CompositionStyle::Standalone,
            niche,
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, &receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();

    let lock = cas.lock_exclusive().unwrap();
    let mut arch = cas
        .read_archive_with_lock(&lock, bid)
        .unwrap()
        .map(|(_, a)| a)
        .unwrap_or_default();
    drop(lock);
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_cas_obj(cas, &arch.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Archive(bid),
        ab,
        kid,
        cone,
        "update archive",
    );

    let mut idx = cas
        .read_candidate_index(bid)
        .unwrap()
        .map(|(_, _, i)| i)
        .unwrap_or_else(|| CandidateIndex::new(bid));
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_cas_obj(cas, &idx.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Candidates(bid),
        ib,
        kid,
        cone,
        "install verified component",
    );
    (receipt.receipt_id, td)
}

fn ref_dot_u16(a: &[u16], b: &[u16]) -> u64 {
    a.iter()
        .zip(b.iter())
        .map(|(&x, &y)| (x as u64) * (y as u64))
        .sum()
}

fn ref_feature_mask(req: &[u32], avail: u32) -> Vec<u8> {
    req.iter()
        .map(|&r| if (r & avail) == r { 1u8 } else { 0u8 })
        .collect()
}

#[test]
fn tier1_wasm_simd128_runner_executes_real_simd_workloads_and_fails_closed_without_host_simd() {
    let root = repo_root();
    let dir = temp_dir("simd_runner_hook");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    install_verified_adapter(&cas, &root, kid);

    let dot_scalar_bytes = real_dot_scalar_wasm();
    let dot_simd_bytes = real_dot_simd_wasm();
    let mask_scalar_bytes = real_mask_scalar_wasm();
    let mask_simd_bytes = real_mask_simd_wasm();

    let td_scalar = TargetDescriptor::wasm_int_default();
    let td_simd = TargetDescriptor::wasm_simd128_default();

    // 1. Live dot_product_u16 parity: scalar (-W simd=n) vs SIMD (-W simd=y)
    let mut dot_scalar = WasmRunner::load_verified_for_target(
        &dot_scalar_bytes,
        &td_scalar,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .expect("load scalar dot_product_u16");
    assert!(!dot_scalar.is_simd_enabled());
    assert_eq!(dot_scalar.sandbox_policy_label(), WASM_SANDBOX_POLICY_LABEL);

    let mut dot_simd = WasmRunner::load_verified_for_target(
        &dot_simd_bytes,
        &td_simd,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .expect("load simd dot_product_u16");
    assert!(dot_simd.is_simd_enabled());
    assert_eq!(
        dot_simd.sandbox_policy_label(),
        WASM_SIMD_SANDBOX_POLICY_LABEL
    );

    let a: Vec<u16> = (0..19).map(|i| (i * 317 + 7) as u16).collect();
    let b: Vec<u16> = (0..19).map(|i| (i * 521 + 13) as u16).collect();
    let frame = encode_dot_u16_wasm_frame(&a, &b).unwrap();
    let r_sc = dot_scalar.call_pure_frame(&frame).unwrap();
    let r_si = dot_simd.call_pure_frame(&frame).unwrap();
    assert_eq!(r_sc.status, 0);
    assert_eq!(r_si.status, 0);
    assert_eq!(r_sc.output_bytes, r_si.output_bytes);
    let sum = u64::from_le_bytes(r_si.output_bytes[0..8].try_into().unwrap());
    assert_eq!(sum, ref_dot_u16(&a, &b));

    // 2. Live feature_mask_batch_u32 parity: scalar vs SIMD
    let mut mask_scalar = WasmRunner::load_verified_for_target(
        &mask_scalar_bytes,
        &td_scalar,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .expect("load scalar feature_mask_batch_u32");
    let mut mask_simd = WasmRunner::load_verified_for_target(
        &mask_simd_bytes,
        &td_simd,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .expect("load simd feature_mask_batch_u32");

    let reqs: Vec<u32> = vec![0x01, 0x03, 0x05, 0x07, 0x0f, 0x10, 0x15, 0x00, 0xff];
    let avail: u32 = 0x15;
    let mframe = encode_feature_mask_wasm_frame(&reqs, avail).unwrap();
    let m_sc = mask_scalar.call_pure_frame(&mframe).unwrap();
    let m_si = mask_simd.call_pure_frame(&mframe).unwrap();
    assert_eq!(m_sc.status, 0);
    assert_eq!(m_si.status, 0);
    assert_eq!(m_sc.output_bytes, m_si.output_bytes);
    assert_eq!(
        decode_feature_mask_wasm_output(&m_si.output_bytes, reqs.len()).unwrap(),
        ref_feature_mask(&reqs, avail)
    );

    // 3. Mandatory wasm_simd128 FAILS CLOSED when host_supports_simd128 == false!
    let no_simd_cfg = WasmLaunchConfig {
        host_supports_simd128: false,
        ..WasmLaunchConfig::default()
    };
    let err = match WasmRunner::load_verified_for_target(
        &dot_simd_bytes,
        &td_simd,
        &cas,
        kid,
        Some(&root),
        no_simd_cfg,
    ) {
        Ok(_) => panic!("expected UnsupportedFeature when host SIMD128 disabled"),
        Err(e) => e,
    };
    assert!(matches!(err, WasmRunnerError::UnsupportedFeature(_)));

    // 4. Scalar runner (`-W simd=n`) REJECTS a SIMD binary at Wasmtime compile/startup!
    let mut scalar_with_simd_bin = WasmRunner::load_verified_for_target(
        &dot_simd_bytes,
        &td_scalar, // forces -W simd=n!
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .expect("spawn child");
    assert!(!scalar_with_simd_bin.is_simd_enabled());
    let reject_err = scalar_with_simd_bin.call_pure_frame(&frame).unwrap_err();
    assert!(
        matches!(
            reject_err,
            WasmRunnerError::GuestCrashed(_) | WasmRunnerError::SandboxIo(_)
        ),
        "SIMD binary under scalar -W simd=n must fail closed, got {reject_err:?}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mode1_independent_parallel_rv64_wasm_scalar_and_wasm_simd_across_1_2_4_workers() {
    let root = repo_root();
    let dir = temp_dir("mode1_independent");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"mode1_dot_u16_bid"));
    let did = DeployId::new(sha256(b"mode1_dot_u16_did"));
    install_verified_adapter(&cas, &root, kid);

    let rv64_bin = encode_program_bytes(&rv64_dot_u16_words());
    let scalar_bin = real_dot_scalar_wasm();
    let simd_bin = real_dot_simd_wasm();

    let (rv64_rid, rv64_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "rv64im", &rv64_bin, 0);
    let (scalar_rid, scalar_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "wasm_int", &scalar_bin, 0);
    let (simd_rid, simd_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "wasm_simd128", &simd_bin, 0);

    // 8 distinct independent dot-product requests with distinct answers
    let batches: Vec<(Vec<u16>, Vec<u16>)> = (0..8)
        .map(|k| {
            let len = (k % 5) + 3;
            let a = (0..len).map(|i| (k * 17 + i * 11 + 1) as u16).collect();
            let b = (0..len).map(|i| (k * 13 + i * 7 + 2) as u16).collect();
            (a, b)
        })
        .collect();
    let expected_sums: Vec<u64> = batches.iter().map(|(a, b)| ref_dot_u16(a, b)).collect();

    for (label, comp_rid, td, bin_bytes, is_rv64) in [
        ("rv64im", rv64_rid, rv64_td, rv64_bin.as_slice(), true),
        (
            "wasm_int",
            scalar_rid,
            scalar_td,
            scalar_bin.as_slice(),
            false,
        ),
        (
            "wasm_simd128",
            simd_rid,
            simd_td,
            simd_bin.as_slice(),
            false,
        ),
    ] {
        let budget = default_parallel_budget_for_target(&td, 4, 1_000_000, 1_000_000, 256);
        let plan = ExecutionPlanDescriptor::independent_for_target(
            &td,
            sha256(bin_bytes),
            vec![ComponentBinding {
                receipt_id: comp_rid,
                role: ComponentRole::Worker,
            }],
            1,
            4,
            0,
            0,
            budget,
        );

        let inputs: Vec<PureWorkerInput> = batches
            .iter()
            .map(|(a, b)| {
                if is_rv64 {
                    let mut interleaved = Vec::with_capacity(a.len() * 2);
                    for (&x, &y) in a.iter().zip(b.iter()) {
                        interleaved.push(x as u64);
                        interleaved.push(y as u64);
                    }
                    PureWorkerInput::Rv64Pure {
                        meta_args: [interleaved.len() as u64, 0, 0, 0, 0],
                        input_words: interleaved,
                        out_words: 0,
                        out_is_array: false,
                    }
                } else {
                    PureWorkerInput::WasmFrame(encode_dot_u16_wasm_frame(a, b).unwrap())
                }
            })
            .collect();

        let mut baseline_digest: Option<Digest> = None;
        for w in [1u32, 2, 4] {
            let pool = IsolatedWorkerPool::load_verified(
                plan.clone(),
                None,
                td.clone(),
                &cas,
                kid,
                ParallelPoolConfig {
                    workers: if w == 1 {
                        WorkerCountPolicy::One
                    } else {
                        WorkerCountPolicy::Fixed(w)
                    },
                    host_worker_cap: Some(4),
                    repo_root: Some(root.clone()),
                    ..ParallelPoolConfig::default()
                },
            )
            .unwrap_or_else(|e| panic!("failed loading {label} W={w}: {e}"));

            // Reverse completion delays at W=4 to verify exact input order preservation!
            let faults = if w == 4 {
                Some(ParallelFaultSpec {
                    reverse_completion_delay_ms: 4,
                    ..ParallelFaultSpec::default()
                })
            } else {
                None
            };

            let (outs, metrics) = pool
                .execute_independent_batch(&inputs, None, faults.as_ref())
                .unwrap_or_else(|e| panic!("failed independent batch {label} W={w}: {e}"));
            let got_sums: Vec<u64> = outs.iter().map(|o| o.scalar).collect();
            assert_eq!(got_sums, expected_sums, "mismatch on {label} W={w}");
            assert_eq!(metrics.effective_workers, w);
            assert_eq!(metrics.worker_pids.len(), w as usize);
            assert_eq!(metrics.cross_partition_effects, 0);
            if !is_rv64 && w > 1 {
                // Distinct isolated OS sandbox PIDs for every worker slot!
                let uniq_pids: BTreeSet<u32> = metrics.worker_pids.iter().copied().collect();
                assert_eq!(
                    uniq_pids.len(),
                    w as usize,
                    "{label} W={w} must spawn distinct isolated OS worker processes"
                );
            }
            match baseline_digest {
                None => baseline_digest = Some(metrics.ordered_gather_digest),
                Some(exp) => assert_eq!(
                    metrics.ordered_gather_digest, exp,
                    "{label} W={w} ordered gather digest must match W=1 identically"
                ),
            }
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mode3_split_join_ordered_gather_uneven_and_more_slots_than_items_across_all_three_targets() {
    let root = repo_root();
    let dir = temp_dir("mode3_split_join");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid_dot = BehaviorId::new(sha256(b"mode3_dot_u16_bid"));
    let bid_mask = BehaviorId::new(sha256(b"mode3_mask_u32_bid"));
    let did = DeployId::new(sha256(b"mode3_did"));
    install_verified_adapter(&cas, &root, kid);

    // Install verified components for BOTH dot_product_u16 AND feature_mask_batch_u32 across all 3 ISAs.
    let rv64_dot_bin = encode_program_bytes(&rv64_dot_u16_words());
    let rv64_mask_bin = encode_program_bytes(&rv64_feature_mask_words());
    let dot_sc_bin = real_dot_scalar_wasm();
    let dot_si_bin = real_dot_simd_wasm();
    let mask_sc_bin = real_mask_scalar_wasm();
    let mask_si_bin = real_mask_simd_wasm();

    let (rv64_dot_rid, rv64_td) =
        install_component_receipt(&cas, &root, bid_dot, did, kid, "rv64im", &rv64_dot_bin, 0);
    let (dot_sc_rid, sc_td) =
        install_component_receipt(&cas, &root, bid_dot, did, kid, "wasm_int", &dot_sc_bin, 0);
    let (dot_si_rid, si_td) = install_component_receipt(
        &cas,
        &root,
        bid_dot,
        did,
        kid,
        "wasm_simd128",
        &dot_si_bin,
        0,
    );

    let (rv64_mask_rid, _) =
        install_component_receipt(&cas, &root, bid_mask, did, kid, "rv64im", &rv64_mask_bin, 0);
    let (mask_sc_rid, _) =
        install_component_receipt(&cas, &root, bid_mask, did, kid, "wasm_int", &mask_sc_bin, 0);
    let (mask_si_rid, _) = install_component_receipt(
        &cas,
        &root,
        bid_mask,
        did,
        kid,
        "wasm_simd128",
        &mask_si_bin,
        0,
    );

    // Test sizes covering: empty (0), more slots than items (2 with W=4), uneven (7 with W=4),
    // and larger multi-chunk input (25 with W=4).
    let test_sizes = [0usize, 2, 7, 25];

    // Part A: Exact associative reduction (`dot_product_u16`) across RV64, Wasm scalar, Wasm SIMD.
    for (label, comp_rid, td, bin, is_rv64) in [
        (
            "rv64im",
            rv64_dot_rid,
            &rv64_td,
            rv64_dot_bin.as_slice(),
            true,
        ),
        ("wasm_int", dot_sc_rid, &sc_td, dot_sc_bin.as_slice(), false),
        (
            "wasm_simd128",
            dot_si_rid,
            &si_td,
            dot_si_bin.as_slice(),
            false,
        ),
    ] {
        let budget = default_parallel_budget_for_target(td, 4, 1_000_000, 1_000_000, 256);
        let plan = ExecutionPlanDescriptor::split_join_for_target(
            td,
            sha256(bin),
            vec![ComponentBinding {
                receipt_id: comp_rid,
                role: ComponentRole::Mapper,
            }],
            1,
            4,
            0,
            0,
            budget,
        );

        for &n in &test_sizes {
            let a: Vec<u16> = (0..n).map(|i| ((i * 257 + 19) % 65535) as u16).collect();
            let b: Vec<u16> = (0..n).map(|i| ((i * 131 + 37) % 65535) as u16).collect();
            let expected = ref_dot_u16(&a, &b);

            for w in [1u32, 2, 4] {
                let pool = IsolatedWorkerPool::load_verified(
                    plan.clone(),
                    None,
                    td.clone(),
                    &cas,
                    kid,
                    ParallelPoolConfig {
                        workers: if w == 1 {
                            WorkerCountPolicy::One
                        } else {
                            WorkerCountPolicy::Fixed(w)
                        },
                        host_worker_cap: Some(4),
                        repo_root: Some(root.clone()),
                        ..ParallelPoolConfig::default()
                    },
                )
                .unwrap();

                let (sum, metrics) = pool
                    .execute_split_join(
                        n,
                        None,
                        |range| {
                            let sa = &a[range.start..range.end];
                            let sb = &b[range.start..range.end];
                            if is_rv64 {
                                let mut words = Vec::with_capacity(sa.len() * 2);
                                for (&x, &y) in sa.iter().zip(sb.iter()) {
                                    words.push(x as u64);
                                    words.push(y as u64);
                                }
                                PureWorkerInput::Rv64Pure {
                                    meta_args: [words.len() as u64, 0, 0, 0, 0],
                                    input_words: words,
                                    out_words: 0,
                                    out_is_array: false,
                                }
                            } else {
                                PureWorkerInput::WasmFrame(
                                    encode_dot_u16_wasm_frame(sa, sb).unwrap(),
                                )
                            }
                        },
                        |_ranges, chunks| {
                            let mut total = 0u64;
                            for c in chunks {
                                total = total.checked_add(c.scalar).ok_or_else(|| {
                                    ParallelError::ExecutionFailed("u64 sum overflow".into())
                                })?;
                            }
                            Ok(total)
                        },
                        None,
                        Some(&ParallelFaultSpec {
                            reverse_completion_delay_ms: if w == 4 && n >= 7 { 5 } else { 0 },
                            ..ParallelFaultSpec::default()
                        }),
                    )
                    .unwrap_or_else(|e| panic!("dot split_join failed {label} n={n} W={w}: {e}"));
                assert_eq!(sum, expected, "dot_u16 mismatch on {label} n={n} W={w}");
                assert_eq!(metrics.chunk_assignments.len(), n.min(w as usize));
            }
        }
    }

    // Part B: Order-sensitive ordered gather (`feature_mask_batch_u32`) across RV64, Wasm scalar, Wasm SIMD.
    let avail: u32 = 0x55AA_0F0F;
    for (label, comp_rid, td, bin, is_rv64) in [
        (
            "rv64im",
            rv64_mask_rid,
            &rv64_td,
            rv64_mask_bin.as_slice(),
            true,
        ),
        (
            "wasm_int",
            mask_sc_rid,
            &sc_td,
            mask_sc_bin.as_slice(),
            false,
        ),
        (
            "wasm_simd128",
            mask_si_rid,
            &si_td,
            mask_si_bin.as_slice(),
            false,
        ),
    ] {
        let budget = default_parallel_budget_for_target(td, 4, 1_000_000, 1_000_000, 256);
        let plan = ExecutionPlanDescriptor::split_join_for_target(
            td,
            sha256(bin),
            vec![ComponentBinding {
                receipt_id: comp_rid,
                role: ComponentRole::Mapper,
            }],
            1,
            4,
            0,
            0,
            budget,
        );

        for &n in &test_sizes {
            // Deliberately asymmetric pattern so any chunk reordering changes the output vector!
            let reqs: Vec<u32> = (0..n)
                .map(|i| match i % 5 {
                    0 => 0x0000_0001, // matches
                    1 => 0x8000_0000, // does NOT match
                    2 => 0x0500_0505, // matches
                    3 => 0x0000_00F0, // does NOT match
                    _ => 0x50AA_000F, // matches
                })
                .collect();
            let expected = ref_feature_mask(&reqs, avail);

            for w in [1u32, 2, 4] {
                let pool = IsolatedWorkerPool::load_verified(
                    plan.clone(),
                    None,
                    td.clone(),
                    &cas,
                    kid,
                    ParallelPoolConfig {
                        workers: if w == 1 {
                            WorkerCountPolicy::One
                        } else {
                            WorkerCountPolicy::Fixed(w)
                        },
                        host_worker_cap: Some(4),
                        repo_root: Some(root.clone()),
                        ..ParallelPoolConfig::default()
                    },
                )
                .unwrap();

                let (gathered, metrics) = pool
                    .execute_split_join(
                        n,
                        None,
                        |range| {
                            let slice = &reqs[range.start..range.end];
                            if is_rv64 {
                                PureWorkerInput::Rv64Pure {
                                    input_words: slice.iter().map(|&r| r as u64).collect(),
                                    meta_args: [slice.len() as u64, avail as u64, 0, 0, 0],
                                    out_words: slice.len(),
                                    out_is_array: true,
                                }
                            } else {
                                PureWorkerInput::WasmFrame(
                                    encode_feature_mask_wasm_frame(slice, avail).unwrap(),
                                )
                            }
                        },
                        |ranges, chunks| {
                            let mut out = Vec::with_capacity(n);
                            for (range, chunk) in ranges.iter().zip(chunks.iter()) {
                                if is_rv64 {
                                    for &w_val in &chunk.words {
                                        out.push(w_val as u8);
                                    }
                                } else {
                                    out.extend_from_slice(&decode_feature_mask_wasm_output(
                                        &chunk.bytes,
                                        range.len(),
                                    )?);
                                }
                            }
                            Ok(out)
                        },
                        None,
                        Some(&ParallelFaultSpec {
                            // Reverse completion order at W=4 -> chunk 3 finishes BEFORE chunk 0!
                            reverse_completion_delay_ms: if w == 4 && n >= 7 { 40 } else { 0 },
                            ..ParallelFaultSpec::default()
                        }),
                    )
                    .unwrap_or_else(|e| panic!("mask split_join failed {label} n={n} W={w}: {e}"));

                assert_eq!(
                    gathered, expected,
                    "ordered gather mismatch on {label} n={n} W={w}"
                );
                if w == 4 && n >= 7 {
                    // Confirm completion order was actually reversed while gathered output stayed exact!
                    let first_ord = metrics.chunk_assignments[0].completion_order;
                    let last_ord = metrics.chunk_assignments[3].completion_order;
                    assert!(
                        last_ord < first_ord,
                        "expected chunk 3 to finish before chunk 0 under reverse delay ({last_ord} vs {first_ord})"
                    );
                }
            }
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mode2_partitioned_disjoint_parallel_contended_serialized_and_1_vs_n_replay_equivalence() {
    let root = repo_root();
    let dir = temp_dir("mode2_partitioned");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"mode2_keyed_vault_bid"));
    let did = DeployId::new(sha256(b"mode2_keyed_vault_did"));
    install_verified_adapter(&cas, &root, kid);

    let rv64_bin = encode_program_bytes(&rv64_keyed_counter_words());
    let (rv64_rid, rv64_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "rv64im", &rv64_bin, 4);
    let (wasm_rid, wasm_td) = install_component_receipt(
        &cas,
        &root,
        bid,
        did,
        kid,
        "wasm_int",
        WASM_KEYED_VAULT_BYTES,
        4,
    );

    let canary: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let secret_words: BTreeSet<usize> = [0usize].into_iter().collect();

    // Logical workload mixing:
    // - Disjoint keys (0, 1, 2, 3) mapped to 4 distinct owner slots at W=4
    // - Heavy contention on key 2 (5 sequential updates + 1 clean business rejection)
    let requests: Vec<PartitionedRequest> = vec![
        PartitionedRequest {
            request_id: 1,
            partition_key: 0,
            cmd: 0,
            args: [10, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 2,
            partition_key: 1,
            cmd: 0,
            args: [20, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 3,
            partition_key: 2,
            cmd: 0,
            args: [5, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 4,
            partition_key: 3,
            cmd: 0,
            args: [30, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 5,
            partition_key: 2,
            cmd: 0,
            args: [7, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 6,
            partition_key: 2,
            cmd: 1,
            args: [0, 0, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        }, // reject
        PartitionedRequest {
            request_id: 7,
            partition_key: 2,
            cmd: 0,
            args: [11, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 8,
            partition_key: 0,
            cmd: 0,
            args: [15, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 9,
            partition_key: 2,
            cmd: 0,
            args: [3, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 10,
            partition_key: 1,
            cmd: 0,
            args: [9, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
    ];

    for (label, comp_rid, td, bin) in [
        ("rv64im", rv64_rid, rv64_td, rv64_bin.as_slice()),
        ("wasm_int", wasm_rid, wasm_td, WASM_KEYED_VAULT_BYTES),
    ] {
        let budget = default_parallel_budget_for_target(&td, 4, 10_000, 10_000, 256);
        let plan = ExecutionPlanDescriptor::partitioned_for_target(
            &td,
            sha256(bin),
            vec![ComponentBinding {
                receipt_id: comp_rid,
                role: ComponentRole::Owner,
            }],
            1,
            4,
            0,
            4,
            budget,
        );

        let mut baseline_states: Option<BTreeMap<u64, (u64, Vec<u64>)>> = None;
        let mut baseline_effects: Option<BTreeMap<(u64, u64), usize>> = None;
        let mut baseline_key2_seq: Option<Vec<(u64, u64, Vec<u64>)>> = None;

        for w in [1u32, 4] {
            let pool = PartitionedServicePool::load_verified(
                plan.clone(),
                None,
                td.clone(),
                vec![0, 100], // [secret=0, pub_count=100]
                secret_words.clone(),
                4,
                &cas,
                kid,
                ParallelPoolConfig {
                    workers: if w == 1 {
                        WorkerCountPolicy::One
                    } else {
                        WorkerCountPolicy::Fixed(w)
                    },
                    host_worker_cap: Some(4),
                    repo_root: Some(root.clone()),
                    ..ParallelPoolConfig::default()
                },
            )
            .unwrap();

            // Inject varied per-task timing at W=4 so disjoint owners finish in different orders!
            let mut delays = BTreeMap::new();
            if w == 4 {
                delays.insert(0, 12);
                delays.insert(1, 6);
                delays.insert(3, 1);
            }
            let (replies, metrics) = pool
                .execute_partitioned_batch(
                    &requests,
                    None,
                    Some(&ParallelFaultSpec {
                        per_task_delay_ms: delays,
                        ..ParallelFaultSpec::default()
                    }),
                )
                .unwrap();

            // Secret canary MUST NEVER leak into public state, replies, or metrics JSON!
            let metrics_json = metrics.to_json().to_canonical_string();
            assert!(!metrics_json.contains(&canary.to_string()));
            for r in &replies {
                assert_eq!(r.post_public_state[0], 0, "secret word 0 must be scrubbed");
            }

            // Contended key 2 MUST remain strictly serialized with monotonic key_seq 1, 2, (reject=2), 3, 4!
            let key2_hist: Vec<(u64, u64, Vec<u64>)> = replies
                .iter()
                .filter(|r| r.partition_key == 2)
                .map(|r| (r.key_seq, r.status, r.post_public_state.clone()))
                .collect();
            assert_eq!(
                key2_hist,
                vec![
                    (1, 0, vec![0, 105]),
                    (2, 0, vec![0, 112]),
                    (2, key2_hist[2].1, vec![0, 112]), // clean reject does not advance seq!
                    (3, 0, vec![0, 123]),
                    (4, 0, vec![0, 126]),
                ],
                "contended key 2 serialization violated on {label} W={w}"
            );
            assert_ne!(key2_hist[2].1, 0);

            let states = pool.snapshot_public_key_states();
            assert_eq!(states.get(&0), Some(&(2, vec![0, 125])));
            assert_eq!(states.get(&1), Some(&(2, vec![0, 129])));
            assert_eq!(states.get(&2), Some(&(4, vec![0, 126])));
            assert_eq!(states.get(&3), Some(&(1, vec![0, 130])));

            let eff_counts: BTreeMap<(u64, u64), usize> = pool
                .snapshot_committed_effects()
                .into_iter()
                .map(|(k, v)| (k, v.len()))
                .collect();

            // 1-vs-N deterministic replay equivalence!
            match &baseline_states {
                None => {
                    baseline_states = Some(states);
                    baseline_effects = Some(eff_counts);
                    baseline_key2_seq = Some(key2_hist);
                }
                Some(exp_st) => {
                    assert_eq!(&states, exp_st, "1-vs-N state history diverged on {label}");
                    assert_eq!(
                        &eff_counts,
                        baseline_effects.as_ref().unwrap(),
                        "1-vs-N committed effects diverged on {label}"
                    );
                    assert_eq!(
                        &key2_hist,
                        baseline_key2_seq.as_ref().unwrap(),
                        "1-vs-N contended key trace diverged on {label}"
                    );
                }
            }

            if w == 4 {
                assert_eq!(
                    metrics.active_workers, 4,
                    "all 4 disjoint keyed owners must be active on {label} W=4"
                );
                // Unauthorized cross-partition effect MUST fail closed with zero state mutation!
                let bad_xpart = PartitionedRequest {
                    request_id: 99,
                    partition_key: 0, // owned by slot 0
                    cmd: 0,
                    args: [500, canary, 0],
                    expected_epoch: 1,
                    effect_target_partition: Some(2), // unauthorized cross-partition effect!
                };
                let xerr = pool.process_request(&bad_xpart, None, false).unwrap_err();
                assert!(matches!(
                    xerr,
                    ParallelError::CrossPartitionEffectForbidden {
                        key: 0,
                        owner_partition: 0,
                        target_partition: 2
                    }
                ));
                assert_eq!(pool.cross_partition_rejections(), 1);
                // State for key 0 and key 2 MUST be completely untouched!
                assert_eq!(
                    pool.snapshot_public_key_states().get(&0),
                    Some(&(2, vec![0, 125]))
                );
                assert_eq!(
                    pool.snapshot_public_key_states().get(&2),
                    Some(&(4, vec![0, 126]))
                );

                // Abrupt owner crash -> zero partial commit, zero leaked frame, clean respawn,
                // and subsequent request executes cleanly with ZERO extra effects!
                let crash_req = PartitionedRequest {
                    request_id: 100,
                    partition_key: 0,
                    cmd: 0,
                    args: [999, canary, 0],
                    expected_epoch: 1,
                    effect_target_partition: None,
                };
                let cerr = pool.process_request(&crash_req, None, true).unwrap_err();
                assert!(matches!(cerr, ParallelError::WorkerCrashed { .. }));
                assert_eq!(
                    pool.snapshot_public_key_states().get(&0),
                    Some(&(2, vec![0, 125])),
                    "crashed owner must produce zero partial commit"
                );
                let after_crash_effs = pool.snapshot_committed_effects().len();

                // Retry after restart succeeds cleanly with exact +1 effect (zero extra effects!)
                let retry_req = PartitionedRequest {
                    request_id: 101,
                    partition_key: 0,
                    cmd: 0,
                    args: [4, canary, 0],
                    expected_epoch: 1,
                    effect_target_partition: None,
                };
                let ok_after = pool.process_request(&retry_req, None, false).unwrap();
                assert_eq!(ok_after.key_seq, 3);
                assert_eq!(ok_after.post_public_state, vec![0, 129]);
                assert_eq!(
                    pool.snapshot_committed_effects().len(),
                    after_crash_effs + 1
                );

                // Stale epoch rejection after epoch advance!
                let new_epoch = pool.epoch_fence().advance();
                assert_eq!(new_epoch, 2);
                let stale_req = PartitionedRequest {
                    request_id: 102,
                    partition_key: 0,
                    cmd: 0,
                    args: [1, canary, 0],
                    expected_epoch: 1, // stale!
                    effect_target_partition: None,
                };
                assert!(matches!(
                    pool.process_request(&stale_req, None, false).unwrap_err(),
                    ParallelError::StaleEpoch {
                        expected: 2,
                        observed: 1
                    }
                ));
                assert_eq!(
                    pool.snapshot_public_key_states().get(&0),
                    Some(&(3, vec![0, 129]))
                );
            }
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn adversarial_fault_matrix_zero_partial_commits_and_clean_worker_replacement() {
    let root = repo_root();
    let dir = temp_dir("fault_matrix");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"fault_matrix_bid"));
    let did = DeployId::new(sha256(b"fault_matrix_did"));
    install_verified_adapter(&cas, &root, kid);

    let simd_bin = real_dot_simd_wasm();
    let (simd_rid, simd_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "wasm_simd128", &simd_bin, 0);

    let budget = default_parallel_budget_for_target(&simd_td, 4, 100_000, 100_000, 64);
    let sj_plan = ExecutionPlanDescriptor::split_join_for_target(
        &simd_td,
        sha256(&simd_bin),
        vec![ComponentBinding {
            receipt_id: simd_rid,
            role: ComponentRole::Mapper,
        }],
        1,
        4,
        0,
        0,
        budget,
    );

    // 1. Incompatible worker (host_supports_simd128 = false) FAILS CLOSED before launch!
    let no_simd = WasmLaunchConfig {
        host_supports_simd128: false,
        ..WasmLaunchConfig::default()
    };
    let incompat = IsolatedWorkerPool::load_verified(
        sj_plan.clone(),
        None,
        simd_td.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Fixed(2),
            host_worker_cap: Some(4),
            wasm_policy: no_simd,
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    );
    assert!(matches!(
        incompat,
        Err(ParallelError::IncompatibleWorker(_))
    ));

    // Launch real 4-worker SIMD Wasm pool with tight queue capacity (max_queue_depth = 4)
    let pool = IsolatedWorkerPool::load_verified(
        sj_plan.clone(),
        None,
        simd_td.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Fixed(4),
            host_worker_cap: Some(4),
            max_queue_depth: 4,
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    )
    .expect("load 4-worker SIMD pool");

    let a: Vec<u16> = (1..=16).collect();
    let b: Vec<u16> = (1..=16).map(|x| x * 3).collect();
    let expected = ref_dot_u16(&a, &b);

    let run_sj = |custom: Option<&[ChunkRange]>,
                  cancel: Option<&CancelToken>,
                  faults: Option<&ParallelFaultSpec>| {
        pool.execute_split_join(
            a.len(),
            custom,
            |r| {
                PureWorkerInput::WasmFrame(
                    encode_dot_u16_wasm_frame(&a[r.start..r.end], &b[r.start..r.end]).unwrap(),
                )
            },
            |_ranges, chunks| Ok(chunks.iter().map(|c| c.scalar).sum::<u64>()),
            cancel,
            faults,
        )
    };

    // 2. Coverage-gap rejection!
    let gapped = vec![
        ChunkRange {
            chunk_index: 0,
            start: 0,
            end: 4,
        },
        ChunkRange {
            chunk_index: 1,
            start: 5,
            end: 16,
        }, // gap at index 4!
    ];
    assert!(matches!(
        run_sj(Some(&gapped), None, None),
        Err(ParallelError::CoverageGap(_))
    ));

    // 3. Bounded queue saturation / backpressure rejection!
    let too_many_chunks: Vec<ChunkRange> = (0..6)
        .map(|i| ChunkRange {
            chunk_index: i,
            start: i * 2,
            end: if i == 5 { 16 } else { (i + 1) * 2 },
        })
        .collect();
    assert!(matches!(
        run_sj(Some(&too_many_chunks), None, None),
        Err(ParallelError::QueueSaturated {
            queued: 6,
            capacity: 4
        })
    ));

    // 4. Mid-flight cancellation -> Cancelled (zero partial result)!
    let cancel_tok = CancelToken::new();
    let cancel_fault = ParallelFaultSpec {
        cancel_after_task_index: Some(0),
        ..ParallelFaultSpec::default()
    };
    assert!(matches!(
        run_sj(None, Some(&cancel_tok), Some(&cancel_fault)),
        Err(ParallelError::Cancelled)
    ));

    // 5. Stale epoch completion -> StaleEpoch!
    let stale_fault = ParallelFaultSpec {
        stale_epoch_task_index: Some(2),
        ..ParallelFaultSpec::default()
    };
    assert!(matches!(
        run_sj(None, None, Some(&stale_fault)),
        Err(ParallelError::StaleEpoch { .. })
    ));

    // 6. Missing chunk -> MissingChunk (zero partial commit)!
    let missing_fault = ParallelFaultSpec {
        drop_chunk_index: Some(1),
        ..ParallelFaultSpec::default()
    };
    assert!(matches!(
        run_sj(None, None, Some(&missing_fault)),
        Err(ParallelError::MissingChunk {
            chunk_index: 1,
            expected_chunks: 4
        })
    ));

    // 7. Duplicate chunk -> DuplicateChunk (zero partial commit)!
    let dup_fault = ParallelFaultSpec {
        duplicate_chunk_index: Some(2),
        ..ParallelFaultSpec::default()
    };
    assert!(matches!(
        run_sj(None, None, Some(&dup_fault)),
        Err(ParallelError::DuplicateChunk { chunk_index: 2 })
    ));

    // 8. Reordered / invalid chunk index -> ReorderedChunkContractViolation!
    let bad_idx_fault = ParallelFaultSpec {
        corrupt_chunk_index: Some(3),
        ..ParallelFaultSpec::default()
    };
    assert!(matches!(
        run_sj(None, None, Some(&bad_idx_fault)),
        Err(ParallelError::ReorderedChunkContractViolation(_))
    ));

    // 9. Abrupt worker crash -> WorkerCrashed + clean reap & replacement!
    let pids_before = pool.worker_pids();
    let crash_fault = ParallelFaultSpec {
        crash_task_index: Some(1),
        ..ParallelFaultSpec::default()
    };
    assert!(matches!(
        run_sj(None, None, Some(&crash_fault)),
        Err(ParallelError::WorkerCrashed { .. })
    ));
    assert_eq!(pool.worker_crashes(), 1);
    assert_eq!(pool.worker_replacements(), 1);
    let pids_after = pool.worker_pids();
    assert_ne!(
        pids_before, pids_after,
        "crashed worker must be reaped and replaced with a fresh isolated OS process PID"
    );

    // 10. Clean recovery: subsequent split-join call succeeds with exact result!
    let (recovered_sum, rec_metrics) = run_sj(None, None, None).unwrap();
    assert_eq!(recovered_sum, expected);
    assert_eq!(rec_metrics.worker_crashes, 1);
    assert_eq!(rec_metrics.worker_replacements, 1);

    // 11. Aggregate work / span / message limit rejection (NOT just per-worker)!
    let tight_work_plan = ExecutionPlanDescriptor::split_join_for_target(
        &simd_td,
        sha256(&simd_bin),
        vec![ComponentBinding {
            receipt_id: simd_rid,
            role: ComponentRole::Mapper,
        }],
        1,
        4,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 5, // too small for 4 chunks * 24-byte frames!
            max_span: 5,
            max_aggregate_memory_bytes: simd_td.max_mem_bytes * 4,
            max_total_messages: 64,
            max_cross_partition_effects: 0,
        },
    );
    let tight_pool = IsolatedWorkerPool::load_verified(
        tight_work_plan,
        None,
        simd_td.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Fixed(4),
            host_worker_cap: Some(4),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    )
    .unwrap();
    let budget_err = tight_pool.execute_split_join(
        a.len(),
        None,
        |r| {
            PureWorkerInput::WasmFrame(
                encode_dot_u16_wasm_frame(&a[r.start..r.end], &b[r.start..r.end]).unwrap(),
            )
        },
        |_ranges, chunks| Ok(chunks.iter().map(|c| c.scalar).sum::<u64>()),
        None,
        None,
    );
    assert!(matches!(budget_err, Err(ParallelError::BudgetExceeded(_))));

    // Aggregate message limit rejection: 4 chunks require 8 messages, cap = 4 -> BudgetExceeded!
    let tight_msg_plan = ExecutionPlanDescriptor::split_join_for_target(
        &simd_td,
        sha256(&simd_bin),
        vec![ComponentBinding {
            receipt_id: simd_rid,
            role: ComponentRole::Mapper,
        }],
        1,
        4,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 100_000,
            max_span: 100_000,
            max_aggregate_memory_bytes: simd_td.max_mem_bytes * 4,
            max_total_messages: 4, // 4 chunks need 8 messages -> REJECTED!
            max_cross_partition_effects: 0,
        },
    );
    let tight_msg_pool = IsolatedWorkerPool::load_verified(
        tight_msg_plan,
        None,
        simd_td,
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Fixed(4),
            host_worker_cap: Some(4),
            repo_root: Some(root),
            ..ParallelPoolConfig::default()
        },
    )
    .unwrap();
    let msg_err = tight_msg_pool.execute_split_join(
        a.len(),
        None,
        |r| {
            PureWorkerInput::WasmFrame(
                encode_dot_u16_wasm_frame(&a[r.start..r.end], &b[r.start..r.end]).unwrap(),
            )
        },
        |_ranges, chunks| Ok(chunks.iter().map(|c| c.scalar).sum::<u64>()),
        None,
        None,
    );
    assert!(matches!(msg_err, Err(ParallelError::BudgetExceeded(_))));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_hardening_worker_policy_fails_closed_on_serial_gt1_and_zero_host_cap() {
    let td = TargetDescriptor::rv64im_default();
    let art = sha256(b"serial_policy_art");
    let serial_plan = ExecutionPlanDescriptor::serial_for_target(&td, art, 0);

    // 1. Explicit Fixed(4) on a Serial plan MUST fail closed (never silently clamp to 1)!
    let err_serial = WorkerCountPolicy::Fixed(4)
        .resolve_for_plan(&serial_plan, Some(4))
        .unwrap_err();
    assert!(
        matches!(err_serial, ParallelError::PlanVerificationFailed(_)),
        "Fixed(4) on Serial plan must fail closed with PlanVerificationFailed, got {err_serial:?}"
    );

    // 2. Auto on a Serial plan cleanly resolves to 1!
    assert_eq!(
        WorkerCountPolicy::Auto
            .resolve_for_plan(&serial_plan, Some(4))
            .unwrap(),
        1
    );
    assert_eq!(
        WorkerCountPolicy::One
            .resolve_for_plan(&serial_plan, Some(4))
            .unwrap(),
        1
    );

    // 3. host_worker_cap == Some(0) MUST fail closed with InsufficientWorkers { available: 0 }!
    for policy in [
        WorkerCountPolicy::One,
        WorkerCountPolicy::Fixed(2),
        WorkerCountPolicy::Auto,
    ] {
        let zero_err = policy.resolve_for_plan(&serial_plan, Some(0)).unwrap_err();
        assert_eq!(
            zero_err,
            ParallelError::InsufficientWorkers {
                required: 1,
                available: 0
            },
            "host_worker_cap=Some(0) must fail closed for {policy:?}"
        );
    }

    // 4. Explicit Fixed(n) > plan.worker_max on a parallel plan MUST fail closed!
    let par_plan = ExecutionPlanDescriptor::independent_for_target(
        &td,
        art,
        vec![ComponentBinding {
            receipt_id: sha256(b"comp"),
            role: ComponentRole::Worker,
        }],
        2,
        4,
        0,
        0,
        default_parallel_budget_for_target(&td, 4, 1000, 1000, 64),
    );
    let over_max = WorkerCountPolicy::Fixed(8)
        .resolve_for_plan(&par_plan, Some(8))
        .unwrap_err();
    assert!(
        matches!(over_max, ParallelError::PlanVerificationFailed(_)),
        "Fixed(8) > worker_max(4) must fail closed, got {over_max:?}"
    );
    let zero_par = WorkerCountPolicy::Auto
        .resolve_for_plan(&par_plan, Some(0))
        .unwrap_err();
    assert_eq!(
        zero_par,
        ParallelError::InsufficientWorkers {
            required: 2,
            available: 0
        }
    );
}

#[test]
fn audit_hardening_serial_branch_cryptographic_verification_rejects_forgeries() {
    let root = repo_root();
    let dir = temp_dir("serial_branch_verify");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"serial_verify_bid"));
    let did = DeployId::new(sha256(b"serial_verify_did"));
    install_verified_adapter(&cas, &root, kid);

    let rv64_bin = encode_program_bytes(&rv64_dot_u16_words());
    let (valid_rv64_rid, rv64_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "rv64im", &rv64_bin, 0);
    let valid_rv64_plan =
        ExecutionPlanDescriptor::serial_for_target(&rv64_td, sha256(&rv64_bin), 0);

    // Control: genuine verified serial receipt loads cleanly!
    let ok_pool = IsolatedWorkerPool::load_verified(
        valid_rv64_plan.clone(),
        Some(valid_rv64_rid),
        rv64_td.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::One,
            host_worker_cap: Some(4),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    );
    assert!(ok_pool.is_ok(), "genuine serial receipt must succeed");

    // 1. Forged/substituted ExecutionPlanDescriptor (different max_effects -> different ExecutionPlanId)!
    let forged_plan = ExecutionPlanDescriptor::serial_for_target(&rv64_td, sha256(&rv64_bin), 99);
    let err_plan = IsolatedWorkerPool::load_verified(
        forged_plan,
        Some(valid_rv64_rid),
        rv64_td.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::One,
            host_worker_cap: Some(4),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    );
    assert!(
        matches!(err_plan, Err(ParallelError::PlanVerificationFailed(_))),
        "forged serial execution plan must fail closed"
    );

    // 2. Forged/mismatched TargetDescriptor (claiming rv64im_zbb for an rv64im receipt)!
    let zbb_td = TargetDescriptor::for_registered_target("rv64im_zbb").unwrap();
    let zbb_plan = ExecutionPlanDescriptor::serial_for_target(&zbb_td, sha256(&rv64_bin), 0);
    let err_target = IsolatedWorkerPool::load_verified(
        zbb_plan,
        Some(valid_rv64_rid),
        zbb_td,
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::One,
            host_worker_cap: Some(4),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    );
    assert!(
        matches!(err_target, Err(ParallelError::PlanVerificationFailed(_))),
        "mismatched target descriptor in serial branch must fail closed"
    );

    // 3. Wasm serial receipt missing required WasmTarget target_cone_id!
    let dot_sc = real_dot_scalar_wasm();
    write_cas_obj(&cas, &dot_sc);
    let wasm_td = TargetDescriptor::wasm_int_default();
    let bad_cone_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            wasm_td.clone(),
            sha256(&dot_sc),
            dot_sc.len() as u64,
            0,
            kid,
            TargetConeId::empty(), // missing required Wasm target cone!
            Vec::new(),
            "root".into(),
            true,
            Some(sha256(b"parallel_worker_spec_fixture")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
            1,
            64,
            CompositionStyle::Standalone,
            classify_wasm_niche(&dot_sc, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(&cas, &bad_cone_rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(bad_cone_rcpt.receipt_id),
        bad_cone_rcpt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let bad_cone_plan = ExecutionPlanDescriptor::serial_for_target(&wasm_td, sha256(&dot_sc), 0);
    let err_cone = IsolatedWorkerPool::load_verified(
        bad_cone_plan,
        Some(bad_cone_rcpt.receipt_id),
        wasm_td,
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::One,
            host_worker_cap: Some(4),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    );
    assert!(
        matches!(err_cone, Err(ParallelError::PlanVerificationFailed(_))),
        "Wasm serial receipt missing WasmTarget cone must fail closed"
    );

    // 4. Untrusted checker_mode in serial receipt!
    let bad_checker_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            rv64_td.clone(),
            sha256(&rv64_bin),
            rv64_bin.len() as u64,
            0,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "forged_checker_mode".into(),
            true,
            Some(sha256(b"parallel_worker_spec_fixture")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
            1,
            64,
            CompositionStyle::Standalone,
            classify_rv64_niche(&rv64_dot_u16_words(), false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(&cas, &bad_checker_rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(bad_checker_rcpt.receipt_id),
        bad_checker_rcpt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let err_checker = IsolatedWorkerPool::load_verified(
        valid_rv64_plan.clone(),
        Some(bad_checker_rcpt.receipt_id),
        rv64_td.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::One,
            host_worker_cap: Some(4),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    );
    assert!(
        matches!(err_checker, Err(ParallelError::PlanVerificationFailed(_))),
        "untrusted checker_mode in serial branch must fail closed"
    );

    // 5. Non-AppAdmission (CompilerAdmission) receipt rejected in serial branch!
    let compiler_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::CompilerAdmission,
            None,
            None,
            rv64_td.clone(),
            sha256(&rv64_bin),
            rv64_bin.len() as u64,
            0,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            None,
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
            1,
            64,
            CompositionStyle::Standalone,
            classify_rv64_niche(&rv64_dot_u16_words(), false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(&cas, &compiler_rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(compiler_rcpt.receipt_id),
        compiler_rcpt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let err_kind = IsolatedWorkerPool::load_verified(
        valid_rv64_plan,
        Some(compiler_rcpt.receipt_id),
        rv64_td,
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::One,
            host_worker_cap: Some(4),
            repo_root: Some(root),
            ..ParallelPoolConfig::default()
        },
    );
    assert!(
        matches!(err_kind, Err(ParallelError::PlanVerificationFailed(_))),
        "CompilerAdmission receipt in serial branch must fail closed"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_hardening_partitioned_atomic_prevalidation_and_per_batch_work_accounting() {
    let root = repo_root();
    let dir = temp_dir("partitioned_atomic_batch");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"partitioned_atomic_bid"));
    let did = DeployId::new(sha256(b"partitioned_atomic_did"));
    install_verified_adapter(&cas, &root, kid);

    let (wasm_rid, wasm_td) = install_component_receipt(
        &cas,
        &root,
        bid,
        did,
        kid,
        "wasm_int",
        WASM_KEYED_VAULT_BYTES,
        4,
    );
    let canary: u64 = 0xCAFE_BABE_1234_5678;
    let secret_words: BTreeSet<usize> = [0usize].into_iter().collect();

    // Tight per-batch budget: allows up to 4 work units, span 2, 8 messages per batch!
    let tight_budget = default_parallel_budget_for_target(&wasm_td, 4, 4, 2, 8);
    let plan = ExecutionPlanDescriptor::partitioned_for_target(
        &wasm_td,
        sha256(WASM_KEYED_VAULT_BYTES),
        vec![ComponentBinding {
            receipt_id: wasm_rid,
            role: ComponentRole::Owner,
        }],
        1,
        4,
        0,
        4,
        tight_budget,
    );

    let pool = PartitionedServicePool::load_verified(
        plan,
        None,
        wasm_td.clone(),
        vec![0, 100],
        secret_words.clone(),
        4,
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Fixed(4),
            host_worker_cap: Some(4),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    )
    .expect("load partitioned pool");

    // (a1) Mixed batch with 1 valid request (key 0 -> slot 0) + 1 cross-partition request
    //      (key 1 -> slot 1 trying to touch partition 0) MUST reject atomically with ZERO
    //      state or effect mutations on ALL owners (including key 0)!
    let mixed_xpart_batch = vec![
        PartitionedRequest {
            request_id: 1,
            partition_key: 0,
            cmd: 0,
            args: [42, canary, 0],
            expected_epoch: 1,
            effect_target_partition: Some(0),
        },
        PartitionedRequest {
            request_id: 2,
            partition_key: 1,
            cmd: 0,
            args: [99, canary, 0],
            expected_epoch: 1,
            effect_target_partition: Some(0), // cross-partition!
        },
    ];
    let xerr = pool
        .execute_partitioned_batch(&mixed_xpart_batch, None, None)
        .unwrap_err();
    assert!(matches!(
        xerr,
        ParallelError::CrossPartitionEffectForbidden {
            key: 1,
            owner_partition: 1,
            target_partition: 0
        }
    ));
    assert!(
        pool.snapshot_public_key_states().is_empty(),
        "rejected cross-partition batch must leave ZERO state mutations on all owners"
    );
    assert!(
        pool.snapshot_committed_effects().is_empty(),
        "rejected cross-partition batch must leave ZERO effect mutations on all owners"
    );

    // (a2) Mixed batch exceeding per-batch budget (5 valid requests > max_total_work=4)
    //      MUST reject atomically BEFORE executing any request, leaving ZERO mutations!
    let over_budget_batch: Vec<PartitionedRequest> = (0..5)
        .map(|i| PartitionedRequest {
            request_id: 10 + i,
            partition_key: i % 4,
            cmd: 0,
            args: [5, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        })
        .collect();
    let berr = pool
        .execute_partitioned_batch(&over_budget_batch, None, None)
        .unwrap_err();
    assert!(matches!(berr, ParallelError::BudgetExceeded(_)));
    assert!(
        pool.snapshot_public_key_states().is_empty(),
        "rejected over-budget batch must leave ZERO state mutations on all owners"
    );
    assert!(
        pool.snapshot_committed_effects().is_empty(),
        "rejected over-budget batch must leave ZERO effect mutations on all owners"
    );

    // (a3) Mixed batch with 3 requests on the same key (span=3 > max_span=2) MUST reject
    //      atomically before executing any request!
    let over_span_batch = vec![
        PartitionedRequest {
            request_id: 20,
            partition_key: 0,
            cmd: 0,
            args: [1, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 21,
            partition_key: 0,
            cmd: 0,
            args: [2, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
        PartitionedRequest {
            request_id: 22,
            partition_key: 0,
            cmd: 0,
            args: [3, canary, 0],
            expected_epoch: 1,
            effect_target_partition: None,
        },
    ];
    let serr = pool
        .execute_partitioned_batch(&over_span_batch, None, None)
        .unwrap_err();
    assert!(matches!(serr, ParallelError::BudgetExceeded(_)));
    assert!(pool.snapshot_public_key_states().is_empty());

    // (b) 5 sequential valid batches of 4 requests each (20 total lifetime work units >
    //     per-batch max_total_work=4) MUST ALL SUCCEED without failing from lifetime
    //     work_units accumulation!
    for round in 0u64..5 {
        let valid_batch: Vec<PartitionedRequest> = (0u64..4)
            .map(|k| PartitionedRequest {
                request_id: 100 + round * 10 + k,
                partition_key: k,
                cmd: 0,
                args: [10, canary, 0],
                expected_epoch: 1,
                effect_target_partition: Some(k as usize),
            })
            .collect();
        let (replies, metrics) = pool
            .execute_partitioned_batch(&valid_batch, None, None)
            .unwrap_or_else(|e| panic!("sequential batch round {round} must succeed: {e}"));
        assert_eq!(replies.len(), 4);
        assert_eq!(
            metrics.aggregate_work_units, 4,
            "aggregate_work_units must reflect per-batch delta, not lifetime accumulation"
        );
        assert_eq!(
            metrics.span_work_units, 1,
            "span_work_units must reflect per-batch delta, not lifetime accumulation"
        );
        assert_eq!(metrics.total_messages, 8);
    }

    let final_states = pool.snapshot_public_key_states();
    for k in 0u64..4 {
        assert_eq!(final_states.get(&k), Some(&(5, vec![0, 150])));
    }

    // (c) Single-request process_request() also enforces budget bounds BEFORE mutating state!
    let tiny_msg_budget = ParallelBudgetBounds {
        max_total_work: 1,
        max_span: 1,
        max_aggregate_memory_bytes: wasm_td.max_mem_bytes * 2,
        max_total_messages: 1, // 1 request requires 2 messages -> fails closed!
        max_cross_partition_effects: 0,
    };
    let tiny_plan = ExecutionPlanDescriptor::partitioned_for_target(
        &wasm_td,
        sha256(WASM_KEYED_VAULT_BYTES),
        vec![ComponentBinding {
            receipt_id: wasm_rid,
            role: ComponentRole::Owner,
        }],
        1,
        2,
        0,
        4,
        tiny_msg_budget,
    );
    let tiny_pool = PartitionedServicePool::load_verified(
        tiny_plan,
        None,
        wasm_td,
        vec![0, 100],
        secret_words,
        4,
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Fixed(2),
            host_worker_cap: Some(2),
            repo_root: Some(root),
            ..ParallelPoolConfig::default()
        },
    )
    .expect("load tiny partitioned pool");
    let single_req = PartitionedRequest {
        request_id: 999,
        partition_key: 0,
        cmd: 0,
        args: [7, canary, 0],
        expected_epoch: 1,
        effect_target_partition: None,
    };
    assert!(matches!(
        tiny_pool.process_request(&single_req, None, false),
        Err(ParallelError::BudgetExceeded(_))
    ));
    assert!(tiny_pool.snapshot_public_key_states().is_empty());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_hardening_concurrent_queue_depth_and_wasm_simd_gate_live() {
    let root = repo_root();
    let dir = temp_dir("concurrent_queue_and_simd");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"concurrent_queue_bid"));
    let did = DeployId::new(sha256(b"concurrent_queue_did"));
    install_verified_adapter(&cas, &root, kid);

    // 1. Live check: forged SIMD descriptor and wasm_frame_adapter are rejected even with real CAS + adapter!
    let dot_simd = real_dot_simd_wasm();
    let mut forged = TargetDescriptor::wasm_int_default();
    forged.isa_profile = "wasm_simd128".into();
    assert!(matches!(
        WasmRunner::load_verified_for_target(
            &dot_simd,
            &forged,
            &cas,
            kid,
            Some(&root),
            WasmLaunchConfig::default(),
        ),
        Err(WasmRunnerError::UnsupportedFeature(_))
    ));
    assert!(matches!(
        WasmRunner::load_verified_for_target(
            &dot_simd,
            &TargetDescriptor::wasm_frame_adapter(),
            &cas,
            kid,
            Some(&root),
            WasmLaunchConfig::default(),
        ),
        Err(WasmRunnerError::UnsupportedFeature(_))
    ));

    // 2. Concurrent `&self` callers on IsolatedWorkerPool enforce `max_queue_depth` atomically!
    let dot_sc = real_dot_scalar_wasm();
    let (sc_rid, sc_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "wasm_int", &dot_sc, 0);
    let plan = ExecutionPlanDescriptor::independent_for_target(
        &sc_td,
        sha256(&dot_sc),
        vec![ComponentBinding {
            receipt_id: sc_rid,
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        default_parallel_budget_for_target(&sc_td, 2, 100_000, 100_000, 64),
    );
    let pool = std::sync::Arc::new(
        IsolatedWorkerPool::load_verified(
            plan,
            None,
            sc_td,
            &cas,
            kid,
            ParallelPoolConfig {
                workers: WorkerCountPolicy::Fixed(2),
                host_worker_cap: Some(2),
                max_queue_depth: 3, // Two concurrent 2-task batches (total 4 > 3) must trip saturation!
                repo_root: Some(root),
                ..ParallelPoolConfig::default()
            },
        )
        .expect("load pool"),
    );

    let frame = encode_dot_u16_wasm_frame(&[1, 2, 3], &[4, 5, 6]).unwrap();
    let batch = vec![
        PureWorkerInput::WasmFrame(frame.clone()),
        PureWorkerInput::WasmFrame(frame),
    ];

    let p1 = std::sync::Arc::clone(&pool);
    let b1 = batch.clone();
    let p2 = std::sync::Arc::clone(&pool);
    let b2 = batch.clone();

    let (r1, r2) = std::thread::scope(|s| {
        let mut delays = BTreeMap::new();
        delays.insert(0, 60);
        let slow = ParallelFaultSpec {
            per_task_delay_ms: delays,
            ..ParallelFaultSpec::default()
        };
        let h1 = s.spawn(move || p1.execute_independent_batch(&b1, None, Some(&slow)));
        // Give caller 1 a moment to reserve 2 of 3 queue slots while running.
        std::thread::sleep(std::time::Duration::from_millis(15));
        let h2 = s.spawn(move || p2.execute_independent_batch(&b2, None, None));
        (h1.join().unwrap(), h2.join().unwrap())
    });

    assert!(r1.is_ok(), "first concurrent batch should succeed: {r1:?}");
    assert!(
        matches!(r2, Err(ParallelError::QueueSaturated { capacity: 3, .. })),
        "second concurrent batch exceeding shared max_queue_depth must fail with QueueSaturated, got {r2:?}"
    );
    // After RAII guard drops, subsequent 2-task batch succeeds cleanly!
    let (outs, _) = pool.execute_independent_batch(&batch, None, None).unwrap();
    assert_eq!(outs.len(), 2);
    assert_eq!(outs[0].scalar, 32);

    let _ = fs::remove_dir_all(&dir);
}
