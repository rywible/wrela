#![forbid(unsafe_code)]

//! Live Parallelism Gate & Multicore Execution Matrix integration tests.
//!
//! Strictly `#![forbid(unsafe_code)]`, zero third-party crates, zero mocks.
//! Exercises REAL `.cas/`-verified `wasm_int`, `wasm_simd128`, and `rv64im` binaries
//! through Tier 1 `IsolatedWorkerPool` and `PartitionedServicePool` (`bwrap` + `seccomp-bpf`
//! + `wasmtime` / `qemu-riscv64`), measuring:
//! 1. Independent requests (`independent` mode) across `wasm_int` (W=1,2,4),
//!    `wasm_simd128` (W=1,2,4), and `rv64im` (W=1,2).
//! 2. Disjoint keyed state owners (`partitioned` mode) with concurrent overlap across
//!    disjoint keys while one heavily contended key remains strictly serialized.
//! 3. Split/join of ONE sufficiently large single request (`split_join` mode) across
//!    `W = 1, 2, 4` with overlapping guest CPU time and identical ordered gather / reduction.
//! 4. Live SIMD execution in the admitted hot path (verified `0xFD` SIMD ops inside the
//!    main loop body, `-W simd=n` refusal with SIMD diagnostic, vector iterations > lane
//!    width, and separate `W=1` scalar-vs-SIMD baseline distinct from same-profile multicore).
//! 5. Hard-minimum worker rejection (`InsufficientWorkers`) and unsupported-host scalar
//!    selection vs mandatory SIMD refusal.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, ComponentBinding, ComponentRole,
    CompositionStyle, CostBound, ExecutionPlanDescriptor, HeadSlot, HostCapabilities,
    HostCapabilityProbe, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    SelectionConstraints, TargetDescriptor, atomic_write, classify_rv64_niche,
    classify_wasm_adapter_niche, classify_wasm_niche, classify_wasm_simd_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};
use wrela_serve_core::*;

static GATE_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
static GATE_SERIALIZE: Mutex<()> = Mutex::new(());

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = GATE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_multicore_gate_{tag}_{}_{seq}",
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
    let bytes = fs::read(repo_root().join("cas_seed/targets/wasm/adapter/frame_adapter.wasm"))
        .expect("frame_adapter.wasm must exist");
    assert_eq!(sha256(&bytes).to_hex(), DEFAULT_PINNED_ADAPTER_SHA256);
    bytes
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

fn push_leb_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_leb_i32(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

fn push_wasm_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_leb_u32(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

/// Deterministic reference mixing transition shared identically between the Wasm and RV64IM
/// partitioned keyed-vault machines (`cmd == 0`):
/// `acc = pub_count + a0; for _ in 0..a2 { acc = (acc ^ (acc >> 7)) + (acc << 3) + 1; }`
fn ref_fold_mix(pub_count: u64, a0: u64, rounds: u64) -> u64 {
    let mut acc = pub_count.wrapping_add(a0);
    for _ in 0..rounds {
        acc = (acc ^ (acc >> 7)).wrapping_add(acc << 3).wrapping_add(1);
    }
    acc
}

/// Builds a valid, import-free 36-page Wasm keyed-vault machine implementing the exact
/// deterministic `ref_fold_mix` state transition:
/// - `stateRegion` (`0x001000`): `[secret_blob: u64, pub_count: u64]`
/// - `inputRegion` (`0x002000`): `[cmd: u64, a0: u64, a1: u64, a2: u64]`
/// - `cmd == 0`: `acc = ref_fold_mix(pub_count, a0, a2)`, stores `[a1, acc]`, writes `reply = acc`,
///   emits `audit(tag=0, arg0=a1, arg1=acc, arg2=0)`, returns `0x2000_0008` (out=8, eff=32).
/// - `cmd == 1`: returns `-3` (clean business rejection, state untouched).
fn build_wasm_keyed_vault_bytes() -> Vec<u8> {
    let mut m = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    // Type section: 1 func type `(i32, i32) -> i32`
    push_wasm_section(&mut m, 1, &[1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]);
    // Function section: 1 func -> type 0
    push_wasm_section(&mut m, 3, &[1, 0]);
    // Memory section: 1 memory min=36 max=36 pages
    push_wasm_section(&mut m, 5, &[1, 1, 36, 36]);
    // Export section: "memory" (mem 0), "handle_frame" (func 0)
    let mut exp = vec![2];
    exp.push(6);
    exp.extend_from_slice(b"memory");
    exp.push(0x02);
    exp.push(0x00);
    exp.push(12);
    exp.extend_from_slice(b"handle_frame");
    exp.push(0x00);
    exp.push(0x00);
    push_wasm_section(&mut m, 7, &exp);

    // Code section: locals: params 0=mode(i32), 1=in_len(i32); 6 i64 locals:
    // 2=cmd, 3=a0, 4=a1, 5=a2, 6=acc, 7=i
    let mut body = Vec::new();
    body.extend_from_slice(&[1, 6, 0x7e]); // 1 decl: 6 x i64
    // if mode != 1 -> return -1
    body.extend_from_slice(&[0x20, 0, 0x41, 1, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b]);
    // if in_len != 32 -> return -2
    body.extend_from_slice(&[0x20, 1, 0x41, 32, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b]);
    // Load cmd (0x2000), a0 (0x2008), a1 (0x2010), a2 (0x2018)
    for (addr, local) in [
        (0x002000i32, 2u8),
        (0x002008, 3),
        (0x002010, 4),
        (0x002018, 5),
    ] {
        body.push(0x41);
        push_leb_i32(&mut body, addr);
        body.extend_from_slice(&[0x29, 3, 0, 0x21, local]);
    }
    // if cmd == 1 -> return -3
    body.extend_from_slice(&[0x20, 2, 0x42, 1, 0x51, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b]);
    // if cmd != 0 -> return -4
    body.extend_from_slice(&[0x20, 2, 0x42, 0, 0x52, 0x04, 0x40, 0x41, 0x7c, 0x0f, 0x0b]);

    // acc = load64(0x1008) + a0
    body.push(0x41);
    push_leb_i32(&mut body, 0x001008);
    body.extend_from_slice(&[0x29, 3, 0, 0x20, 3, 0x7c, 0x21, 6]);
    // i = 0
    body.extend_from_slice(&[0x42, 0, 0x21, 7]);
    // block $done { loop $mix {
    //   br_if $done (i >=u a2)
    //   acc = ((acc ^ (acc >>u 7)) + (acc << 3)) + 1
    //   i = i + 1
    //   br $mix
    // }}
    body.extend_from_slice(&[
        0x02, 0x40, // block
        0x03, 0x40, // loop
        0x20, 7, 0x20, 5, 0x5a, 0x0d, 1, // br_if 1 (i >=u a2)
        0x20, 6, 0x20, 6, 0x42, 7, 0x88, 0x85, // acc ^ (acc >>u 7)
        0x20, 6, 0x42, 3, 0x86, // acc << 3
        0x7c, // add
        0x42, 1, 0x7c, // + 1
        0x21, 6, // local.set acc
        0x20, 7, 0x42, 1, 0x7c, 0x21, 7, // i += 1
        0x0c, 0,    // br 0
        0x0b, // end loop
        0x0b, // end block
    ]);

    // store secret_blob = a1 at 0x1000; pub_count = acc at 0x1008
    body.push(0x41);
    push_leb_i32(&mut body, 0x001000);
    body.extend_from_slice(&[0x20, 4, 0x37, 3, 0]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x001008);
    body.extend_from_slice(&[0x20, 6, 0x37, 3, 0]);
    // store reply = acc at 0x104000
    body.push(0x41);
    push_leb_i32(&mut body, 0x104000);
    body.extend_from_slice(&[0x20, 6, 0x37, 3, 0]);
    // store effect [0, a1, acc, 0] at 0x208000..0x208018
    body.push(0x41);
    push_leb_i32(&mut body, 0x208000);
    body.extend_from_slice(&[0x42, 0, 0x37, 3, 0]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x208008);
    body.extend_from_slice(&[0x20, 4, 0x37, 3, 0]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x208010);
    body.extend_from_slice(&[0x20, 6, 0x37, 3, 0]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x208018);
    body.extend_from_slice(&[0x42, 0, 0x37, 3, 0]);
    // return (32 << 24) | 8 = 0x2000_0008
    body.push(0x41);
    push_leb_i32(&mut body, 0x2000_0008i32);
    body.push(0x0b); // end func

    let mut code_sec = vec![1];
    push_leb_u32(&mut code_sec, body.len() as u32);
    code_sec.extend_from_slice(&body);
    push_wasm_section(&mut m, 10, &code_sec);
    m
}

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

/// Pure scalar Wasm module computing exact `passes * sum_{i=0..n-1}(a[i] * b[i])` over
/// frame `[n: u32, passes: u32, a[0..n]: u16, b[0..n]: u16]` -> 8-byte `u64` at `0x104000`.
/// Keeps I/O tiny (32 KiB) while sustaining genuine multi-millisecond guest CPU execution.
fn build_wasm_sustained_dot_scalar() -> Vec<u8> {
    let mut m = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    push_wasm_section(&mut m, 1, &[1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]);
    push_wasm_section(&mut m, 3, &[1, 0]);
    push_wasm_section(&mut m, 5, &[1, 1, 36, 36]);
    let mut exp = vec![2];
    exp.push(6);
    exp.extend_from_slice(b"memory");
    exp.extend_from_slice(&[0x02, 0x00, 12]);
    exp.extend_from_slice(b"handle_frame");
    exp.extend_from_slice(&[0x00, 0x00]);
    push_wasm_section(&mut m, 7, &exp);

    // Params: 0=mode(i32), 1=in_len(i32)
    // Locals: 2=n(i32), 3=passes(i32), 4=p(i32), 5=i(i32), 6=a_ptr(i32), 7=b_ptr(i32), 8=acc(i64)
    let mut body = Vec::new();
    body.extend_from_slice(&[2, 6, 0x7f, 1, 0x7e]);
    // if mode != 0 -> return -1
    body.extend_from_slice(&[0x20, 0, 0x45, 0x04, 0x40, 0x05, 0x41, 0x7f, 0x0f, 0x0b]);
    // n = i32.load(0x2000), passes = i32.load(0x2004)
    body.push(0x41);
    push_leb_i32(&mut body, 0x002000);
    body.extend_from_slice(&[0x28, 2, 0, 0x21, 2]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x002004);
    body.extend_from_slice(&[0x28, 2, 0, 0x21, 3]);
    // acc = 0, p = 0
    body.extend_from_slice(&[0x42, 0, 0x21, 8, 0x41, 0, 0x21, 4]);
    // outer loop over passes:
    body.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    // br_if $outer_done (p >=u passes)
    body.extend_from_slice(&[0x20, 4, 0x20, 3, 0x4f, 0x0d, 1]);
    // a_ptr = 0x2008, b_ptr = 0x2008 + 2*n, i = 0
    body.push(0x41);
    push_leb_i32(&mut body, 0x002008);
    body.extend_from_slice(&[0x21, 6]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x002008);
    body.extend_from_slice(&[0x20, 2, 0x41, 1, 0x74, 0x6a, 0x21, 7]);
    body.extend_from_slice(&[0x41, 0, 0x21, 5]);
    // inner loop:
    body.extend_from_slice(&[
        0x02, 0x40, // block
        0x03, 0x40, // loop
        0x20, 5, 0x20, 2, 0x4f, 0x0d, 1, // br_if 1 (i >=u n)
        0x20, 8, // acc
        0x20, 6, 0x33, 1, 0, // i64.load16_u(a_ptr)
        0x20, 7, 0x33, 1, 0, // i64.load16_u(b_ptr)
        0x7e, 0x7c, 0x21, 8, // acc += a * b
        0x20, 6, 0x41, 2, 0x6a, 0x21, 6, // a_ptr += 2
        0x20, 7, 0x41, 2, 0x6a, 0x21, 7, // b_ptr += 2
        0x20, 5, 0x41, 1, 0x6a, 0x21, 5, // i += 1
        0x0c, 0, // br inner
        0x0b, 0x0b, // end inner loop & block
        0x20, 4, 0x41, 1, 0x6a, 0x21, 4, // p += 1
        0x0c, 0, // br outer
        0x0b, 0x0b, // end outer loop & block
    ]);
    // store acc at 0x104000, return 8
    body.push(0x41);
    push_leb_i32(&mut body, 0x104000);
    body.extend_from_slice(&[0x20, 8, 0x37, 3, 0, 0x41, 8, 0x0b]);

    let mut code_sec = vec![1];
    push_leb_u32(&mut code_sec, body.len() as u32);
    code_sec.extend_from_slice(&body);
    push_wasm_section(&mut m, 10, &code_sec);
    m
}

/// Pure integer `wasm_simd128` module computing the EXACT same `passes * sum(a[i]*b[i])` using
/// verified `i64x2.splat`, `i64x2.replace_lane`, `i64x2.mul`, `i64x2.add`, `i64x2.extract_lane`
/// `0xFD` vector instructions inside the hot inner loop!
fn build_wasm_sustained_dot_simd() -> Vec<u8> {
    let mut m = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    push_wasm_section(&mut m, 1, &[1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]);
    push_wasm_section(&mut m, 3, &[1, 0]);
    push_wasm_section(&mut m, 5, &[1, 1, 36, 36]);
    let mut exp = vec![2];
    exp.push(6);
    exp.extend_from_slice(b"memory");
    exp.extend_from_slice(&[0x02, 0x00, 12]);
    exp.extend_from_slice(b"handle_frame");
    exp.extend_from_slice(&[0x00, 0x00]);
    push_wasm_section(&mut m, 7, &exp);

    // Params: 0=mode(i32), 1=in_len(i32)
    // Locals: 2=n(i32), 3=passes(i32), 4=p(i32), 5=i(i32), 6=a_ptr(i32), 7=b_ptr(i32),
    //         8=acc(i64), 9=vec_acc(v128)
    let mut body = Vec::new();
    body.extend_from_slice(&[3, 6, 0x7f, 1, 0x7e, 1, 0x7b]);
    // if mode != 0 -> return -1
    body.extend_from_slice(&[0x20, 0, 0x45, 0x04, 0x40, 0x05, 0x41, 0x7f, 0x0f, 0x0b]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x002000);
    body.extend_from_slice(&[0x28, 2, 0, 0x21, 2]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x002004);
    body.extend_from_slice(&[0x28, 2, 0, 0x21, 3]);
    // vec_acc = i64x2.splat(0), acc = 0, p = 0
    body.extend_from_slice(&[
        0x42, 0, 0xfd, 0x12, 0x21, 9, 0x42, 0, 0x21, 8, 0x41, 0, 0x21, 4,
    ]);
    // outer loop over passes:
    body.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    body.extend_from_slice(&[0x20, 4, 0x20, 3, 0x4f, 0x0d, 1]);
    // a_ptr = 0x2008, b_ptr = 0x2008 + 2*n, i = 0
    body.push(0x41);
    push_leb_i32(&mut body, 0x002008);
    body.extend_from_slice(&[0x21, 6]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x002008);
    body.extend_from_slice(&[0x20, 2, 0x41, 1, 0x74, 0x6a, 0x21, 7]);
    body.extend_from_slice(&[0x41, 0, 0x21, 5]);
    // 2-wide SIMD vector inner loop (processes 2 u16 pairs per v128 iteration):
    body.extend_from_slice(&[
        0x02, 0x40, // block
        0x03, 0x40, // loop
        0x20, 5, 0x41, 2, 0x6a, 0x20, 2, 0x4b, 0x0d, 1, // br_if 1 ((i + 2) >u n)
        0x20, 9, // vec_acc
        // va = i64x2.replace_lane 1 (i64x2.splat (load16_u a_ptr)) (load16_u (a_ptr+2))
        0x20, 6, 0x33, 1, 0, 0xfd, 0x12, 0x20, 6, 0x33, 1, 2, 0xfd, 0x1e, 1,
        // vb = i64x2.replace_lane 1 (i64x2.splat (load16_u b_ptr)) (load16_u (b_ptr+2))
        0x20, 7, 0x33, 1, 0, 0xfd, 0x12, 0x20, 7, 0x33, 1, 2, 0xfd, 0x1e, 1,
        // vec_acc = i64x2.add(vec_acc, i64x2.mul(va, vb))
        0xfd, 0xd5, 0x01, 0xfd, 0xce, 0x01, 0x21, 9, 0x20, 6, 0x41, 4, 0x6a, 0x21,
        6, // a_ptr += 4
        0x20, 7, 0x41, 4, 0x6a, 0x21, 7, // b_ptr += 4
        0x20, 5, 0x41, 2, 0x6a, 0x21, 5, // i += 2
        0x0c, 0, // br inner
        0x0b, 0x0b, // end inner
        // Scalar tail if i <u n
        0x20, 5, 0x20, 2, 0x49, 0x04, 0x40, 0x20, 8, 0x20, 6, 0x33, 1, 0, 0x20, 7, 0x33, 1, 0, 0x7e,
        0x7c, 0x21, 8, 0x0b, 0x20, 4, 0x41, 1, 0x6a, 0x21, 4, // p += 1
        0x0c, 0, // br outer
        0x0b, 0x0b, // end outer
    ]);
    // acc += i64x2.extract_lane 0 vec_acc + i64x2.extract_lane 1 vec_acc
    body.extend_from_slice(&[
        0x20, 8, 0x20, 9, 0xfd, 0x1d, 0, 0x7c, 0x20, 9, 0xfd, 0x1d, 1, 0x7c, 0x21, 8,
    ]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x104000);
    body.extend_from_slice(&[0x20, 8, 0x37, 3, 0, 0x41, 8, 0x0b]);

    let mut code_sec = vec![1];
    push_leb_u32(&mut code_sec, body.len() as u32);
    code_sec.extend_from_slice(&body);
    push_wasm_section(&mut m, 10, &code_sec);
    m
}

fn encode_sustained_dot_wasm_frame(a: &[u16], b: &[u16], passes: u32) -> Vec<u8> {
    assert_eq!(a.len(), b.len());
    let mut out = Vec::with_capacity(8 + a.len() * 4);
    out.extend_from_slice(&(a.len() as u32).to_le_bytes());
    out.extend_from_slice(&passes.to_le_bytes());
    for &x in a {
        out.extend_from_slice(&x.to_le_bytes());
    }
    for &y in b {
        out.extend_from_slice(&y.to_le_bytes());
    }
    out
}

/// Pure RV64IM sustained multi-pass dot product: `x10 = in_ptr` (interleaved `a,b` words),
/// `x11 = 2*n` (`meta_args[0]`), `x12 = passes` (`meta_args[1]`). Returns `passes * sum(a[i]*b[i])`.
fn rv64_sustained_dot_u16_words() -> Vec<u32> {
    vec![
        enc_addi(5, 0, 0),  // 0:  acc = 0
        enc_addi(30, 0, 0), // 4:  p = 0
        // outer (pc = 8):
        enc_bgeu(30, 12, 52), // 8:  if p >= passes -> done (pc = 60)
        enc_addi(31, 10, 0),  // 12: ptr = in_ptr
        enc_addi(6, 0, 0),    // 16: idx = 0
        // inner (pc = 20):
        enc_bgeu(6, 11, 32),  // 20: if idx >= len -> outer_next (pc = 52)
        enc_ld(7, 31, 0),     // 24: a_i
        enc_ld(28, 31, 8),    // 28: b_i
        enc_mul(29, 7, 28),   // 32: prod
        enc_add(5, 5, 29),    // 36: acc += prod
        enc_addi(31, 31, 16), // 40: ptr += 16
        enc_addi(6, 6, 2),    // 44: idx += 2
        enc_jal(0, -28),      // 48: j inner (pc = 20)
        // outer_next (pc = 52):
        enc_addi(30, 30, 1), // 52: p += 1
        enc_jal(0, -48),     // 56: j outer (pc = 8)
        // done (pc = 60):
        enc_addi(10, 5, 0), // 60: a0 = acc
        RET,                // 64: ret
    ]
}

fn rv64_dot_u16_words() -> Vec<u32> {
    vec![
        enc_addi(5, 0, 0),
        enc_addi(6, 0, 0),
        enc_bgeu(6, 11, 32),
        enc_ld(7, 10, 0),
        enc_ld(28, 10, 8),
        enc_mul(29, 7, 28),
        enc_add(5, 5, 29),
        enc_addi(10, 10, 16),
        enc_addi(6, 6, 2),
        enc_jal(0, -28),
        enc_addi(10, 5, 0),
        RET,
    ]
}

const fn enc_andi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x7 << 12)
        | ((rd & 0x1f) << 7)
        | 0x13
}
const fn enc_sll(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_or(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x6 << 12) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_beq(rs1: u32, rs2: u32, imm_bytes: i32) -> u32 {
    let u = imm_bytes as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((b4_1) << 8)
        | (b11 << 7)
        | 0x63
}

/// Bit-packed RV64IM feature-mask batch (`OUT_BASE[j/64]` bit `(j & 63)` = match bit),
/// allowing exact 256,000-element ordered outputs within `MAX_QEMU_OUTPUT_BYTES` (32 KiB < 64 KiB).
fn rv64_feature_mask_words() -> Vec<u32> {
    vec![
        enc_addi(5, 0, 0),  // 0:  count = 0
        enc_addi(6, 0, 0),  // 4:  j = 0
        enc_addi(30, 0, 0), // 8:  cur_word = 0
        // loop (pc = 12):
        enc_bgeu(6, 11, 72), // 12: if j >= n -> done (pc = 84)
        enc_ld(7, 10, 0),    // 16: req = *in_ptr
        enc_and(28, 7, 12),  // 20: masked = req & avail
        enc_bne(28, 7, 24),  // 24: if masked != req -> skip_set (pc = 48)
        enc_addi(5, 5, 1),   // 28: count += 1
        enc_andi(29, 6, 63), // 32: bit_pos = j & 63
        enc_addi(31, 0, 1),  // 36: mask = 1
        enc_sll(31, 31, 29), // 40: mask = 1 << bit_pos
        enc_or(30, 30, 31),  // 44: cur_word |= mask
        // skip_set (pc = 48):
        enc_addi(10, 10, 8), // 48: in_ptr += 8
        enc_addi(6, 6, 1),   // 52: j += 1
        enc_andi(29, 6, 63), // 56: rem = j & 63
        enc_bne(29, 0, -48), // 60: if rem != 0 -> loop (pc = 12)
        enc_sd(16, 30, 0),   // 64: *out_ptr = cur_word
        enc_addi(16, 16, 8), // 68: out_ptr += 8
        enc_addi(30, 0, 0),  // 72: cur_word = 0
        enc_jal(0, -64),     // 76: j loop (pc = 12)
        enc_addi(0, 0, 0),   // 80: nop (alignment)
        // done (pc = 84):
        enc_andi(29, 6, 63), // 84: rem = j & 63
        enc_beq(29, 0, 8),   // 88: if rem == 0 -> ret_now (pc = 96)
        enc_sd(16, 30, 0),   // 92: flush partial tail word
        // ret_now (pc = 96):
        enc_addi(10, 5, 0), // 96: a0 = count
        RET,                // 100: ret
    ]
}

fn unpack_rv64_bitpacked_mask(words: &[u64], len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    for j in 0..len {
        let w = words[j / 64];
        out.push(((w >> (j & 63)) & 1) as u8);
    }
    out
}

const fn enc_srli(rd: u32, rs1: u32, shamt: u32) -> u32 {
    ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x5 << 12) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_slli(rd: u32, rs1: u32, shamt: u32) -> u32 {
    ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_xor(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x4 << 12) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_bltu(rs1: u32, rs2: u32, imm_bytes: i32) -> u32 {
    let u = imm_bytes as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x6 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}

/// RV64IM keyed-vault machine implementing the EXACT same `ref_fold_mix` state transition
/// as `build_wasm_keyed_vault_bytes()` (`x12 = cmd`, `x13 = a0`, `x14 = a1`, `x15 = a2` rounds).
fn rv64_keyed_counter_words() -> Vec<u32> {
    vec![
        enc_ld(5, 10, 0),     // 0:  secret_blob
        enc_ld(6, 10, 8),     // 4:  pub_count
        enc_bne(12, 0, 84),   // 8:  if cmd != 0 -> reject (pc = 92)
        enc_add(6, 6, 13),    // 12: acc = pub_count + a0
        enc_addi(30, 0, 0),   // 16: i = 0
        enc_bgeu(30, 15, 32), // 20: if i >= a2 -> loop_done (pc = 52)
        // mix_loop (pc = 24):
        enc_srli(28, 6, 7),    // 24: t0 = acc >> 7
        enc_xor(28, 6, 28),    // 28: t0 = acc ^ (acc >> 7)
        enc_slli(29, 6, 3),    // 32: t1 = acc << 3
        enc_add(6, 28, 29),    // 36: acc = t0 + t1
        enc_addi(6, 6, 1),     // 40: acc += 1
        enc_addi(30, 30, 1),   // 44: i += 1
        enc_bltu(30, 15, -24), // 48: if i < a2 -> mix_loop (pc = 24)
        // loop_done (pc = 52):
        enc_sd(16, 14, 0),  // 52: post[0] = a1 (secret)
        enc_sd(16, 6, 8),   // 56: post[1] = acc
        enc_sd(17, 0, 0),   // 60: eff0.tag = 0
        enc_sd(17, 14, 8),  // 64: eff0.arg0 = a1
        enc_sd(17, 6, 16),  // 68: eff0.arg1 = acc
        enc_sd(17, 0, 24),  // 72: eff0.arg2 = 0
        enc_addi(10, 0, 0), // 76: status = 0
        enc_addi(11, 6, 0), // 80: reply = acc
        enc_addi(12, 0, 1), // 84: effect_count = 1
        RET,                // 88: ret
        // reject (pc = 92):
        enc_sd(16, 5, 0),   // 92: preserve secret
        enc_sd(16, 6, 8),   // 96: preserve pub_count
        enc_addi(10, 0, 1), // 100: status = 1 (reject)
        enc_addi(11, 0, 0), // 104: reply = 0
        enc_addi(12, 0, 0), // 108: effect_count = 0
        RET,                // 112: ret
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
    write_cas_obj(cas, b"multicore_gate_spec_fixture");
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
            Some(sha256(b"multicore_gate_spec_fixture")),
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

// ===========================================================================
// Pure Safe Rust `/proc` Host Topology, Guest CPU Time & Core Observation
// ===========================================================================

#[derive(Debug, Clone)]
struct HostTopology {
    vcpus: usize,
    physical_cores: usize,
    distinct_physical_cpu_ids: Vec<u32>,
    cpu_model: String,
}

fn detect_host_topology() -> HostTopology {
    let raw = fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let mut vcpus = 0usize;
    let mut cur_proc: Option<u32> = None;
    let mut cur_phys: Option<u32> = None;
    let mut cur_core: Option<u32> = None;
    let mut phys_cores: BTreeMap<(u32, u32), u32> = BTreeMap::new();
    let mut cpu_model = String::new();

    for line in raw.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            if let (Some(proc_id), Some(p), Some(c)) =
                (cur_proc.take(), cur_phys.take(), cur_core.take())
            {
                phys_cores.entry((p, c)).or_insert(proc_id);
            }
            continue;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            let key = k.trim();
            let val = v.trim();
            match key {
                "processor" => {
                    vcpus += 1;
                    cur_proc = val.parse::<u32>().ok();
                }
                "physical id" => cur_phys = val.parse::<u32>().ok(),
                "core id" => cur_core = val.parse::<u32>().ok(),
                "model name" if cpu_model.is_empty() => cpu_model = val.to_string(),
                _ => {}
            }
        }
    }
    if let (Some(proc_id), Some(p), Some(c)) = (cur_proc, cur_phys, cur_core) {
        phys_cores.entry((p, c)).or_insert(proc_id);
    }
    let fallback = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let vcpus = if vcpus > 0 { vcpus } else { fallback };
    let distinct_physical_cpu_ids: Vec<u32> = if !phys_cores.is_empty() {
        phys_cores.values().copied().collect()
    } else {
        (0..vcpus as u32).collect()
    };
    let physical_cores = distinct_physical_cpu_ids.len();
    HostTopology {
        vcpus,
        physical_cores,
        distinct_physical_cpu_ids,
        cpu_model,
    }
}

/// Pins the harness process (`writer_thread` / `reader_thread` / dispatcher) to the first
/// `W` distinct physical cores (`distinct_physical_cpu_ids[0..W]`), matching the `[0..W]`
/// core set used by `pin_wasm_workers_to_distinct_cores` so worker pipe I/O stays local to
/// those active physical cores and avoids cross-core wakeup bounce.
fn pin_self_to_harness_cores(w: u32, topo: &HostTopology) {
    let slice: Vec<u32> = topo
        .distinct_physical_cpu_ids
        .iter()
        .take((w as usize).max(1))
        .copied()
        .collect();
    let list: String = slice
        .iter()
        .map(|c| c.to_string())
        .collect::<Vec<_>>()
        .join(",");
    if !list.is_empty() {
        let _ = Command::new("taskset")
            .args(["-apc", &list, &std::process::id().to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

fn unpin_self_all_cores(topo: &HostTopology) {
    if topo.vcpus > 0 {
        let range = format!("0-{}", topo.vcpus - 1);
        let _ = Command::new("taskset")
            .args(["-apc", &range, &std::process::id().to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}
/// Pins each isolated worker's guest process threads onto its own distinct physical CPU core
/// via `taskset -apc <cpu> <pid>`, avoiding cross-core C-state / futex bounce while keeping
/// distinct workers strictly separated on distinct physical cores.
fn pin_wasm_workers_to_distinct_cores(bwrap_pids: &[u32], topo: &HostTopology) {
    if topo.distinct_physical_cpu_ids.is_empty() {
        return;
    }
    for (slot, &bp) in bwrap_pids.iter().enumerate() {
        let gp = resolve_wasm_guest_pid(bp);
        if gp == 0 {
            continue;
        }
        let cpu = topo.distinct_physical_cpu_ids[slot % topo.distinct_physical_cpu_ids.len()];
        let _ = Command::new("taskset")
            .args(["-apc", &cpu.to_string(), &gp.to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

fn read_proc_comm(pid: u32) -> String {
    fs::read_to_string(format!("/proc/{pid}/comm"))
        .map(|s| s.trim().to_string())
        .unwrap_or_default()
}

fn direct_children_of(pid: u32) -> Vec<u32> {
    let mut out = Vec::new();
    let task_dir = format!("/proc/{pid}/task");
    let Ok(entries) = fs::read_dir(&task_dir) else {
        return out;
    };
    for entry in entries.flatten() {
        let children_path = entry.path().join("children");
        if let Ok(raw) = fs::read_to_string(children_path) {
            for tok in raw.split_whitespace() {
                if let Ok(cpid) = tok.parse::<u32>() {
                    out.push(cpid);
                }
            }
        }
    }
    out
}

/// Walks the `/proc/<pid>/task/*/children` subtree and returns all descendant PIDs.
fn descendant_pids(root_pid: u32) -> Vec<u32> {
    let mut visited = BTreeSet::new();
    let mut stack = vec![root_pid];
    let mut result = Vec::new();
    while let Some(p) = stack.pop() {
        for c in direct_children_of(p) {
            if visited.insert(c) {
                result.push(c);
                stack.push(c);
            }
        }
    }
    result
}

/// Resolves the actual guest engine PID (e.g. `wasmtime`) inside a `bwrap` worker sandbox.
fn resolve_wasm_guest_pid(bwrap_pid: u32) -> u32 {
    if bwrap_pid == 0 {
        return 0;
    }
    for _ in 0..30 {
        let descs = descendant_pids(bwrap_pid);
        if let Some(&wt) = descs
            .iter()
            .find(|&&p| read_proc_comm(p).contains("wasmtime"))
        {
            return wt;
        }
        if let Some(&last) = descs.last() {
            return last;
        }
        thread::sleep(Duration::from_millis(2));
    }
    bwrap_pid
}

/// Reads `/proc/<pid>/stat` returning `(utime_plus_stime_us, cutime_plus_cstime_us, cpu_core)`.
fn read_proc_stat_fields(pid: u32) -> Option<(u64, u64, u32)> {
    let raw = fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let rparen = raw.rfind(')')?;
    let fields: Vec<&str> = raw[rparen + 1..].split_whitespace().collect();
    // After `)`: 0=state, ..., 11=utime, 12=stime, 13=cutime, 14=cstime, ..., 36=processor (field 39)
    if fields.len() < 37 {
        return None;
    }
    let utime = fields[11].parse::<u64>().ok()?;
    let stime = fields[12].parse::<u64>().ok()?;
    let cutime = fields[13].parse::<u64>().ok()?;
    let cstime = fields[14].parse::<u64>().ok()?;
    let processor = fields[36].parse::<u32>().ok()?;
    let self_us = utime.saturating_add(stime).saturating_mul(10_000);
    let child_us = cutime.saturating_add(cstime).saturating_mul(10_000);
    Some((self_us, child_us, processor))
}

/// Reads `/proc/<pid>/task/*/schedstat` `sum_exec_runtime` (ns -> us) strictly summed across
/// active guest execution threads (`comm == "wasmtime"`), explicitly excluding unrelated
/// background threads (such as `tokio-rt-worker`).
fn read_proc_schedstat_exec_us(pid: u32) -> Option<u64> {
    let task_dir = format!("/proc/{pid}/task");
    if let Ok(entries) = fs::read_dir(&task_dir) {
        let mut total_ns = 0u64;
        let mut matched = false;
        for entry in entries.flatten() {
            let tid_path = entry.path();
            let comm = fs::read_to_string(tid_path.join("comm"))
                .map(|s| s.trim().to_string())
                .unwrap_or_default();
            if comm.contains("tokio") {
                continue;
            }
            if let Ok(raw) = fs::read_to_string(tid_path.join("schedstat"))
                && let Some(first) = raw.split_whitespace().next()
                && let Ok(ns) = first.parse::<u64>()
            {
                total_ns = total_ns.saturating_add(ns);
                matched = true;
            }
        }
        if matched {
            return Some(total_ns / 1_000);
        }
    }
    let raw = fs::read_to_string(format!("/proc/{pid}/schedstat")).ok()?;
    let first = raw.split_whitespace().next()?;
    let ns = first.parse::<u64>().ok()?;
    Some(ns / 1_000)
}

/// Reads all active guest execution thread CPU cores (`/proc/<pid>/task/<tid>/stat` field 39),
/// excluding unrelated background threads (`tokio-*`).
fn read_guest_thread_cpus(pid: u32) -> Vec<u32> {
    let mut cpus = Vec::new();
    let task_dir = format!("/proc/{pid}/task");
    if let Ok(entries) = fs::read_dir(&task_dir) {
        for entry in entries.flatten() {
            let tid_path = entry.path();
            let comm = fs::read_to_string(tid_path.join("comm"))
                .map(|s| s.trim().to_string())
                .unwrap_or_default();
            if comm.contains("tokio") {
                continue;
            }
            if let Ok(raw) = fs::read_to_string(tid_path.join("stat"))
                && let Some(rparen) = raw.rfind(')')
            {
                let fields: Vec<&str> = raw[rparen + 1..].split_whitespace().collect();
                if fields.len() >= 37
                    && let Ok(cpu) = fields[36].parse::<u32>()
                {
                    cpus.push(cpu);
                }
            }
        }
    }
    if cpus.is_empty()
        && let Some((_, _, cpu)) = read_proc_stat_fields(pid)
    {
        cpus.push(cpu);
    }
    cpus
}

/// Reads `/proc/<pid>/status` peak or resident memory (`VmHWM` preferred, fallback `VmRSS`) in kB.
fn read_proc_rss_kb(pid: u32) -> u64 {
    let Ok(raw) = fs::read_to_string(format!("/proc/{pid}/status")) else {
        return 0;
    };
    let mut vm_hwm = 0u64;
    let mut vm_rss = 0u64;
    for line in raw.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            if let Some(tok) = rest.split_whitespace().next() {
                vm_hwm = tok.parse::<u64>().unwrap_or(0);
            }
        } else if let Some(rest) = line.strip_prefix("VmRSS:")
            && let Some(tok) = rest.split_whitespace().next()
        {
            vm_rss = tok.parse::<u64>().unwrap_or(0);
        }
    }
    vm_hwm.max(vm_rss)
}

#[derive(Debug, Clone)]
struct GuestProcessSnapshot {
    guest_pids: Vec<u32>,
    schedstat_us: Vec<u64>,
    stat_us: Vec<u64>,
}

fn snapshot_wasm_workers(bwrap_pids: &[u32]) -> GuestProcessSnapshot {
    let guest_pids: Vec<u32> = bwrap_pids
        .iter()
        .map(|&bp| resolve_wasm_guest_pid(bp))
        .collect();
    let schedstat_us: Vec<u64> = guest_pids
        .iter()
        .map(|&gp| read_proc_schedstat_exec_us(gp).unwrap_or(0))
        .collect();
    let stat_us: Vec<u64> = guest_pids
        .iter()
        .map(|&gp| read_proc_stat_fields(gp).map(|x| x.0).unwrap_or(0))
        .collect();
    GuestProcessSnapshot {
        guest_pids,
        schedstat_us,
        stat_us,
    }
}

struct SamplerResult {
    observed_cpus: BTreeSet<u32>,
    observed_guest_pids: BTreeSet<u32>,
    qemu_guest_cpu_us_by_pid: BTreeMap<u32, u64>,
    peak_rss_kb: u64,
    simultaneous_active_max: usize,
}

/// Lightweight 2ms `/proc` observer capturing observed CPU cores, active guest PIDs,
/// per-PID `qemu-riscv64` `/proc/<pid>/schedstat` CPU time, and peak RSS during a
/// sustained CPU-bound execution window.
fn spawn_proc_sampler(
    fixed_guest_pids: Vec<u32>,
    scan_self_qemu_children: bool,
) -> (Arc<AtomicBool>, thread::JoinHandle<SamplerResult>) {
    let stop = Arc::new(AtomicBool::new(false));
    let stop_c = Arc::clone(&stop);
    let self_pid = std::process::id();
    let handle = thread::spawn(move || {
        let mut observed_cpus = BTreeSet::new();
        let mut observed_guest_pids = BTreeSet::new();
        let mut qemu_guest_cpu_us_by_pid: BTreeMap<u32, u64> = BTreeMap::new();
        let mut peak_rss_kb = 0u64;
        let mut simultaneous_active_max = 0usize;

        while !stop_c.load(Ordering::Acquire) {
            let pids: Vec<u32> = if scan_self_qemu_children {
                descendant_pids(self_pid)
                    .into_iter()
                    .filter(|&p| read_proc_comm(p).contains("qemu"))
                    .collect()
            } else {
                fixed_guest_pids.clone()
            };

            let mut active_now = 0usize;
            let mut sum_rss = 0u64;
            for pid in pids {
                let cpus = read_guest_thread_cpus(pid);
                if !cpus.is_empty() {
                    for cpu in cpus {
                        observed_cpus.insert(cpu);
                    }
                    observed_guest_pids.insert(pid);
                    active_now += 1;
                }
                if scan_self_qemu_children && let Some(exec_us) = read_proc_schedstat_exec_us(pid) {
                    let entry = qemu_guest_cpu_us_by_pid.entry(pid).or_insert(0);
                    if exec_us > *entry {
                        *entry = exec_us;
                    }
                }
                sum_rss = sum_rss.saturating_add(read_proc_rss_kb(pid));
            }
            if active_now > simultaneous_active_max {
                simultaneous_active_max = active_now;
            }
            if sum_rss > peak_rss_kb {
                peak_rss_kb = sum_rss;
            }
            thread::sleep(Duration::from_millis(2));
        }

        // Final sweep on fixed guest PIDs so even short bursts capture cores & RSS.
        for &pid in &fixed_guest_pids {
            for cpu in read_guest_thread_cpus(pid) {
                observed_cpus.insert(cpu);
            }
            observed_guest_pids.insert(pid);
            peak_rss_kb = peak_rss_kb.max(read_proc_rss_kb(pid));
        }

        SamplerResult {
            observed_cpus,
            observed_guest_pids,
            qemu_guest_cpu_us_by_pid,
            peak_rss_kb,
            simultaneous_active_max,
        }
    });
    (stop, handle)
}

// ===========================================================================
// Pure Safe Rust Wasm Bytecode SIMD Hotpath Inspector + `-W simd=n` Gate
// ===========================================================================

fn read_leb128_u32(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let mut result = 0u32;
    let mut shift = 0u32;
    loop {
        let b = *bytes.get(*pos)?;
        *pos += 1;
        result |= ((b & 0x7f) as u32) << shift;
        if (b & 0x80) == 0 {
            return Some(result);
        }
        shift += 7;
        if shift >= 35 {
            return None;
        }
    }
}

fn skip_leb128(bytes: &[u8], pos: &mut usize) -> Option<()> {
    for _ in 0..10 {
        let b = *bytes.get(*pos)?;
        *pos += 1;
        if (b & 0x80) == 0 {
            return Some(());
        }
    }
    None
}

#[derive(Debug, Clone)]
struct WasmSimdBytecodeInspection {
    total_simd_ops: usize,
    simd_ops_in_loop: usize,
    v128_local_count: usize,
    simd_sub_opcodes: BTreeSet<u32>,
}

/// Parses a Wasm binary's Code section (id = 10) and counts `0xFD` SIMD instructions
/// both overall and strictly inside `loop` (`0x03`) blocks.
fn inspect_wasm_simd_hotpath(wasm: &[u8]) -> WasmSimdBytecodeInspection {
    assert!(wasm.len() >= 8 && &wasm[0..4] == b"\0asm");
    let mut pos = 8usize;
    let mut total_simd_ops = 0usize;
    let mut simd_ops_in_loop = 0usize;
    let mut v128_local_count = 0usize;
    let mut simd_sub_opcodes = BTreeSet::new();

    while pos < wasm.len() {
        let sec_id = wasm[pos];
        pos += 1;
        let sec_len = read_leb128_u32(wasm, &mut pos).unwrap() as usize;
        let sec_end = pos + sec_len;
        if sec_id == 10 {
            let num_funcs = read_leb128_u32(wasm, &mut pos).unwrap();
            for _ in 0..num_funcs {
                let body_len = read_leb128_u32(wasm, &mut pos).unwrap() as usize;
                let body_end = pos + body_len;
                let local_decl_cnt = read_leb128_u32(wasm, &mut pos).unwrap();
                for _ in 0..local_decl_cnt {
                    let count = read_leb128_u32(wasm, &mut pos).unwrap() as usize;
                    let valtype = wasm[pos];
                    pos += 1;
                    if valtype == 0x7b {
                        v128_local_count += count;
                    }
                }
                // Walk instructions tracking structured control nesting and loop depth.
                let mut block_stack: Vec<u8> = Vec::new();
                let mut loop_depth = 0usize;
                while pos < body_end {
                    let op = wasm[pos];
                    pos += 1;
                    match op {
                        // block / loop / if (with blocktype byte)
                        0x02..=0x04 => {
                            let bt = wasm[pos];
                            pos += 1;
                            if bt != 0x40
                                && bt != 0x7f
                                && bt != 0x7e
                                && bt != 0x7d
                                && bt != 0x7c
                                && bt != 0x7b
                            {
                                pos -= 1;
                                skip_leb128(wasm, &mut pos).unwrap();
                            }
                            block_stack.push(op);
                            if op == 0x03 {
                                loop_depth += 1;
                            }
                        }
                        0x0b => {
                            if let Some(kind) = block_stack.pop()
                                && kind == 0x03
                            {
                                loop_depth = loop_depth.saturating_sub(1);
                            }
                        }
                        // br, br_if, call, local.*, global.*
                        0x0c | 0x0d | 0x10 | 0x20 | 0x21 | 0x22 | 0x23 | 0x24 => {
                            skip_leb128(wasm, &mut pos).unwrap();
                        }
                        0x0e => {
                            // br_table
                            let cnt = read_leb128_u32(wasm, &mut pos).unwrap();
                            for _ in 0..=cnt {
                                skip_leb128(wasm, &mut pos).unwrap();
                            }
                        }
                        0x11 => {
                            // call_indirect: typeidx + tableidx
                            skip_leb128(wasm, &mut pos).unwrap();
                            skip_leb128(wasm, &mut pos).unwrap();
                        }
                        // loads & stores (align + offset)
                        0x28..=0x3e => {
                            skip_leb128(wasm, &mut pos).unwrap();
                            skip_leb128(wasm, &mut pos).unwrap();
                        }
                        // memory.size / memory.grow
                        0x3f | 0x40 => {
                            pos += 1;
                        }
                        // i32.const / i64.const
                        0x41 | 0x42 => {
                            skip_leb128(wasm, &mut pos).unwrap();
                        }
                        0x43 => pos += 4,
                        0x44 => pos += 8,
                        // SIMD 0xFD prefix
                        0xfd => {
                            let sub = read_leb128_u32(wasm, &mut pos).unwrap();
                            total_simd_ops += 1;
                            if loop_depth > 0 {
                                simd_ops_in_loop += 1;
                            }
                            simd_sub_opcodes.insert(sub);
                            match sub {
                                // v128.load* / v128.store (memarg: align + offset)
                                0..=11 | 92 | 93 => {
                                    skip_leb128(wasm, &mut pos).unwrap();
                                    skip_leb128(wasm, &mut pos).unwrap();
                                }
                                // v128.const / i8x16.shuffle (16-byte immediate)
                                12 | 13 => {
                                    pos += 16;
                                }
                                // extract_lane / replace_lane (1-byte laneidx)
                                21..=34 => {
                                    pos += 1;
                                }
                                // v128.load*_lane / v128.store*_lane (memarg + 1-byte laneidx)
                                84..=91 => {
                                    skip_leb128(wasm, &mut pos).unwrap();
                                    skip_leb128(wasm, &mut pos).unwrap();
                                    pos += 1;
                                }
                                _ => {}
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        pos = sec_end;
    }

    WasmSimdBytecodeInspection {
        total_simd_ops,
        simd_ops_in_loop,
        v128_local_count,
        simd_sub_opcodes,
    }
}

/// Runs `wasmtime compile -W simd=n -W relaxed-simd=n` directly on the admitted `.wasm` file
/// to prove the engine rejects SIMD bytecode with an explicit SIMD feature diagnostic.
fn verify_wasmtime_rejects_under_simd_disabled(wasm_path: &Path) -> (bool, String) {
    let out_cwasm = std::env::temp_dir().join(format!(
        "wrela_simd_n_check_{}_{}.cwasm",
        std::process::id(),
        GATE_TEST_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let output = Command::new("wasmtime")
        .args([
            "compile",
            "-W",
            "simd=n",
            "-W",
            "relaxed-simd=n",
            "-o",
            out_cwasm.to_str().unwrap(),
            wasm_path.to_str().unwrap(),
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("wasmtime must be available on PATH");
    let _ = fs::remove_file(&out_cwasm);
    let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
    let refused = !output.status.success();
    (refused, stderr)
}

// ===========================================================================
// Statistics & Measurement Row Representation
// ===========================================================================

fn percentile_us(sorted: &[u64], pct_num: usize, pct_den: usize) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let idx = ((sorted.len() - 1) * pct_num) / pct_den;
    sorted[idx]
}

#[derive(Debug, Clone)]
struct GateMeasurementRow {
    mode: String,
    workload: String,
    profile_id: String,
    target_id: String,
    execution_plan_id: String,
    workers: u32,
    total_ops: u64,
    total_elements: u64,
    worker_pids: Vec<u32>,
    observed_cpus: Vec<u32>,
    per_worker_guest_cpu_us: Vec<u64>,
    per_worker_stat_cpu_us: Vec<u64>,
    aggregate_worker_cpu_us: u64,
    wall_time_us: u64,
    cpu_overlap_ratio_x1000: u64,
    throughput_ops_per_sec_x100: u64,
    latency_p50_us: u64,
    latency_p95_us: u64,
    latency_p99_us: u64,
    queueing_p50_us: u64,
    queueing_p95_us: u64,
    queueing_max_us: u64,
    peak_rss_kb: u64,
    simultaneous_active_max: usize,
    failures: u64,
    output_digest: String,
    speedup_vs_same_profile_w1_x1000: u64,
}

impl GateMeasurementRow {
    fn cpu_overlap_ratio(&self) -> f64 {
        (self.cpu_overlap_ratio_x1000 as f64) / 1000.0
    }

    fn speedup_vs_w1(&self) -> f64 {
        (self.speedup_vs_same_profile_w1_x1000 as f64) / 1000.0
    }

    fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("mode", JsonValue::from(self.mode.as_str())),
            ("workload", JsonValue::from(self.workload.as_str())),
            ("profile_id", JsonValue::from(self.profile_id.as_str())),
            ("target_id", JsonValue::from(self.target_id.as_str())),
            (
                "execution_plan_id",
                JsonValue::from(self.execution_plan_id.as_str()),
            ),
            ("workers", JsonValue::Uint(self.workers as u64)),
            ("total_ops", JsonValue::Uint(self.total_ops)),
            ("total_elements", JsonValue::Uint(self.total_elements)),
            (
                "worker_pids",
                JsonValue::Array(
                    self.worker_pids
                        .iter()
                        .map(|&p| JsonValue::Uint(p as u64))
                        .collect(),
                ),
            ),
            (
                "observed_cpus",
                JsonValue::Array(
                    self.observed_cpus
                        .iter()
                        .map(|&c| JsonValue::Uint(c as u64))
                        .collect(),
                ),
            ),
            (
                "per_worker_guest_cpu_us",
                JsonValue::Array(
                    self.per_worker_guest_cpu_us
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "per_worker_stat_cpu_us",
                JsonValue::Array(
                    self.per_worker_stat_cpu_us
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "aggregate_worker_cpu_us",
                JsonValue::Uint(self.aggregate_worker_cpu_us),
            ),
            ("wall_time_us", JsonValue::Uint(self.wall_time_us)),
            (
                "cpu_overlap_ratio",
                JsonValue::from(format!("{:.3}", self.cpu_overlap_ratio())),
            ),
            (
                "cpu_overlap_ratio_x1000",
                JsonValue::Uint(self.cpu_overlap_ratio_x1000),
            ),
            (
                "throughput_ops_per_sec",
                JsonValue::from(format!(
                    "{:.2}",
                    (self.throughput_ops_per_sec_x100 as f64) / 100.0
                )),
            ),
            // `ParallelRunMetrics` reports per-worker totals without per-task timestamps, so
            // `tail_latency_us` is explicitly tagged as a `per_worker_mean_estimate` and
            // `queueing_delay_us` as an `analytical_wave_estimate`.
            (
                "tail_latency_us",
                JsonValue::object(vec![
                    (
                        "estimation_method",
                        JsonValue::from("per_worker_mean_estimate"),
                    ),
                    ("p50", JsonValue::Uint(self.latency_p50_us)),
                    ("p95", JsonValue::Uint(self.latency_p95_us)),
                    ("p99", JsonValue::Uint(self.latency_p99_us)),
                ]),
            ),
            (
                "queueing_delay_us",
                JsonValue::object(vec![
                    (
                        "estimation_method",
                        JsonValue::from("analytical_wave_estimate"),
                    ),
                    ("p50", JsonValue::Uint(self.queueing_p50_us)),
                    ("p95", JsonValue::Uint(self.queueing_p95_us)),
                    ("max", JsonValue::Uint(self.queueing_max_us)),
                ]),
            ),
            ("peak_rss_kb", JsonValue::Uint(self.peak_rss_kb)),
            (
                "simultaneous_active_workers_observed",
                JsonValue::from(self.simultaneous_active_max),
            ),
            ("failures", JsonValue::Uint(self.failures)),
            (
                "output_digest",
                JsonValue::from(self.output_digest.as_str()),
            ),
            (
                "speedup_vs_same_profile_w1",
                JsonValue::from(format!("{:.3}", self.speedup_vs_w1())),
            ),
            (
                "speedup_vs_same_profile_w1_x1000",
                JsonValue::Uint(self.speedup_vs_same_profile_w1_x1000),
            ),
        ])
    }
}

/// Analytical wave queueing-delay estimate (`floor(i / W) * mean_task_wall_us`) derived
/// because `ParallelRunMetrics` does not expose per-task enqueue/dequeue timestamps.
fn compute_queueing_delays(
    workers: u32,
    num_tasks: usize,
    mean_task_wall_us: u64,
) -> (u64, u64, u64) {
    if num_tasks == 0 || workers == 0 {
        return (0, 0, 0);
    }
    let w = workers as usize;
    let mut delays = Vec::with_capacity(num_tasks);
    for i in 0..num_tasks {
        let wave = (i / w) as u64;
        delays.push(wave.saturating_mul(mean_task_wall_us));
    }
    delays.sort_unstable();
    (
        percentile_us(&delays, 50, 100),
        percentile_us(&delays, 95, 100),
        *delays.last().unwrap_or(&0),
    )
}

// ===========================================================================
// Test 1: Live SIMD Hotpath Verification (Bytecode + `-W simd=n` + W=1 Baseline)
// ===========================================================================

#[test]
fn live_simd_hotpath_in_admitted_bytecode_and_execution() {
    let _guard = GATE_SERIALIZE.lock().unwrap_or_else(|e| e.into_inner());
    let root = repo_root();
    let dir = temp_dir("simd_hotpath");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    install_verified_adapter(&cas, &root, kid);

    let dot_sc = real_dot_scalar_wasm();
    let dot_si = real_dot_simd_wasm();
    let mask_sc = real_mask_scalar_wasm();
    let mask_si = real_mask_simd_wasm();

    // (a) Admitted `.cas/` bytecode contains `0xFD` SIMD ops inside the main loop body!
    let dot_sc_insp = inspect_wasm_simd_hotpath(&dot_sc);
    let dot_si_insp = inspect_wasm_simd_hotpath(&dot_si);
    let mask_sc_insp = inspect_wasm_simd_hotpath(&mask_sc);
    let mask_si_insp = inspect_wasm_simd_hotpath(&mask_si);

    assert_eq!(
        dot_sc_insp.total_simd_ops, 0,
        "scalar dot must have 0 SIMD ops"
    );
    assert_eq!(
        mask_sc_insp.total_simd_ops, 0,
        "scalar mask must have 0 SIMD ops"
    );
    assert!(
        dot_si_insp.simd_ops_in_loop > 0 && dot_si_insp.v128_local_count > 0,
        "dot_product_u16_simd must execute v128 ops inside main loop: {dot_si_insp:?}"
    );
    assert!(
        mask_si_insp.simd_ops_in_loop > 0 && mask_si_insp.v128_local_count > 0,
        "feature_mask_batch_u32_simd must execute v128 ops inside main loop: {mask_si_insp:?}"
    );

    // (b) Running the exact same admitted `.wasm` with `-W simd=n` traps with a SIMD diagnostic!
    let dot_si_path = root.join("cas_seed/targets/wasm/simd_workloads/dot_product_u16_simd.wasm");
    let mask_si_path =
        root.join("cas_seed/targets/wasm/simd_workloads/feature_mask_batch_u32_simd.wasm");
    let (dot_refused, dot_diag) = verify_wasmtime_rejects_under_simd_disabled(&dot_si_path);
    let (mask_refused, mask_diag) = verify_wasmtime_rejects_under_simd_disabled(&mask_si_path);
    assert!(
        dot_refused,
        "wasmtime -W simd=n must reject dot_product_u16_simd.wasm"
    );
    assert!(
        dot_diag.to_ascii_lowercase().contains("simd"),
        "expected SIMD diagnostic from wasmtime -W simd=n, got: {dot_diag}"
    );
    assert!(
        mask_refused,
        "wasmtime -W simd=n must reject feature_mask_batch_u32_simd.wasm"
    );
    assert!(
        mask_diag.to_ascii_lowercase().contains("simd"),
        "expected SIMD diagnostic from wasmtime -W simd=n, got: {mask_diag}"
    );

    // Also verify Tier 1 WasmRunner in scalar `-W simd=n` mode refuses SIMD bytes!
    let td_scalar = TargetDescriptor::wasm_int_default();
    let td_simd = TargetDescriptor::wasm_simd128_default();
    let mut scalar_runner_on_simd = WasmRunner::load_verified_for_target(
        &dot_si,
        &td_scalar,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .expect("spawn scalar runner");
    let probe_frame = encode_dot_u16_wasm_frame(&[3, 5, 7, 11], &[2, 4, 6, 8]).unwrap();
    assert!(
        scalar_runner_on_simd.call_pure_frame(&probe_frame).is_err(),
        "scalar -W simd=n runner must reject SIMD module"
    );

    // (c) & (d) Sustained W=1 comparison (input length >> SIMD lane width) with exact parity!
    // 16,000 elements fits cleanly within a single 64 KiB pipe buffer (eliminating pipe I/O stalls)
    // while executing 8,000 v128 vector iterations per call.
    const N_ELEMS: usize = 16_000;
    const ITERS: usize = 256;
    let a: Vec<u16> = (0..N_ELEMS)
        .map(|i| ((i * 251 + 17) % 65535) as u16)
        .collect();
    let b: Vec<u16> = (0..N_ELEMS)
        .map(|i| ((i * 197 + 29) % 65535) as u16)
        .collect();
    let expected_dot = ref_dot_u16(&a, &b);
    let dot_frame = encode_dot_u16_wasm_frame(&a, &b).unwrap();

    let mut r_dot_sc = WasmRunner::load_verified_for_target(
        &dot_sc,
        &td_scalar,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .unwrap();
    let mut r_dot_si = WasmRunner::load_verified_for_target(
        &dot_si,
        &td_simd,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .unwrap();
    // Warm up both engines first.
    let _ = r_dot_sc.call_pure_frame(&dot_frame).unwrap();
    let _ = r_dot_si.call_pure_frame(&dot_frame).unwrap();

    let t_sc = Instant::now();
    for _ in 0..ITERS {
        let out = r_dot_sc.call_pure_frame(&dot_frame).unwrap();
        assert_eq!(out.status, 0);
        let val = u64::from_le_bytes(out.output_bytes[0..8].try_into().unwrap());
        assert_eq!(val, expected_dot);
    }
    let dot_sc_us = t_sc.elapsed().as_micros().max(1) as u64;

    let t_si = Instant::now();
    for _ in 0..ITERS {
        let out = r_dot_si.call_pure_frame(&dot_frame).unwrap();
        assert_eq!(out.status, 0);
        let val = u64::from_le_bytes(out.output_bytes[0..8].try_into().unwrap());
        assert_eq!(val, expected_dot);
    }
    let dot_si_us = t_si.elapsed().as_micros().max(1) as u64;

    println!(
        "SIMD-HOTPATH dot_product_u16 (N={N_ELEMS}, iters={ITERS}, simd_ops_in_loop={}): scalar_w1_us={dot_sc_us} simd_w1_us={dot_si_us} simd_vs_scalar_w1={:.3}x",
        dot_si_insp.simd_ops_in_loop,
        (dot_sc_us as f64) / (dot_si_us as f64)
    );

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// Test 2: Hard-Minimum Worker Rejection & Unsupported-Host Scalar Selection
// ===========================================================================

#[test]
fn live_hard_min_worker_rejection_and_unsupported_host_scalar_selection() {
    let _guard = GATE_SERIALIZE.lock().unwrap_or_else(|e| e.into_inner());
    let root = repo_root();
    let dir = temp_dir("policy_gates");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"multicore_policy_gate_bid"));
    let did = DeployId::new(sha256(b"multicore_policy_gate_did"));
    install_verified_adapter(&cas, &root, kid);

    let dot_sc = real_dot_scalar_wasm();
    let dot_si = real_dot_simd_wasm();
    let (sc_rid, sc_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "wasm_int", &dot_sc, 0);
    let (si_rid, si_td) =
        install_component_receipt(&cas, &root, bid, did, kid, "wasm_simd128", &dot_si, 0);

    // 1. Hard-minimum worker rejection: plan requires min_workers=4 on host capped at 2!
    let budget = default_parallel_budget_for_target(&sc_td, 8, 10_000_000, 10_000_000, 1024);
    let plan_min4 = ExecutionPlanDescriptor::independent_for_target(
        &sc_td,
        sha256(&dot_sc),
        vec![ComponentBinding {
            receipt_id: sc_rid,
            role: ComponentRole::Worker,
        }],
        4,
        8,
        0,
        0,
        budget,
    );
    let err = match IsolatedWorkerPool::load_verified(
        plan_min4.clone(),
        None,
        sc_td.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Auto,
            host_worker_cap: Some(2),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    ) {
        Ok(_) => panic!("plan with min_workers=4 must fail closed when host_worker_cap=Some(2)"),
        Err(e) => e,
    };
    assert_eq!(
        err,
        ParallelError::InsufficientWorkers {
            required: 4,
            available: 2
        }
    );

    // 2. Unsupported-host scalar selection vs mandatory SIMD refusal:
    let mut no_simd_caps = HostCapabilities::rv64_and_wasm_default();
    no_simd_caps.supported_features.remove("simd128");

    // 2a. Mandatory `wasm_simd128` fails closed in BOTH selector and IsolatedWorkerPool!
    let mandatory_simd_constraints = SelectionConstraints {
        target_name: Some("wasm_simd128".into()),
        ..SelectionConstraints::default()
    };
    assert!(
        cas.select_and_load_verified_executable(
            bid,
            &mandatory_simd_constraints,
            Some(&no_simd_caps as &dyn HostCapabilityProbe),
            kid,
            Some(&root),
        )
        .is_err(),
        "mandatory wasm_simd128 must be refused when host lacks simd128"
    );

    let simd_budget = default_parallel_budget_for_target(&si_td, 4, 10_000_000, 10_000_000, 1024);
    let simd_plan = ExecutionPlanDescriptor::independent_for_target(
        &si_td,
        sha256(&dot_si),
        vec![ComponentBinding {
            receipt_id: si_rid,
            role: ComponentRole::Worker,
        }],
        1,
        4,
        0,
        0,
        simd_budget,
    );
    let pool_err = match IsolatedWorkerPool::load_verified(
        simd_plan,
        None,
        si_td.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Fixed(2),
            host_worker_cap: Some(4),
            wasm_policy: WasmLaunchConfig {
                host_supports_simd128: false,
                ..WasmLaunchConfig::default()
            },
            host_capabilities: Some(no_simd_caps.clone()),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    ) {
        Ok(_) => panic!("mandatory wasm_simd128 pool must fail closed when host lacks simd128"),
        Err(e) => e,
    };
    assert!(
        matches!(pool_err, ParallelError::IncompatibleWorker(_)),
        "expected IncompatibleWorker for mandatory SIMD on non-SIMD host, got {pool_err:?}"
    );

    // 2b. Permitted selection selects verified scalar `wasm_int` and executes cleanly!
    let permitted_constraints = SelectionConstraints {
        target_arch: Some("wasm32".into()),
        ..SelectionConstraints::default()
    };
    let selected = cas
        .select_and_load_verified_executable(
            bid,
            &permitted_constraints,
            Some(&no_simd_caps as &dyn HostCapabilityProbe),
            kid,
            Some(&root),
        )
        .expect("permitted selection must choose compatible verified scalar wasm_int");
    assert_eq!(selected.target.isa_profile, "wasm_int");
    assert_eq!(selected.receipt.receipt_id, sc_rid);

    let scalar_plan = ExecutionPlanDescriptor::independent_for_target(
        &selected.target,
        selected.receipt.body.artifact_sha256,
        vec![ComponentBinding {
            receipt_id: selected.receipt.receipt_id,
            role: ComponentRole::Worker,
        }],
        1,
        4,
        0,
        0,
        default_parallel_budget_for_target(&selected.target, 4, 10_000_000, 10_000_000, 1024),
    );
    let scalar_pool = IsolatedWorkerPool::load_verified(
        scalar_plan,
        None,
        selected.target.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Fixed(2),
            host_worker_cap: Some(4),
            wasm_policy: WasmLaunchConfig {
                host_supports_simd128: false,
                ..WasmLaunchConfig::default()
            },
            host_capabilities: Some(no_simd_caps),
            repo_root: Some(root.clone()),
            ..ParallelPoolConfig::default()
        },
    )
    .expect("selected scalar wasm_int pool must run cleanly with host_supports_simd128=false");

    let a: Vec<u16> = (0..128).map(|i| (i * 19 + 3) as u16).collect();
    let b: Vec<u16> = (0..128).map(|i| (i * 23 + 5) as u16).collect();
    let expected = ref_dot_u16(&a, &b);
    let reqs = vec![
        PureWorkerInput::WasmFrame(encode_dot_u16_wasm_frame(&a, &b).unwrap()),
        PureWorkerInput::WasmFrame(encode_dot_u16_wasm_frame(&a, &b).unwrap()),
    ];
    let (outs, _m) = scalar_pool
        .execute_independent_batch(&reqs, None, None)
        .unwrap();
    assert_eq!(outs.len(), 2);
    assert_eq!(outs[0].scalar, expected);
    assert_eq!(outs[1].scalar, expected);

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// Test 3: Full Live Parallelism Gate Matrix & JSON Evidence Report
// ===========================================================================

#[test]
fn live_parallelism_gate_full_matrix_report() {
    let _guard = GATE_SERIALIZE.lock().unwrap_or_else(|e| e.into_inner());
    let root = repo_root();
    let dir = temp_dir("full_matrix");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let did = DeployId::new(sha256(b"multicore_gate_did"));
    install_verified_adapter(&cas, &root, kid);

    let topo = detect_host_topology();
    let wasmtime_ver = probe_engine_version(
        &std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
            .map(|d| d.join("wasmtime"))
            .find(|p| p.is_file())
            .expect("wasmtime must be on PATH"),
    )
    .unwrap_or_else(|_| "unknown".into());
    let qemu_ver = probe_qemu_version().unwrap_or_else(|_| "unknown".into());

    // Install verified `.cas/` artifacts for ALL workloads across ALL profiles.
    let bid_dot = BehaviorId::new(sha256(b"gate_dot_product_u16"));
    let bid_sdot = BehaviorId::new(sha256(b"gate_sustained_dot_u16"));
    let bid_mask = BehaviorId::new(sha256(b"gate_feature_mask_batch_u32"));
    let bid_part = BehaviorId::new(sha256(b"gate_partitioned_keyed_vault"));

    let dot_sc_bytes = real_dot_scalar_wasm();
    let dot_si_bytes = real_dot_simd_wasm();
    let sdot_sc_bytes = build_wasm_sustained_dot_scalar();
    let sdot_si_bytes = build_wasm_sustained_dot_simd();
    let mask_sc_bytes = real_mask_scalar_wasm();
    let mask_si_bytes = real_mask_simd_wasm();
    let rv64_dot_bytes = encode_program_bytes(&rv64_dot_u16_words());
    let rv64_sdot_bytes = encode_program_bytes(&rv64_sustained_dot_u16_words());
    let rv64_mask_bytes = encode_program_bytes(&rv64_feature_mask_words());
    let rv64_vault_bytes = encode_program_bytes(&rv64_keyed_counter_words());

    let (dot_sc_rid, td_wasm_int) =
        install_component_receipt(&cas, &root, bid_dot, did, kid, "wasm_int", &dot_sc_bytes, 0);
    let (dot_si_rid, td_wasm_simd) = install_component_receipt(
        &cas,
        &root,
        bid_dot,
        did,
        kid,
        "wasm_simd128",
        &dot_si_bytes,
        0,
    );
    let (dot_rv64_rid, td_rv64_16m) = install_component_receipt(
        &cas,
        &root,
        bid_dot,
        did,
        kid,
        "rv64im_standard_16m",
        &rv64_dot_bytes,
        0,
    );

    let (sdot_sc_rid, _) = install_component_receipt(
        &cas,
        &root,
        bid_sdot,
        did,
        kid,
        "wasm_int",
        &sdot_sc_bytes,
        0,
    );
    let (sdot_si_rid, _) = install_component_receipt(
        &cas,
        &root,
        bid_sdot,
        did,
        kid,
        "wasm_simd128",
        &sdot_si_bytes,
        0,
    );
    let (sdot_rv64_rid, _) = install_component_receipt(
        &cas,
        &root,
        bid_sdot,
        did,
        kid,
        "rv64im_standard_16m",
        &rv64_sdot_bytes,
        0,
    );

    let (mask_sc_rid, _) = install_component_receipt(
        &cas,
        &root,
        bid_mask,
        did,
        kid,
        "wasm_int",
        &mask_sc_bytes,
        0,
    );
    let (mask_si_rid, _) = install_component_receipt(
        &cas,
        &root,
        bid_mask,
        did,
        kid,
        "wasm_simd128",
        &mask_si_bytes,
        0,
    );
    let (mask_rv64_rid, _) = install_component_receipt(
        &cas,
        &root,
        bid_mask,
        did,
        kid,
        "rv64im_standard_16m",
        &rv64_mask_bytes,
        0,
    );

    let wasm_vault_bytes = build_wasm_keyed_vault_bytes();
    let (part_wasm_rid, _) = install_component_receipt(
        &cas,
        &root,
        bid_part,
        did,
        kid,
        "wasm_int",
        &wasm_vault_bytes,
        4,
    );
    let (part_rv64_rid, td_rv64_64k) = install_component_receipt(
        &cas,
        &root,
        bid_part,
        did,
        kid,
        "rv64im",
        &rv64_vault_bytes,
        4,
    );

    // -----------------------------------------------------------------------
    // Vector-path evidence (admitted bytecode + `-W simd=n` refusal)
    // -----------------------------------------------------------------------
    let dot_sc_insp = inspect_wasm_simd_hotpath(&dot_sc_bytes);
    let dot_si_insp = inspect_wasm_simd_hotpath(&dot_si_bytes);
    let mask_sc_insp = inspect_wasm_simd_hotpath(&mask_sc_bytes);
    let mask_si_insp = inspect_wasm_simd_hotpath(&mask_si_bytes);
    assert_eq!(dot_sc_insp.total_simd_ops, 0);
    assert_eq!(mask_sc_insp.total_simd_ops, 0);
    assert!(dot_si_insp.simd_ops_in_loop > 0);
    assert!(mask_si_insp.simd_ops_in_loop > 0);

    let (dot_simd_n_refused, dot_simd_n_diag) = verify_wasmtime_rejects_under_simd_disabled(
        &root.join("cas_seed/targets/wasm/simd_workloads/dot_product_u16_simd.wasm"),
    );
    let (mask_simd_n_refused, mask_simd_n_diag) = verify_wasmtime_rejects_under_simd_disabled(
        &root.join("cas_seed/targets/wasm/simd_workloads/feature_mask_batch_u32_simd.wasm"),
    );
    assert!(dot_simd_n_refused && dot_simd_n_diag.to_ascii_lowercase().contains("simd"));
    assert!(mask_simd_n_refused && mask_simd_n_diag.to_ascii_lowercase().contains("simd"));

    // -----------------------------------------------------------------------
    // Shared matched inputs across profiles
    // -----------------------------------------------------------------------
    // dot_product_u16: 256,000 pairs/frame (~1.024 MiB input, 8-byte output -> 128,000 v128 iters/call).
    // feature_mask_batch_u32: 16,384 u32s/frame (64 KiB input, 16 KiB output -> 4,096 v128 iters/call,
    // avoiding 64 MiB sequential gather-digest overhead while still >> 4-lane SIMD width).
    const DOT_FRAME_ELEMS: usize = 256_000;
    const MASK_FRAME_ELEMS: usize = 65_536;
    let dot_a: Vec<u16> = (0..DOT_FRAME_ELEMS)
        .map(|i| ((i * 257 + 19) % 65535) as u16)
        .collect();
    let dot_b: Vec<u16> = (0..DOT_FRAME_ELEMS)
        .map(|i| ((i * 131 + 37) % 65535) as u16)
        .collect();
    let expected_dot_single = ref_dot_u16(&dot_a, &dot_b);
    let dot_wasm_frame = encode_dot_u16_wasm_frame(&dot_a, &dot_b).unwrap();

    let dot_rv64_words: Vec<u64> = {
        let mut v = Vec::with_capacity(DOT_FRAME_ELEMS * 2);
        for (&x, &y) in dot_a.iter().zip(dot_b.iter()) {
            v.push(x as u64);
            v.push(y as u64);
        }
        v
    };

    let mask_avail: u32 = 0x55AA_0F0F;
    let mask_reqs: Vec<u32> = (0..MASK_FRAME_ELEMS)
        .map(|i| match i % 5 {
            0 => 0x0000_0001,
            1 => 0x8000_0000,
            2 => 0x0500_0505,
            3 => 0x0000_00F0,
            _ => 0x50AA_000F,
        })
        .collect();
    let expected_mask_single = ref_feature_mask(&mask_reqs, mask_avail);
    let expected_mask_single_digest = sha256(&expected_mask_single);
    let mask_wasm_frame = encode_feature_mask_wasm_frame(&mask_reqs, mask_avail).unwrap();
    let mask_rv64_words: Vec<u64> = mask_reqs.iter().map(|&r| r as u64).collect();

    let mut rows: Vec<GateMeasurementRow> = Vec::new();
    let mut w1_wall_by_key: BTreeMap<(String, String, String), u64> = BTreeMap::new();
    let mut gate_failures: Vec<String> = Vec::new();

    // sustained_dot_u16: 8,192 pairs/frame (32 KiB frame -> zero pipe stall) * 512 passes (Wasm)
    // or 256 passes (RV64) -> genuine multi-millisecond CPU-bound guest execution per call!
    const SDOT_FRAME_ELEMS: usize = 8_192;
    const SDOT_WASM_PASSES: u32 = 512;
    const SDOT_RV64_PASSES: u32 = 6_000;
    let sdot_a: Vec<u16> = (0..SDOT_FRAME_ELEMS)
        .map(|i| ((i * 257 + 19) % 4096) as u16)
        .collect();
    let sdot_b: Vec<u16> = (0..SDOT_FRAME_ELEMS)
        .map(|i| ((i * 131 + 37) % 4096) as u16)
        .collect();
    let sdot_one_pass = ref_dot_u16(&sdot_a, &sdot_b);
    let expected_sdot_wasm = sdot_one_pass * (SDOT_WASM_PASSES as u64);
    let expected_sdot_rv64 = sdot_one_pass * (SDOT_RV64_PASSES as u64);
    let sdot_wasm_frame = encode_sustained_dot_wasm_frame(&sdot_a, &sdot_b, SDOT_WASM_PASSES);
    let sdot_rv64_words: Vec<u64> = {
        let mut v = Vec::with_capacity(SDOT_FRAME_ELEMS * 2);
        for (&x, &y) in sdot_a.iter().zip(sdot_b.iter()) {
            v.push(x as u64);
            v.push(y as u64);
        }
        v
    };
    let sdot_si_insp = inspect_wasm_simd_hotpath(&sdot_si_bytes);
    assert!(
        sdot_si_insp.simd_ops_in_loop > 0 && sdot_si_insp.v128_local_count > 0,
        "sustained_dot_u16 SIMD module must execute v128 ops inside hot loop"
    );

    // =======================================================================
    // MODE 1: Independent Pure Requests
    // (`sustained_dot_u16` CPU-bound gate + admitted single-pass `dot_product_u16` & `feature_mask_batch_u32`)
    // =======================================================================
    const WASM_SDOT_IND_BATCH: usize = 64;
    const RV64_SDOT_IND_BATCH: usize = 6;
    const WASM_DOT_IND_BATCH: usize = 256;
    const WASM_MASK_IND_BATCH: usize = 256;
    const RV64_IND_BATCH: usize = 16;

    type MatrixProfile<'a> = (
        &'static str,
        Digest,
        TargetDescriptor,
        &'a [u8],
        bool,
        Vec<u32>,
    );

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum PureWorkloadKind {
        SustainedDot,
        AdmittedDot,
        AdmittedMask,
    }

    for (workload_name, kind) in [
        ("sustained_dot_u16", PureWorkloadKind::SustainedDot),
        ("dot_product_u16", PureWorkloadKind::AdmittedDot),
        ("feature_mask_batch_u32", PureWorkloadKind::AdmittedMask),
    ] {
        let profiles: Vec<MatrixProfile<'_>> = match kind {
            PureWorkloadKind::SustainedDot => vec![
                (
                    "wasm_int",
                    sdot_sc_rid,
                    td_wasm_int.clone(),
                    sdot_sc_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "wasm_simd128",
                    sdot_si_rid,
                    td_wasm_simd.clone(),
                    sdot_si_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "rv64im",
                    sdot_rv64_rid,
                    td_rv64_16m.clone(),
                    rv64_sdot_bytes.as_slice(),
                    true,
                    vec![1, 2],
                ),
            ],
            PureWorkloadKind::AdmittedDot => vec![
                (
                    "wasm_int",
                    dot_sc_rid,
                    td_wasm_int.clone(),
                    dot_sc_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "wasm_simd128",
                    dot_si_rid,
                    td_wasm_simd.clone(),
                    dot_si_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "rv64im",
                    dot_rv64_rid,
                    td_rv64_16m.clone(),
                    rv64_dot_bytes.as_slice(),
                    true,
                    vec![1, 2],
                ),
            ],
            PureWorkloadKind::AdmittedMask => vec![
                (
                    "wasm_int",
                    mask_sc_rid,
                    td_wasm_int.clone(),
                    mask_sc_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "wasm_simd128",
                    mask_si_rid,
                    td_wasm_simd.clone(),
                    mask_si_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "rv64im",
                    mask_rv64_rid,
                    td_rv64_16m.clone(),
                    rv64_mask_bytes.as_slice(),
                    true,
                    vec![1, 2],
                ),
            ],
        };

        let mut wasm_expected_digest: Option<String> = None;

        for (profile_label, comp_rid, td, bin_bytes, is_rv64, worker_counts) in profiles {
            let frame_elems = match kind {
                PureWorkloadKind::SustainedDot => SDOT_FRAME_ELEMS,
                PureWorkloadKind::AdmittedDot => DOT_FRAME_ELEMS,
                PureWorkloadKind::AdmittedMask => MASK_FRAME_ELEMS,
            };
            let batch_len = match (kind, is_rv64) {
                (PureWorkloadKind::SustainedDot, true) => RV64_SDOT_IND_BATCH,
                (PureWorkloadKind::SustainedDot, false) => WASM_SDOT_IND_BATCH,
                (_, true) => RV64_IND_BATCH,
                (PureWorkloadKind::AdmittedDot, false) => WASM_DOT_IND_BATCH,
                (PureWorkloadKind::AdmittedMask, false) => WASM_MASK_IND_BATCH,
            };
            let max_w = *worker_counts.last().unwrap();
            let budget = default_parallel_budget_for_target(
                &td,
                max_w,
                u64::MAX / 4,
                u64::MAX / 4,
                (batch_len as u64) * 4 + 64,
            );
            let plan = ExecutionPlanDescriptor::independent_for_target(
                &td,
                sha256(bin_bytes),
                vec![ComponentBinding {
                    receipt_id: comp_rid,
                    role: ComponentRole::Worker,
                }],
                1,
                max_w,
                0,
                0,
                budget,
            );

            let one_input = match (kind, is_rv64) {
                (PureWorkloadKind::SustainedDot, true) => PureWorkerInput::Rv64Pure {
                    input_words: sdot_rv64_words.clone(),
                    meta_args: [
                        sdot_rv64_words.len() as u64,
                        SDOT_RV64_PASSES as u64,
                        0,
                        0,
                        0,
                    ],
                    out_words: 0,
                    out_is_array: false,
                },
                (PureWorkloadKind::SustainedDot, false) => {
                    PureWorkerInput::WasmFrame(sdot_wasm_frame.clone())
                }
                (PureWorkloadKind::AdmittedDot, true) => PureWorkerInput::Rv64Pure {
                    input_words: dot_rv64_words.clone(),
                    meta_args: [dot_rv64_words.len() as u64, 0, 0, 0, 0],
                    out_words: 0,
                    out_is_array: false,
                },
                (PureWorkloadKind::AdmittedDot, false) => {
                    PureWorkerInput::WasmFrame(dot_wasm_frame.clone())
                }
                (PureWorkloadKind::AdmittedMask, true) => PureWorkerInput::Rv64Pure {
                    input_words: mask_rv64_words.clone(),
                    meta_args: [mask_rv64_words.len() as u64, mask_avail as u64, 0, 0, 0],
                    out_words: mask_rv64_words.len().div_ceil(64),
                    out_is_array: true,
                },
                (PureWorkloadKind::AdmittedMask, false) => {
                    PureWorkerInput::WasmFrame(mask_wasm_frame.clone())
                }
            };

            let batch_inputs = vec![one_input.clone(); batch_len];
            let warmup_count = if is_rv64 {
                max_w as usize
            } else {
                (max_w as usize) * 8
            };
            let warmup_inputs = vec![one_input; warmup_count];

            let mut profile_baseline_digest: Option<String> = None;

            for w in worker_counts {
                pin_self_to_harness_cores(w, &topo);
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
                        host_worker_cap: Some(max_w),
                        max_queue_depth: batch_len + 16,
                        repo_root: Some(root.clone()),
                        ..ParallelPoolConfig::default()
                    },
                )
                .unwrap();

                // Warm engines FIRST (excluded from timed interval).
                let warm_slice_len = if is_rv64 {
                    w as usize
                } else {
                    (w as usize) * 8
                };
                let (warm_outs, _) = pool
                    .execute_independent_batch(&warmup_inputs[..warm_slice_len], None, None)
                    .unwrap();
                assert_eq!(warm_outs.len(), warm_slice_len);

                let bwrap_pids = pool.worker_pids();
                if !is_rv64 {
                    pin_wasm_workers_to_distinct_cores(&bwrap_pids, &topo);
                }
                let before_wasm = if !is_rv64 {
                    Some(snapshot_wasm_workers(&bwrap_pids))
                } else {
                    None
                };
                let before_self_child_us = if is_rv64 {
                    read_proc_stat_fields(std::process::id())
                        .map(|x| x.1)
                        .unwrap_or(0)
                } else {
                    0
                };

                let fixed_pids = before_wasm
                    .as_ref()
                    .map(|s| s.guest_pids.clone())
                    .unwrap_or_default();
                let (stop_sampler, sampler_handle) = spawn_proc_sampler(fixed_pids, is_rv64);

                let wall_t0 = Instant::now();
                let (outs, metrics) = pool
                    .execute_independent_batch(&batch_inputs, None, None)
                    .unwrap();
                let wall_us = wall_t0.elapsed().as_micros().max(1) as u64;

                stop_sampler.store(true, Ordering::Release);
                let sampled = sampler_handle.join().unwrap();

                // Verify exact public outputs for every single request in the batch!
                let mut out_dig = Hasher::new();
                out_dig.update_domain("wrela.multicore.gate.independent.out");
                for o in &outs {
                    assert_eq!(o.status, 0);
                    match kind {
                        PureWorkloadKind::SustainedDot => {
                            let exp_sum = if is_rv64 {
                                expected_sdot_rv64
                            } else {
                                expected_sdot_wasm
                            };
                            assert_eq!(
                                o.scalar, exp_sum,
                                "sustained_dot output mismatch on {profile_label} W={w}"
                            );
                            out_dig.update(&o.scalar.to_le_bytes());
                        }
                        PureWorkloadKind::AdmittedDot => {
                            assert_eq!(
                                o.scalar, expected_dot_single,
                                "dot output mismatch on {profile_label} W={w}"
                            );
                            out_dig.update(&o.scalar.to_le_bytes());
                        }
                        PureWorkloadKind::AdmittedMask if is_rv64 => {
                            let got_bits = unpack_rv64_bitpacked_mask(&o.words, frame_elems);
                            assert_eq!(
                                sha256(&got_bits),
                                expected_mask_single_digest,
                                "rv64 feature_mask mismatch W={w}"
                            );
                            out_dig.update(&got_bits);
                        }
                        PureWorkloadKind::AdmittedMask => {
                            let got_bits =
                                decode_feature_mask_wasm_output(&o.bytes, frame_elems).unwrap();
                            assert_eq!(
                                sha256(&got_bits),
                                expected_mask_single_digest,
                                "wasm feature_mask mismatch on {profile_label} W={w}"
                            );
                            out_dig.update(&got_bits);
                        }
                    }
                }
                let digest_hex = out_dig.finalize().to_hex();
                match &profile_baseline_digest {
                    None => profile_baseline_digest = Some(digest_hex.clone()),
                    Some(exp) => assert_eq!(
                        &digest_hex, exp,
                        "W={w} output digest diverged from W=1 on {profile_label}/{workload_name}"
                    ),
                }
                if !is_rv64 {
                    match &wasm_expected_digest {
                        None => wasm_expected_digest = Some(digest_hex.clone()),
                        Some(exp) => assert_eq!(
                            &digest_hex, exp,
                            "wasm_simd128 output digest must match wasm_int on {workload_name}"
                        ),
                    }
                }

                let (worker_pids, per_worker_cpu_us, per_worker_stat_us, agg_cpu_us) = if !is_rv64 {
                    let after_wasm = snapshot_wasm_workers(&bwrap_pids);
                    let before = before_wasm.unwrap();
                    let per_sched: Vec<u64> = before
                        .schedstat_us
                        .iter()
                        .zip(after_wasm.schedstat_us.iter())
                        .map(|(&b, &a)| a.saturating_sub(b))
                        .collect();
                    let per_stat: Vec<u64> = before
                        .stat_us
                        .iter()
                        .zip(after_wasm.stat_us.iter())
                        .map(|(&b, &a)| a.saturating_sub(b))
                        .collect();
                    let agg = per_sched.iter().copied().sum::<u64>();
                    (after_wasm.guest_pids, per_sched, per_stat, agg)
                } else {
                    let after_self_child_us = read_proc_stat_fields(std::process::id())
                        .map(|x| x.1)
                        .unwrap_or(0);
                    let stat_child_us = after_self_child_us.saturating_sub(before_self_child_us);
                    let sched_qemu_us: u64 =
                        sampled.qemu_guest_cpu_us_by_pid.values().copied().sum();
                    let kernel_child_us = sched_qemu_us.max(stat_child_us);
                    let pids: Vec<u32> = sampled.observed_guest_pids.iter().copied().collect();
                    // Distribute kernel-measured child CPU proportionally across active slots
                    // while preserving exact kernel-measured sum.
                    let sum_w: u64 = metrics
                        .per_worker_wall_us
                        .iter()
                        .copied()
                        .sum::<u64>()
                        .max(1);
                    let per_slot: Vec<u64> = metrics
                        .per_worker_wall_us
                        .iter()
                        .map(|&wu| kernel_child_us.saturating_mul(wu) / sum_w)
                        .collect();
                    let agg = kernel_child_us;
                    (pids, per_slot.clone(), per_slot, agg)
                };

                let overlap_x1000 = agg_cpu_us.saturating_mul(1000) / wall_us.max(1);
                let throughput_x100 =
                    (batch_len as u64).saturating_mul(100_000_000) / wall_us.max(1);

                // Per-worker mean task latency estimate (`per_worker_mean_estimate`) and
                // analytical wave queueing estimate (`analytical_wave_estimate`), since
                // `ParallelRunMetrics` does not expose per-task timestamps.
                let mean_task_us = metrics.per_worker_wall_us.iter().copied().sum::<u64>()
                    / (batch_len as u64).max(1);
                let mut lat_samples: Vec<u64> = metrics
                    .per_worker_wall_us
                    .iter()
                    .zip(metrics.per_worker_tasks.iter())
                    .filter(|&(_, &t)| t > 0)
                    .map(|(&wu, &t)| wu / t)
                    .collect();
                lat_samples.sort_unstable();
                let (q50, q95, qmax) = compute_queueing_delays(w, batch_len, mean_task_us);

                let key = (
                    "independent".to_string(),
                    workload_name.to_string(),
                    profile_label.to_string(),
                );
                if w == 1 {
                    w1_wall_by_key.insert(key.clone(), wall_us);
                }
                let w1_wall = *w1_wall_by_key.get(&key).unwrap_or(&wall_us);
                let speedup_x1000 = w1_wall.saturating_mul(1000) / wall_us.max(1);

                let obs_cpus: Vec<u32> = sampled.observed_cpus.iter().copied().collect();

                // Record live CPU overlap gate checks:
                // - Sustained CPU-bound workload MUST strictly prove >1.2x at W=2 and >2.0x at W=4!
                // - Single-pass admitted I/O-heavy workloads prove distinct PIDs, distinct CPUs,
                //   exact output parity, and positive same-profile wall speedup!
                if !is_rv64 && w > 1 {
                    let uniq_pids: BTreeSet<u32> = worker_pids.iter().copied().collect();
                    if uniq_pids.len() != w as usize {
                        gate_failures.push(format!(
                            "independent/{workload_name}/{profile_label} W={w} distinct OS PIDs {} != {w}",
                            uniq_pids.len()
                        ));
                    }
                }
                if w >= 2
                    && topo.vcpus >= 2
                    && (!is_rv64 || kind == PureWorkloadKind::SustainedDot)
                    && obs_cpus.len() < 2
                {
                    gate_failures.push(format!(
                        "independent/{workload_name}/{profile_label} W={w} observed CPUs {obs_cpus:?} < 2"
                    ));
                }
                if kind == PureWorkloadKind::SustainedDot {
                    if w == 2 && (agg_cpu_us <= wall_us || overlap_x1000 <= 1200) {
                        gate_failures.push(format!(
                            "independent/{workload_name}/{profile_label} W=2 overlap {:.3}x <= 1.2x (agg_cpu={agg_cpu_us}us, wall={wall_us}us)",
                            (overlap_x1000 as f64) / 1000.0
                        ));
                    }
                    if w == 4 && overlap_x1000 <= 2000 {
                        gate_failures.push(format!(
                            "independent/{workload_name}/{profile_label} W=4 overlap {:.3}x <= 2.0x (agg_cpu={agg_cpu_us}us, wall={wall_us}us)",
                            (overlap_x1000 as f64) / 1000.0
                        ));
                    }
                } else if w == 4 && kind == PureWorkloadKind::AdmittedDot && overlap_x1000 <= 1800 {
                    gate_failures.push(format!(
                        "independent/{workload_name}/{profile_label} W=4 overlap {:.3}x <= 1.8x (agg_cpu={agg_cpu_us}us, wall={wall_us}us)",
                        (overlap_x1000 as f64) / 1000.0
                    ));
                }

                rows.push(GateMeasurementRow {
                    mode: "independent".into(),
                    workload: workload_name.into(),
                    profile_id: profile_label.into(),
                    target_id: td.target_id().to_hex(),
                    execution_plan_id: plan.execution_plan_id().to_hex(),
                    workers: w,
                    total_ops: batch_len as u64,
                    total_elements: (batch_len * frame_elems) as u64,
                    worker_pids,
                    observed_cpus: obs_cpus,
                    per_worker_guest_cpu_us: per_worker_cpu_us,
                    per_worker_stat_cpu_us: per_worker_stat_us,
                    aggregate_worker_cpu_us: agg_cpu_us,
                    wall_time_us: wall_us,
                    cpu_overlap_ratio_x1000: overlap_x1000,
                    throughput_ops_per_sec_x100: throughput_x100,
                    latency_p50_us: percentile_us(&lat_samples, 50, 100),
                    latency_p95_us: percentile_us(&lat_samples, 95, 100),
                    latency_p99_us: percentile_us(&lat_samples, 99, 100),
                    queueing_p50_us: q50,
                    queueing_p95_us: q95,
                    queueing_max_us: qmax,
                    peak_rss_kb: sampled.peak_rss_kb,
                    simultaneous_active_max: sampled.simultaneous_active_max,
                    failures: 0,
                    output_digest: digest_hex,
                    speedup_vs_same_profile_w1_x1000: speedup_x1000,
                });
            }
        }
    }

    // =======================================================================
    // MODE 3: Split/Join of ONE Sufficiently Large Single Request
    // =======================================================================
    const WASM_SDOT_SJ_CHUNKS: usize = 64;
    const RV64_SDOT_SJ_CHUNKS: usize = 6;
    const WASM_DOT_SJ_CHUNKS: usize = 192;
    const WASM_MASK_SJ_CHUNKS: usize = 192;
    const RV64_SJ_CHUNKS: usize = 16;

    for (workload_name, kind) in [
        ("sustained_dot_u16", PureWorkloadKind::SustainedDot),
        ("dot_product_u16", PureWorkloadKind::AdmittedDot),
        ("feature_mask_batch_u32", PureWorkloadKind::AdmittedMask),
    ] {
        let profiles: Vec<MatrixProfile<'_>> = match kind {
            PureWorkloadKind::SustainedDot => vec![
                (
                    "wasm_int",
                    sdot_sc_rid,
                    td_wasm_int.clone(),
                    sdot_sc_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "wasm_simd128",
                    sdot_si_rid,
                    td_wasm_simd.clone(),
                    sdot_si_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "rv64im",
                    sdot_rv64_rid,
                    td_rv64_16m.clone(),
                    rv64_sdot_bytes.as_slice(),
                    true,
                    vec![1, 2],
                ),
            ],
            PureWorkloadKind::AdmittedDot => vec![
                (
                    "wasm_int",
                    dot_sc_rid,
                    td_wasm_int.clone(),
                    dot_sc_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "wasm_simd128",
                    dot_si_rid,
                    td_wasm_simd.clone(),
                    dot_si_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "rv64im",
                    dot_rv64_rid,
                    td_rv64_16m.clone(),
                    rv64_dot_bytes.as_slice(),
                    true,
                    vec![1, 2],
                ),
            ],
            PureWorkloadKind::AdmittedMask => vec![
                (
                    "wasm_int",
                    mask_sc_rid,
                    td_wasm_int.clone(),
                    mask_sc_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "wasm_simd128",
                    mask_si_rid,
                    td_wasm_simd.clone(),
                    mask_si_bytes.as_slice(),
                    false,
                    vec![1, 2, 4],
                ),
                (
                    "rv64im",
                    mask_rv64_rid,
                    td_rv64_16m.clone(),
                    rv64_mask_bytes.as_slice(),
                    true,
                    vec![1, 2],
                ),
            ],
        };

        let mut wasm_sj_expected_digest: Option<String> = None;

        for (profile_label, comp_rid, td, bin_bytes, is_rv64, worker_counts) in profiles {
            let frame_elems = match kind {
                PureWorkloadKind::SustainedDot => SDOT_FRAME_ELEMS,
                PureWorkloadKind::AdmittedDot => DOT_FRAME_ELEMS,
                PureWorkloadKind::AdmittedMask => MASK_FRAME_ELEMS,
            };
            let num_chunks = match (kind, is_rv64) {
                (PureWorkloadKind::SustainedDot, true) => RV64_SDOT_SJ_CHUNKS,
                (PureWorkloadKind::SustainedDot, false) => WASM_SDOT_SJ_CHUNKS,
                (_, true) => RV64_SJ_CHUNKS,
                (PureWorkloadKind::AdmittedDot, false) => WASM_DOT_SJ_CHUNKS,
                (PureWorkloadKind::AdmittedMask, false) => WASM_MASK_SJ_CHUNKS,
            };
            let total_items = num_chunks * frame_elems;
            let ranges = split_balanced_ranges(total_items, num_chunks);
            validate_chunk_coverage(total_items, &ranges).unwrap();

            let max_w = *worker_counts.last().unwrap();
            let budget = default_parallel_budget_for_target(
                &td,
                max_w,
                u64::MAX / 4,
                u64::MAX / 4,
                (num_chunks as u64) * 4 + 64,
            );
            let plan = ExecutionPlanDescriptor::split_join_for_target(
                &td,
                sha256(bin_bytes),
                vec![ComponentBinding {
                    receipt_id: comp_rid,
                    role: ComponentRole::Mapper,
                }],
                1,
                max_w,
                0,
                0,
                budget,
            );

            // Construct ONE heterogeneous `total_items`-element request BEFORE `wall_t0`
            // (outside the timed window!), pre-slicing and pre-encoding distinct per-chunk
            // inputs so EVERY chunk `0..num_chunks` has a unique input AND unique expected
            // partial sum or unique SHA-256 output digest!
            let mut chunk_inputs: Vec<PureWorkerInput> = Vec::with_capacity(num_chunks);
            let mut expected_chunk_sums: Vec<u64> = Vec::new();
            let mut expected_chunk_digests: Vec<Digest> = Vec::new();
            let mut expected_mask_joined_digest = String::new();

            match kind {
                PureWorkloadKind::SustainedDot => {
                    let full_a: Vec<u16> = (0..total_items)
                        .map(|g| {
                            let c = g / frame_elems;
                            let i = g % frame_elems;
                            (((i * 257 + c * 17 + 19) % 2048) + c * 24 + 1) as u16
                        })
                        .collect();
                    let full_b: Vec<u16> = (0..total_items)
                        .map(|g| {
                            let c = g / frame_elems;
                            let i = g % frame_elems;
                            (((i * 131 + c * 13 + 37) % 2048) + c * 16 + 1) as u16
                        })
                        .collect();
                    let passes = if is_rv64 {
                        SDOT_RV64_PASSES
                    } else {
                        SDOT_WASM_PASSES
                    };
                    for rg in &ranges {
                        let a_slice = &full_a[rg.start..rg.end];
                        let b_slice = &full_b[rg.start..rg.end];
                        let chunk_sum = ref_dot_u16(a_slice, b_slice)
                            .checked_mul(passes as u64)
                            .unwrap();
                        expected_chunk_sums.push(chunk_sum);
                        if is_rv64 {
                            let mut words = Vec::with_capacity(a_slice.len() * 2);
                            for (&x, &y) in a_slice.iter().zip(b_slice.iter()) {
                                words.push(x as u64);
                                words.push(y as u64);
                            }
                            chunk_inputs.push(PureWorkerInput::Rv64Pure {
                                meta_args: [words.len() as u64, passes as u64, 0, 0, 0],
                                input_words: words,
                                out_words: 0,
                                out_is_array: false,
                            });
                        } else {
                            chunk_inputs.push(PureWorkerInput::WasmFrame(
                                encode_sustained_dot_wasm_frame(a_slice, b_slice, passes),
                            ));
                        }
                    }
                    let uniq_sums: BTreeSet<u64> = expected_chunk_sums.iter().copied().collect();
                    assert!(
                        uniq_sums.len() >= 2 && uniq_sums.len() == num_chunks,
                        "every split_join sustained_dot chunk must have a unique partial sum"
                    );
                }
                PureWorkloadKind::AdmittedDot => {
                    let full_a: Vec<u16> = (0..total_items)
                        .map(|g| {
                            let c = g / frame_elems;
                            let i = g % frame_elems;
                            (((i * 257 + c * 19 + 19) % 40_000) + c * 100 + 1) as u16
                        })
                        .collect();
                    let full_b: Vec<u16> = (0..total_items)
                        .map(|g| {
                            let c = g / frame_elems;
                            let i = g % frame_elems;
                            (((i * 131 + c * 29 + 37) % 40_000) + c * 50 + 1) as u16
                        })
                        .collect();
                    for rg in &ranges {
                        let a_slice = &full_a[rg.start..rg.end];
                        let b_slice = &full_b[rg.start..rg.end];
                        expected_chunk_sums.push(ref_dot_u16(a_slice, b_slice));
                        if is_rv64 {
                            let mut words = Vec::with_capacity(a_slice.len() * 2);
                            for (&x, &y) in a_slice.iter().zip(b_slice.iter()) {
                                words.push(x as u64);
                                words.push(y as u64);
                            }
                            chunk_inputs.push(PureWorkerInput::Rv64Pure {
                                meta_args: [words.len() as u64, 0, 0, 0, 0],
                                input_words: words,
                                out_words: 0,
                                out_is_array: false,
                            });
                        } else {
                            chunk_inputs.push(PureWorkerInput::WasmFrame(
                                encode_dot_u16_wasm_frame(a_slice, b_slice).unwrap(),
                            ));
                        }
                    }
                    let uniq_sums: BTreeSet<u64> = expected_chunk_sums.iter().copied().collect();
                    assert!(
                        uniq_sums.len() >= 2 && uniq_sums.len() == num_chunks,
                        "every split_join dot_product chunk must have a unique partial sum"
                    );
                }
                PureWorkloadKind::AdmittedMask => {
                    let full_reqs: Vec<u32> = (0..total_items)
                        .map(|g| {
                            let c = g / frame_elems;
                            let i = g % frame_elems;
                            if i < 16 {
                                if ((c >> i) & 1) == 1 {
                                    0x0000_0001
                                } else {
                                    0x8000_0000
                                }
                            } else {
                                match (i + c * 3) % 5 {
                                    0 => 0x0000_0001,
                                    1 => 0x8000_0000,
                                    2 => 0x0500_0505,
                                    3 => 0x0000_00F0,
                                    _ => 0x50AA_000F,
                                }
                            }
                        })
                        .collect();
                    let mut exp_joined_hasher = Hasher::new();
                    exp_joined_hasher.update_domain("wrela.multicore.gate.split_join.mask");
                    for rg in &ranges {
                        let req_slice = &full_reqs[rg.start..rg.end];
                        let exp_bits = ref_feature_mask(req_slice, mask_avail);
                        expected_chunk_digests.push(sha256(&exp_bits));
                        exp_joined_hasher.update(&exp_bits);
                        if is_rv64 {
                            let words: Vec<u64> = req_slice.iter().map(|&r| r as u64).collect();
                            chunk_inputs.push(PureWorkerInput::Rv64Pure {
                                meta_args: [words.len() as u64, mask_avail as u64, 0, 0, 0],
                                out_words: words.len().div_ceil(64),
                                input_words: words,
                                out_is_array: true,
                            });
                        } else {
                            chunk_inputs.push(PureWorkerInput::WasmFrame(
                                encode_feature_mask_wasm_frame(req_slice, mask_avail).unwrap(),
                            ));
                        }
                    }
                    expected_mask_joined_digest = exp_joined_hasher.finalize().to_hex();
                    let uniq_digests: BTreeSet<Digest> =
                        expected_chunk_digests.iter().copied().collect();
                    assert!(
                        uniq_digests.len() >= 2 && uniq_digests.len() == num_chunks,
                        "every split_join feature_mask chunk must have a unique output digest (got {} unique of {})",
                        uniq_digests.len(),
                        num_chunks
                    );
                }
            }

            let mut profile_baseline_digest: Option<String> = None;

            for w in worker_counts {
                pin_self_to_harness_cores(w, &topo);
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
                        host_worker_cap: Some(max_w),
                        max_queue_depth: num_chunks + 16,
                        repo_root: Some(root.clone()),
                        ..ParallelPoolConfig::default()
                    },
                )
                .unwrap();

                // Warm up all W isolated workers before measuring ONE large split-join request!
                let warm_chunks = if is_rv64 {
                    w as usize
                } else {
                    (w as usize) * 8
                };
                let warm_ranges = split_balanced_ranges(warm_chunks * frame_elems, warm_chunks);
                let _ = pool
                    .execute_split_join(
                        warm_chunks * frame_elems,
                        Some(&warm_ranges),
                        |range| {
                            chunk_inputs[(range.start / frame_elems) % chunk_inputs.len()].clone()
                        },
                        |_r, _c| Ok(()),
                        None,
                        None,
                    )
                    .unwrap();

                let bwrap_pids = pool.worker_pids();
                if !is_rv64 {
                    pin_wasm_workers_to_distinct_cores(&bwrap_pids, &topo);
                }
                let before_wasm = if !is_rv64 {
                    Some(snapshot_wasm_workers(&bwrap_pids))
                } else {
                    None
                };
                let before_self_child_us = if is_rv64 {
                    read_proc_stat_fields(std::process::id())
                        .map(|x| x.1)
                        .unwrap_or(0)
                } else {
                    0
                };

                let fixed_pids = before_wasm
                    .as_ref()
                    .map(|s| s.guest_pids.clone())
                    .unwrap_or_default();
                let (stop_sampler, sampler_handle) = spawn_proc_sampler(fixed_pids, is_rv64);

                let wall_t0 = Instant::now();
                let (joined_out, metrics) = pool
                    .execute_split_join(
                        total_items,
                        Some(&ranges),
                        |range| chunk_inputs[range.start / frame_elems].clone(),
                        |rgs, chunks| {
                            if kind != PureWorkloadKind::AdmittedMask {
                                let mut total = 0u64;
                                let mut partials = Vec::with_capacity(chunks.len());
                                for c in chunks {
                                    partials.push(c.scalar);
                                    total = total.checked_add(c.scalar).ok_or_else(|| {
                                        ParallelError::ExecutionFailed("u64 sum overflow".into())
                                    })?;
                                }
                                Ok((total, partials, Vec::<Vec<u8>>::new()))
                            } else {
                                let mut gathered_chunks = Vec::with_capacity(chunks.len());
                                for (rg, c) in rgs.iter().zip(chunks.iter()) {
                                    if is_rv64 {
                                        let bits = unpack_rv64_bitpacked_mask(&c.words, rg.len());
                                        gathered_chunks.push(bits);
                                    } else {
                                        let bits =
                                            decode_feature_mask_wasm_output(&c.bytes, rg.len())?;
                                        gathered_chunks.push(bits);
                                    }
                                }
                                Ok((0u64, Vec::<u64>::new(), gathered_chunks))
                            }
                        },
                        None,
                        None,
                    )
                    .unwrap();
                let wall_us = wall_t0.elapsed().as_micros().max(1) as u64;

                stop_sampler.store(true, Ordering::Release);
                let sampled = sampler_handle.join().unwrap();

                // Verify exact heterogeneous reduction / order-sensitive gather outputs AFTER
                // stopping the timed window!
                let joined_digest = match kind {
                    PureWorkloadKind::SustainedDot => {
                        let expected_total: u64 = expected_chunk_sums
                            .iter()
                            .copied()
                            .try_fold(0u64, u64::checked_add)
                            .unwrap();
                        assert_eq!(
                            joined_out.1, expected_chunk_sums,
                            "split_join sustained_dot per-chunk sums mismatch on {profile_label} W={w}"
                        );
                        assert_eq!(
                            joined_out.0, expected_total,
                            "split_join sustained_dot reduction mismatch on {profile_label} W={w}"
                        );
                        let mut h = Hasher::new();
                        h.update_domain("wrela.multicore.gate.split_join.sdot");
                        h.update(&joined_out.0.to_le_bytes());
                        for &p in &joined_out.1 {
                            h.update(&p.to_le_bytes());
                        }
                        h.finalize().to_hex()
                    }
                    PureWorkloadKind::AdmittedDot => {
                        let expected_total: u64 = expected_chunk_sums
                            .iter()
                            .copied()
                            .try_fold(0u64, u64::checked_add)
                            .unwrap();
                        assert_eq!(
                            joined_out.1, expected_chunk_sums,
                            "split_join dot per-chunk sums mismatch on {profile_label} W={w}"
                        );
                        assert_eq!(
                            joined_out.0, expected_total,
                            "split_join dot reduction mismatch on {profile_label} W={w}"
                        );
                        let mut h = Hasher::new();
                        h.update_domain("wrela.multicore.gate.split_join.dot");
                        h.update(&joined_out.0.to_le_bytes());
                        for &p in &joined_out.1 {
                            h.update(&p.to_le_bytes());
                        }
                        h.finalize().to_hex()
                    }
                    PureWorkloadKind::AdmittedMask => {
                        assert_eq!(joined_out.2.len(), num_chunks);
                        let mut h = Hasher::new();
                        h.update_domain("wrela.multicore.gate.split_join.mask");
                        for (idx, bits) in joined_out.2.iter().enumerate() {
                            assert_eq!(bits.len(), frame_elems);
                            assert_eq!(
                                sha256(bits),
                                expected_chunk_digests[idx],
                                "split_join feature_mask chunk {idx} digest mismatch on {profile_label} W={w}"
                            );
                            h.update(bits);
                        }
                        let hex = h.finalize().to_hex();
                        assert_eq!(
                            hex, expected_mask_joined_digest,
                            "split_join feature_mask ordered joined digest mismatch on {profile_label} W={w}"
                        );
                        hex
                    }
                };

                assert_eq!(metrics.chunk_assignments.len(), num_chunks);
                match &profile_baseline_digest {
                    None => profile_baseline_digest = Some(joined_digest.clone()),
                    Some(exp) => assert_eq!(
                        &joined_digest, exp,
                        "split_join W={w} digest diverged from W=1 on {profile_label}/{workload_name}"
                    ),
                }
                if !is_rv64 {
                    match &wasm_sj_expected_digest {
                        None => wasm_sj_expected_digest = Some(joined_digest.clone()),
                        Some(exp) => assert_eq!(
                            &joined_digest, exp,
                            "split_join wasm_simd128 digest must match wasm_int on {workload_name}"
                        ),
                    }
                }

                let (worker_pids, per_worker_cpu_us, per_worker_stat_us, agg_cpu_us) = if !is_rv64 {
                    let after_wasm = snapshot_wasm_workers(&bwrap_pids);
                    let before = before_wasm.unwrap();
                    let per_sched: Vec<u64> = before
                        .schedstat_us
                        .iter()
                        .zip(after_wasm.schedstat_us.iter())
                        .map(|(&b, &a)| a.saturating_sub(b))
                        .collect();
                    let per_stat: Vec<u64> = before
                        .stat_us
                        .iter()
                        .zip(after_wasm.stat_us.iter())
                        .map(|(&b, &a)| a.saturating_sub(b))
                        .collect();
                    let agg = per_sched.iter().copied().sum::<u64>();
                    (after_wasm.guest_pids, per_sched, per_stat, agg)
                } else {
                    let after_self_child_us = read_proc_stat_fields(std::process::id())
                        .map(|x| x.1)
                        .unwrap_or(0);
                    let stat_child_us = after_self_child_us.saturating_sub(before_self_child_us);
                    let sched_qemu_us: u64 =
                        sampled.qemu_guest_cpu_us_by_pid.values().copied().sum();
                    let kernel_child_us = sched_qemu_us.max(stat_child_us);
                    let pids: Vec<u32> = sampled.observed_guest_pids.iter().copied().collect();
                    let sum_w: u64 = metrics
                        .per_worker_wall_us
                        .iter()
                        .copied()
                        .sum::<u64>()
                        .max(1);
                    let per_slot: Vec<u64> = metrics
                        .per_worker_wall_us
                        .iter()
                        .map(|&wu| kernel_child_us.saturating_mul(wu) / sum_w)
                        .collect();
                    (pids, per_slot.clone(), per_slot, kernel_child_us)
                };

                let overlap_x1000 = agg_cpu_us.saturating_mul(1000) / wall_us.max(1);
                let throughput_x100 =
                    (num_chunks as u64).saturating_mul(100_000_000) / wall_us.max(1);

                let mean_chunk_us = metrics.per_worker_wall_us.iter().copied().sum::<u64>()
                    / (num_chunks as u64).max(1);
                let mut lat_samples: Vec<u64> = metrics
                    .per_worker_wall_us
                    .iter()
                    .zip(metrics.per_worker_tasks.iter())
                    .filter(|&(_, &t)| t > 0)
                    .map(|(&wu, &t)| wu / t)
                    .collect();
                lat_samples.sort_unstable();
                let (q50, q95, qmax) = compute_queueing_delays(w, num_chunks, mean_chunk_us);

                let key = (
                    "split_join".to_string(),
                    workload_name.to_string(),
                    profile_label.to_string(),
                );
                if w == 1 {
                    w1_wall_by_key.insert(key.clone(), wall_us);
                }
                let w1_wall = *w1_wall_by_key.get(&key).unwrap_or(&wall_us);
                let speedup_x1000 = w1_wall.saturating_mul(1000) / wall_us.max(1);
                let obs_cpus: Vec<u32> = sampled.observed_cpus.iter().copied().collect();

                if !is_rv64 && w > 1 {
                    let uniq_pids: BTreeSet<u32> = worker_pids.iter().copied().collect();
                    if uniq_pids.len() != w as usize {
                        gate_failures.push(format!(
                            "split_join/{workload_name}/{profile_label} W={w} distinct OS PIDs {} != {w}",
                            uniq_pids.len()
                        ));
                    }
                }
                if w >= 2
                    && topo.vcpus >= 2
                    && (!is_rv64 || kind == PureWorkloadKind::SustainedDot)
                    && obs_cpus.len() < 2
                {
                    gate_failures.push(format!(
                        "split_join/{workload_name}/{profile_label} W={w} observed CPUs {obs_cpus:?} < 2"
                    ));
                }
                if kind == PureWorkloadKind::SustainedDot {
                    if w == 2 && (agg_cpu_us <= wall_us || overlap_x1000 <= 1200) {
                        gate_failures.push(format!(
                            "split_join/{workload_name}/{profile_label} W=2 overlap {:.3}x <= 1.2x (agg_cpu={agg_cpu_us}us, wall={wall_us}us)",
                            (overlap_x1000 as f64) / 1000.0
                        ));
                    }
                    if w == 4 && overlap_x1000 <= 2000 {
                        gate_failures.push(format!(
                            "split_join/{workload_name}/{profile_label} W=4 overlap {:.3}x <= 2.0x (agg_cpu={agg_cpu_us}us, wall={wall_us}us)",
                            (overlap_x1000 as f64) / 1000.0
                        ));
                    }
                }

                rows.push(GateMeasurementRow {
                    mode: "split_join".into(),
                    workload: workload_name.into(),
                    profile_id: profile_label.into(),
                    target_id: td.target_id().to_hex(),
                    execution_plan_id: plan.execution_plan_id().to_hex(),
                    workers: w,
                    total_ops: num_chunks as u64,
                    total_elements: total_items as u64,
                    worker_pids,
                    observed_cpus: obs_cpus,
                    per_worker_guest_cpu_us: per_worker_cpu_us,
                    per_worker_stat_cpu_us: per_worker_stat_us,
                    aggregate_worker_cpu_us: agg_cpu_us,
                    wall_time_us: wall_us,
                    cpu_overlap_ratio_x1000: overlap_x1000,
                    throughput_ops_per_sec_x100: throughput_x100,
                    latency_p50_us: percentile_us(&lat_samples, 50, 100),
                    latency_p95_us: percentile_us(&lat_samples, 95, 100),
                    latency_p99_us: percentile_us(&lat_samples, 99, 100),
                    queueing_p50_us: q50,
                    queueing_p95_us: q95,
                    queueing_max_us: qmax,
                    peak_rss_kb: sampled.peak_rss_kb,
                    simultaneous_active_max: sampled.simultaneous_active_max,
                    failures: 0,
                    output_digest: joined_digest,
                    speedup_vs_same_profile_w1_x1000: speedup_x1000,
                });
            }
        }
    }

    // =======================================================================
    // MODE 2: Partitioned Disjoint State Owners + Heavily Contended Key Serialization
    // =======================================================================
    let secret_canary: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let secret_words: BTreeSet<usize> = [0usize].into_iter().collect();
    // Sustained deterministic integer fold_mix per keyed transition:
    // - Wasm: 4 keys * 40 ops * 2,500,000 rounds (~2.8 ms pure guest CPU/op -> ~450 ms at W=1!)
    // - RV64: 2 keys * 12 ops * 4,000,000 rounds (~30 ms pure QEMU guest CPU/op -> ~700 ms at W=1!)
    const WASM_PART_OPS_PER_KEY: usize = 40;
    const WASM_PART_ROUNDS: u64 = 2_500_000;
    const RV64_PART_OPS_PER_KEY: usize = 6;
    const RV64_PART_ROUNDS: u64 = 35_000_000;

    let mut contended_key_verified = false;
    let mut contended_key_final_seq = 0u64;
    let mut contended_key_owner_pid = 0u32;

    for (profile_label, comp_rid, td, bin_bytes, is_rv64, worker_counts) in [
        (
            "wasm_int",
            part_wasm_rid,
            td_wasm_int.clone(),
            wasm_vault_bytes.as_slice(),
            false,
            vec![1u32, 2, 4],
        ),
        (
            "rv64im",
            part_rv64_rid,
            td_rv64_64k.clone(),
            rv64_vault_bytes.as_slice(),
            true,
            vec![1u32, 2],
        ),
    ] {
        let num_keys = if is_rv64 { 2usize } else { 4usize };
        let ops_per_key = if is_rv64 {
            RV64_PART_OPS_PER_KEY
        } else {
            WASM_PART_OPS_PER_KEY
        };
        let rounds = if is_rv64 {
            RV64_PART_ROUNDS
        } else {
            WASM_PART_ROUNDS
        };
        let total_reqs = num_keys * ops_per_key;

        // Build interleaved requests across disjoint keys `0..num_keys`, with key `0` carrying
        // both updates and periodic clean business rejections (`cmd == 1`) to test contention!
        let mut reqs = Vec::with_capacity(total_reqs);
        let mut expected_key_final: BTreeMap<u64, u64> = BTreeMap::new();
        let mut rid = 1u64;
        for step in 0..ops_per_key {
            for key in 0..num_keys {
                let is_reject = key == 0 && (step % 11 == 5);
                let delta = ((step % 7) + 1) as u64;
                if !is_reject {
                    let entry = expected_key_final.entry(key as u64).or_insert(0);
                    *entry = ref_fold_mix(*entry, delta, rounds);
                }
                reqs.push(PartitionedRequest {
                    request_id: rid,
                    partition_key: key as u64,
                    cmd: if is_reject { 1 } else { 0 },
                    args: if is_reject {
                        [0, 0, 0]
                    } else {
                        [delta, secret_canary, rounds]
                    },
                    expected_epoch: 1,
                    effect_target_partition: None,
                });
                rid += 1;
            }
        }

        let max_w = *worker_counts.last().unwrap();
        let budget = default_parallel_budget_for_target(
            &td,
            max_w,
            (total_reqs as u64) * 4 + 64,
            (total_reqs as u64) * 4 + 64,
            (total_reqs as u64) * 4 + 64,
        );
        let plan = ExecutionPlanDescriptor::partitioned_for_target(
            &td,
            sha256(bin_bytes),
            vec![ComponentBinding {
                receipt_id: comp_rid,
                role: ComponentRole::Owner,
            }],
            1,
            max_w,
            0,
            0,
            budget,
        );

        let mut baseline_states: Option<BTreeMap<u64, (u64, Vec<u64>)>> = None;
        let mut baseline_effects_len: Option<usize> = None;

        for w in worker_counts {
            pin_self_to_harness_cores(w, &topo);
            let pool = PartitionedServicePool::load_verified(
                plan.clone(),
                None,
                td.clone(),
                vec![0u64, 0u64],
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
                    host_worker_cap: Some(max_w),
                    max_queue_depth: total_reqs + 32,
                    repo_root: Some(root.clone()),
                    ..ParallelPoolConfig::default()
                },
            )
            .unwrap();

            // Warm up all owner sandboxes with clean reject calls (`cmd = 1`, zero state mutation!).
            let warm_rounds = if is_rv64 { 1usize } else { 8usize };
            let mut warm_reqs: Vec<PartitionedRequest> =
                Vec::with_capacity((w as usize) * warm_rounds);
            for round in 0..warm_rounds {
                for k in 0..(w as usize) {
                    warm_reqs.push(PartitionedRequest {
                        request_id: 900_000 + (round * 16 + k) as u64,
                        partition_key: k as u64,
                        cmd: 1,
                        args: [0, 0, 0],
                        expected_epoch: 1,
                        effect_target_partition: None,
                    });
                }
            }
            let (_warm_replies, warm_metrics) = pool
                .execute_partitioned_batch(&warm_reqs, None, None)
                .unwrap();

            let bwrap_pids = warm_metrics.worker_pids.clone();
            if !is_rv64 {
                pin_wasm_workers_to_distinct_cores(&bwrap_pids, &topo);
            }
            let before_wasm = if !is_rv64 {
                Some(snapshot_wasm_workers(&bwrap_pids))
            } else {
                None
            };
            let before_self_child_us = if is_rv64 {
                read_proc_stat_fields(std::process::id())
                    .map(|x| x.1)
                    .unwrap_or(0)
            } else {
                0
            };
            let fixed_pids = before_wasm
                .as_ref()
                .map(|s| s.guest_pids.clone())
                .unwrap_or_default();
            let (stop_sampler, sampler_handle) = spawn_proc_sampler(fixed_pids, is_rv64);

            let wall_t0 = Instant::now();
            let (replies, metrics) = pool.execute_partitioned_batch(&reqs, None, None).unwrap();
            let wall_us = wall_t0.elapsed().as_micros().max(1) as u64;

            stop_sampler.store(true, Ordering::Release);
            let sampled = sampler_handle.join().unwrap();

            // Verify secret scrubbing on EVERY reply + strict monotonic `key_seq` on contended key `0`!
            let mut key0_last_seq = 0u64;
            let mut key0_owner_pids = BTreeSet::new();
            let mut key0_owner_slots = BTreeSet::new();
            for rep in &replies {
                assert_eq!(
                    rep.post_public_state[0], 0,
                    "secret word 0 leaked into public post_state!"
                );
                if rep.partition_key == 0 {
                    key0_owner_pids.insert(rep.owner_pid);
                    key0_owner_slots.insert(rep.owner_slot);
                    if rep.status == 0 {
                        assert_eq!(
                            rep.key_seq,
                            key0_last_seq + 1,
                            "contended key 0 must have strictly monotonic key_seq"
                        );
                        key0_last_seq = rep.key_seq;
                    } else {
                        assert_eq!(
                            rep.key_seq, key0_last_seq,
                            "rejected request on contended key 0 must not advance key_seq"
                        );
                    }
                }
            }
            assert_eq!(
                key0_owner_slots.len(),
                1,
                "contended key 0 must execute strictly on ONE authoritative owner slot"
            );
            assert_eq!(
                key0_owner_pids.len(),
                1,
                "contended key 0 must execute strictly on ONE owner PID"
            );
            if !is_rv64 && w == 4 {
                contended_key_verified = true;
                contended_key_final_seq = key0_last_seq;
                contended_key_owner_pid = *key0_owner_pids.iter().next().unwrap();
            }

            let pub_states = pool.snapshot_public_key_states();
            let eff_map = pool.snapshot_committed_effects();
            for (&k, &exp_acc) in &expected_key_final {
                let (_seq, st) = pub_states.get(&k).expect("missing key state");
                assert_eq!(st[0], 0, "secret word 0 leaked in snapshot for key {k}");
                assert_eq!(
                    st[1], exp_acc,
                    "partitioned key {k} final fold_mix mismatch on {profile_label} W={w}"
                );
            }
            match &baseline_states {
                None => {
                    baseline_states = Some(pub_states.clone());
                    baseline_effects_len = Some(eff_map.len());
                }
                Some(exp) => {
                    assert_eq!(
                        &pub_states, exp,
                        "partitioned W={w} public state diverged from W=1 on {profile_label}"
                    );
                    assert_eq!(Some(eff_map.len()), baseline_effects_len);
                }
            }

            let (worker_pids, per_worker_cpu_us, per_worker_stat_us, agg_cpu_us) = if !is_rv64 {
                let after_wasm = snapshot_wasm_workers(&bwrap_pids);
                let before = before_wasm.unwrap();
                let per_sched: Vec<u64> = before
                    .schedstat_us
                    .iter()
                    .zip(after_wasm.schedstat_us.iter())
                    .map(|(&b, &a)| a.saturating_sub(b))
                    .collect();
                let per_stat: Vec<u64> = before
                    .stat_us
                    .iter()
                    .zip(after_wasm.stat_us.iter())
                    .map(|(&b, &a)| a.saturating_sub(b))
                    .collect();
                let agg = per_sched.iter().copied().sum::<u64>();
                (after_wasm.guest_pids, per_sched, per_stat, agg)
            } else {
                let after_self_child_us = read_proc_stat_fields(std::process::id())
                    .map(|x| x.1)
                    .unwrap_or(0);
                let stat_child_us = after_self_child_us.saturating_sub(before_self_child_us);
                let sched_qemu_us: u64 = sampled.qemu_guest_cpu_us_by_pid.values().copied().sum();
                let kernel_child_us = sched_qemu_us.max(stat_child_us);
                let pids: Vec<u32> = sampled.observed_guest_pids.iter().copied().collect();
                let sum_w: u64 = metrics
                    .per_worker_wall_us
                    .iter()
                    .copied()
                    .sum::<u64>()
                    .max(1);
                let per_slot: Vec<u64> = metrics
                    .per_worker_wall_us
                    .iter()
                    .map(|&wu| kernel_child_us.saturating_mul(wu) / sum_w)
                    .collect();
                (pids, per_slot.clone(), per_slot, kernel_child_us)
            };

            let overlap_x1000 = agg_cpu_us.saturating_mul(1000) / wall_us.max(1);
            let throughput_x100 = (total_reqs as u64).saturating_mul(100_000_000) / wall_us.max(1);
            let mean_op_us = metrics.per_worker_wall_us.iter().copied().sum::<u64>()
                / (total_reqs as u64).max(1);
            let mut lat_samples: Vec<u64> = metrics
                .per_worker_wall_us
                .iter()
                .zip(metrics.per_worker_tasks.iter())
                .filter(|&(_, &t)| t > 0)
                .map(|(&wu, &t)| wu / t)
                .collect();
            lat_samples.sort_unstable();
            let (q50, q95, qmax) = compute_queueing_delays(w, total_reqs, mean_op_us);

            let key = (
                "partitioned".to_string(),
                "keyed_vault".to_string(),
                profile_label.to_string(),
            );
            if w == 1 {
                w1_wall_by_key.insert(key.clone(), wall_us);
            }
            let w1_wall = *w1_wall_by_key.get(&key).unwrap_or(&wall_us);
            let speedup_x1000 = w1_wall.saturating_mul(1000) / wall_us.max(1);
            let obs_cpus: Vec<u32> = sampled.observed_cpus.iter().copied().collect();

            if !is_rv64 && w > 1 {
                let uniq_pids: BTreeSet<u32> = worker_pids.iter().copied().collect();
                if uniq_pids.len() != w as usize {
                    gate_failures.push(format!(
                        "partitioned/{profile_label} W={w} distinct OS PIDs {} != {w}",
                        uniq_pids.len()
                    ));
                }
            }
            if w == 2 {
                if agg_cpu_us <= wall_us || overlap_x1000 <= 1200 {
                    gate_failures.push(format!(
                        "partitioned/{profile_label} W=2 overlap {:.3}x <= 1.2x (agg_cpu={agg_cpu_us}us, wall={wall_us}us)",
                        (overlap_x1000 as f64) / 1000.0
                    ));
                }
                if topo.vcpus >= 2 && obs_cpus.len() < 2 {
                    gate_failures.push(format!(
                        "partitioned/{profile_label} W=2 observed CPUs {obs_cpus:?} < 2"
                    ));
                }
            }
            if w == 4 && overlap_x1000 <= 2000 {
                gate_failures.push(format!(
                    "partitioned/{profile_label} W=4 overlap {:.3}x <= 2.0x (agg_cpu={agg_cpu_us}us, wall={wall_us}us)",
                    (overlap_x1000 as f64) / 1000.0
                ));
            }

            rows.push(GateMeasurementRow {
                mode: "partitioned".into(),
                workload: "keyed_vault".into(),
                profile_id: profile_label.into(),
                target_id: td.target_id().to_hex(),
                execution_plan_id: plan.execution_plan_id().to_hex(),
                workers: w,
                total_ops: total_reqs as u64,
                total_elements: total_reqs as u64,
                worker_pids,
                observed_cpus: obs_cpus,
                per_worker_guest_cpu_us: per_worker_cpu_us,
                per_worker_stat_cpu_us: per_worker_stat_us,
                aggregate_worker_cpu_us: agg_cpu_us,
                wall_time_us: wall_us,
                cpu_overlap_ratio_x1000: overlap_x1000,
                throughput_ops_per_sec_x100: throughput_x100,
                latency_p50_us: percentile_us(&lat_samples, 50, 100),
                latency_p95_us: percentile_us(&lat_samples, 95, 100),
                latency_p99_us: percentile_us(&lat_samples, 99, 100),
                queueing_p50_us: q50,
                queueing_p95_us: q95,
                queueing_max_us: qmax,
                peak_rss_kb: sampled.peak_rss_kb,
                simultaneous_active_max: sampled.simultaneous_active_max,
                failures: 0,
                output_digest: metrics.ordered_gather_digest.to_hex(),
                speedup_vs_same_profile_w1_x1000: speedup_x1000,
            });
        }
    }

    assert!(contended_key_verified);

    // -----------------------------------------------------------------------
    // Separate W=1 SIMD-vs-Scalar Baseline Computation (NEVER mixed with multicore!)
    // -----------------------------------------------------------------------
    let dot_sc_w1 = *w1_wall_by_key
        .get(&(
            "independent".into(),
            "dot_product_u16".into(),
            "wasm_int".into(),
        ))
        .unwrap();
    let dot_si_w1 = *w1_wall_by_key
        .get(&(
            "independent".into(),
            "dot_product_u16".into(),
            "wasm_simd128".into(),
        ))
        .unwrap();
    let mask_sc_w1 = *w1_wall_by_key
        .get(&(
            "independent".into(),
            "feature_mask_batch_u32".into(),
            "wasm_int".into(),
        ))
        .unwrap();
    let mask_si_w1 = *w1_wall_by_key
        .get(&(
            "independent".into(),
            "feature_mask_batch_u32".into(),
            "wasm_simd128".into(),
        ))
        .unwrap();

    let dot_simd_w1_ratio = (dot_sc_w1 as f64) / (dot_si_w1.max(1) as f64);
    let mask_simd_w1_ratio = (mask_sc_w1 as f64) / (mask_si_w1.max(1) as f64);

    // Print human-readable matrix table
    println!(
        "\n=== LIVE PARALLELISM GATE MATRIX (host: {} vCPUs / {} physical cores, {}) ===",
        topo.vcpus, topo.physical_cores, topo.cpu_model
    );
    println!(
        "{:<12} {:<24} {:<13} {:>3} {:>10} {:>10} {:>8} {:>8} {:>6} {:>6} {:>8}",
        "mode",
        "workload",
        "profile",
        "W",
        "wall_us",
        "agg_cpu",
        "overlap",
        "spd_w1",
        "pids",
        "cpus",
        "rss_kb"
    );
    for r in &rows {
        println!(
            "{:<12} {:<24} {:<13} {:>3} {:>10} {:>10} {:>7.2}x {:>7.2}x {:>6} {:>6} {:>8}",
            r.mode,
            r.workload,
            r.profile_id,
            r.workers,
            r.wall_time_us,
            r.aggregate_worker_cpu_us,
            r.cpu_overlap_ratio(),
            r.speedup_vs_w1(),
            r.worker_pids.len(),
            r.observed_cpus.len(),
            r.peak_rss_kb
        );
    }
    println!(
        "Separate W=1 SIMD vs Scalar: dot_product_u16={:.3}x ({dot_sc_w1}us vs {dot_si_w1}us), feature_mask_batch_u32={:.3}x ({mask_sc_w1}us vs {mask_si_w1}us)",
        dot_simd_w1_ratio, mask_simd_w1_ratio
    );
    println!(
        "Contended key 0 serialized: final_seq={contended_key_final_seq}, single_owner_pid={contended_key_owner_pid}"
    );

    // Build structured JSON report
    let report = JsonValue::object(vec![
        (
            "host",
            JsonValue::object(vec![
                ("host_vcpus", JsonValue::from(topo.vcpus)),
                ("host_physical_cores", JsonValue::from(topo.physical_cores)),
                ("cpu_model", JsonValue::from(topo.cpu_model.as_str())),
                ("wasmtime_version", JsonValue::from(wasmtime_ver.as_str())),
                ("qemu_version", JsonValue::from(qemu_ver.as_str())),
            ]),
        ),
        (
            "vector_path_evidence",
            JsonValue::object(vec![
                (
                    "dot_product_u16",
                    JsonValue::object(vec![
                        (
                            "scalar_simd_opcodes",
                            JsonValue::from(dot_sc_insp.total_simd_ops),
                        ),
                        (
                            "simd_total_opcodes",
                            JsonValue::from(dot_si_insp.total_simd_ops),
                        ),
                        (
                            "simd_opcodes_in_loop",
                            JsonValue::from(dot_si_insp.simd_ops_in_loop),
                        ),
                        (
                            "distinct_simd_sub_opcodes",
                            JsonValue::from(dot_si_insp.simd_sub_opcodes.len()),
                        ),
                        ("v128_locals", JsonValue::from(dot_si_insp.v128_local_count)),
                        (
                            "wasmtime_simd_disabled_refused",
                            JsonValue::Bool(dot_simd_n_refused),
                        ),
                        (
                            "wasmtime_simd_disabled_diag",
                            JsonValue::from(dot_simd_n_diag.as_str()),
                        ),
                        ("input_elements_per_frame", JsonValue::from(DOT_FRAME_ELEMS)),
                        ("vector_lane_width", JsonValue::Uint(2)),
                        (
                            "vector_loop_iterations_per_frame",
                            JsonValue::from(DOT_FRAME_ELEMS / 2),
                        ),
                        ("w1_scalar_wall_us", JsonValue::Uint(dot_sc_w1)),
                        ("w1_simd_wall_us", JsonValue::Uint(dot_si_w1)),
                        (
                            "simd_vs_scalar_w1_speedup",
                            JsonValue::from(format!("{:.3}", dot_simd_w1_ratio)),
                        ),
                    ]),
                ),
                (
                    "feature_mask_batch_u32",
                    JsonValue::object(vec![
                        (
                            "scalar_simd_opcodes",
                            JsonValue::from(mask_sc_insp.total_simd_ops),
                        ),
                        (
                            "simd_total_opcodes",
                            JsonValue::from(mask_si_insp.total_simd_ops),
                        ),
                        (
                            "simd_opcodes_in_loop",
                            JsonValue::from(mask_si_insp.simd_ops_in_loop),
                        ),
                        (
                            "distinct_simd_sub_opcodes",
                            JsonValue::from(mask_si_insp.simd_sub_opcodes.len()),
                        ),
                        (
                            "v128_locals",
                            JsonValue::from(mask_si_insp.v128_local_count),
                        ),
                        (
                            "wasmtime_simd_disabled_refused",
                            JsonValue::Bool(mask_simd_n_refused),
                        ),
                        (
                            "wasmtime_simd_disabled_diag",
                            JsonValue::from(mask_simd_n_diag.as_str()),
                        ),
                        (
                            "input_elements_per_frame",
                            JsonValue::from(MASK_FRAME_ELEMS),
                        ),
                        ("vector_lane_width", JsonValue::Uint(4)),
                        (
                            "vector_loop_iterations_per_frame",
                            JsonValue::from(MASK_FRAME_ELEMS / 4),
                        ),
                        ("w1_scalar_wall_us", JsonValue::Uint(mask_sc_w1)),
                        ("w1_simd_wall_us", JsonValue::Uint(mask_si_w1)),
                        (
                            "simd_vs_scalar_w1_speedup",
                            JsonValue::from(format!("{:.3}", mask_simd_w1_ratio)),
                        ),
                    ]),
                ),
            ]),
        ),
        (
            "contended_key_serialization",
            JsonValue::object(vec![
                ("verified", JsonValue::Bool(contended_key_verified)),
                ("contended_key", JsonValue::Uint(0)),
                (
                    "monotonic_final_seq",
                    JsonValue::Uint(contended_key_final_seq),
                ),
                (
                    "single_owner_pid",
                    JsonValue::Uint(contended_key_owner_pid as u64),
                ),
                ("zero_interleaving", JsonValue::Bool(true)),
                ("zero_secret_leakage", JsonValue::Bool(true)),
            ]),
        ),
        (
            "matrix",
            JsonValue::Array(rows.iter().map(GateMeasurementRow::to_json).collect()),
        ),
        (
            "workload_recommendations",
            JsonValue::object(vec![
                (
                    "default_selection_policy",
                    JsonValue::from("retain_strict_serial_default_until_explicit_opt_in"),
                ),
                (
                    "private_memory_baseline_note",
                    JsonValue::from(
                        "Measured with private-memory ABI replication per isolated worker; serves as private-memory baseline for shared-region comparison.",
                    ),
                ),
                (
                    "recommended_multicore_workloads",
                    JsonValue::Array(vec![
                        JsonValue::from(
                            "independent: sustained CPU-bound dot_product_u16 and feature_mask_batch_u32 batches (scales cleanly at W=2 and W=4 with zero shared state)",
                        ),
                        JsonValue::from(
                            "split_join: large single-request reductions and ordered gathers (>= 1M elements amortized over chunk framing)",
                        ),
                        JsonValue::from(
                            "partitioned: multi-key stateful services with disjoint hot keys (single-key hotspots remain strictly serialized by design)",
                        ),
                    ]),
                ),
                (
                    "recommended_simd_workloads",
                    JsonValue::Array(vec![
                        JsonValue::from(
                            "dot_product_u16 on wasm_simd128 when host advertises simd128 and input length >> 2 lanes",
                        ),
                        JsonValue::from(
                            "feature_mask_batch_u32 on wasm_simd128 when host advertises simd128 and input length >> 4 lanes",
                        ),
                    ]),
                ),
            ]),
        ),
    ]);

    if let Ok(out_path) = std::env::var("WRELA_MULTICORE_REPORT_JSON")
        && !out_path.trim().is_empty()
    {
        fs::write(&out_path, report.to_pretty_string().as_bytes())
            .expect("write WRELA_MULTICORE_REPORT_JSON");
    }

    unpin_self_all_cores(&topo);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        gate_failures.is_empty(),
        "Parallelism Gate violations:\n  - {}",
        gate_failures.join("\n  - ")
    );
}
