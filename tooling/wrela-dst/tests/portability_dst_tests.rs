//! Real end-to-end 1,000-tick multi-target Cluster DST integration tests (zero mocks!).
//!
//! Exercises:
//! 1. Verified `rv64im` binary for >= 1,000 ticks (`rv64_executions > 0`, `safety_violations == 0`,
//!    bit-identical `trace_digest` across repeated runs with the same seed).
//! 2. Verified `wasm_int` binary via isolated `WasmRunner` (`bwrap` + `seccomp-bpf` + `wasmtime`
//!    and `.cas/`-verified `frame_adapter.wasm`) for >= 1,000 ticks (`wasm_executions > 0`,
//!    `safety_violations == 0`, bit-identical `trace_digest` across repeated runs).
//! 3. Mixed cross-target `rv64im <-> wasm_int` hot-swap replacement for >= 1,000 ticks
//!    (`rv64_executions > 0 && wasm_executions > 0 && target_swaps > 0`,
//!    `rejected_swaps > 0`, `pending_effects_recovered > 0`, `safety_violations == 0`,
//!    and exact matching `behavior_projection_sha256` vs single-target RV64 and Wasm runs!).
//! 4. Labeled negative unverified/tampered fixture caught fail-closed without installing
//!    any unverified binary into `.cas/` or running it under `--require-verified-binary`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    atomic_write, classify_rv64_niche, classify_wasm_adapter_niche, classify_wasm_niche,
};
use wrela_admit::elf::{Rv64ElfProfile, encode_program_bytes};
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::sha256 as admit_sha256;
use wrela_dst::{
    ClusterDstConfig, ClusterNodeBackend, ClusterTargetMode, ClusterTxProfile, ConsistencyModel,
    Rv64TargetCandidate, VerifiedClusterBackendOptions, WasmTargetCandidate,
    build_verified_cluster_backend_with_options, cmd_dst, run_cluster_dst,
    verify_negative_candidate_fixture,
};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_serve_core::{
    BuiltinReprCodec, DEFAULT_PINNED_ADAPTER_SHA256, RepresentationCodec, WasmLaunchConfig,
};
use wrela_spec::check_bytes;

const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");
const RET: u32 = 0x0000_8067;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_portability_dst_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn real_adapter_bytes() -> Vec<u8> {
    let p = repo_root()
        .join("cas_seed")
        .join("targets")
        .join("wasm")
        .join("adapter")
        .join("frame_adapter.wasm");
    let bytes = fs::read(&p).expect("frame_adapter.wasm must exist in repo");
    assert_eq!(admit_sha256(&bytes).to_hex(), DEFAULT_PINNED_ADAPTER_SHA256);
    bytes
}

fn enc_addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}
fn enc_slli(rd: u32, rs1: u32, shamt: u32) -> u32 {
    ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x13
}
fn enc_ld(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | (0x3 << 12) | ((rd & 0x1f) << 7) | 0x03
}
fn enc_sd(rs1: u32, rs2: u32, imm: i32) -> u32 {
    let u = (imm as u32) & 0x0fff;
    let hi = (u >> 5) & 0x7f;
    let lo = u & 0x1f;
    (hi << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x3 << 12) | (lo << 7) | 0x23
}
fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
fn enc_sub(rd: u32, rs1: u32, rs2: u32) -> u32 {
    (0x20 << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
fn enc_b(funct3: u32, rs1: u32, rs2: u32, off: i32) -> u32 {
    let u = off as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}

struct MiniAsm {
    words: Vec<u32>,
    labels: BTreeMap<String, usize>,
    fixups: Vec<(usize, u32, u32, u32, String)>,
}
impl MiniAsm {
    fn new() -> Self {
        Self {
            words: Vec::new(),
            labels: BTreeMap::new(),
            fixups: Vec::new(),
        }
    }
    fn label(&mut self, name: &str) {
        self.labels.insert(name.to_string(), self.words.len());
    }
    fn emit(&mut self, w: u32) {
        self.words.push(w);
    }
    fn branch(&mut self, funct3: u32, rs1: u32, rs2: u32, target: &str) {
        let idx = self.words.len();
        self.words.push(0);
        self.fixups
            .push((idx, funct3, rs1, rs2, target.to_string()));
    }
    fn assemble(mut self) -> Vec<u32> {
        for (idx, funct3, rs1, rs2, target) in self.fixups {
            let dst = *self.labels.get(&target).expect("missing branch label");
            let off = ((dst as i32) - (idx as i32)) * 4;
            self.words[idx] = enc_b(funct3, rs1, rs2, off);
        }
        self.words
    }
}

/// Real 4-account conservative transfer machine on RV64IM matching `WASM_LEDGER_MACHINE_BYTES`
/// bit-for-bit on every input (including guards, overflow check, reply, and declared `audit` effect).
fn build_ledger_rv64_words() -> Vec<u32> {
    let mut a = MiniAsm::new();
    for i in 0..4 {
        a.emit(enc_ld(5, 10, i * 8));
        a.emit(enc_sd(16, 5, i * 8));
    }
    a.branch(0x1, 12, 0, "reject");
    a.emit(enc_addi(28, 0, 4));
    a.branch(0x7, 13, 28, "reject");
    a.branch(0x7, 14, 28, "reject");
    a.branch(0x0, 13, 14, "reject");
    a.branch(0x0, 15, 0, "reject");
    a.emit(enc_slli(5, 13, 3));
    a.emit(enc_add(6, 16, 5));
    a.emit(enc_ld(7, 6, 0));
    a.branch(0x6, 7, 15, "reject");
    a.emit(enc_slli(29, 14, 3));
    a.emit(enc_add(30, 16, 29));
    a.emit(enc_ld(31, 30, 0));
    a.emit(enc_add(27, 31, 15));
    a.branch(0x6, 27, 31, "reject"); // overflow check: new_dst < old_dst
    a.emit(enc_sub(7, 7, 15));
    a.emit(enc_sd(6, 7, 0));
    a.emit(enc_sd(30, 27, 0));
    a.emit(enc_sd(17, 0, 0));
    a.emit(enc_sd(17, 14, 8));
    a.emit(enc_sd(17, 27, 16));
    a.emit(enc_sd(17, 15, 24));
    a.emit(enc_addi(10, 0, 0));
    a.emit(enc_addi(11, 27, 0));
    a.emit(enc_addi(12, 0, 1));
    a.emit(RET);

    a.label("reject");
    a.emit(enc_addi(10, 0, 1));
    a.emit(enc_addi(11, 0, 0));
    a.emit(enc_addi(12, 0, 0));
    a.emit(RET);
    a.assemble()
}

/// Real import-free 36-page Wasm 4-account conservative ledger machine (`wasm-validate` clean),
/// exact semantic twin of `build_ledger_rv64_words()`.
const WASM_LEDGER_MACHINE_BYTES: &[u8] = &[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01,
    0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d,
    0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66,
    0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0x86, 0x02, 0x01, 0x83, 0x02, 0x03, 0x04, 0x7e, 0x02,
    0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01,
    0x41, 0x20, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00,
    0x21, 0x02, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x90, 0xc0, 0x00, 0x29,
    0x03, 0x00, 0x21, 0x04, 0x41, 0x98, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x20, 0x02, 0x42,
    0x00, 0x52, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x03, 0x42, 0x04, 0x5a, 0x04, 0x40, 0x41,
    0x7d, 0x0f, 0x0b, 0x20, 0x04, 0x42, 0x04, 0x5a, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x03,
    0x20, 0x04, 0x51, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x05, 0x50, 0x04, 0x40, 0x41, 0x7d,
    0x0f, 0x0b, 0x41, 0x80, 0x20, 0x20, 0x03, 0xa7, 0x41, 0x03, 0x74, 0x6a, 0x21, 0x06, 0x41, 0x80,
    0x20, 0x20, 0x04, 0xa7, 0x41, 0x03, 0x74, 0x6a, 0x21, 0x07, 0x20, 0x06, 0x29, 0x03, 0x00, 0x21,
    0x08, 0x20, 0x08, 0x20, 0x05, 0x54, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x07, 0x29, 0x03,
    0x00, 0x21, 0x09, 0x20, 0x09, 0x20, 0x05, 0x7c, 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x09, 0x54, 0x04,
    0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x06, 0x20, 0x08, 0x20, 0x05, 0x7d, 0x37, 0x03, 0x00, 0x20,
    0x07, 0x20, 0x0a, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x0a, 0x37, 0x03, 0x00,
    0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20,
    0x04, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x0a, 0x37, 0x03, 0x00, 0x41, 0x98,
    0xc0, 0x81, 0x01, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0b,
];

const DUAL_TARGET_LEDGER_SPEC: &str = r#"
machine dual_target_cluster_ledger {
  state durable bal : Array<U64>[4] = [100, 100, 100, 100]
  effect audit(dst : U64, bal_dst : U64, amt : U64)
  invariant sum(i in 0..4: bal[i]) == 400

  on transfer(src : U64, dst : U64, amt : U64) -> Result<U64, Reject> {
    require src < 4
    require dst < 4
    require src != dst
    require amt > 0
    require amt <= bal[src]
    next bal[src] = bal[src] - amt
    next bal[dst] = bal[dst] + amt
    emit audit(dst, bal[dst], amt)
    reply ok(bal[dst])
  }
}

deploy dual_target_cluster_ledger {
  budget steps <= 256
  budget effects <= 4
}
"#;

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

fn wasm_target_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
    ]
}

fn write_cas_obj(cas: &CasStore, bytes: &[u8]) -> wrela_admit::sha256::Digest {
    let d = admit_sha256(bytes);
    atomic_write(&cas.object_path(d), bytes).unwrap();
    d
}

fn write_cas_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target_digest: wrela_admit::sha256::Digest,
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

fn install_verified_adapter(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    adapter_bytes: &[u8],
) -> wrela_admit::sha256::Digest {
    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();
    let ch_d = write_cas_obj(cas, b"adapter_challenge_export");
    let pr_d = write_cas_obj(cas, b"adapter_proof_export");
    let bin_d = write_cas_obj(cas, adapter_bytes);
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
            classify_wasm_adapter_niche(adapter_bytes),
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

fn install_dual_target_ledger_cas(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    checked: &wrela_spec::CheckedSpec,
) -> (wrela_admit::sha256::Digest, wrela_admit::sha256::Digest) {
    let bid = to_admit_behavior_id(checked.behavior_id);
    let did = to_admit_deploy_id(checked.deploy_id);
    install_verified_adapter(cas, root, kid, &real_adapter_bytes());

    let rv64_words = build_ledger_rv64_words();
    let rv64_bin = encode_program_bytes(&rv64_words);
    let spec_d = write_cas_obj(cas, DUAL_TARGET_LEDGER_SPEC.as_bytes());
    let rv64_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::rv64im_default(),
            admit_sha256(&rv64_bin),
            rv64_bin.len() as u64,
            4,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(spec_d),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 128, 0, 32, 0, 16, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(&rv64_words, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, &rv64_bin);
    write_cas_obj(cas, &rv64_rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(rv64_rcpt.receipt_id),
        rv64_rcpt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();

    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();
    let wasm_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::wasm_int_default(),
            admit_sha256(WASM_LEDGER_MACHINE_BYTES),
            WASM_LEDGER_MACHINE_BYTES.len() as u64,
            4,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            Some(spec_d),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 160, 0, 32, 0, 16, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_niche(
                WASM_LEDGER_MACHINE_BYTES,
                false,
                CompositionStyle::Standalone,
            ),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, WASM_LEDGER_MACHINE_BYTES);
    write_cas_obj(cas, &wasm_rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(wasm_rcpt.receipt_id),
        wasm_rcpt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();

    // Register both targets in Archive and CandidateIndex.
    let lock = cas.lock_exclusive().unwrap();
    let mut arch = cas
        .read_archive_with_lock(&lock, bid)
        .unwrap()
        .map(|(_, a)| a)
        .unwrap_or_default();
    drop(lock);
    arch.record(
        rv64_rcpt.body.niche,
        rv64_rcpt.body.to_candidate_metrics(rv64_rcpt.receipt_id),
    );
    arch.record(
        wasm_rcpt.body.niche,
        wasm_rcpt.body.to_candidate_metrics(wasm_rcpt.receipt_id),
    );
    let ab = write_cas_obj(cas, &arch.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Archive(bid),
        ab,
        kid,
        TargetConeId::empty(),
        "archive dual target ledger",
    );

    let mut idx = CandidateIndex::new(bid);
    let e_rv64 = rv64_rcpt
        .body
        .to_candidate_index_entry(rv64_rcpt.receipt_id)
        .unwrap();
    let e_wasm = wasm_rcpt
        .body
        .to_candidate_index_entry(wasm_rcpt.receipt_id)
        .unwrap();
    idx.insert_candidate(e_rv64.clone());
    idx.set_active(&e_rv64);
    idx.insert_candidate(e_wasm.clone());
    idx.set_active(&e_wasm);
    let ib = write_cas_obj(cas, &idx.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Candidates(bid),
        ib,
        kid,
        TargetConeId::empty(),
        "install dual target ledger candidates",
    );
    (rv64_rcpt.receipt_id, wasm_rcpt.receipt_id)
}

#[test]
fn thousand_tick_verified_rv64_wasm_and_mixed_cluster_dst_equivalence_and_determinism() {
    let root = repo_root();
    let dir = fresh_temp_dir("1000_tick_dual");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let checked = check_bytes(DUAL_TARGET_LEDGER_SPEC.as_bytes(), DEFAULTS).unwrap();
    let (rv64_rid, wasm_rid) = install_dual_target_ledger_cas(&cas, &root, kid, &checked);

    let spec_path = dir.join("dual_target_cluster_ledger.wrela");
    fs::write(&spec_path, DUAL_TARGET_LEDGER_SPEC).unwrap();

    let seed = 0x2026_7777u64;
    let base_opts = |mode: ClusterTargetMode| VerifiedClusterBackendOptions {
        target_mode: mode,
        pinned_receipt: match mode {
            ClusterTargetMode::Rv64Im | ClusterTargetMode::Mixed => Some(rv64_rid),
            ClusterTargetMode::WasmInt => Some(wasm_rid),
            ClusterTargetMode::Auto => None,
        },
        swap_receipt: if mode == ClusterTargetMode::Mixed {
            Some(wasm_rid)
        } else {
            None
        },
        swap_interval_commits: 4,
        repo_root: Some(root.clone()),
        ..VerifiedClusterBackendOptions::default()
    };

    let make_cfg = |mode: ClusterTargetMode| ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 1000,
        seed,
        partition_rate: 15,
        drop_rate: 10,
        dup_rate: 10,
        reorder_rate: 20,
        crash_rate: 10,
        clock_skew_ms: 40,
        byzantine_rate: 35,
        consistency: ConsistencyModel::Linearizable,
        backend: build_verified_cluster_backend_with_options(
            checked.clone(),
            &cas,
            kid,
            &base_opts(mode),
        )
        .unwrap(),
    };

    // 1. Real 1,000-tick RV64IM verified Cluster DST (2 repeated runs -> bit-identical trace!).
    let rv64_cfg = make_cfg(ClusterTargetMode::Rv64Im);
    let rv64_1 = run_cluster_dst(&rv64_cfg).expect("1000-tick RV64IM cluster DST run 1");
    let rv64_2 = run_cluster_dst(&rv64_cfg).expect("1000-tick RV64IM cluster DST run 2");
    assert_eq!(rv64_1, rv64_2, "RV64IM 1000-tick run must be deterministic");
    assert_eq!(rv64_1.trace_digest, rv64_2.trace_digest);
    assert_eq!(rv64_1.safety_violations, 0);
    assert!(rv64_1.rv64_executions > 0);
    assert_eq!(rv64_1.wasm_executions, 0);
    assert!(rv64_1.trace_events > 0 && rv64_1.trace_bytes > 0);

    // 2. Real 1,000-tick isolated Wasm (`wasm_int`) verified Cluster DST (2 repeated runs!).
    let wasm_cfg = make_cfg(ClusterTargetMode::WasmInt);
    let wasm_1 = run_cluster_dst(&wasm_cfg).expect("1000-tick Wasm cluster DST run 1");
    let wasm_2 = run_cluster_dst(&wasm_cfg).expect("1000-tick Wasm cluster DST run 2");
    assert_eq!(wasm_1, wasm_2, "Wasm 1000-tick run must be deterministic");
    assert_eq!(wasm_1.trace_digest, wasm_2.trace_digest);
    assert_eq!(wasm_1.safety_violations, 0);
    assert_eq!(wasm_1.rv64_executions, 0);
    assert!(wasm_1.wasm_executions > 0);

    // 3. Real 1,000-tick Mixed cross-target (`rv64im <-> wasm_int`) hot-swap Cluster DST!
    let mixed_cfg = make_cfg(ClusterTargetMode::Mixed);
    let mixed_1 = run_cluster_dst(&mixed_cfg).expect("1000-tick Mixed cluster DST run 1");
    let mixed_2 = run_cluster_dst(&mixed_cfg).expect("1000-tick Mixed cluster DST run 2");
    assert_eq!(
        mixed_1, mixed_2,
        "Mixed 1000-tick run must be deterministic"
    );
    assert_eq!(mixed_1.trace_digest, mixed_2.trace_digest);
    assert_eq!(mixed_1.safety_violations, 0);
    assert!(
        mixed_1.rv64_executions > 0 && mixed_1.wasm_executions > 0,
        "mixed run must execute both RV64 and Wasm (rv64={}, wasm={})",
        mixed_1.rv64_executions,
        mixed_1.wasm_executions
    );
    assert!(
        mixed_1.target_swaps > 0,
        "mixed run must perform cross-target checkpoint swaps"
    );
    assert!(
        mixed_1.rejected_swaps > 0,
        "mixed run must exercise fail-closed rejected swap probes"
    );
    assert!(
        mixed_1.pending_effects_recovered > 0,
        "mixed run must recover carried-over pending effects across swaps"
    );

    // 4. Projected deterministic public behavior MUST match EXACTLY across RV64-only,
    //    Wasm-only, and Mixed RV64<->Wasm hot-swap runs for identical seeded inputs!
    assert_eq!(
        rv64_1.behavior_projection_sha256, wasm_1.behavior_projection_sha256,
        "RV64-only and Wasm-only 1000-tick runs must produce identical projected behavior"
    );
    assert_eq!(
        rv64_1.behavior_projection_sha256, mixed_1.behavior_projection_sha256,
        "Mixed cross-target 1000-tick run must produce identical projected behavior to single-target runs"
    );

    // Print structured evidence summary for audit logs (`cargo test -- --nocapture`).
    eprintln!("PORTABILITY-DST-RV64:  {}", rv64_1.format_summary().trim());
    eprintln!("PORTABILITY-DST-WASM:  {}", wasm_1.format_summary().trim());
    eprintln!("PORTABILITY-DST-MIXED: {}", mixed_1.format_summary().trim());

    // 5. CLI smoke for `--require-verified-binary --target wasm_int` and `--target mixed`!
    let cli_mixed_args: Vec<String> = vec![
        "--cluster",
        "--require-verified-binary",
        "--spec",
        spec_path.to_str().unwrap(),
        "--target",
        "mixed",
        "--receipt",
        &rv64_rid.to_hex(),
        "--swap-receipt",
        &wasm_rid.to_hex(),
        "--swap-interval",
        "4",
        "--ticks",
        "200",
        "--seed",
        "99",
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_dst(&cli_mixed_args)
        .expect("CLI `wrela dst --cluster --require-verified-binary --target mixed`");

    // 6. Negative unverified/tampered fixture caught fail-closed without touching `.cas/`!
    let neg_path = dir.join("tampered_candidate.wasm");
    let mut bad_wasm = WASM_LEDGER_MACHINE_BYTES.to_vec();
    let last_idx = bad_wasm.len() - 1;
    bad_wasm[last_idx] ^= 0xff;
    fs::write(&neg_path, &bad_wasm).unwrap();

    let neg_rep = verify_negative_candidate_fixture(
        &neg_path,
        to_admit_behavior_id(checked.behavior_id),
        &cas,
        kid,
        Some(&root),
    )
    .expect("negative unverified fixture must be rejected fail-closed");
    assert!(neg_rep.rejected_fail_closed);
    assert!(neg_rep.cas_unmodified);

    // Also verify CLI `--negative-fixture` passes cleanly on the tampered binary!
    let cli_neg_args: Vec<String> = vec![
        "--cluster",
        "--require-verified-binary",
        "--spec",
        spec_path.to_str().unwrap(),
        "--negative-fixture",
        neg_path.to_str().unwrap(),
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    cmd_dst(&cli_neg_args).expect("CLI `--negative-fixture` must confirm fail-closed rejection");

    // And confirming a real verified binary passed as `--negative-fixture` fails the negative check!
    let good_wasm_path = dir.join("verified_good.wasm");
    fs::write(&good_wasm_path, WASM_LEDGER_MACHINE_BYTES).unwrap();
    assert!(
        verify_negative_candidate_fixture(
            &good_wasm_path,
            to_admit_behavior_id(checked.behavior_id),
            &cas,
            kid,
            Some(&root),
        )
        .is_err(),
        "passing an actually verified binary as --negative-fixture must error"
    );

    let _ = fs::remove_dir_all(&dir);
}

const WASM_SORTED_SEATS_BYTES: &[u8] = &[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01,
    0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d,
    0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66,
    0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0xf4, 0x01, 0x01, 0xf1, 0x01, 0x03, 0x02, 0x7e, 0x03,
    0x7f, 0x01, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01,
    0x41, 0x20, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00,
    0x21, 0x02, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x20, 0x02, 0x42, 0x00, 0x52,
    0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x03, 0x42, 0xc0, 0x00, 0x5a, 0x04, 0x40, 0x41, 0x7d,
    0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0xa7, 0x21, 0x04, 0x20, 0x04, 0x41, 0xc0, 0x00,
    0x4f, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x41, 0x00, 0x21, 0x05, 0x02, 0x40, 0x03, 0x40, 0x20,
    0x05, 0x20, 0x04, 0x4f, 0x0d, 0x01, 0x41, 0x88, 0x20, 0x20, 0x05, 0x41, 0x03, 0x74, 0x6a, 0x29,
    0x03, 0x00, 0x21, 0x07, 0x20, 0x07, 0x20, 0x03, 0x51, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20,
    0x07, 0x20, 0x03, 0x56, 0x0d, 0x01, 0x20, 0x05, 0x41, 0x01, 0x6a, 0x21, 0x05, 0x0c, 0x00, 0x0b,
    0x0b, 0x20, 0x04, 0x21, 0x06, 0x02, 0x40, 0x03, 0x40, 0x20, 0x06, 0x20, 0x05, 0x4d, 0x0d, 0x01,
    0x41, 0x88, 0x20, 0x20, 0x06, 0x41, 0x03, 0x74, 0x6a, 0x41, 0x88, 0x20, 0x20, 0x06, 0x41, 0x01,
    0x6b, 0x41, 0x03, 0x74, 0x6a, 0x29, 0x03, 0x00, 0x37, 0x03, 0x00, 0x20, 0x06, 0x41, 0x01, 0x6b,
    0x21, 0x06, 0x0c, 0x00, 0x0b, 0x0b, 0x41, 0x88, 0x20, 0x20, 0x05, 0x41, 0x03, 0x74, 0x6a, 0x20,
    0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0x20, 0x20, 0x04, 0x41, 0x01, 0x6a, 0xad, 0x37, 0x03, 0x00,
    0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0b,
];

const WASM_EPHEMERAL_LEDGER_BYTES: &[u8] = &[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01,
    0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d,
    0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66,
    0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0x95, 0x02, 0x01, 0x92, 0x02, 0x03, 0x04, 0x7e, 0x02,
    0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01,
    0x41, 0x20, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00,
    0x21, 0x02, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x90, 0xc0, 0x00, 0x29,
    0x03, 0x00, 0x21, 0x04, 0x41, 0x98, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x20, 0x02, 0x42,
    0x00, 0x52, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x03, 0x42, 0x04, 0x5a, 0x04, 0x40, 0x41,
    0x7d, 0x0f, 0x0b, 0x20, 0x04, 0x42, 0x04, 0x5a, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x03,
    0x20, 0x04, 0x51, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x05, 0x50, 0x04, 0x40, 0x41, 0x7d,
    0x0f, 0x0b, 0x41, 0x80, 0x20, 0x20, 0x03, 0xa7, 0x41, 0x03, 0x74, 0x6a, 0x21, 0x06, 0x41, 0x80,
    0x20, 0x20, 0x04, 0xa7, 0x41, 0x03, 0x74, 0x6a, 0x21, 0x07, 0x20, 0x06, 0x29, 0x03, 0x00, 0x21,
    0x08, 0x20, 0x08, 0x20, 0x05, 0x54, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x07, 0x29, 0x03,
    0x00, 0x21, 0x09, 0x20, 0x09, 0x20, 0x05, 0x7c, 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x09, 0x54, 0x04,
    0x40, 0x41, 0x7d, 0x0f, 0x0b, 0x20, 0x06, 0x20, 0x08, 0x20, 0x05, 0x7d, 0x37, 0x03, 0x00, 0x20,
    0x07, 0x20, 0x0a, 0x37, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x42,
    0x01, 0x7c, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x0a, 0x37, 0x03, 0x00, 0x41,
    0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x04,
    0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x0a, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0,
    0x81, 0x01, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0b,
];

fn enc_sll(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x33
}
fn enc_or(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x6 << 12) | ((rd & 0x1f) << 7) | 0x33
}
fn enc_and(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x7 << 12) | ((rd & 0x1f) << 7) | 0x33
}

/// 3-word RV64IM Bitset64 seat claim machine (`[mask, count, cap=64]`), exact semantic twin of
/// `WASM_SORTED_SEATS_BYTES` (65-word `SortedSet64`).
fn build_bitset_seats_rv64_words() -> Vec<u32> {
    let mut a = MiniAsm::new();
    for i in 0..3 {
        a.emit(enc_ld(5 + i as u32, 10, i * 8));
        a.emit(enc_sd(16, 5 + i as u32, i * 8));
    }
    a.branch(0x1, 12, 0, "reject");
    a.emit(enc_addi(28, 0, 64));
    a.branch(0x7, 13, 28, "reject");
    a.emit(enc_addi(29, 0, 1));
    a.emit(enc_sll(29, 29, 13));
    a.emit(enc_and(30, 5, 29));
    a.branch(0x1, 30, 0, "reject");
    a.emit(enc_or(5, 5, 29));
    a.emit(enc_addi(6, 6, 1));
    a.emit(enc_sd(16, 5, 0));
    a.emit(enc_sd(16, 6, 8));
    a.emit(enc_addi(10, 0, 0));
    a.emit(enc_addi(11, 13, 0));
    a.emit(enc_addi(12, 0, 0));
    a.emit(RET);

    a.label("reject");
    a.emit(enc_addi(10, 0, 1));
    a.emit(enc_addi(11, 0, 0));
    a.emit(enc_addi(12, 0, 0));
    a.emit(RET);
    a.assemble()
}

/// 5-word RV64IM ledger with 4 durable accounts + 1 ephemeral counter word (`state[4]`),
/// exact semantic twin of `WASM_EPHEMERAL_LEDGER_BYTES`.
fn build_ephemeral_ledger_rv64_words() -> Vec<u32> {
    let mut a = MiniAsm::new();
    for i in 0..5 {
        a.emit(enc_ld(5, 10, i * 8));
        a.emit(enc_sd(16, 5, i * 8));
    }
    a.branch(0x1, 12, 0, "reject");
    a.emit(enc_addi(28, 0, 4));
    a.branch(0x7, 13, 28, "reject");
    a.branch(0x7, 14, 28, "reject");
    a.branch(0x0, 13, 14, "reject");
    a.branch(0x0, 15, 0, "reject");
    a.emit(enc_slli(5, 13, 3));
    a.emit(enc_add(6, 16, 5));
    a.emit(enc_ld(7, 6, 0));
    a.branch(0x6, 7, 15, "reject");
    a.emit(enc_slli(29, 14, 3));
    a.emit(enc_add(30, 16, 29));
    a.emit(enc_ld(31, 30, 0));
    a.emit(enc_add(27, 31, 15));
    a.branch(0x6, 27, 31, "reject");
    a.emit(enc_sub(7, 7, 15));
    a.emit(enc_sd(6, 7, 0));
    a.emit(enc_sd(30, 27, 0));
    // Increment ephemeral word state[4] at offset 32
    a.emit(enc_ld(5, 16, 32));
    a.emit(enc_addi(5, 5, 1));
    a.emit(enc_sd(16, 5, 32));
    a.emit(enc_sd(17, 0, 0));
    a.emit(enc_sd(17, 14, 8));
    a.emit(enc_sd(17, 27, 16));
    a.emit(enc_sd(17, 15, 24));
    a.emit(enc_addi(10, 0, 0));
    a.emit(enc_addi(11, 27, 0));
    a.emit(enc_addi(12, 0, 1));
    a.emit(RET);

    a.label("reject");
    a.emit(enc_addi(10, 0, 1));
    a.emit(enc_addi(11, 0, 0));
    a.emit(enc_addi(12, 0, 0));
    a.emit(RET);
    a.assemble()
}

#[test]
fn causal_mixed_target_cross_repr_bitset_sorted_set_rematerialization_and_attribution() {
    let root = repo_root();
    let dir = fresh_temp_dir("causal_cross_repr");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());

    let bid = wrela_admit::sha256::BehaviorId::new(admit_sha256(b"causal_cross_repr_seats_bid"));
    let rv64_words = build_bitset_seats_rv64_words();
    let backend = ClusterNodeBackend::MixedVerifiedBackends {
        label: "seats_bitset_vs_sorted_set".into(),
        behavior_id: bid,
        rv64: Rv64TargetCandidate {
            receipt_id: admit_sha256(b"rv64_seats_rcpt"),
            target_id: TargetDescriptor::rv64im_default().target_id(),
            repr_codec: BuiltinReprCodec::Bitset64,
            profile: Rv64ElfProfile::Standard64k,
            words: rv64_words,
            allow_zkr: false,
            state_words: 3,
        },
        wasm: WasmTargetCandidate {
            receipt_id: admit_sha256(b"wasm_seats_rcpt"),
            target_id: TargetDescriptor::wasm_int_default().target_id(),
            repr_codec: BuiltinReprCodec::SortedSet64,
            wasm_bytes: WASM_SORTED_SEATS_BYTES.to_vec(),
            cas_root: cas.root().to_path_buf(),
            kernel_id: kid,
            repo_root: Some(root.clone()),
            wasm_policy: WasmLaunchConfig::default(),
            state_words: 65,
            canonical_handler_abi: false,
        },
        swap_interval_commits: 2,
        inject_interrupted_swap_rate: 50,
        init_state: vec![0, 0, 64],
        max_effects: 0,
        durable_mask: vec![true, true, true],
        checked: None,
        tx_profile: Some(ClusterTxProfile {
            handlers: vec![(0, vec!["seat".into()])],
            valid_effect_tags: std::collections::BTreeSet::new(),
            effect_names: Vec::new(),
        }),
        conserved_slice: None,
    };

    let cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 180,
        seed: 0x2026_C405,
        partition_rate: 25,
        drop_rate: 10,
        dup_rate: 10,
        reorder_rate: 25,
        crash_rate: 5,
        clock_skew_ms: 30,
        byzantine_rate: 30,
        consistency: ConsistencyModel::Causal,
        backend,
    };
    let report = run_cluster_dst(&cfg).expect("Causal cross-repr Bitset64<->SortedSet64 DST");
    assert_eq!(report.safety_violations, 0);
    assert!(
        report.causal_converged,
        "causal cross-repr replicas must converge"
    );
    assert!(
        report.rv64_executions > 0 && report.wasm_executions > 0,
        "both RV64 (Bitset64) and Wasm (SortedSet64) must execute (rv64={}, wasm={})",
        report.rv64_executions,
        report.wasm_executions
    );
    assert!(report.target_swaps > 0, "must perform cross-repr swaps");
    assert!(
        report.rejected_swaps > 0,
        "must verify fail-closed rejected swaps"
    );

    // Confirm every honest node holds a valid state in its representation AND projects to the
    // exact same canonical Set<Seat>!
    let mut expected_proj = None;
    for ns in report.node_summaries.iter().filter(|n| !n.is_byzantine) {
        let proj = match ns.final_state.len() {
            3 => BuiltinReprCodec::Bitset64
                .export_public(&ns.final_state)
                .unwrap(),
            65 => BuiltinReprCodec::SortedSet64
                .export_public(&ns.final_state)
                .unwrap(),
            other => panic!("unexpected state length {other} for node {}", ns.node_id),
        };
        if let Some(ref exp) = expected_proj {
            assert_eq!(
                &proj, exp,
                "canonical projection mismatch on node {}",
                ns.node_id
            );
        } else {
            expected_proj = Some(proj);
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mixed_target_linearizable_with_ephemeral_words_shadow_replay_parity() {
    let root = repo_root();
    let dir = fresh_temp_dir("mixed_ephemeral_parity");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());

    let bid = wrela_admit::sha256::BehaviorId::new(admit_sha256(b"mixed_ephemeral_ledger_bid"));
    let mut valid_effect_tags = std::collections::BTreeSet::new();
    valid_effect_tags.insert(0u64);
    let backend = ClusterNodeBackend::MixedVerifiedBackends {
        label: "ephemeral_dual_ledger".into(),
        behavior_id: bid,
        rv64: Rv64TargetCandidate {
            receipt_id: admit_sha256(b"rv64_eph_rcpt"),
            target_id: TargetDescriptor::rv64im_default().target_id(),
            repr_codec: BuiltinReprCodec::Direct,
            profile: Rv64ElfProfile::Standard64k,
            words: build_ephemeral_ledger_rv64_words(),
            allow_zkr: false,
            state_words: 5,
        },
        wasm: WasmTargetCandidate {
            receipt_id: admit_sha256(b"wasm_eph_rcpt"),
            target_id: TargetDescriptor::wasm_int_default().target_id(),
            repr_codec: BuiltinReprCodec::Direct,
            wasm_bytes: WASM_EPHEMERAL_LEDGER_BYTES.to_vec(),
            cas_root: cas.root().to_path_buf(),
            kernel_id: kid,
            repo_root: Some(root.clone()),
            wasm_policy: WasmLaunchConfig::default(),
            state_words: 5,
            canonical_handler_abi: false,
        },
        swap_interval_commits: 2,
        inject_interrupted_swap_rate: 50,
        init_state: vec![100, 100, 100, 100, 0],
        max_effects: 4,
        durable_mask: vec![true, true, true, true, false],
        checked: None,
        tx_profile: Some(ClusterTxProfile {
            handlers: vec![(0, vec!["src".into(), "dst".into(), "amt".into()])],
            valid_effect_tags,
            effect_names: vec!["audit".into()],
        }),
        conserved_slice: Some((0, 4)),
    };

    let cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 240,
        seed: 0x2026_E94E,
        partition_rate: 15,
        drop_rate: 10,
        dup_rate: 5,
        reorder_rate: 15,
        crash_rate: 10,
        clock_skew_ms: 25,
        byzantine_rate: 30,
        consistency: ConsistencyModel::Linearizable,
        backend,
    };
    let report = run_cluster_dst(&cfg).expect(
        "Mixed linearizable DST with ephemeral words must match shadow replay across swaps",
    );
    assert_eq!(report.safety_violations, 0);
    assert!(
        report.target_swaps > 0,
        "must perform swaps resetting ephemeral words"
    );
    assert!(report.rv64_executions > 0 && report.wasm_executions > 0);
    assert!(report.rejected_swaps > 0);

    let _ = fs::remove_dir_all(&dir);
}
