#![forbid(unsafe_code)]

//! Live end-to-end dual-target (`rv64im` + `wasm_int`) clock port, clock-fault matrix,
//! host migration, and 1,000-tick paired replay tests (zero mocks!).
//!
//! Exercises EVERY scenario required for verified time & temporal monitors:
//! 1. Identical samples (within stall bound -> `Satisfied`),
//! 2. Stalled time (exceeding stall bound -> `FailedEnvironmentAssumption`),
//! 3. Clock regression (`tick < last_tick` -> `FailedEnvironmentAssumption`),
//! 4. Clock skew (`delta > max_step_delta` -> `FailedEnvironmentAssumption`),
//! 5. Out-of-order replies,
//! 6. Duplicated replies (idempotent),
//! 7. Exact deadline boundary (`tick == deadline` satisfied vs `tick == deadline + 1` -> `ViolatedGuarantee`),
//! 8. Unrelated correlation IDs,
//! 9. Network partition,
//! 10. Kill/restart (outstanding deadlines & correlation keys preserved cleanly!),
//! 11. Host reboot (monotonic epoch increment, authority suspended until revalidation),
//! 12. Host migration (`rv64im -> wasm_int` via `CanonicalCheckpoint` preserving deadlines & keys!),
//! 13. Missing clock port (`MissingClock`),
//! 14. Operational corruption (`OperationalFault`), Pending eventuality (`PendingResponse`),
//! 15. Paired 1,000-tick deterministic replays on BOTH real verified `rv64im` AND `wasm_int`
//!     `.cas/` binaries with bit-identical projection digest, identical verdicts, bounded
//!     `O(active)` monitor memory at ticks 100/500/1,000, and measured clock persistence overhead!

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    atomic_write, classify_rv64_niche, classify_wasm_adapter_niche, classify_wasm_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{Digest, sha256 as admit_sha256};
use wrela_dst::{
    ClockFaultProfile, ClockReplayConfig, ClockReplayTarget, cmd_dst,
    run_host_migration_clock_replay, run_paired_dual_target_clock_replay,
    run_single_target_clock_replay, runtime_meta_from_checked_spec,
};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_serve_core::{
    ClockPolicy, DEFAULT_PINNED_ADAPTER_SHA256, TemporalOutcome, WasmLaunchConfig,
    local_wasm_engine_available,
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
        "wrela_clock_replay_{tag}_{}_{}",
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
    a.branch(0x6, 27, 31, "reject");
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
machine dual_target_clock_ledger {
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

deploy dual_target_clock_ledger {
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

fn write_cas_obj(cas: &CasStore, bytes: &[u8]) -> Digest {
    let d = admit_sha256(bytes);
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

fn install_dual_target_cas(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    checked: &wrela_spec::CheckedSpec,
) -> (Digest, Digest) {
    let bid = to_admit_behavior_id(checked.behavior_id);
    let did = to_admit_deploy_id(checked.deploy_id);
    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();

    // Install verified frame_adapter.wasm
    let adapter_bytes = real_adapter_bytes();
    let ch_d = write_cas_obj(cas, b"adapter_challenge_export");
    let pr_d = write_cas_obj(cas, b"adapter_proof_export");
    let adp_d = write_cas_obj(cas, &adapter_bytes);
    let adp_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AdapterAdmission,
            None,
            None,
            TargetDescriptor::wasm_frame_adapter(),
            adp_d,
            adapter_bytes.len() as u64,
            0,
            kid,
            cone,
            mods.clone(),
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
    write_cas_obj(cas, &adp_rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(adp_rcpt.receipt_id),
        adp_rcpt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    write_cas_head(
        cas,
        &HeadSlot::Adapter(adp_d),
        adp_rcpt.receipt_id,
        kid,
        cone,
        "install verified adapter",
    );

    // Install verified RV64IM ledger binary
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

    // Install verified wasm_int ledger binary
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
        "archive dual target clock ledger",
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
    let idx_d = write_cas_obj(cas, &idx.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Candidates(bid),
        idx_d,
        kid,
        TargetConeId::empty(),
        "register dual-target clock ledger candidates",
    );

    (rv64_rcpt.receipt_id, wasm_rcpt.receipt_id)
}

#[test]
fn live_clock_fault_matrix_all_scenarios_and_five_verdicts_verified() {
    let root = repo_root();
    assert!(
        local_wasm_engine_available(&WasmLaunchConfig::default()),
        "wasmtime + bwrap required for live dual-target clock fault matrix"
    );
    let dir = fresh_temp_dir("fault_matrix");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let checked = check_bytes(DUAL_TARGET_LEDGER_SPEC.as_bytes(), DEFAULTS).unwrap();
    let (meta, manifest) = runtime_meta_from_checked_spec(&checked).unwrap();
    let (rv64_rcpt, wasm_rcpt) = install_dual_target_cas(&cas, &root, kid, &checked);

    let scenarios: &[(ClockFaultProfile, &str)] = &[
        (ClockFaultProfile::IdenticalSamples, "satisfied"),
        (
            ClockFaultProfile::StalledTime,
            "failed_environment_assumption",
        ),
        (
            ClockFaultProfile::ClockRegression,
            "failed_environment_assumption",
        ),
        (
            ClockFaultProfile::ClockSkew,
            "failed_environment_assumption",
        ),
        (ClockFaultProfile::OutOfOrderAndDuplicate, "satisfied"),
        (ClockFaultProfile::ExactDeadlineHit, "satisfied"),
        (ClockFaultProfile::ExactDeadlineMiss, "violated_guarantee"),
        (ClockFaultProfile::PendingEventuality, "pending_response"),
        (ClockFaultProfile::MissingClock, "missing_clock"),
        (
            ClockFaultProfile::OperationalCorruption,
            "operational_fault",
        ),
        (ClockFaultProfile::NetworkPartition, "satisfied"),
        (ClockFaultProfile::KillRestart, "satisfied"),
        (ClockFaultProfile::HostReboot, "satisfied"),
    ];

    for &(profile, expected_verdict) in scenarios {
        let cfg = ClockReplayConfig {
            ticks: 32,
            profile,
            init_state: Some(vec![100, 100, 100, 100]),
            ..ClockReplayConfig::default()
        };

        let rep = run_paired_dual_target_clock_replay(
            &meta,
            &manifest,
            &cas,
            kid,
            Some(rv64_rcpt),
            Some(wasm_rcpt),
            &cfg,
            &dir.join(profile.as_str()),
            &root,
            WasmLaunchConfig::default(),
        )
        .unwrap_or_else(|e| panic!("scenario '{}' failed: {e}", profile.as_str()));

        assert!(
            rep.projections_match,
            "projection digest diverged between rv64im and wasm_int for scenario '{}'",
            profile.as_str()
        );
        assert!(
            rep.verdicts_match,
            "verdict diverged between rv64im and wasm_int for scenario '{}'",
            profile.as_str()
        );
        assert!(
            rep.final_states_match,
            "final state diverged between rv64im and wasm_int for scenario '{}'",
            profile.as_str()
        );
        assert_eq!(
            rep.rv64.diagnostics.outcome.kind_str(),
            expected_verdict,
            "unexpected verdict for scenario '{}': {:?}",
            profile.as_str(),
            rep.rv64.diagnostics.outcome
        );
        assert!(rep.rv64.guest_steps_executed >= 1);
        assert!(rep.wasm.guest_steps_executed >= 1);

        match profile {
            ClockFaultProfile::OutOfOrderAndDuplicate => {
                assert_eq!(rep.rv64.diagnostics.out_of_order_replies, 1);
                assert_eq!(rep.rv64.diagnostics.duplicate_replies_ignored, 1);
                assert_eq!(rep.rv64.diagnostics.unrelated_replies_ignored, 1);
            }
            ClockFaultProfile::ExactDeadlineMiss => {
                assert!(matches!(
                    rep.rv64.diagnostics.outcome,
                    TemporalOutcome::ViolatedGuarantee { ref witness }
                        if witness.correlation_id == 302
                            && witness.deadline_tick == 15
                            && witness.observed_tick == 16
                ));
            }
            ClockFaultProfile::KillRestart => {
                assert_eq!(rep.rv64.restarts_performed, 1);
                assert_eq!(rep.wasm.restarts_performed, 1);
            }
            ClockFaultProfile::HostReboot => {
                assert_eq!(rep.rv64.reboots_performed, 1);
                assert_eq!(rep.rv64.diagnostics.clock_epoch, 2);
                assert!(rep.rv64.diagnostics.authority_valid);
                assert_eq!(rep.rv64.diagnostics.aborted_by_epoch_change, 1);
            }
            _ => {}
        }
    }

    // Live cross-target host migration: rv64im -> CanonicalCheckpoint -> wasm_int
    let mig = run_host_migration_clock_replay(
        &meta,
        &manifest,
        &cas,
        kid,
        Some(rv64_rcpt),
        Some(wasm_rcpt),
        ClockPolicy::authoritative_default(),
        Some(vec![100, 100, 100, 100]),
        &dir.join("host_migration"),
        &root,
        WasmLaunchConfig::default(),
    )
    .unwrap();
    assert_eq!(mig.pending_before_migration, 2);
    assert_eq!(mig.pending_after_migration, 2);
    assert_eq!(mig.preserved_correlation_ids, vec![9001, 9002]);
    assert_eq!(mig.final_diagnostics.outcome.kind_str(), "satisfied");
    assert_eq!(mig.final_diagnostics.resolved_count, 2);
    assert_eq!(mig.final_state, vec![93, 104, 103, 100]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn live_paired_1000_tick_dual_target_clock_replay_memory_and_persistence_overhead() {
    let root = repo_root();
    assert!(
        local_wasm_engine_available(&WasmLaunchConfig::default()),
        "wasmtime + bwrap required for live 1,000-tick dual-target clock replay"
    );
    let dir = fresh_temp_dir("paired_1000_ticks");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let checked = check_bytes(DUAL_TARGET_LEDGER_SPEC.as_bytes(), DEFAULTS).unwrap();
    let (meta, manifest) = runtime_meta_from_checked_spec(&checked).unwrap();
    let (rv64_rcpt, wasm_rcpt) = install_dual_target_cas(&cas, &root, kid, &checked);

    let cfg = ClockReplayConfig {
        seed: 2026,
        ticks: 1_000,
        target: ClockReplayTarget::Dual,
        profile: ClockFaultProfile::FullReplay,
        persist_clock: true,
        guest_step_stride: 4, // 250 real verified RV64IM + 250 real verified wasm_int calls
        measure_persistence_overhead: true,
        init_state: Some(vec![100, 100, 100, 100]),
        ..ClockReplayConfig::default()
    };

    let rep = run_paired_dual_target_clock_replay(
        &meta,
        &manifest,
        &cas,
        kid,
        Some(rv64_rcpt),
        Some(wasm_rcpt),
        &cfg,
        &dir.join("run_1000"),
        &root,
        WasmLaunchConfig::default(),
    )
    .unwrap();

    // Emit machine-readable telemetry line for verify.sh evidence reporting.
    eprintln!("{}", rep.format_summary());
    eprintln!(
        "MEMORY-SAMPLES-RV64: {:?}",
        rep.rv64
            .memory_samples
            .iter()
            .map(|m| (m.tick, m.active_obligations, m.estimated_memory_bytes))
            .collect::<Vec<_>>()
    );

    assert!(
        rep.projections_match,
        "RV64IM and wasm_int projections MUST match"
    );
    assert!(
        rep.verdicts_match,
        "RV64IM and wasm_int verdicts MUST match"
    );
    assert!(
        rep.final_states_match,
        "RV64IM and wasm_int final states MUST match"
    );
    assert!(
        rep.memory_bounded,
        "monitor memory MUST stay bounded O(active)"
    );
    assert_eq!(rep.rv64.ticks_executed, 1_000);
    assert_eq!(rep.wasm.ticks_executed, 1_000);
    assert_eq!(rep.rv64.guest_steps_executed, 250);
    assert_eq!(rep.wasm.guest_steps_executed, 250);
    assert_eq!(rep.rv64.diagnostics.outcome.kind_str(), "satisfied");
    assert_eq!(rep.rv64.restarts_performed, 1);
    assert!(rep.rv64.diagnostics.duplicate_replies_ignored > 0);
    assert!(rep.rv64.diagnostics.unrelated_replies_ignored > 0);
    assert!(rep.rv64.diagnostics.out_of_order_replies > 0);
    assert_eq!(rep.rv64.final_state.iter().sum::<u64>(), 400);

    // Assert strictly bounded O(active) memory across 100 / 500 / 1,000 ticks!
    assert_eq!(rep.rv64.memory_samples.len(), 3);
    let mem_100 = rep.rv64.memory_samples[0].estimated_memory_bytes;
    let mem_500 = rep.rv64.memory_samples[1].estimated_memory_bytes;
    let mem_1000 = rep.rv64.memory_samples[2].estimated_memory_bytes;
    assert!(
        mem_1000 <= mem_100 + 2048 && mem_500 <= mem_100 + 2048,
        "monitor memory grew unexpectedly with trace length: t100={mem_100}, t500={mem_500}, t1000={mem_1000}"
    );

    // Assert clock persistence overhead measurement is populated.
    let ov = rep
        .persistence_overhead
        .as_ref()
        .expect("persistence overhead must be measured");
    assert!(ov.persist_writes >= 200);
    assert!(ov.avg_bytes_per_write > 0);

    // Also exercise `wrela dst --clock-replay` CLI surface with --json!
    let spec_file = dir.join("clock_ledger.wrela");
    fs::write(&spec_file, DUAL_TARGET_LEDGER_SPEC.as_bytes()).unwrap();
    cmd_dst(&[
        "--clock-replay".into(),
        "--spec".into(),
        spec_file.display().to_string(),
        "--target".into(),
        "rv64im".into(),
        "--clock-faults".into(),
        "exact_deadline_miss".into(),
        "--ticks".into(),
        "20".into(),
        "--init-state".into(),
        "100,100,100,100".into(),
        "--rv64-receipt".into(),
        rv64_rcpt.to_hex(),
        "--work-dir".into(),
        dir.join("cli_smoke").display().to_string(),
        "--cas".into(),
        cas.root().display().to_string(),
        "--root".into(),
        root.display().to_string(),
        "--json".into(),
    ])
    .unwrap();

    // Determinism check: re-running single target with same seed yields identical projection_digest!
    let rep_again = run_single_target_clock_replay(
        &meta,
        &manifest,
        &cas,
        kid,
        "wasm_int",
        Some(wasm_rcpt),
        &ClockReplayConfig {
            ticks: 100,
            profile: ClockFaultProfile::FullReplay,
            init_state: Some(vec![100, 100, 100, 100]),
            ..ClockReplayConfig::default()
        },
        &dir.join("det_1"),
        &root,
        WasmLaunchConfig::default(),
    )
    .unwrap();
    let rep_again_2 = run_single_target_clock_replay(
        &meta,
        &manifest,
        &cas,
        kid,
        "wasm_int",
        Some(wasm_rcpt),
        &ClockReplayConfig {
            ticks: 100,
            profile: ClockFaultProfile::FullReplay,
            init_state: Some(vec![100, 100, 100, 100]),
            ..ClockReplayConfig::default()
        },
        &dir.join("det_2"),
        &root,
        WasmLaunchConfig::default(),
    )
    .unwrap();
    assert_eq!(rep_again.projection_digest, rep_again_2.projection_digest);

    let _ = fs::remove_dir_all(&dir);
}
