//! End-to-end integration tests for canonical cross-target & cross-representation
//! checkpoint export/import, crash-safe interrupted replacement recovery, pending outbox
//! preservation, secret canary isolation, and public-behavior admissibility comparison.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    atomic_write, classify_rv64_niche, classify_wasm_adapter_niche, classify_wasm_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_serve_core::*;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_checkpoint_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn real_adapter_bytes() -> Vec<u8> {
    let p = repo_root()
        .join("cas_seed")
        .join("targets")
        .join("wasm")
        .join("adapter")
        .join("frame_adapter.wasm");
    let bytes = fs::read(&p).expect("frame_adapter.wasm must exist in repo");
    assert_eq!(sha256(&bytes).to_hex(), DEFAULT_PINNED_ADAPTER_SHA256);
    bytes
}

/// Import-free 36-page Wasm vault machine implementing the private frame ABI:
/// - `stateRegion`: `[secret_blob: u64, pub_count: u64]`
/// - `cmd == 0` ("update"): `pub_count += a0`, `secret_blob = a1`, emits `audit(a1, pub_count)`
/// - `cmd == 1` ("reject"): clean business rejection (`-3`, zero mutations, zero effects)
const WASM_VAULT_MACHINE_BYTES: &[u8] = &[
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
const fn enc_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}
const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_bne(rs1: u32, rs2: u32, off: i32) -> u32 {
    let u = off as u32;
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
const RET: u32 = 0x0000_8067;

/// Identical vault semantics on RV64IM using disjoint PUBLIC_OUT_BASE & SECRET_STATE_BASE,
/// including clean business rejection when `cmd != 0` (preserving pre-state with zero effects).
fn rv64_vault_words() -> Vec<u32> {
    vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(5, 10, 0),    // pre secret_blob
        enc_ld(6, 10, 8),    // pre pub_count
        enc_sd(25, 6, 0),    // copy pre pub_count
        enc_sd(26, 5, 0),    // copy pre secret_blob
        enc_bne(12, 0, 44),  // if cmd != 0 -> jump to reject (+11 words = +44 bytes)
        enc_add(6, 6, 13),   // pub_count += a0
        enc_sd(25, 6, 0),    // PUBLIC_OUT_BASE[0] = pub_count
        enc_sd(26, 14, 0),   // SECRET_STATE_BASE[0] = a1 (secret)
        enc_sd(17, 0, 0),    // eff0.tag = 0 ("audit")
        enc_sd(17, 14, 8),   // eff0.arg0 = a1 (secret)
        enc_sd(17, 6, 16),   // eff0.arg1 = pub_count (public)
        enc_addi(10, 0, 0),  // status = 0
        enc_addi(11, 14, 0), // reply = a1 (secret)
        enc_addi(12, 0, 1),  // effect_count = 1
        RET,
        // reject:
        enc_addi(10, 0, 1), // status = 1 (reject)
        enc_addi(11, 0, 0),
        enc_addi(12, 0, 0),
        RET,
    ]
}

fn vault_meta(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    let mut mask = SecretMask::new();
    mask.word_indices.insert(0);
    mask.handler_args.insert((0, 1));
    mask.handler_name_args.insert(("update".into(), 1));
    mask.secret_reply_cmds.insert(0);
    mask.secret_reply_handlers.insert("update".into());
    mask.secret_effect_args.insert(("audit".into(), 0));
    MachineRuntimeMeta {
        spec_name: "dual_target_vault".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 2,
        durable_word_indices: vec![0, 1],
        default_init_words: vec![0, 10],
        abi_secret_indices: vec![0],
        secret_mask: mask,
        handlers: vec![
            HandlerDesc {
                cmd_id: 0,
                name: "update".into(),
                arg_count: 2,
            },
            HandlerDesc {
                cmd_id: 1,
                name: "reject".into(),
                arg_count: 0,
            },
        ],
        effects: vec![EffectDesc {
            tag: 0,
            name: "audit".into(),
            arity: 2,
        }],
        max_effects: 4,
        allow_zkr: false,
    }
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

fn wasm_target_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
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

fn install_verified_adapter(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    adapter_bytes: &[u8],
) -> Digest {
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

fn install_candidate(
    cas: &CasStore,
    bid: BehaviorId,
    kid: CoreKernelId,
    cone: TargetConeId,
    receipt: &AdmissionReceipt,
    bin_bytes: &[u8],
) -> Digest {
    write_cas_obj(cas, bin_bytes);
    write_cas_obj(cas, b"checkpoint_fixture_spec");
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
    write_cas_head(cas, &HeadSlot::Archive(bid), ab, kid, cone, "archive");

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
    write_cas_head(cas, &HeadSlot::Candidates(bid), ib, kid, cone, "candidate");
    receipt.receipt_id
}

fn install_rv64_candidate(
    cas: &CasStore,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    words: &[u32],
) -> Digest {
    let bin = encode_program_bytes(words);
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::rv64im_default(),
            sha256(&bin),
            bin.len() as u64,
            4,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(sha256(b"checkpoint_fixture_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(words, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    install_candidate(cas, bid, kid, TargetConeId::empty(), &receipt, &bin)
}

fn install_wasm_candidate(
    cas: &CasStore,
    root: &Path,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    wasm_bytes: &[u8],
) -> Digest {
    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::wasm_int_default(),
            sha256(wasm_bytes),
            wasm_bytes.len() as u64,
            4,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            Some(sha256(b"checkpoint_fixture_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 96, 0, 16, 0, 8, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_niche(wasm_bytes, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    install_candidate(cas, bid, kid, cone, &receipt, wasm_bytes)
}

/// Test effect dispatcher that intentionally fails dispatch until enabled, forcing real
/// pending outbox entries to remain in `OutboxWal` across cross-target checkpoint swaps.
struct GatedAuditDispatcher {
    fail_dispatch: bool,
    delivered: Vec<DispatchedEffect>,
}

impl EffectDispatcher for GatedAuditDispatcher {
    fn is_empty(&self) -> bool {
        false
    }
    fn has_adapter_for_port(&self, port: &str) -> bool {
        port == "audit"
    }
    fn preflight_all(
        &self,
        _effects: &[DispatchedEffect],
        _manifest: &CapabilityManifest,
    ) -> Result<(), (String, String)> {
        Ok(())
    }
    fn dispatch_single(&mut self, effect: &DispatchedEffect) -> Result<(), String> {
        if self.fail_dispatch {
            return Err("simulated downstream outage".into());
        }
        self.delivered.push(effect.clone());
        Ok(())
    }
}

#[test]
fn bidirectional_rv64_wasm_checkpoint_swap_preserves_state_secrets_and_pending_outbox() {
    let root = repo_root();
    let dir = temp_dir("bidir_swap");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"bidir_swap_bid"));
    let did = DeployId::new(sha256(b"bidir_swap_did"));

    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());
    let rv64_rid = install_rv64_candidate(&cas, bid, did, kid, &rv64_vault_words());
    let wasm_rid = install_wasm_candidate(&cas, &root, bid, did, kid, WASM_VAULT_MACHINE_BYTES);

    let meta = vault_meta(bid, did);
    let schema = CheckpointFieldSchema::default_from_meta(&meta);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let canary_a: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let canary_b: u64 = 0x0123_4567_89AB_CDEF;

    let state_file = dir.join("state.json");
    let out_log = dir.join("out.ndjson");

    // 1. Start on RV64IM, process an accepted event with failing adapter so OutboxWal retains
    //    a genuine pending durable effect, PLUS a rejected event that must NOT mutate state.
    {
        let mut rt = ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some("rv64im".into()),
                repo_root: Some(root.clone()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert_eq!(rt.receipt_id(), rv64_rid);
        rt.set_effect_dispatcher(Box::new(GatedAuditDispatcher {
            fail_dispatch: true,
            delivered: Vec::new(),
        }));

        let out1 = rt
            .process_event(
                &parse_json(&format!(r#"{{"handler":"update","args":[5,{canary_a}]}}"#)).unwrap(),
            )
            .unwrap();
        assert!(matches!(
            out1,
            EventOutcome::CommittedOutboxPending {
                durable_seq: 1,
                pending_outbox_entries: 1,
                ..
            }
        ));
        assert_eq!(rt.state(), &[0, 15]);
        assert_eq!(rt.pending_outbox_entries().len(), 1);

        // Rejected action MUST NOT mutate durable state or sequence number.
        let rej = rt
            .process_event(&parse_json(r#"{"handler":"reject","args":[]}"#).unwrap())
            .unwrap();
        assert!(matches!(rej, EventOutcome::Rejected { durable_seq: 1 }));
        assert_eq!(rt.state(), &[0, 15]);
        assert_eq!(rt.durable_seq(), 1);

        // Export canonical checkpoint from live RV64IM runtime.
        let cp_path = dir.join("rv64_to_wasm.checkpoint.json");
        let handoff_path = secret_handoff_path(&cp_path);
        let cp = rt
            .export_checkpoint(
                &BuiltinReprCodec::Direct,
                schema.clone(),
                0,
                Some(&handoff_path),
            )
            .unwrap();
        cp.save_atomic(&cp_path, cas.root()).unwrap();

        // Public checkpoint JSON MUST NEVER contain secret canary bytes!
        let cp_text = fs::read_to_string(&cp_path).unwrap();
        assert!(
            !contains_forbidden_u64_canary(&cp_text, canary_a),
            "secret canary leaked into public checkpoint JSON!"
        );
        assert_eq!(cp.source_target, "rv64im");
        assert_eq!(cp.sequence_num, 1);
        assert_eq!(cp.pending_outbox.len(), 1);
        assert!(cp.secret_handoff.has_secret_fields);
    }

    // 2. Import checkpoint atomically onto Wasm (`wasm_int`) target and restart on Wasm!
    let cp_path = dir.join("rv64_to_wasm.checkpoint.json");
    let handoff_path = secret_handoff_path(&cp_path);
    let loaded_cp = CanonicalCheckpoint::load_and_verify(&cp_path).unwrap();
    let import_rep = import_checkpoint_atomic(
        &loaded_cp,
        &CheckpointImportRequest {
            state_file: &state_file,
            target_meta: &meta,
            expected_schema: &schema,
            target_codec: &BuiltinReprCodec::Direct,
            cas: &cas,
            kernel_id: kid,
            repo_root: Some(&root),
            target_name: Some("wasm_int"),
            target_id: None,
            pinned_receipt_id: Some(wasm_rid),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: Some(&handoff_path),
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap();
    assert_eq!(import_rep.target_receipt_id, wasm_rid);
    assert_eq!(import_rep.target_isa, "wasm_int");
    assert_eq!(import_rep.new_epoch, 1);
    assert_eq!(import_rep.pending_outbox_entries, 1);
    assert!(import_rep.secret_handoff_verified);

    // 3. Restart on Wasm, verify carried-over pending outbox drains cleanly, secret survived,
    //    process another accepted event + rejected event, then swap BACK Wasm -> RV64IM!
    {
        let mut rt = ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some("wasm_int".into()),
                repo_root: Some(root.clone()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert_eq!(rt.receipt_id(), wasm_rid);
        assert!(rt.is_wasm());
        assert_eq!(rt.durable_seq(), 1);
        assert_eq!(rt.state(), &[0, 15]);
        assert!(
            rt.regions()
                .secret_state
                .ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary_a]))
        );
        // Pending outbox entry survived the RV64 -> Wasm swap!
        assert_eq!(rt.pending_outbox_entries().len(), 1);

        // Attach healthy dispatcher and drain the pending effect on Wasm (zero lost/duplicated!).
        rt.set_effect_dispatcher(Box::new(GatedAuditDispatcher {
            fail_dispatch: false,
            delivered: Vec::new(),
        }));
        let drained = rt.drain_outbox().unwrap();
        assert_eq!(drained, 1);
        assert!(rt.pending_outbox_entries().is_empty());

        // Process event #2 on Wasm (updating secret canary_b and pub_count 15 -> 27) + rejected event.
        let out2 = rt
            .process_event(
                &parse_json(&format!(r#"{{"handler":"update","args":[12,{canary_b}]}}"#)).unwrap(),
            )
            .unwrap();
        assert!(matches!(
            out2,
            EventOutcome::Accepted { durable_seq: 2, .. }
        ));
        let rej2 = rt
            .process_event(&parse_json(r#"{"handler":"reject","args":[]}"#).unwrap())
            .unwrap();
        assert!(matches!(rej2, EventOutcome::Rejected { durable_seq: 2 }));
        assert_eq!(rt.state(), &[0, 27]);
    }

    // 4. Export from disk on Wasm and import back onto RV64IM (reverse direction!).
    let cp_back_path = dir.join("wasm_to_rv64.checkpoint.json");
    let handoff_back = secret_handoff_path(&cp_back_path);
    let cp_back = export_checkpoint_from_disk(
        &state_file,
        &meta,
        schema.clone(),
        &BuiltinReprCodec::Direct,
        &cas,
        kid,
        Some(&root),
        Some(wasm_rid),
        Some("wasm_int"),
        None,
        Some(&handoff_back),
    )
    .unwrap();
    assert_eq!(cp_back.source_target, "wasm_int");
    assert_eq!(cp_back.epoch, 1);
    assert_eq!(cp_back.sequence_num, 2);
    cp_back.save_atomic(&cp_back_path, cas.root()).unwrap();
    assert!(!contains_forbidden_u64_canary(
        &fs::read_to_string(&cp_back_path).unwrap(),
        canary_b
    ));

    let back_rep = import_checkpoint_atomic(
        &cp_back,
        &CheckpointImportRequest {
            state_file: &state_file,
            target_meta: &meta,
            expected_schema: &schema,
            target_codec: &BuiltinReprCodec::Direct,
            cas: &cas,
            kernel_id: kid,
            repo_root: Some(&root),
            target_name: Some("rv64im"),
            target_id: None,
            pinned_receipt_id: Some(rv64_rid),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: Some(&handoff_back),
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap();
    assert_eq!(back_rep.target_receipt_id, rv64_rid);
    assert_eq!(back_rep.new_epoch, 2);
    assert_eq!(back_rep.sequence_num, 2);

    // 5. Continue on RV64IM and confirm exact state + secret continuity!
    let mut rt_final = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file),
            out_log: Some(out_log),
            target_name: Some("rv64im".into()),
            repo_root: Some(root),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    assert_eq!(rt_final.durable_seq(), 2);
    assert_eq!(rt_final.state(), &[0, 27]);
    assert!(
        rt_final
            .regions()
            .secret_state
            .ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary_b]))
    );
    let out3 = rt_final
        .process_event(&parse_json(r#"{"handler":"update","args":[3,999]}"#).unwrap())
        .unwrap();
    assert!(matches!(
        out3,
        EventOutcome::Accepted { durable_seq: 3, .. }
    ));
    assert_eq!(rt_final.state(), &[0, 30]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn checkpoint_fail_closed_rejections_and_interrupted_swap_recovery() {
    let root = repo_root();
    let dir = temp_dir("fail_closed_and_crash");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"fail_closed_bid"));
    let did = DeployId::new(sha256(b"fail_closed_did"));

    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());
    let rv64_rid = install_rv64_candidate(&cas, bid, did, kid, &rv64_vault_words());
    let wasm_rid = install_wasm_candidate(&cas, &root, bid, did, kid, WASM_VAULT_MACHINE_BYTES);

    let meta = vault_meta(bid, did);
    let schema = CheckpointFieldSchema::default_from_meta(&meta);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let state_file = dir.join("state.json");
    let out_log = dir.join("out.ndjson");
    let canary: u64 = 0xCAFE_F00D_1234_5678;

    // Seed initial RV64 state at seq=1 with a pending outbox entry.
    let cp_path = dir.join("cp.json");
    let handoff_path = secret_handoff_path(&cp_path);
    let cp_seq1 = {
        let mut rt = ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some("rv64im".into()),
                repo_root: Some(root.clone()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        rt.set_effect_dispatcher(Box::new(GatedAuditDispatcher {
            fail_dispatch: true,
            delivered: Vec::new(),
        }));
        let _ = rt
            .process_event(
                &parse_json(&format!(r#"{{"handler":"update","args":[8,{canary}]}}"#)).unwrap(),
            )
            .unwrap();
        let cp = rt
            .export_checkpoint(
                &BuiltinReprCodec::Direct,
                schema.clone(),
                0,
                Some(&handoff_path),
            )
            .unwrap();
        cp.save_atomic(&cp_path, cas.root()).unwrap();
        cp
    };

    let make_req = |crash: SwapCrashPoint| CheckpointImportRequest {
        state_file: &state_file,
        target_meta: &meta,
        expected_schema: &schema,
        target_codec: &BuiltinReprCodec::Direct,
        cas: &cas,
        kernel_id: kid,
        repo_root: Some(&root),
        target_name: Some("wasm_int"),
        target_id: None,
        pinned_receipt_id: Some(wasm_rid),
        memory_mode: None,
        execution_plan_id: None,
        host_capabilities: None,
        allow_budget_mismatch: false,
        secret_handoff_file: Some(&handoff_path),
        crash_point: crash,
    };

    // 1. Tampered checkpoint digest -> REJECTED.
    let mut tampered = cp_seq1.clone();
    tampered.checkpoint_sha256 = Digest::from_bytes([0xaa; 32]);
    let err = import_checkpoint_atomic(&tampered, &make_req(SwapCrashPoint::None), |_| Ok(()))
        .unwrap_err();
    assert!(err.contains("integrity mismatch"), "unexpected err: {err}");

    // 2. Incompatible BehaviorId -> REJECTED.
    let wrong_bid_cp = CanonicalCheckpoint::build(
        BehaviorId::new(sha256(b"other_behavior")),
        rv64_rid,
        "rv64im".into(),
        "direct".into(),
        schema.clone(),
        cp_seq1.canonical_state.clone(),
        0,
        1,
        Vec::new(),
        cp_seq1.secret_handoff.clone(),
    )
    .unwrap();
    let err = import_checkpoint_atomic(&wrong_bid_cp, &make_req(SwapCrashPoint::None), |_| Ok(()))
        .unwrap_err();
    assert!(err.contains("behavior_id"), "unexpected err: {err}");

    // 3. Incompatible schema fields -> REJECTED.
    let mut bad_schema = schema.clone();
    bad_schema[1].ty = "Bitset<64>".into();
    let bad_schema_cp = CanonicalCheckpoint::build(
        bid,
        rv64_rid,
        "rv64im".into(),
        "direct".into(),
        bad_schema,
        cp_seq1.canonical_state.clone(),
        0,
        1,
        Vec::new(),
        cp_seq1.secret_handoff.clone(),
    )
    .unwrap();
    let err = import_checkpoint_atomic(&bad_schema_cp, &make_req(SwapCrashPoint::None), |_| Ok(()))
        .unwrap_err();
    assert!(
        err.contains("incompatible checkpoint schema"),
        "unexpected err: {err}"
    );

    // 4. Unverified / unknown target receipt -> REJECTED.
    let mut bad_rcpt_req = make_req(SwapCrashPoint::None);
    bad_rcpt_req.pinned_receipt_id = Some(Digest::from_bytes([0x55; 32]));
    let err = import_checkpoint_atomic(&cp_seq1, &bad_rcpt_req, |_| Ok(())).unwrap_err();
    assert!(
        err.contains("target receipt verification failed"),
        "unexpected err: {err}"
    );

    // 5. Missing secret handoff file for secret-bearing checkpoint -> REJECTED.
    let mut no_sec_req = make_req(SwapCrashPoint::None);
    no_sec_req.secret_handoff_file = None;
    let err = import_checkpoint_atomic(&cp_seq1, &no_sec_req, |_| Ok(())).unwrap_err();
    assert!(err.contains("secret"), "unexpected err: {err}");

    // 6. Interrupted replacement mid-swap (AfterStateBeforeOutbox) -> leaves Prepared journal,
    //    and automatic recovery on ServeCoreRuntime restart rolls back cleanly to exact prior state
    //    and pending outbox!
    let cp_next = CanonicalCheckpoint::build(
        bid,
        rv64_rid,
        "rv64im".into(),
        "direct".into(),
        schema.clone(),
        vec![CanonicalStateField {
            name: "durable_words".into(),
            value: CanonicalValue::Words(vec![999]),
        }],
        1,
        5,
        Vec::new(),
        cp_seq1.secret_handoff.clone(),
    )
    .unwrap();
    let crash_err = import_checkpoint_atomic(
        &cp_next,
        &make_req(SwapCrashPoint::AfterStateBeforeOutbox),
        |_| Ok(()),
    )
    .unwrap_err();
    assert!(crash_err.contains("AfterStateBeforeOutbox"));
    assert!(swap_journal_path(&state_file).exists());

    // Recover explicitly and verify exact pre-swap state (pub_count=18, seq=1, 1 pending outbox)!
    let rec = recover_interrupted_replacement(&state_file, cas.root()).unwrap();
    assert!(matches!(
        rec,
        SwapRecoveryOutcome::RolledBackInterruptedSwap {
            from_epoch: 0,
            aborted_epoch: 2,
            restored_seq: 1,
            ..
        }
    ));
    assert!(!swap_journal_path(&state_file).exists());
    let restored_sf = DurableStateFile::load_and_verify(&state_file, bid).unwrap();
    assert_eq!(restored_sf.seq, 1);
    assert_eq!(restored_sf.durable_words, vec![0, 18]);
    let restored_wal = OutboxWal::load_or_empty(&outbox_wal_path(&state_file), bid).unwrap();
    assert_eq!(restored_wal.entries.len(), 1);

    // 7. Also verify automatic rollback inside ServeCoreRuntime::load after AfterJournalPrepared!
    let _ = import_checkpoint_atomic(
        &cp_next,
        &make_req(SwapCrashPoint::AfterJournalPrepared),
        |_| Ok(()),
    )
    .unwrap_err();
    assert!(swap_journal_path(&state_file).exists());
    {
        let rt = ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some("rv64im".into()),
                repo_root: Some(root.clone()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert!(!swap_journal_path(&state_file).exists());
        assert_eq!(rt.durable_seq(), 1);
        assert_eq!(rt.state(), &[0, 18]);
        assert_eq!(rt.pending_outbox_entries().len(), 1);
    }

    // 8. Complete valid swap to seq=5, epoch=2, then attempt stale rollback (seq=1, epoch=0) -> REJECTED!
    let ok_rep =
        import_checkpoint_atomic(&cp_next, &make_req(SwapCrashPoint::None), |_| Ok(())).unwrap();
    assert_eq!(ok_rep.new_epoch, 2);
    assert_eq!(ok_rep.sequence_num, 5);
    let stale_err = import_checkpoint_atomic(&cp_seq1, &make_req(SwapCrashPoint::None), |_| Ok(()))
        .unwrap_err();
    assert!(
        stale_err.contains("stale checkpoint rejected"),
        "expected stale checkpoint rejection, got: {stale_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cross_representation_bitset_and_sorted_set_interchange_and_admissibility_comparator() {
    let bid = BehaviorId::new(sha256(b"seats_cross_repr_bid"));
    let bitset = BuiltinReprCodec::Bitset64;
    let sorted = BuiltinReprCodec::SortedSet64;

    // Exercise empty -> partial -> full (all 64 seats) -> released transitions across bitset <-> sorted_set!
    let cases: &[(u64, &[u64])] = &[
        (0u64, &[]),
        ((1u64 << 0) | (1u64 << 7) | (1u64 << 63), &[0, 7, 63]),
        (u64::MAX, &(0..64u64).collect::<Vec<_>>()),
    ];
    for &(mask, expected_elems) in cases {
        // Export from 1-word bitset -> canonical SetU64 -> import into 65-word sorted_set array!
        let canon_from_bitset = bitset.export_public(&[mask]).unwrap();
        assert_eq!(
            canon_from_bitset,
            vec![CanonicalStateField {
                name: "taken".into(),
                value: CanonicalValue::SetU64(expected_elems.to_vec()),
            }]
        );
        let sorted_words = sorted.import_public(&canon_from_bitset, 65).unwrap();
        assert_eq!(sorted_words[0], expected_elems.len() as u64);
        assert_eq!(&sorted_words[1..1 + expected_elems.len()], expected_elems);

        // Export back from 65-word sorted_set -> identical canonical SetU64 -> import into bitset!
        let canon_from_sorted = sorted.export_public(&sorted_words).unwrap();
        assert_eq!(canon_from_sorted, canon_from_bitset);
        let roundtrip_bitset = bitset.import_public(&canon_from_sorted, 1).unwrap();
        assert_eq!(roundtrip_bitset, vec![mask]);

        // Also verify 3-word (taken, count, cap) bitset layout round-trips cleanly!
        let roundtrip_3w = bitset.import_public(&canon_from_sorted, 3).unwrap();
        assert_eq!(roundtrip_3w, vec![mask, expected_elems.len() as u64, 64]);
        let canon_from_3w = bitset.export_public(&roundtrip_3w).unwrap();
        assert_eq!(canon_from_3w[0], canon_from_bitset[0]);
    }

    // Admissibility comparator: deterministic exact equality vs nondeterministic choice relation!
    let step_a = ObservedStep {
        cmd: 0,
        args: [0, 0, 0],
        accepted: true,
        reply: 0,
        reply_redacted: false,
        effects: Vec::new(),
        canonical_post_state: vec![CanonicalStateField {
            name: "taken".into(),
            value: CanonicalValue::SetU64(vec![0]),
        }],
    };
    let step_b = ObservedStep {
        cmd: 0,
        args: [0, 0, 0],
        accepted: true,
        reply: 5,
        reply_redacted: false,
        effects: Vec::new(),
        canonical_post_state: vec![CanonicalStateField {
            name: "taken".into(),
            value: CanonicalValue::SetU64(vec![5]),
        }],
    };
    let det_ok = compare_deterministic_traces(
        bid,
        std::slice::from_ref(&step_a),
        std::slice::from_ref(&step_a),
    )
    .unwrap();
    assert_eq!(
        det_ok.left_projection_sha256,
        det_ok.right_projection_sha256
    );
    assert!(
        compare_deterministic_traces(
            bid,
            std::slice::from_ref(&step_a),
            std::slice::from_ref(&step_b),
        )
        .is_err()
    );

    // Under explicit nondeterministic choice (`choose any` free seat in 0..64), BOTH step_a (seat 0)
    // and step_b (seat 5) are admissible even though their raw replies differ!
    let choice_ok = compare_admissible_choice_traces(
        bid,
        std::slice::from_ref(&step_a),
        std::slice::from_ref(&step_b),
        |_idx, step| {
            if step.accepted && step.reply < 64 {
                Ok(())
            } else {
                Err(format!("seat {} outside 0..64", step.reply))
            }
        },
    )
    .unwrap();
    assert!(!choice_ok.deterministic_exact);
    assert_eq!(choice_ok.steps_compared, 1);

    let inadmissible = ObservedStep {
        reply: 99,
        ..step_b
    };
    assert!(
        compare_admissible_choice_traces(bid, &[step_a], &[inadmissible], |_idx, step| {
            if step.reply < 64 {
                Ok(())
            } else {
                Err("out of range".into())
            }
        })
        .is_err()
    );
}

#[test]
fn serve_core_binary_cli_export_and_import_checkpoint_across_targets() {
    let root = repo_root();
    let dir = temp_dir("cli_bin_swap");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"cli_bin_swap_bid"));
    let did = DeployId::new(sha256(b"cli_bin_swap_did"));

    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());
    let _rv64_rid = install_rv64_candidate(&cas, bid, did, kid, &rv64_vault_words());
    let _wasm_rid = install_wasm_candidate(&cas, &root, bid, did, kid, WASM_VAULT_MACHINE_BYTES);

    let meta_path = dir.join("meta.json");
    fs::write(
        &meta_path,
        format!(
            r#"{{
  "schema_version": 1,
  "spec_name": "dual_target_vault",
  "behavior_id": "{bid}",
  "deploy_id": "{did}",
  "state_word_count": 2,
  "durable_word_indices": [0, 1],
  "default_init_words": [0, 10],
  "abi_secret_indices": [0],
  "secret_mask": {{
    "word_indices": [0],
    "handler_args": [[0, 1]],
    "handler_name_args": [["update", 1]],
    "secret_reply_cmds": [0],
    "secret_reply_handlers": ["update"],
    "secret_effect_args": [["audit", 0]]
  }},
  "handlers": [
    {{"cmd_id": 0, "name": "update", "arg_count": 2}},
    {{"cmd_id": 1, "name": "reject", "arg_count": 0}}
  ],
  "effects": [
    {{"tag": 0, "name": "audit", "arity": 2}}
  ],
  "max_effects": 4,
  "allow_zkr": false
}}"#
        ),
    )
    .unwrap();
    let caps_path = dir.join("caps.json");
    fs::write(&caps_path, r#"{"allowed_effects":["audit"]}"#).unwrap();
    let events1 = dir.join("ev1.ndjson");
    fs::write(&events1, "{\"handler\":\"update\",\"args\":[7,424242]}\n").unwrap();
    let events2 = dir.join("ev2.ndjson");
    fs::write(&events2, "{\"handler\":\"update\",\"args\":[3,424242]}\n").unwrap();

    let state_rv64 = dir.join("state_rv64.json");
    let state_wasm = dir.join("state_wasm.json");
    let cp_path = dir.join("handoff.checkpoint.json");
    let bin = env!("CARGO_BIN_EXE_wrela-serve-core");

    // 1. Run on RV64IM and export canonical checkpoint (+ automatic 0600 secret handoff).
    let out1 = Command::new(bin)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--target",
            "rv64im",
            "--state-file",
            state_rv64.to_str().unwrap(),
            "--export-checkpoint",
            cp_path.to_str().unwrap(),
            "--events",
            events1.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out1.status.success(),
        "rv64 export failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    assert!(cp_path.exists());
    assert!(secret_handoff_path(&cp_path).exists());

    // 2. Import checkpoint into Wasm target and run events2 -> pub_count reaches 10 + 7 + 3 = 20!
    let out2 = Command::new(bin)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--state-file",
            state_wasm.to_str().unwrap(),
            "--import-checkpoint",
            cp_path.to_str().unwrap(),
            "--events",
            events2.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out2.status.success(),
        "wasm import failed: {}",
        String::from_utf8_lossy(&out2.stderr)
    );
    let summary_j = parse_json(&String::from_utf8_lossy(&out2.stdout)).unwrap();
    assert_eq!(summary_j.req_str("isa_profile").unwrap(), "wasm_int");
    assert_eq!(summary_j.req_u64("durable_seq").unwrap(), 2);
    let fs_arr = summary_j.req_array("final_state").unwrap();
    assert_eq!(fs_arr[0].as_str(), Some(REDACTED_SECRET_MARKER));
    assert_eq!(fs_arr[1].as_u64(), Some(20));

    let _ = fs::remove_dir_all(&dir);
}
