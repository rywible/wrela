use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, HostCapabilities, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    TargetDescriptor, atomic_write, classify_rv64_niche, classify_wasm_adapter_niche,
    classify_wasm_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_serve_core::*;

static WASM_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = WASM_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_wasm_runtime_{tag}_{}_{seq}",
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
    assert_eq!(
        sha256(&bytes).to_hex(),
        DEFAULT_PINNED_ADAPTER_SHA256,
        "frame_adapter.wasm digest must match pinned constant"
    );
    bytes
}

fn real_smoke_wasm_bytes() -> Vec<u8> {
    let p = repo_root()
        .join("cas_seed")
        .join("targets")
        .join("wasm")
        .join("smoke")
        .join("smoke_add_u64.wasm");
    fs::read(&p).expect("smoke_add_u64.wasm must exist in repo")
}

/// Import-free 36-page Wasm vault machine implementing the private frame ABI:
/// - `stateRegion` (`0x001000`): `[secret_blob: u64, pub_count: u64]`
/// - `inputRegion` (`0x002000`): `[cmd: u64, a0: u64, a1: u64, a2: u64]` (`in_len == 32`)
/// - `cmd == 0` ("update"): `pub_count += a0`, `secret_blob = a1`, emits `audit(a1, pub_count)`, reply = `a1`
/// - `cmd == 1` ("reject"): returns `-3` (clean business rejection, 0 mutations, 0 effects)
/// - `cmd == 2` ("trap"): `unreachable` trap
/// - `cmd == 3` ("spin"): infinite loop (timeout test)
/// - `cmd == 4` ("oversize_out"): returns `0x0010_0001` (> 1 MiB -> adapter fail-closed exit)
/// - `cmd == 5` ("bad_out_len"): returns `3` (invalid non-8-byte machine reply)
/// - `cmd == 6` ("div_zero"): integer divide-by-zero trap
/// - `cmd == 7` ("read_pub"): returns `pub_count` without touching `secret_blob`, 0 effects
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
const RET: u32 = 0x0000_8067;

/// Identical vault semantics on RV64IM using disjoint PUBLIC_OUT_BASE & SECRET_STATE_BASE.
fn rv64_vault_words() -> Vec<u32> {
    vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(6, 10, 8),    // pub_count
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
            HandlerDesc {
                cmd_id: 2,
                name: "trap".into(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 3,
                name: "spin".into(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 4,
                name: "oversize_out".into(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 5,
                name: "bad_out_len".into(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 6,
                name: "div_zero".into(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 7,
                name: "read_pub".into(),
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
        canonical_handler_abi: false,
        schema_fields: None,
    }
}

fn wasm_target_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
    ]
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
    write_cas_obj(cas, b"dual_target_spec_fixture");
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
        "install candidate",
    );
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
            Some(sha256(b"dual_target_spec_fixture")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 32, 0, 16, 0, 4, 0, 0),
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
            Some(sha256(b"dual_target_spec_fixture")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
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

fn assert_no_canary_leak(label: &str, text: &str, canary: u64) {
    let dec = canary.to_string();
    let hex_lo = format!("{canary:x}");
    assert!(
        !text.contains(&dec) && !text.to_ascii_lowercase().contains(&hex_lo),
        "SECRET CANARY LEAKED in {label}: {text}"
    );
}

#[test]
fn wasm_runner_smoke_add_u64_pure_frames_and_variable_length_limits() {
    let root = repo_root();
    let dir = temp_dir("smoke_pure");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let adapter_bytes = real_adapter_bytes();
    let adapter_rid = install_verified_adapter(&cas, &root, kid, &adapter_bytes);
    let smoke_bytes = real_smoke_wasm_bytes();

    let mut runner = WasmRunner::load_verified(
        &smoke_bytes,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .expect("load verified smoke_add_u64.wasm");
    assert_eq!(runner.adapter_receipt_id(), adapter_rid);
    assert_eq!(
        runner.adapter_sha256().to_hex(),
        DEFAULT_PINNED_ADAPTER_SHA256
    );
    assert!(
        runner
            .engine_version()
            .to_ascii_lowercase()
            .contains("wasmtime")
    );
    assert_eq!(runner.spawn_count(), 1);

    // Warm multi-frame streaming on one resident child
    for (a, b) in [
        (0u64, 0u64),
        (7, 35),
        (u64::MAX, 1),
        (0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210),
    ] {
        let mut payload = [0u8; 16];
        payload[0..8].copy_from_slice(&a.to_le_bytes());
        payload[8..16].copy_from_slice(&b.to_le_bytes());
        let reply = runner.call_pure_frame(&payload).unwrap();
        assert_eq!(reply.status, 0);
        assert_eq!(reply.output_bytes.len(), 8);
        assert!(reply.state_bytes.is_empty());
        assert!(reply.effect_bytes.is_empty());
        assert_eq!(
            u64::from_le_bytes(reply.output_bytes[0..8].try_into().unwrap()),
            a.wrapping_add(b)
        );
    }
    // Same warm resident child served all 4 frames without respawning
    assert_eq!(runner.spawn_count(), 1);

    // Variable-length invalid payload returns clean negative status (-2) without killing child
    let bad_len = runner.call_pure_frame(&[1, 2, 3, 4, 5, 6, 7, 8]).unwrap();
    assert_eq!(bad_len.status, -2);
    assert!(bad_len.output_bytes.is_empty());
    assert_eq!(runner.spawn_count(), 1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn dual_target_live_tcp_transactions_effects_and_secret_canary_isolation() {
    let root = repo_root();
    let dir = temp_dir("dual_tcp");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"dual_tcp_bid"));
    let did = DeployId::new(sha256(b"dual_tcp_did"));

    let adapter_rid = install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());
    let rv64_rid = install_rv64_candidate(&cas, bid, did, kid, &rv64_vault_words());
    let wasm_rid = install_wasm_candidate(&cas, &root, bid, did, kid, WASM_VAULT_MACHINE_BYTES);

    let meta = vault_meta(bid, did);
    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:0"}"#).unwrap(),
    )
    .unwrap();
    let canary: u64 = 0xDEAD_BEEF_CAFE_BABE;

    for (target_name, expected_rid, expected_arch, expected_engine, expected_adp) in [
        ("rv64im", rv64_rid, "rv64", "qemu-riscv64", None),
        (
            "wasm_int",
            wasm_rid,
            "wasm32",
            "wasmtime",
            Some(adapter_rid),
        ),
    ] {
        let sub = dir.join(target_name);
        fs::create_dir_all(&sub).unwrap();
        let state_file = sub.join("state.json");
        let out_log = sub.join("out.ndjson");

        // Loopback sidecar TCP capture to prove zero secret leaks on wire
        let side_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let side_addr = side_listener.local_addr().unwrap();
        let sidecar_capture = thread::spawn(move || {
            let (stream, _) = side_listener.accept().unwrap();
            BufReader::new(stream)
                .lines()
                .map_while(Result::ok)
                .collect::<Vec<_>>()
        });

        let mut rt = ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some(target_name.into()),
                repo_root: Some(root.clone()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap_or_else(|e| panic!("failed loading {target_name}: {e}"));

        let ev = rt.runtime_evidence().clone();
        assert_eq!(ev.receipt_id, expected_rid);
        assert_eq!(ev.target_arch, expected_arch);
        assert_eq!(ev.isa_profile, target_name);
        assert_eq!(ev.engine_name, expected_engine);
        assert_eq!(ev.adapter_receipt_id, expected_adp);
        assert!(ev.runtime_id.is_some());
        assert!(!ev.engine_version.is_empty());

        let (ch_tx, ch_rx) = mpsc::sync_channel(16);
        rt.add_sidecar_sink(Box::new(ChannelSidecarSink::new(ch_tx)));
        rt.add_sidecar_sink(Box::new(
            NonBlockingTcpSink::connect_addr(side_addr).unwrap(),
        ));
        rt.emit_run_start();

        let (addr_tx, addr_rx) = mpsc::channel();
        let server_thread = thread::spawn(move || {
            let max_ev = if target_name == "wasm_int" { 3 } else { 2 };
            let res = rt.run_tcp_server("127.0.0.1:0".parse().unwrap(), Some(max_ev), |a| {
                addr_tx.send(a).map_err(|e| e.to_string())
            });
            rt.emit_run_end();
            res.unwrap();
            let summary = rt.summary();
            let sec_path = rt.secret_state_file().unwrap().to_path_buf();
            let regions = rt.regions().clone();
            (summary, sec_path, regions)
        });

        let bind_addr = addr_rx.recv_timeout(Duration::from_secs(5)).unwrap();
        let mut sock = TcpStream::connect(bind_addr).unwrap();
        let _ = sock.set_nodelay(true);
        let mut reader = BufReader::new(sock.try_clone().unwrap());

        for (step, delta) in [(1u64, 5u64), (2u64, 7u64)] {
            writeln!(sock, r#"{{"handler":"update","args":[{delta},{canary}]}}"#).unwrap();
            sock.flush().unwrap();
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            assert_no_canary_leak(&format!("{target_name} tcp reply #{step}"), &line, canary);
            let j = parse_json(line.trim()).unwrap();
            assert_eq!(j.req_str("status").unwrap(), "ok");
            assert_eq!(j.req_str("reply").unwrap(), REDACTED_SECRET_MARKER);
            assert_eq!(j.req_u64("durable_seq").unwrap(), step);
            let effs = j.req_array("effects").unwrap();
            assert_eq!(effs.len(), 1);
            assert_eq!(effs[0].req_str("port").unwrap(), "audit");
            let eargs = effs[0].req_array("args").unwrap();
            assert_eq!(eargs[0].as_str(), Some(REDACTED_SECRET_MARKER));
            assert_eq!(eargs[1].as_u64(), Some(10 + if step == 1 { 5 } else { 12 }));
        }

        if target_name == "wasm_int" {
            // Exercise clean business rejection over TCP on Wasm
            writeln!(sock, r#"{{"handler":"reject","args":[]}}"#).unwrap();
            sock.flush().unwrap();
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            assert_no_canary_leak("wasm_int tcp reject", &line, canary);
            let j = parse_json(line.trim()).unwrap();
            assert_eq!(j.req_str("status").unwrap(), "reject");
            assert_eq!(j.req_u64("durable_seq").unwrap(), 2);
            assert!(j.req_array("effects").unwrap().is_empty());
        }
        drop(sock);

        let (summary, sec_path, regions) = server_thread.join().unwrap();
        assert_eq!(summary.durable_seq, 2);
        assert_eq!(summary.accepted_events, 2);
        assert_eq!(summary.effects_dispatched, 2);
        assert_eq!(summary.final_state, vec![0, 22]);
        assert_eq!(regions.public_out.words(), &[22]);
        assert!(
            regions
                .secret_state
                .ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary]))
        );

        let summary_json = summary.to_json(None).to_canonical_string();
        assert_no_canary_leak(
            &format!("{target_name} summary json"),
            &summary_json,
            canary,
        );
        assert!(summary_json.contains(expected_engine));

        // Verify 0600 SECRET_STATE_BASE storage + zero canary in state.json and out.ndjson
        assert_eq!(fs::read(&sec_path).unwrap(), canary.to_le_bytes());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(&sec_path).unwrap().permissions().mode() & 0o777,
                0o600
            );
            assert_eq!(
                fs::metadata(&state_file).unwrap().permissions().mode() & 0o777,
                0o600
            );
        }
        assert_no_canary_leak(
            &format!("{target_name} state.json"),
            &fs::read_to_string(&state_file).unwrap(),
            canary,
        );
        let out_log_text = fs::read_to_string(&out_log).unwrap();
        assert_eq!(out_log_text.lines().count(), 2);
        assert_no_canary_leak(&format!("{target_name} out.ndjson"), &out_log_text, canary);

        // Verify zero canary leakage in channel & TCP sidecar frames
        for frame in ch_rx.try_iter() {
            assert_no_canary_leak(
                &format!("{target_name} channel sidecar"),
                &frame.to_wire_line(),
                canary,
            );
        }
        let wire_lines = sidecar_capture.join().unwrap();
        assert!(wire_lines.len() >= 4);
        for line in &wire_lines {
            assert_no_canary_leak(&format!("{target_name} tcp sidecar"), line, canary);
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wasm_guest_trap_divzero_timeout_malformed_and_oversize_fail_closed_and_recover() {
    let root = repo_root();
    let dir = temp_dir("wasm_faults");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"wasm_faults_bid"));
    let did = DeployId::new(sha256(b"wasm_faults_did"));

    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());
    install_wasm_candidate(&cas, &root, bid, did, kid, WASM_VAULT_MACHINE_BYTES);

    let meta = vault_meta(bid, did);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let state_file = dir.join("state.json");
    let out_log = dir.join("out.ndjson");

    let wasm_policy = WasmLaunchConfig {
        call_timeout: Duration::from_millis(350),
        ..WasmLaunchConfig::default()
    };

    let mut rt = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file.clone()),
            out_log: Some(out_log.clone()),
            target_name: Some("wasm_int".into()),
            repo_root: Some(root),
            wasm_policy,
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();

    let canary: u64 = 0xDEAD_BEEF_CAFE_BABE;
    // 1. Valid commit plants secret canary and advances durable_seq to 1
    let ok1 = rt
        .process_event(
            &parse_json(&format!(r#"{{"handler":"update","args":[5,{canary}]}}"#)).unwrap(),
        )
        .unwrap();
    assert!(matches!(ok1, EventOutcome::Accepted { durable_seq: 1, .. }));
    assert_eq!(rt.state(), &[0, 15]);
    assert_eq!(fs::read_to_string(&out_log).unwrap().lines().count(), 1);

    // 2. unreachable trap -> fail-closed, child killed/reaped, 0 partial commit, secret-free error
    let err_trap = rt
        .process_event(&parse_json(r#"{"handler":"trap","args":[]}"#).unwrap())
        .unwrap_err();
    assert_no_canary_leak("trap error", &err_trap, canary);
    assert_eq!(rt.durable_seq(), 1);
    assert_eq!(rt.state(), &[0, 15]);

    // 3. divide-by-zero trap -> fail-closed, 0 partial commit
    let err_div0 = rt
        .process_event(&parse_json(r#"{"handler":"div_zero","args":[]}"#).unwrap())
        .unwrap_err();
    assert_no_canary_leak("div_zero error", &err_div0, canary);
    assert_eq!(rt.durable_seq(), 1);

    // 4. infinite loop timeout -> fires within call_timeout, child killed/reaped, 0 partial commit
    let t_spin = Instant::now();
    let err_spin = rt
        .process_event(&parse_json(r#"{"handler":"spin","args":[]}"#).unwrap())
        .unwrap_err();
    let elapsed_spin = t_spin.elapsed();
    assert!(
        err_spin.contains("timed out"),
        "expected timeout error, got: {err_spin}"
    );
    assert!(
        elapsed_spin < Duration::from_secs(3),
        "timeout took too long: {elapsed_spin:?}"
    );
    assert_no_canary_leak("timeout error", &err_spin, canary);
    assert_eq!(rt.durable_seq(), 1);

    // 5. oversize output (> 1 MiB) -> adapter exits fail-closed, 0 partial commit
    let err_over = rt
        .process_event(&parse_json(r#"{"handler":"oversize_out","args":[]}"#).unwrap())
        .unwrap_err();
    assert_no_canary_leak("oversize error", &err_over, canary);
    assert_eq!(rt.durable_seq(), 1);

    // 6. malformed machine reply output length (3 bytes) -> rejected fail-closed, 0 partial commit
    let err_badlen = rt
        .process_event(&parse_json(r#"{"handler":"bad_out_len","args":[]}"#).unwrap())
        .unwrap_err();
    assert!(
        err_badlen.contains("malformed") || err_badlen.contains("invalid"),
        "expected malformed reply error, got: {err_badlen}"
    );
    assert_no_canary_leak("bad_out_len error", &err_badlen, canary);
    assert_eq!(rt.durable_seq(), 1);
    assert_eq!(fs::read_to_string(&out_log).unwrap().lines().count(), 1);

    // 7. Subsequent valid call cleanly respawns a fresh isolated child and commits durable_seq = 2!
    let ok2 = rt
        .process_event(
            &parse_json(&format!(r#"{{"handler":"update","args":[7,{canary}]}}"#)).unwrap(),
        )
        .unwrap();
    assert!(matches!(ok2, EventOutcome::Accepted { durable_seq: 2, .. }));
    assert_eq!(rt.state(), &[0, 22]);
    assert!(
        rt.regions()
            .secret_state
            .ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary]))
    );
    assert_eq!(fs::read_to_string(&out_log).unwrap().lines().count(), 2);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn fail_closed_wrong_target_incompatible_host_missing_engine_and_bad_adapter() {
    let root = repo_root();
    let dir = temp_dir("fail_closed_matrix");
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"matrix_bid"));
    let did = DeployId::new(sha256(b"matrix_did"));
    let meta = vault_meta(bid, did);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    // Case A: Wrong target (`--target wasm_int` with RV64-only CAS)
    let cas_rv64_only = CasStore::new(dir.join("cas_rv64_only"));
    install_rv64_candidate(&cas_rv64_only, bid, did, kid, &rv64_vault_words());
    let err = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas_rv64_only,
        kid,
        ServeCoreConfig {
            target_name: Some("wasm_int".into()),
            repo_root: Some(root.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .err()
    .expect("wasm_int on rv64-only CAS MUST fail closed");
    assert!(
        err.contains("wasm_int") || err.contains("compatible") || err.contains("target"),
        "unexpected error: {err}"
    );

    // Case B: Wrong target (`--target rv64im` with Wasm-only CAS)
    let cas_wasm_only = CasStore::new(dir.join("cas_wasm_only"));
    install_verified_adapter(&cas_wasm_only, &root, kid, &real_adapter_bytes());
    install_wasm_candidate(
        &cas_wasm_only,
        &root,
        bid,
        did,
        kid,
        WASM_VAULT_MACHINE_BYTES,
    );
    let err = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas_wasm_only,
        kid,
        ServeCoreConfig {
            target_name: Some("rv64im".into()),
            repo_root: Some(root.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .err()
    .expect("rv64im on wasm-only CAS MUST fail closed");
    assert!(
        err.contains("rv64im") || err.contains("compatible") || err.contains("target"),
        "unexpected error: {err}"
    );

    // Case C: Incompatible host capabilities (RV64-only host with Wasm-only receipt)
    let err = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas_wasm_only,
        kid,
        ServeCoreConfig {
            target_name: Some("wasm_int".into()),
            host_capabilities: Some(HostCapabilities::rv64_default()),
            repo_root: Some(root.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .err()
    .expect("incompatible host MUST fail closed with zero unverified fallback");
    assert!(
        err.contains("host") || err.contains("wasm32") || err.contains("compatible"),
        "unexpected error: {err}"
    );

    // Case D: Missing wasmtime engine path -> fail closed, ZERO fallback to PATH,
    // and ZERO newly created state/secret/out_log files on disk.
    let missing_engine_state = dir.join("missing_engine_state.json");
    let missing_engine_out = dir.join("missing_engine_out.ndjson");
    let missing_engine_policy = WasmLaunchConfig {
        wasmtime_bin: Some(dir.join("nonexistent_wasmtime_binary")),
        ..WasmLaunchConfig::default()
    };
    let err = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas_wasm_only,
        kid,
        ServeCoreConfig {
            state_file: Some(missing_engine_state.clone()),
            out_log: Some(missing_engine_out.clone()),
            target_name: Some("wasm_int".into()),
            wasm_policy: missing_engine_policy,
            repo_root: Some(root.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .err()
    .expect("missing wasmtime binary MUST fail closed");
    assert!(
        err.contains("wasmtime") && err.contains("not found"),
        "unexpected error: {err}"
    );
    assert!(
        !missing_engine_state.exists()
            && !secret_state_path(&missing_engine_state).exists()
            && !missing_engine_out.exists(),
        "fail-closed startup must leave zero newly created state/secret/out_log files"
    );

    // Case E: Missing verified adapter receipt in CAS -> fail closed with zero state files written
    let cas_no_adapter = CasStore::new(dir.join("cas_no_adapter"));
    install_wasm_candidate(
        &cas_no_adapter,
        &root,
        bid,
        did,
        kid,
        WASM_VAULT_MACHINE_BYTES,
    );
    let no_adapter_state = dir.join("no_adapter_state.json");
    let err = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas_no_adapter,
        kid,
        ServeCoreConfig {
            state_file: Some(no_adapter_state.clone()),
            target_name: Some("wasm_int".into()),
            repo_root: Some(root.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .err()
    .expect("missing verified adapter MUST fail closed");
    assert!(
        err.contains("adapter"),
        "expected adapter failure error, got: {err}"
    );
    assert!(
        !no_adapter_state.exists() && !secret_state_path(&no_adapter_state).exists(),
        "fail-closed adapter check must leave zero newly created state/secret files"
    );

    // Case F: Wrong-digest adapter pin -> fail closed
    let wrong_adp_policy = WasmLaunchConfig {
        expected_adapter_sha256: sha256(b"wrong_adapter_digest"),
        ..WasmLaunchConfig::default()
    };
    let err = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas_wasm_only,
        kid,
        ServeCoreConfig {
            target_name: Some("wasm_int".into()),
            wasm_policy: wrong_adp_policy,
            repo_root: Some(root),
            ..ServeCoreConfig::default()
        },
    )
    .err()
    .expect("wrong-digest adapter MUST fail closed");
    assert!(
        err.contains("adapter"),
        "expected adapter digest failure, got: {err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

struct FlakyEffectDispatcher {
    fail_next: bool,
    delivered: Arc<Mutex<Vec<DispatchedEffect>>>,
}

impl EffectDispatcher for FlakyEffectDispatcher {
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
        if self.fail_next {
            return Err("simulated downstream outage before ack".into());
        }
        self.delivered.lock().unwrap().push(effect.clone());
        Ok(())
    }
}

#[test]
fn abrupt_process_restart_preserves_state_secrets_and_outbox_wal_for_both_targets() {
    let root = repo_root();
    let dir = temp_dir("abrupt_restart");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"restart_bid"));
    let did = DeployId::new(sha256(b"restart_did"));

    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());
    install_rv64_candidate(&cas, bid, did, kid, &rv64_vault_words());
    install_wasm_candidate(&cas, &root, bid, did, kid, WASM_VAULT_MACHINE_BYTES);

    let meta = vault_meta(bid, did);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let canary: u64 = 0xDEAD_BEEF_CAFE_BABE;

    for target_name in ["rv64im", "wasm_int"] {
        let sub = dir.join(target_name);
        fs::create_dir_all(&sub).unwrap();
        let state_file = sub.join("state.json");
        let out_log = sub.join("out.ndjson");
        let delivered = Arc::new(Mutex::new(Vec::new()));

        // Process incarnation 1: commit tx 1 while downstream adapter fails after durable WAL commit
        {
            let mut rt = ServeCoreRuntime::load(
                meta.clone(),
                manifest.clone(),
                &cas,
                kid,
                ServeCoreConfig {
                    state_file: Some(state_file.clone()),
                    out_log: Some(out_log.clone()),
                    target_name: Some(target_name.into()),
                    repo_root: Some(root.clone()),
                    ..ServeCoreConfig::default()
                },
            )
            .unwrap();
            rt.set_effect_dispatcher(Box::new(FlakyEffectDispatcher {
                fail_next: true,
                delivered: Arc::clone(&delivered),
            }));
            let out = rt
                .process_event(
                    &parse_json(&format!(r#"{{"handler":"update","args":[11,{canary}]}}"#))
                        .unwrap(),
                )
                .unwrap();
            assert!(
                matches!(
                    out,
                    EventOutcome::CommittedOutboxPending {
                        durable_seq: 1,
                        pending_outbox_entries: 1,
                        ..
                    }
                ),
                "{target_name} expected CommittedOutboxPending, got {out:?}"
            );
            assert_eq!(delivered.lock().unwrap().len(), 0);
            // Simulate abrupt drop before adapter recovery completes!
        }

        // Process incarnation 2: reload from durable state + outbox.wal + 0600 secret storage
        let mut rt2 = ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some(target_name.into()),
                repo_root: Some(root.clone()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert!(rt2.restarted_from_state_file());
        assert_eq!(rt2.durable_seq(), 1);
        assert_eq!(rt2.state(), &[0, 21]);
        assert!(
            rt2.regions()
                .secret_state
                .ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary]))
        );
        assert_eq!(rt2.pending_outbox_entries().len(), 1);

        // Attach healthy dispatcher and drain: exactly 1 delivery, zero duplicates!
        rt2.set_effect_dispatcher(Box::new(FlakyEffectDispatcher {
            fail_next: false,
            delivered: Arc::clone(&delivered),
        }));
        let drained = rt2.drain_outbox().unwrap();
        assert_eq!(drained, 1);
        assert!(rt2.pending_outbox_entries().is_empty());
        assert_eq!(delivered.lock().unwrap().len(), 1);
        assert_eq!(delivered.lock().unwrap()[0].seq, 1);
        assert_eq!(fs::read_to_string(&out_log).unwrap().lines().count(), 1);

        // Transaction 2 continues cleanly across the recovered runtime
        let out2 = rt2
            .process_event(
                &parse_json(&format!(r#"{{"handler":"update","args":[4,{canary}]}}"#)).unwrap(),
            )
            .unwrap();
        assert!(matches!(
            out2,
            EventOutcome::Accepted { durable_seq: 2, .. }
        ));
        assert_eq!(rt2.state(), &[0, 25]);
        assert_eq!(delivered.lock().unwrap().len(), 2);
        assert_eq!(delivered.lock().unwrap()[1].seq, 2);
        assert_eq!(fs::read_to_string(&out_log).unwrap().lines().count(), 2);

        // Drain again is a strict no-op (zero duplicate dispatches!)
        assert_eq!(rt2.drain_outbox().unwrap(), 0);
        assert_eq!(delivered.lock().unwrap().len(), 2);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn primary_request_path_non_blocking_when_sidecar_stalled_for_both_targets() {
    let root = repo_root();
    let dir = temp_dir("stalled_sidecar");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"stalled_bid"));
    let did = DeployId::new(sha256(b"stalled_did"));

    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());
    install_rv64_candidate(&cas, bid, did, kid, &rv64_vault_words());
    install_wasm_candidate(&cas, &root, bid, did, kid, WASM_VAULT_MACHINE_BYTES);

    let meta = vault_meta(bid, did);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    for target_name in ["rv64im", "wasm_int"] {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let sink = NonBlockingTcpSink::connect_addr(addr).unwrap();
        let (_stalled_peer, _) = listener.accept().unwrap();

        let (ch_tx, _ch_rx_unconsumed) = mpsc::sync_channel(1);

        let mut rt = ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                target_name: Some(target_name.into()),
                repo_root: Some(root.clone()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        rt.add_sidecar_sink(Box::new(sink));
        rt.add_sidecar_sink(Box::new(ChannelSidecarSink::new(ch_tx)));
        rt.emit_run_start();

        let started = Instant::now();
        for _ in 0..5 {
            let out = rt
                .process_event(&parse_json(r#"{"handler":"update","args":[1,42]}"#).unwrap())
                .unwrap();
            assert!(matches!(out, EventOutcome::Accepted { .. }));
        }
        rt.emit_run_end();
        assert!(
            started.elapsed() < Duration::from_secs(5),
            "{target_name} primary path stalled on blocked sidecars: {:?}",
            started.elapsed()
        );
        let summary = rt.summary();
        assert_eq!(summary.accepted_events, 5);
        assert!(
            summary.sidecar_dropped_frames > 0,
            "{target_name} expected full sidecar channel to drop frames without blocking"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

fn percentile_ms(sorted_us: &[u64], pct: usize) -> f64 {
    if sorted_us.is_empty() {
        return 0.0;
    }
    let idx = ((sorted_us.len() - 1) * pct) / 100;
    (sorted_us[idx] as f64) / 1000.0
}

#[test]
fn separated_cold_start_and_100_event_steady_state_measurements_rv64_and_wasm() {
    let root = repo_root();
    let dir = temp_dir("perf_measure");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"perf_bid"));
    let did = DeployId::new(sha256(b"perf_did"));

    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());
    install_rv64_candidate(&cas, bid, did, kid, &rv64_vault_words());
    install_wasm_candidate(&cas, &root, bid, did, kid, WASM_VAULT_MACHINE_BYTES);

    let meta = vault_meta(bid, did);
    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:0"}"#).unwrap(),
    )
    .unwrap();

    for target_name in ["rv64im", "wasm_int"] {
        let sub = dir.join(target_name);
        fs::create_dir_all(&sub).unwrap();
        let state_file = sub.join("state.json");
        let out_log = sub.join("out.ndjson");

        let t_cold_start = Instant::now();
        let mut rt = ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some(target_name.into()),
                repo_root: Some(root.clone()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        let load_ms = t_cold_start.elapsed().as_secs_f64() * 1000.0;
        let engine_version = rt.runtime_evidence().engine_version.clone();
        let (side_tx, side_rx) = mpsc::sync_channel(128);
        rt.add_sidecar_sink(Box::new(ChannelSidecarSink::new(side_tx)));

        let (addr_tx, addr_rx) = mpsc::channel();
        let server = thread::spawn(move || {
            rt.run_tcp_server("127.0.0.1:0".parse().unwrap(), Some(101), |a| {
                addr_tx.send(a).map_err(|e| e.to_string())
            })
            .unwrap();
            rt.summary()
        });

        let bind_addr = addr_rx.recv_timeout(Duration::from_secs(5)).unwrap();
        let mut sock = TcpStream::connect(bind_addr).unwrap();
        let _ = sock.set_nodelay(true);
        let mut reader = BufReader::new(sock.try_clone().unwrap());

        // Event #1 completes the cold-start measurement
        writeln!(sock, r#"{{"handler":"update","args":[1,99]}}"#).unwrap();
        sock.flush().unwrap();
        let mut resp = String::new();
        reader.read_line(&mut resp).unwrap();
        assert_eq!(
            parse_json(resp.trim()).unwrap().req_str("status").unwrap(),
            "ok"
        );
        let cold_start_total_ms = t_cold_start.elapsed().as_secs_f64() * 1000.0;

        // Events #2..=#101 measure 100-event warm steady-state TCP transactions
        let mut latencies_us = Vec::with_capacity(100);
        let t_warm = Instant::now();
        for i in 0..100u64 {
            let t0 = Instant::now();
            writeln!(sock, r#"{{"handler":"update","args":[1,{}]}}"#, 100 + i).unwrap();
            sock.flush().unwrap();
            resp.clear();
            reader.read_line(&mut resp).unwrap();
            let dt = t0.elapsed().as_micros() as u64;
            let j = parse_json(resp.trim()).unwrap();
            assert_eq!(j.req_str("status").unwrap(), "ok");
            assert_eq!(j.req_u64("durable_seq").unwrap(), i + 2);
            latencies_us.push(dt);
        }
        let warm_total_ms = t_warm.elapsed().as_secs_f64() * 1000.0;
        drop(sock);

        let summary = server.join().unwrap();
        assert_eq!(summary.total_events, 101);
        assert_eq!(summary.accepted_events, 101);
        assert_eq!(summary.effects_dispatched, 101);
        assert_eq!(summary.final_state, vec![0, 111]);
        assert_eq!(fs::read_to_string(&out_log).unwrap().lines().count(), 101);

        latencies_us.sort_unstable();
        let p50 = percentile_ms(&latencies_us, 50);
        let p95 = percentile_ms(&latencies_us, 95);
        let p99 = percentile_ms(&latencies_us, 99);
        let mut exec_us: Vec<u64> = side_rx
            .try_iter()
            .filter_map(|f| match f {
                SidecarFrame::Event(ev) if ev.event_seq >= 2 => Some(ev.primary_exec_us),
                _ => None,
            })
            .collect();
        exec_us.sort_unstable();
        let exec_p50 = percentile_ms(&exec_us, 50);
        let exec_p95 = percentile_ms(&exec_us, 95);
        let exec_p99 = percentile_ms(&exec_us, 99);
        println!(
            "MEASURE target={target_name} engine=\"{engine_version}\" load_ms={load_ms:.2} cold_start_ms={cold_start_total_ms:.2} warm_100_total_ms={warm_total_ms:.2} warm_p50_ms={p50:.2} warm_p95_ms={p95:.2} warm_p99_ms={p99:.2} exec_p50_ms={exec_p50:.3} exec_p95_ms={exec_p95:.3} exec_p99_ms={exec_p99:.3} errors=0"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

/// Valid 36-page Wasm module whose `(start 1)` function spins forever before `frame_adapter.wasm`
/// can ever read a single byte from stdin — triggers a >64 KiB kernel pipe write block unless
/// `stdin.write_all` runs asynchronously off the caller thread under `call_timeout`.
const WASM_STALLED_START_BYTES: &[u8] = &[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic + version
    0x01, 0x0a, 0x02, // type section (10 bytes): 2 types
    0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, // type 0: (i32, i32) -> i32
    0x60, 0x00, 0x00, // type 1: () -> ()
    0x03, 0x03, 0x02, 0x00, 0x01, // func section: func 0 -> type 0, func 1 -> type 1
    0x05, 0x04, 0x01, 0x01, 0x24, 0x24, // memory: min=36, max=36
    0x07, 0x19, 0x02, // export section
    0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, // "memory"
    0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00,
    0x00, // "handle_frame"
    0x08, 0x01, 0x01, // start section: func 1
    0x0a, 0x0e, 0x02, // code section (14 bytes): 2 bodies
    0x04, 0x00, 0x41, 0x00, 0x0b, // func 0 (4 bytes): i32.const 0; end
    0x07, 0x00, 0x03, 0x40, 0x0c, 0x00, 0x0b, 0x0b, // func 1 (7 bytes): loop; br 0; end; end
];

#[test]
fn wasm_stalled_guest_over_64kib_write_times_out_reaps_and_respawns() {
    let root = repo_root();
    let dir = temp_dir("stalled_over_64kib");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());

    let large_payload = vec![0xA5u8; 131_072]; // 128 KiB (> 64 KiB Linux pipe capacity)

    // 1. Stalled guest never drains stdin -> 128 KiB frame MUST NOT deadlock!
    let mut stalled = WasmRunner::load_verified(
        WASM_STALLED_START_BYTES,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig {
            call_timeout: Duration::from_millis(350),
            ..WasmLaunchConfig::default()
        },
    )
    .expect("load stalled-start Wasm module");
    assert_eq!(stalled.spawn_count(), 1);

    let t0 = Instant::now();
    let err1 = stalled
        .call_pure_frame(&large_payload)
        .expect_err("stalled guest with 128 KiB request MUST time out");
    let dt1 = t0.elapsed();
    assert!(
        matches!(err1, WasmRunnerError::Timeout { timeout_ms: 350 }),
        "expected Timeout(350), got: {err1:?}"
    );
    assert!(
        dt1 < Duration::from_secs(2),
        "stalled >64 KiB write took too long ({dt1:?})"
    );

    // 2. Subsequent call cleanly respawns a fresh isolated child and enforces timeout again!
    let t1 = Instant::now();
    let err2 = stalled
        .call_pure_frame(&large_payload)
        .expect_err("respawned stalled guest MUST time out again");
    let dt2 = t1.elapsed();
    assert!(
        matches!(err2, WasmRunnerError::Timeout { timeout_ms: 350 }),
        "expected Timeout(350) after respawn, got: {err2:?}"
    );
    assert!(
        dt2 < Duration::from_secs(2),
        "respawned stalled >64 KiB write took too long ({dt2:?})"
    );
    assert_eq!(
        stalled.spawn_count(),
        2,
        "child must have been reaped and cleanly respawned"
    );

    // 3. Healthy guest cleanly handles a 128 KiB frame via writer_thread and stays warm!
    let mut healthy = WasmRunner::load_verified(
        &real_smoke_wasm_bytes(),
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig {
            call_timeout: Duration::from_secs(5),
            ..WasmLaunchConfig::default()
        },
    )
    .expect("load healthy smoke_add_u64.wasm");
    let large_reply = healthy
        .call_pure_frame(&large_payload)
        .expect("healthy guest should cleanly drain 128 KiB frame");
    assert_eq!(large_reply.status, -2);
    assert_eq!(healthy.spawn_count(), 1);
    let mut ok_in = [0u8; 16];
    ok_in[0..8].copy_from_slice(&19u64.to_le_bytes());
    ok_in[8..16].copy_from_slice(&23u64.to_le_bytes());
    let ok_reply = healthy.call_pure_frame(&ok_in).unwrap();
    assert_eq!(ok_reply.status, 0);
    assert_eq!(
        u64::from_le_bytes(ok_reply.output_bytes[0..8].try_into().unwrap()),
        42
    );
    assert_eq!(healthy.spawn_count(), 1);

    let _ = fs::remove_dir_all(&dir);
}

/// 36-page Wasm module implementing the canonical transition handler ABI:
/// - `mode == 1`, `in_len == 0` (`cmd=0`, 0 args): `state[0] += 1`, reply = `state[0]`
/// - `mode == 2`, `in_len == 8` (`cmd=1`, 1 arg):  `state[0] += input[0]`, reply = `state[0]`
/// - `in_len > 24` -> `-2`; unknown mode/arity -> `-1`
const WASM_CANONICAL_HANDLER_BYTES: &[u8] = &[
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01,
    0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d,
    0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66,
    0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0x74, 0x01, 0x72, 0x01, 0x01, 0x7e, 0x20, 0x01, 0x41,
    0x18, 0x4b, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x01, 0x46, 0x20, 0x01, 0x41,
    0x00, 0x46, 0x71, 0x04, 0x40, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x7c, 0x21, 0x02,
    0x41, 0x80, 0x20, 0x20, 0x02, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x02, 0x37,
    0x03, 0x00, 0x41, 0x08, 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x02, 0x46, 0x20, 0x01, 0x41, 0x08, 0x46,
    0x71, 0x04, 0x40, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00,
    0x7c, 0x21, 0x02, 0x41, 0x80, 0x20, 0x20, 0x02, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00,
    0x20, 0x02, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0f, 0x0b, 0x41, 0x7f, 0x0b,
];

#[test]
fn wasm_canonical_handler_abi_dispatches_exact_arity_and_mode() {
    let root = repo_root();
    let dir = temp_dir("canonical_handler_abi");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    install_verified_adapter(&cas, &root, kid, &real_adapter_bytes());

    let mut runner = WasmRunner::load_verified(
        WASM_CANONICAL_HANDLER_BYTES,
        &cas,
        kid,
        Some(&root),
        WasmLaunchConfig::default(),
    )
    .expect("load canonical handler wasm");

    // Legacy 32-byte call_machine_step must be rejected (-2) by canonical handler ABI (`in_len > 24`).
    let legacy = runner.call_machine_step(&[10], 0, [0, 0, 0], 0).unwrap();
    assert_eq!(legacy.status, (-2i64) as u64);

    // cmd=0 (0-arg) -> mode=1, in_len=0 -> state[0]=11, reply=11.
    let step0 = runner
        .call_canonical_machine_step(&[10], 0, &[], 0)
        .unwrap();
    assert_eq!(step0.status, 0);
    assert_eq!(step0.reply, 11);
    assert_eq!(step0.post_state_words, vec![11]);

    // cmd=1 (1-arg) -> mode=2, in_len=8 -> state[0]=11+31=42, reply=42.
    let step1 = runner
        .call_canonical_machine_step(&step0.post_state_words, 1, &[31], 0)
        .unwrap();
    assert_eq!(step1.status, 0);
    assert_eq!(step1.reply, 42);
    assert_eq!(step1.post_state_words, vec![42]);

    // Unknown handler cmd=2 -> mode=3 -> clean business rejection (-1).
    let rej = runner
        .call_canonical_machine_step(&step1.post_state_words, 2, &[], 0)
        .unwrap();
    assert_eq!(rej.status, (-1i64) as u64);

    // Overflowing handler cmd values (`u32::MAX as u64` -> `u32::MAX + 1`, and `u64::MAX`)
    // MUST be rejected fail-closed with FrameBoundsExceeded before reaching the guest!
    for overflow_cmd in [u32::MAX as u64, u64::MAX] {
        let err = runner
            .call_canonical_machine_step(&step1.post_state_words, overflow_cmd, &[], 0)
            .expect_err("overflowing canonical handler cmd must be rejected");
        assert!(
            matches!(err, WasmRunnerError::FrameBoundsExceeded(ref msg) if msg.contains("overflows u32 frame mode")),
            "expected FrameBoundsExceeded for cmd={overflow_cmd}, got: {err:?}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
