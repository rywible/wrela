use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    atomic_write, classify_rv64_niche, classify_wasm_adapter_niche, classify_wasm_niche,
};
use wrela_admit::elf::decode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_serve_core::{DEFAULT_PINNED_ADAPTER_SHA256, REDACTED_SECRET_MARKER};

static CLI_WASM_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = CLI_WASM_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_cli_wasm_{tag}_{}_{seq}", std::process::id()));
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
    target: Digest,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) {
    let prev = cas.read_head(slot).unwrap().map(|h| h.record_digest);
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest: target,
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

fn install_adapter(cas: &CasStore, root: &Path, kid: CoreKernelId) -> Digest {
    let bytes = fs::read(
        root.join("cas_seed")
            .join("targets")
            .join("wasm")
            .join("adapter")
            .join("frame_adapter.wasm"),
    )
    .unwrap();
    assert_eq!(sha256(&bytes).to_hex(), DEFAULT_PINNED_ADAPTER_SHA256);
    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();
    let ch = write_cas_obj(cas, b"cli_adapter_ch");
    let pr = write_cas_obj(cas, b"cli_adapter_pr");
    let bin_d = write_cas_obj(cas, &bytes);
    let rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AdapterAdmission,
            None,
            None,
            TargetDescriptor::wasm_frame_adapter(),
            bin_d,
            bytes.len() as u64,
            0,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            None,
            Some(ch),
            Some(pr),
            None,
            Vec::new(),
            CostBound::from_linear(0, 1, 0, 0, 0, 0, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_adapter_niche(&bytes),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, &rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(rcpt.receipt_id),
        rcpt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    write_cas_head(
        cas,
        &HeadSlot::Adapter(bin_d),
        rcpt.receipt_id,
        kid,
        cone,
        "install adapter",
    );
    rcpt.receipt_id
}

fn install_app_receipt(
    cas: &CasStore,
    bid: BehaviorId,
    kid: CoreKernelId,
    cone: TargetConeId,
    rcpt: &AdmissionReceipt,
    bin_bytes: &[u8],
    spec_bytes: &[u8],
) -> Digest {
    write_cas_obj(cas, bin_bytes);
    write_cas_obj(cas, spec_bytes);
    write_cas_obj(cas, &rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(rcpt.receipt_id),
        rcpt.to_json().to_pretty_string().as_bytes(),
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
        rcpt.body.niche,
        rcpt.body.to_candidate_metrics(rcpt.receipt_id),
    );
    let ab = write_cas_obj(cas, &arch.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Archive(bid),
        ab,
        kid,
        cone,
        "install archive",
    );

    let mut idx = cas
        .read_candidate_index(bid)
        .unwrap()
        .map(|(_, _, i)| i)
        .unwrap_or_else(|| CandidateIndex::new(bid));
    let entry = rcpt.body.to_candidate_index_entry(rcpt.receipt_id).unwrap();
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
    rcpt.receipt_id
}

/// Same 36-page Wasm vault machine as runtime tests (`cmd 0 = update`, emits `audit`).
const WASM_VAULT_BYTES: &[u8] = &[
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

#[test]
fn cli_wrela_run_dual_target_wasm_and_rv64_plus_missing_adapter_fail_closed() {
    let root = repo_root();
    let dir = temp_dir("cli_run");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();

    let smoke_dir = root
        .join("cas_seed")
        .join("targets")
        .join("wasm")
        .join("smoke");
    let wasm_spec_path = smoke_dir.join("smoke_add_u64.wrela");
    let rv64_spec_path = smoke_dir.join("smoke_add_u64_rv64.wrela");
    let wasm_bin = fs::read(smoke_dir.join("smoke_add_u64.wasm")).unwrap();
    let rv64_bin = fs::read(smoke_dir.join("smoke_add_u64_rv64.bin")).unwrap();
    let defaults_bytes = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();

    let wasm_spec_bytes = fs::read(&wasm_spec_path).unwrap();
    let rv64_spec_bytes = fs::read(&rv64_spec_path).unwrap();
    let checked_wasm =
        wrela_spec::canonical::check_canonical_bytes(&wasm_spec_bytes, &defaults_bytes, &[])
            .unwrap();
    let checked_rv64 =
        wrela_spec::canonical::check_canonical_bytes(&rv64_spec_bytes, &defaults_bytes, &[])
            .unwrap();
    assert_eq!(checked_wasm.behavior_id, checked_rv64.behavior_id);
    let bid = to_admit_behavior_id(checked_wasm.behavior_id);
    let did_wasm = to_admit_deploy_id(checked_wasm.deploy_id);
    let did_rv64 = to_admit_deploy_id(checked_rv64.deploy_id);

    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(&root, &mods).unwrap();
    let wasm_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did_wasm),
            TargetDescriptor::wasm_int_default(),
            sha256(&wasm_bin),
            wasm_bin.len() as u64,
            0,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            Some(sha256(&wasm_spec_bytes)),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 11, 0, 3, 0, 2, 0, 0),
            0,
            0,
            CompositionStyle::Standalone,
            classify_wasm_niche(&wasm_bin, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    let wasm_rid = install_app_receipt(
        &cas,
        bid,
        kid,
        cone,
        &wasm_rcpt,
        &wasm_bin,
        &wasm_spec_bytes,
    );

    let rv64_words = decode_program_bytes(&rv64_bin).unwrap();
    let rv64_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did_rv64),
            TargetDescriptor::rv64im_default(),
            sha256(&rv64_bin),
            rv64_bin.len() as u64,
            0,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(sha256(&rv64_spec_bytes)),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            0,
            0,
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
    let rv64_rid = install_app_receipt(
        &cas,
        bid,
        kid,
        TargetConeId::empty(),
        &rv64_rcpt,
        &rv64_bin,
        &rv64_spec_bytes,
    );

    let wrela_bin = env!("CARGO_BIN_EXE_wrela");

    // 1. WITHOUT verified adapter in .cas/, `wrela run --target wasm_int` MUST fail closed!
    let fail_no_adp = Command::new(wrela_bin)
        .args([
            "run",
            "--spec",
            wasm_spec_path.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--args",
            "7,35",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        !fail_no_adp.status.success(),
        "wrela run --target wasm_int without verified adapter MUST fail closed"
    );
    let stderr_no_adp = String::from_utf8_lossy(&fail_no_adp.stderr);
    assert!(
        stderr_no_adp.contains("adapter"),
        "expected adapter error, got: {stderr_no_adp}"
    );

    // 2. Install verified frame adapter -> `wrela run --target wasm_int` succeeds with full evidence!
    let adp_rid = install_adapter(&cas, &root, kid);
    let ok_wasm = Command::new(wrela_bin)
        .args([
            "run",
            "--spec",
            wasm_spec_path.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--args",
            "7,35",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        ok_wasm.status.success(),
        "wrela run --target wasm_int failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ok_wasm.stdout),
        String::from_utf8_lossy(&ok_wasm.stderr)
    );
    let jw = parse_json(std::str::from_utf8(&ok_wasm.stdout).unwrap().trim()).unwrap();
    assert_eq!(jw.req_u64("result").unwrap(), 42);
    assert_eq!(jw.req_str("receipt_id").unwrap(), wasm_rid.to_hex());
    assert_eq!(jw.req_str("isa_profile").unwrap(), "wasm_int");
    assert_eq!(jw.req_str("target_arch").unwrap(), "wasm32");
    assert_eq!(jw.req_str("engine_name").unwrap(), "wasmtime");
    assert_eq!(jw.req_str("adapter_receipt_id").unwrap(), adp_rid.to_hex());
    assert_eq!(
        jw.req_str("adapter_sha256").unwrap(),
        DEFAULT_PINNED_ADAPTER_SHA256
    );
    assert!(jw.req_str("runtime_id").is_ok());

    // 3. Pinned `--receipt <wasm_rid>` executes exact Wasm receipt
    let ok_pinned = Command::new(wrela_bin)
        .args([
            "run",
            "--spec",
            wasm_spec_path.to_str().unwrap(),
            "--receipt",
            &wasm_rid.to_hex(),
            "--args",
            "100,200",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(ok_pinned.status.success());
    let jp = parse_json(std::str::from_utf8(&ok_pinned.stdout).unwrap().trim()).unwrap();
    assert_eq!(jp.req_u64("result").unwrap(), 300);
    assert_eq!(jp.req_str("receipt_id").unwrap(), wasm_rid.to_hex());

    // 4. Coexisting `--target rv64im` on the SAME BehaviorId runs via QEMU
    let ok_rv64 = Command::new(wrela_bin)
        .args([
            "run",
            "--spec",
            rv64_spec_path.to_str().unwrap(),
            "--target",
            "rv64im",
            "--args",
            "7,35",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        ok_rv64.status.success(),
        "wrela run --target rv64im failed:\nstderr: {}",
        String::from_utf8_lossy(&ok_rv64.stderr)
    );
    let jr = parse_json(std::str::from_utf8(&ok_rv64.stdout).unwrap().trim()).unwrap();
    assert_eq!(jr.req_u64("result").unwrap(), 42);
    assert_eq!(jr.req_str("receipt_id").unwrap(), rv64_rid.to_hex());
    assert_eq!(jr.req_str("isa_profile").unwrap(), "rv64im");
    assert_eq!(jr.req_str("engine_name").unwrap(), "qemu-riscv64");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_wrela_serve_wasm_target_events_and_live_tcp_with_secrets() {
    let root = repo_root();
    let dir = temp_dir("cli_serve_wasm");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();

    let spec_src = r#"canonical
transition cli_wasm_vault {
  state secret sec_word : U64 = 0;
  state durable pub_count : U64 = 10;
  on update(delta : U64, secret_val : U64) -> Result<U64, U64> {
    dom true;
    accept iff true;
    changes only sec_word, pub_count;
    emit audit(secret_val, pub_count);
    ensure (next(pub_count) == (old(pub_count) + delta));
  }
  on reject() -> Result<U64, U64> {
    dom true;
    accept iff false;
    changes only ;
    emit ;
    ensure true;
  }
  invariant true;
}
deploy {
  checker_version 1;
  target wasm_int;
  budget steps <= 0/1*n + 0*log2(n) + 0*n^2 + 64;
  max_effects <= 4;
  max_mem_bytes <= 2359296;
  memory_mode private;
}
"#;
    let spec_path = dir.join("cli_wasm_vault.wrela");
    fs::write(&spec_path, spec_src).unwrap();
    let defaults_bytes = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let checked =
        wrela_spec::canonical::check_canonical_bytes(spec_src.as_bytes(), &defaults_bytes, &[])
            .unwrap();
    let bid: BehaviorId = to_admit_behavior_id(checked.behavior_id);
    let did: DeployId = to_admit_deploy_id(checked.deploy_id);

    let adp_rid = install_adapter(&cas, &root, kid);
    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(&root, &mods).unwrap();
    let wasm_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::wasm_int_default(),
            sha256(WASM_VAULT_BYTES),
            WASM_VAULT_BYTES.len() as u64,
            4,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            Some(sha256(spec_src.as_bytes())),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_niche(WASM_VAULT_BYTES, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    let wasm_rid = install_app_receipt(
        &cas,
        bid,
        kid,
        cone,
        &wasm_rcpt,
        WASM_VAULT_BYTES,
        spec_src.as_bytes(),
    );

    let caps_path = dir.join("caps.json");
    fs::write(
        &caps_path,
        r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:0"}"#,
    )
    .unwrap();
    let state_file = dir.join("state.json");
    let out_log = dir.join("out.ndjson");
    let events_file = dir.join("events.ndjson");
    fs::write(
        &events_file,
        "{\"handler\":\"update\",\"args\":[5,777]}\n{\"handler\":\"reject\",\"args\":[]}\n",
    )
    .unwrap();

    let wrela_bin = env!("CARGO_BIN_EXE_wrela");

    // 1. Batch `--events --json` via `wrela serve --target wasm_int`
    let out_ev = Command::new(wrela_bin)
        .args([
            "serve",
            "--spec",
            spec_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--state-file",
            state_file.to_str().unwrap(),
            "--out-log",
            out_log.to_str().unwrap(),
            "--events",
            events_file.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out_ev.status.success(),
        "wrela serve --target wasm_int --events failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out_ev.stdout),
        String::from_utf8_lossy(&out_ev.stderr)
    );
    let je = parse_json(std::str::from_utf8(&out_ev.stdout).unwrap().trim()).unwrap();
    assert_eq!(je.req_str("receipt_id").unwrap(), wasm_rid.to_hex());
    assert_eq!(je.req_str("isa_profile").unwrap(), "wasm_int");
    assert_eq!(je.req_str("engine_name").unwrap(), "wasmtime");
    assert_eq!(je.req_str("adapter_receipt_id").unwrap(), adp_rid.to_hex());
    assert_eq!(je.req_u64("accepted_events").unwrap(), 1);
    assert_eq!(je.req_u64("rejected_events").unwrap(), 1);
    assert_eq!(je.req_u64("durable_seq").unwrap(), 1);
    let fstate = je.req_array("final_state").unwrap();
    assert_eq!(fstate[0].as_str(), Some(REDACTED_SECRET_MARKER));
    assert_eq!(fstate[1].as_u64(), Some(15));

    // 2. Live TCP `--tcp 127.0.0.1:0` resuming the persisted durable state
    let mut child = Command::new(wrela_bin)
        .args([
            "serve",
            "--spec",
            spec_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--state-file",
            state_file.to_str().unwrap(),
            "--out-log",
            out_log.to_str().unwrap(),
            "--tcp",
            "127.0.0.1:0",
            "--max-events",
            "2",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut listening = String::new();
    stdout.read_line(&mut listening).unwrap();
    let addr = listening
        .trim()
        .strip_prefix("LISTENING ")
        .expect("expected LISTENING line from wrela serve --target wasm_int");

    let mut sock = TcpStream::connect(addr).unwrap();
    let mut reader = BufReader::new(sock.try_clone().unwrap());
    for (i, delta) in [(2u64, 10u64), (3u64, 20u64)] {
        writeln!(sock, r#"{{"handler":"update","args":[{delta},888]}}"#).unwrap();
        sock.flush().unwrap();
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        let j = parse_json(line.trim()).unwrap();
        assert_eq!(j.req_str("status").unwrap(), "ok");
        assert_eq!(j.req_u64("durable_seq").unwrap(), i);
    }
    drop(sock);
    let st = child.wait().unwrap();
    assert!(st.success());
    assert_eq!(fs::read_to_string(&out_log).unwrap().lines().count(), 3);

    let _ = fs::remove_dir_all(&dir);
}
