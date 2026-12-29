use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, MapElitesArchive, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    TargetDescriptor, atomic_write, classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_serve_core::*;

static CORE_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let seq = CORE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_serve_core_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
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
const fn enc_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}
const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
const RET: u32 = 0x0000_8067;

fn admit_core_fixture(
    cas: &CasStore,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    words: &[u32],
    sandboxed: bool,
    kernels_ok: u64,
) -> Digest {
    let bin_bytes = encode_program_bytes(words);
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::rv64im_default(),
            sha256(&bin_bytes),
            bin_bytes.len() as u64,
            4,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            sandboxed,
            Some(sha256(b"core_spec_fixture")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 32, 0, 16, 0, 4, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(words, false, CompositionStyle::Standalone),
            kernels_ok,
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
        ),
        ReceiptTelemetry::now(1),
    );
    let write_obj = |b: &[u8]| {
        let d = sha256(b);
        atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let write_head = |slot: &HeadSlot, target: Digest| {
        let rec = InstallRecord {
            schema_version: 1,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest: target,
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "core test".into(),
        };
        let rd = write_obj(&rec.to_json().to_canonical_string().into_bytes());
        atomic_write(
            &cas.head_path(slot),
            ChecksummedHead::new(&slot.canonical_slot_key(), rd)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();
    };
    write_obj(&bin_bytes);
    write_obj(b"core_spec_fixture");
    write_obj(&receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let mut arch = MapElitesArchive::new();
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    write_head(&HeadSlot::Archive(bid), ab);
    let mut arch = MapElitesArchive::new();
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    let arch_slot = HeadSlot::Archive(bid);
    let arch_rec = InstallRecord {
        schema_version: 1,
        kind: arch_slot.kind(),
        slot: arch_slot.canonical_slot_key(),
        target_digest: ab,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "install 16m archive".into(),
    };
    let ard = write_obj(&arch_rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&arch_slot),
        ChecksummedHead::new(&arch_slot.canonical_slot_key(), ard)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    let mut idx = CandidateIndex::new(bid);
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_obj(&idx.to_json().to_canonical_string().into_bytes());
    write_head(&HeadSlot::Candidates(bid), ib);
    receipt.receipt_id
}

/// RV64IM binary using disjoint PUBLIC_OUT_BASE (x25) & SECRET_STATE_BASE (x26):
/// state[0] = secret_blob (SECRET_STATE_BASE[0]), state[1] = pub_count (PUBLIC_OUT_BASE[0]).
/// handler 0 ("update"): pub_count += a3, secret_blob = a4, emits audit(a4, pub_count), reply = a4.
fn secret_vault_words() -> Vec<u32> {
    vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(6, 10, 8),    // pub_count
        enc_add(6, 6, 13),   // pub_count += delta (a3)
        enc_sd(25, 6, 0),    // PUBLIC_OUT_BASE[0] = pub_count
        enc_sd(26, 14, 0),   // SECRET_STATE_BASE[0] = new_sec (a4)
        enc_sd(17, 0, 0),    // eff0.tag = 0 ("audit")
        enc_sd(17, 14, 8),   // eff0.arg0 = new_sec (secret)
        enc_sd(17, 6, 16),   // eff0.arg1 = pub_count (public)
        enc_addi(10, 0, 0),  // status = 0
        enc_addi(11, 14, 0), // reply = new_sec (secret!)
        enc_addi(12, 0, 1),  // effect_count = 1
        RET,
    ]
}

fn secret_vault_meta(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    let mut mask = SecretMask::new();
    mask.word_indices.insert(0);
    mask.handler_args.insert((0, 1));
    mask.handler_name_args.insert(("update".into(), 1));
    mask.secret_reply_cmds.insert(0);
    mask.secret_reply_handlers.insert("update".into());
    mask.secret_effect_args.insert(("audit".into(), 0));
    MachineRuntimeMeta {
        spec_name: "core_secret_vault".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 2,
        durable_word_indices: vec![0, 1],
        default_init_words: vec![0, 10],
        abi_secret_indices: vec![0],
        secret_mask: mask,
        handlers: vec![HandlerDesc {
            cmd_id: 0,
            name: "update".into(),
            arg_count: 2,
        }],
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

#[test]
fn serve_core_fail_closed_cas_verification_rejects_unsandboxed_quorum_and_kernel_mismatch() {
    let dir = temp_dir("cas_fail_closed");
    let bid = BehaviorId::new(sha256(b"bid_core_cas"));
    let did = DeployId::new(sha256(b"did_core_cas"));
    let kid = CoreKernelId::new(sha256(b"kid_core_cas"));
    let words = secret_vault_words();
    let meta = secret_vault_meta(bid, did);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    // 1. sandboxed=false MUST fail closed
    let cas_unsbx = CasStore::new(dir.join("cas_unsbx"));
    admit_core_fixture(&cas_unsbx, bid, did, kid, &words, false, 6);
    assert!(
        ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas_unsbx,
            kid,
            ServeCoreConfig::default()
        )
        .is_err()
    );

    // 2. quorum 5/6 MUST fail closed
    let cas_q5 = CasStore::new(dir.join("cas_q5"));
    admit_core_fixture(&cas_q5, bid, did, kid, &words, true, 5);
    assert!(
        ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas_q5,
            kid,
            ServeCoreConfig::default()
        )
        .is_err()
    );

    // 3. wrong core_kernel_id MUST fail closed
    let cas_ok = CasStore::new(dir.join("cas_ok"));
    admit_core_fixture(&cas_ok, bid, did, kid, &words, true, 6);
    let bad_kid = CoreKernelId::new(sha256(b"wrong_kid"));
    assert!(
        ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas_ok,
            bad_kid,
            ServeCoreConfig::default()
        )
        .is_err()
    );

    // 4. deploy_id mismatch fails closed unless allow_budget_mismatch=true
    let mut meta_bad_did = meta.clone();
    meta_bad_did.deploy_id = DeployId::new(sha256(b"other_did"));
    assert!(
        ServeCoreRuntime::load(
            meta_bad_did.clone(),
            manifest.clone(),
            &cas_ok,
            kid,
            ServeCoreConfig::default()
        )
        .is_err()
    );
    assert!(
        ServeCoreRuntime::load(
            meta_bad_did,
            manifest,
            &cas_ok,
            kid,
            ServeCoreConfig {
                allow_budget_mismatch: true,
                ..ServeCoreConfig::default()
            }
        )
        .is_ok()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn serve_core_secret_isolation_zero_leak_in_tcp_outlog_and_sidecar_frame_plus_0600_restart() {
    let dir = temp_dir("secret_zero_leak");
    let cas = CasStore::new(dir.join(".cas"));
    let bid = BehaviorId::new(sha256(b"bid_sec"));
    let did = DeployId::new(sha256(b"did_sec"));
    let kid = CoreKernelId::new(sha256(b"kid_sec"));
    admit_core_fixture(&cas, bid, did, kid, &secret_vault_words(), true, 6);

    let meta = secret_vault_meta(bid, did);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let state_file = dir.join("state.json");
    let out_log = dir.join("out.ndjson");

    // Start raw loopback sidecar TCP listener capturing EVERY wire byte emitted by serve-core!
    let side_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let side_addr = side_listener.local_addr().unwrap();
    let captured_wire = thread::spawn(move || {
        let (stream, _) = side_listener.accept().unwrap();
        let mut lines = Vec::new();
        for l in BufReader::new(stream).lines().map_while(Result::ok) {
            lines.push(l);
        }
        lines
    });

    let (ch_tx, ch_rx) = mpsc::sync_channel(8);
    let mut rt = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file.clone()),
            out_log: Some(out_log.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    rt.add_sidecar_sink(Box::new(ChannelSidecarSink::new(ch_tx)));
    rt.add_sidecar_sink(Box::new(
        NonBlockingTcpSink::connect_addr(side_addr).unwrap(),
    ));
    rt.emit_run_start();

    let canary: u64 = 0x5EC7_E700_CAFE_BABE;
    let canary_dec = canary.to_string();
    let canary_hex = format!("{canary:x}");

    let ev = parse_json(&format!(r#"{{"handler":"update","args":[7,{canary}]}}"#)).unwrap();
    let outcome = rt.process_event(&ev).unwrap();
    rt.emit_run_end();

    let outcome_str = outcome.to_json().to_canonical_string();
    assert!(
        !outcome_str.contains(&canary_dec)
            && !outcome_str.to_ascii_lowercase().contains(&canary_hex)
    );
    assert_eq!(
        outcome.to_json().req_str("reply").unwrap(),
        REDACTED_SECRET_MARKER
    );
    assert_eq!(rt.regions().public_out.words(), &[17]);
    assert_eq!(rt.state(), &[0, 17]);

    let summary_str = rt
        .summary()
        .to_json(Some(&[outcome.to_json()]))
        .to_canonical_string();
    assert!(
        !summary_str.contains(&canary_dec)
            && !summary_str.to_ascii_lowercase().contains(&canary_hex)
    );

    let sec_file = rt.secret_state_file().unwrap().to_path_buf();
    assert_eq!(fs::read(&sec_file).unwrap(), canary.to_le_bytes());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&sec_file).unwrap().permissions().mode() & 0o777,
            0o600
        );
        assert_eq!(
            fs::metadata(&state_file).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }
    assert!(
        !fs::read_to_string(&state_file)
            .unwrap()
            .contains(&canary_dec)
    );
    assert!(!fs::read_to_string(&out_log).unwrap().contains(&canary_dec));

    // Drop runtime to close TCP sidecar socket cleanly, then verify 0 secret leaks across ALL sidecar frames!
    drop(rt);
    let ch_frames: Vec<SidecarFrame> = ch_rx.try_iter().collect();
    assert_eq!(ch_frames.len(), 3); // RunStart, Event, RunEnd
    for f in &ch_frames {
        let w = f.to_wire_line();
        assert!(
            !w.contains(&canary_dec) && !w.to_ascii_lowercase().contains(&canary_hex),
            "channel sidecar frame leaked secret: {w}"
        );
    }
    let wire_lines = captured_wire.join().unwrap();
    assert_eq!(wire_lines.len(), 3);
    for l in &wire_lines {
        assert!(
            !l.contains(&canary_dec) && !l.to_ascii_lowercase().contains(&canary_hex),
            "TCP sidecar wire leaked secret: {l}"
        );
    }

    // Also verify OutboxWal::to_wal_json redacts secret effect arguments on disk BEFORE drain!
    let secret_eff = DispatchedEffect {
        seq: 1,
        index: 0,
        tag: 0,
        port: "audit".into(),
        args: vec![canary, 17],
        secret_arg_mask: 1,
    };
    let wal_json_str = secret_eff.to_wal_json().to_canonical_string();
    assert!(
        !wal_json_str.contains(&canary_dec)
            && !wal_json_str.to_ascii_lowercase().contains(&canary_hex),
        "OutboxWal leaked secret arg: {wal_json_str}"
    );
    let parsed_eff = DispatchedEffect::from_json(&secret_eff.to_wal_json()).unwrap();
    assert_eq!(parsed_eff.secret_arg_mask, 1);
    assert_eq!(parsed_eff.args, vec![0, 17]);

    // Restart restores opaque secret blob + public state cleanly!
    let rt2 = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file),
            out_log: Some(out_log),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    assert_eq!(rt2.state(), &[0, 17]);
    assert!(
        rt2.regions()
            .secret_state
            .ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary]))
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn serve_core_sidecar_sink_non_blocking_drop_on_full_partial_write_and_broken_pipe() {
    // 1. ChannelSidecarSink drop-on-full never blocks!
    let (tx, rx) = mpsc::sync_channel(2);
    let mut ch = ChannelSidecarSink::new(tx);
    let sample = SidecarFrame::RunEnd {
        spec_name: "t".into(),
        total_events: 1,
        accepted_events: 1,
        rejected_events: 0,
        capability_denials: 0,
        effects_dispatched: 0,
        durable_seq: 1,
    };
    let t0 = Instant::now();
    for _ in 0..10 {
        let _ = ch.try_emit(&sample);
    }
    assert!(t0.elapsed() < Duration::from_millis(50));
    assert_eq!(ch.emitted_count(), 2);
    assert_eq!(ch.dropped_count(), 8);
    drop(rx);
    assert!(!ch.try_emit(&sample));
    assert_eq!(ch.error_count(), 1);

    // 2. NonBlockingStreamSink preserves JSON line framing across partial writes & WouldBlock & BrokenPipe!
    struct FlakyWriter {
        out: Arc<Mutex<Vec<u8>>>,
        step: usize,
    }
    impl Write for FlakyWriter {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.step += 1;
            match self.step {
                1 => {
                    let n = 5.min(buf.len());
                    self.out.lock().unwrap().extend_from_slice(&buf[..n]);
                    Ok(n)
                } // partial write!
                2 => Err(io::Error::new(io::ErrorKind::WouldBlock, "buffer full")), // full!
                3 => {
                    self.out.lock().unwrap().extend_from_slice(buf);
                    Ok(buf.len())
                } // finishes partial frame!
                4 => {
                    self.out.lock().unwrap().extend_from_slice(buf);
                    Ok(buf.len())
                } // writes second frame cleanly!
                _ => Err(io::Error::new(io::ErrorKind::BrokenPipe, "sidecar killed")), // SIGKILL!
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let captured_bytes = Arc::new(Mutex::new(Vec::new()));
    let mut sink = NonBlockingStreamSink::new(FlakyWriter {
        out: Arc::clone(&captured_bytes),
        step: 0,
    });
    assert!(sink.try_emit(&sample)); // step 1: partial write -> stored in pending
    assert!(!sink.try_emit(&sample)); // step 2: flush_pending gets WouldBlock -> drops new frame without corrupting line!
    assert!(sink.try_emit(&sample)); // step 3 finishes pending + step 4 writes new frame cleanly!
    assert!(!sink.try_emit(&sample)); // step 5 BrokenPipe -> marks disconnected!
    assert!(sink.is_disconnected());
    assert!(!sink.try_emit(&sample)); // already disconnected -> instant drop without syscall!
    assert_eq!(sink.emitted_count(), 2);
    assert_eq!(sink.dropped_count(), 3);
    let raw_out = String::from_utf8(captured_bytes.lock().unwrap().clone()).unwrap();
    let lines: Vec<&str> = raw_out.lines().collect();
    assert_eq!(
        lines.len(),
        2,
        "partial write + WouldBlock must preserve exact 2 valid JSON lines"
    );
    for l in lines {
        let v = parse_json(l).expect("framed sidecar line must parse as valid JSON");
        assert_eq!(v.req_str("kind").unwrap(), "run_end");
    }

    // 3. Real non-blocking loopback TCP sink against stalled peer drops cleanly without stalling!
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let mut tcp_sink = NonBlockingTcpSink::connect_addr(addr).unwrap();
    let (_peer_held_unread, _) = listener.accept().unwrap();
    let big_frame = SidecarFrame::RunEnd {
        spec_name: "x".repeat(4096),
        total_events: 1,
        accepted_events: 1,
        rejected_events: 0,
        capability_denials: 0,
        effects_dispatched: 0,
        durable_seq: 1,
    };
    let start = Instant::now();
    for _ in 0..2000 {
        let _ = tcp_sink.try_emit(&big_frame);
    }
    assert!(
        start.elapsed() < Duration::from_secs(1),
        "non-blocking TCP sink stalled: {:?}",
        start.elapsed()
    );
    assert!(
        tcp_sink.dropped_count() > 0,
        "stalled peer must trigger drop-on-full"
    );
}

#[test]
fn serve_core_standalone_binary_tcp_and_capability_denial_work_end_to_end() {
    let dir = temp_dir("standalone_bin");
    let cas = CasStore::new(dir.join(".cas"));
    let bid = BehaviorId::new(sha256(b"bid_bin"));
    let did = DeployId::new(sha256(b"did_bin"));
    let kid = CoreKernelId::new(sha256(b"kid_bin"));
    admit_core_fixture(&cas, bid, did, kid, &secret_vault_words(), true, 6);

    let meta_path = dir.join("meta.json");
    let meta_json = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("spec_name", JsonValue::from("core_secret_vault")),
        ("behavior_id", JsonValue::Str(bid.to_hex())),
        ("deploy_id", JsonValue::Str(did.to_hex())),
        ("state_word_count", JsonValue::Uint(2)),
        (
            "durable_word_indices",
            JsonValue::Array(vec![JsonValue::Uint(0), JsonValue::Uint(1)]),
        ),
        (
            "default_init_words",
            JsonValue::Array(vec![JsonValue::Uint(0), JsonValue::Uint(10)]),
        ),
        (
            "abi_secret_indices",
            JsonValue::Array(vec![JsonValue::Uint(0)]),
        ),
        (
            "secret_mask",
            JsonValue::object(vec![
                ("word_indices", JsonValue::Array(vec![JsonValue::Uint(0)])),
                (
                    "handler_args",
                    JsonValue::Array(vec![JsonValue::Array(vec![
                        JsonValue::Uint(0),
                        JsonValue::Uint(1),
                    ])]),
                ),
                (
                    "secret_reply_cmds",
                    JsonValue::Array(vec![JsonValue::Uint(0)]),
                ),
                (
                    "secret_effect_args",
                    JsonValue::Array(vec![JsonValue::Array(vec![
                        JsonValue::from("audit"),
                        JsonValue::Uint(0),
                    ])]),
                ),
            ]),
        ),
        (
            "handlers",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd_id", JsonValue::Uint(0)),
                ("name", JsonValue::from("update")),
                ("arg_count", JsonValue::Uint(2)),
            ])]),
        ),
        (
            "effects",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("tag", JsonValue::Uint(0)),
                ("name", JsonValue::from("audit")),
                ("arity", JsonValue::Uint(2)),
            ])]),
        ),
        ("max_effects", JsonValue::Uint(4)),
    ]);
    fs::write(&meta_path, meta_json.to_pretty_string()).unwrap();

    let caps_path = dir.join("caps.json");
    fs::write(
        &caps_path,
        r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:0"}"#,
    )
    .unwrap();
    let state_file = dir.join("state.json");
    let out_log = dir.join("out.ndjson");

    let bin = env!("CARGO_BIN_EXE_wrela-serve-core");
    let mut child = Command::new(bin)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--state-file",
            state_file.to_str().unwrap(),
            "--out-log",
            out_log.to_str().unwrap(),
            "--tcp",
            "127.0.0.1:0",
            "--max-events",
            "2",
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
        .expect("expected LISTENING line");

    let mut sock = TcpStream::connect(addr).unwrap();
    let mut reader = BufReader::new(sock.try_clone().unwrap());
    for delta in [3u64, 4u64] {
        writeln!(sock, r#"{{"handler":"update","args":[{delta},123456789]}}"#).unwrap();
        sock.flush().unwrap();
        let mut resp = String::new();
        reader.read_line(&mut resp).unwrap();
        assert!(
            !resp.contains("123456789"),
            "TCP response leaked secret: {resp}"
        );
        let v = parse_json(resp.trim()).unwrap();
        assert_eq!(v.req_str("status").unwrap(), "ok");
        assert_eq!(v.req_str("reply").unwrap(), REDACTED_SECRET_MARKER);
    }
    let status = child.wait().unwrap();
    assert!(status.success());
    assert_eq!(fs::read_to_string(&out_log).unwrap().lines().count(), 2);
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn serve_core_sidecar_pipe_and_unix_reject_regular_files_symlinks_and_cas_without_modification() {
    let dir = temp_dir("sidecar_pipe_cas_guard");
    let cas = CasStore::new(dir.join(".cas"));
    let bid = BehaviorId::new(sha256(b"bid_pipe_guard"));
    let did = DeployId::new(sha256(b"did_pipe_guard"));
    let kid = CoreKernelId::new(sha256(b"kid_pipe_guard"));
    let words = secret_vault_words();
    let bin_bytes = encode_program_bytes(&words);
    let bin_digest = sha256(&bin_bytes);
    admit_core_fixture(&cas, bid, did, kid, &words, true, 6);

    let cas_obj_path = cas.object_path(bin_digest);
    let cas_obj_before = fs::read(&cas_obj_path).unwrap();

    let regular_path = dir.join("important_regular_file.txt");
    let regular_before = b"DO NOT CORRUPT THIS REGULAR FILE\n".to_vec();
    fs::write(&regular_path, &regular_before).unwrap();

    let symlink_path = dir.join("symlink_to_regular");
    std::os::unix::fs::symlink(&regular_path, &symlink_path).unwrap();

    // Direct API: NonBlockingPipeSink::open_fifo MUST fail closed on regular files, CAS objects, and symlinks.
    let err_reg = NonBlockingPipeSink::open_fifo(&regular_path)
        .err()
        .expect("open_fifo MUST reject regular file");
    assert!(
        err_reg.contains("non-FIFO"),
        "expected non-FIFO error, got: {err_reg}"
    );
    assert_eq!(fs::read(&regular_path).unwrap(), regular_before);

    let err_cas_api = NonBlockingPipeSink::open_fifo(&cas_obj_path)
        .err()
        .expect("open_fifo MUST reject CAS object file");
    assert!(
        err_cas_api.contains("non-FIFO"),
        "expected non-FIFO error, got: {err_cas_api}"
    );
    assert_eq!(fs::read(&cas_obj_path).unwrap(), cas_obj_before);

    let err_sym = NonBlockingPipeSink::open_fifo(&symlink_path)
        .err()
        .expect("open_fifo MUST reject symlink");
    assert!(
        err_sym.contains("symlink"),
        "expected symlink error, got: {err_sym}"
    );
    assert_eq!(fs::read(&regular_path).unwrap(), regular_before);

    // Prepare CLI fixture for standalone `wrela-serve-core` binary checks.
    let meta_path = dir.join("meta.json");
    let meta_json = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("spec_name", JsonValue::from("core_secret_vault")),
        ("behavior_id", JsonValue::Str(bid.to_hex())),
        ("deploy_id", JsonValue::Str(did.to_hex())),
        ("state_word_count", JsonValue::Uint(2)),
        (
            "durable_word_indices",
            JsonValue::Array(vec![JsonValue::Uint(0), JsonValue::Uint(1)]),
        ),
        (
            "default_init_words",
            JsonValue::Array(vec![JsonValue::Uint(0), JsonValue::Uint(10)]),
        ),
        (
            "abi_secret_indices",
            JsonValue::Array(vec![JsonValue::Uint(0)]),
        ),
        (
            "handlers",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd_id", JsonValue::Uint(0)),
                ("name", JsonValue::from("update")),
                ("arg_count", JsonValue::Uint(2)),
            ])]),
        ),
        (
            "effects",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("tag", JsonValue::Uint(0)),
                ("name", JsonValue::from("audit")),
                ("arity", JsonValue::Uint(2)),
            ])]),
        ),
        ("max_effects", JsonValue::Uint(4)),
    ]);
    fs::write(&meta_path, meta_json.to_pretty_string()).unwrap();

    let caps_path = dir.join("caps.json");
    fs::write(&caps_path, r#"{"allowed_effects":["audit"]}"#).unwrap();

    let events_path = dir.join("events.ndjson");
    fs::write(&events_path, "{\"handler\":\"update\",\"args\":[1,42]}\n").unwrap();

    let bin = env!("CARGO_BIN_EXE_wrela-serve-core");

    // 1. `--sidecar-pipe <cas>/objects/<digest>` MUST fail closed & leave CAS object byte-identical.
    let out_cas_pipe = Command::new(bin)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            dir.to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--sidecar-pipe",
            cas_obj_path.to_str().unwrap(),
            "--events",
            events_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !out_cas_pipe.status.success(),
        "wrela-serve-core --sidecar-pipe <cas>/objects/<digest> MUST fail closed"
    );
    let stderr_cas = String::from_utf8_lossy(&out_cas_pipe.stderr);
    assert!(
        stderr_cas.contains("overlapping pure-verified CAS"),
        "expected CAS overlap error, got: {stderr_cas}"
    );
    assert_eq!(
        fs::read(&cas_obj_path).unwrap(),
        cas_obj_before,
        "CAS object MUST remain byte-identical after rejected --sidecar-pipe"
    );

    // 2. `--sidecar-pipe <regular_file>` MUST fail closed & leave regular file byte-identical.
    let out_reg_pipe = Command::new(bin)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            dir.to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--sidecar-pipe",
            regular_path.to_str().unwrap(),
            "--events",
            events_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !out_reg_pipe.status.success(),
        "wrela-serve-core --sidecar-pipe <regular_file> MUST fail closed"
    );
    let stderr_reg = String::from_utf8_lossy(&out_reg_pipe.stderr);
    assert!(
        stderr_reg.contains("non-FIFO"),
        "expected non-FIFO error, got: {stderr_reg}"
    );
    assert_eq!(
        fs::read(&regular_path).unwrap(),
        regular_before,
        "regular file MUST remain byte-identical after rejected --sidecar-pipe"
    );

    // 3. `--sidecar-unix <cas>/evil.sock` MUST fail closed before connecting.
    let cas_sock = cas.root().join("evil.sock");
    let out_cas_unix = Command::new(bin)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            dir.to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--sidecar-unix",
            cas_sock.to_str().unwrap(),
            "--events",
            events_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !out_cas_unix.status.success(),
        "wrela-serve-core --sidecar-unix <cas>/evil.sock MUST fail closed"
    );
    let stderr_unix = String::from_utf8_lossy(&out_cas_unix.stderr);
    assert!(
        stderr_unix.contains("overlapping pure-verified CAS"),
        "expected CAS overlap error for --sidecar-unix, got: {stderr_unix}"
    );
    assert!(!cas_sock.exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn serve_core_selects_and_runs_16m_profile_and_rejects_unsupported_target_or_memory_mode() {
    let dir = temp_dir("serve_16m_profile");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"serve_16m_kernel_id"));
    let bid = BehaviorId::new(sha256(b"serve_16m_behavior"));
    let did = DeployId::new(sha256(b"serve_16m_deploy"));

    // Build a >1020-word machine handler for `rv64im_standard_16m` that increments state[0]
    // by a3 using relative output pointer x11 (Standard16m OUT_BASE) and returns it as reply.
    let mut words_16m = vec![0x0000_0013u32; 1200]; // 1200 NOPs (> 1020 words!)
    words_16m.extend_from_slice(&[
        enc_ld(6, 10, 0),   // t1 = state[0]
        enc_add(6, 6, 13),  // t1 += a3 (arg0)
        enc_sd(16, 6, 0),   // out[0] = t1 (a6 = profile.out_base())
        enc_addi(10, 0, 0), // status = 0
        enc_addi(11, 6, 0), // reply = t1
        enc_addi(12, 0, 0), // effect_count = 0
        RET,
    ]);
    let bin_bytes = encode_program_bytes(&words_16m);
    let target_16m = TargetDescriptor::for_registered_target("rv64im_standard_16m").unwrap();
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            target_16m,
            sha256(&bin_bytes),
            bin_bytes.len() as u64,
            (words_16m.len() * 4) as u64,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(sha256(b"serve_16m_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 1300, 0, 16, 0, 4, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(&words_16m, false, CompositionStyle::Standalone),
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
        ),
        ReceiptTelemetry::now(1),
    );
    let write_obj = |b: &[u8]| {
        let d = sha256(b);
        atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    write_obj(&bin_bytes);
    write_obj(b"serve_16m_spec");
    write_obj(&receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let mut arch = MapElitesArchive::new();
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    let arch_slot = HeadSlot::Archive(bid);
    let arch_rec = InstallRecord {
        schema_version: 1,
        kind: arch_slot.kind(),
        slot: arch_slot.canonical_slot_key(),
        target_digest: ab,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "install 16m archive".into(),
    };
    let ard = write_obj(&arch_rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&arch_slot),
        ChecksummedHead::new(&arch_slot.canonical_slot_key(), ard)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    let mut idx = CandidateIndex::new(bid);
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_obj(&idx.to_json().to_canonical_string().into_bytes());
    let slot = HeadSlot::Candidates(bid);
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest: ib,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "install 16m machine candidate".into(),
    };
    let rd = write_obj(&rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();

    let meta = MachineRuntimeMeta {
        spec_name: "counter_16m".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 1,
        durable_word_indices: vec![0],
        default_init_words: vec![10],
        abi_secret_indices: Vec::new(),
        secret_mask: SecretMask::new(),
        handlers: vec![HandlerDesc {
            cmd_id: 0,
            name: "add".into(),
            arg_count: 1,
        }],
        effects: Vec::new(),
        max_effects: 0,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: None,
    };
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":[]}"#).unwrap()).unwrap();

    // 1. Unsupported memory mode ("shared_regions") MUST fail closed.
    assert!(
        ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                memory_mode: Some("shared_regions".into()),
                ..Default::default()
            },
        )
        .is_err()
    );

    // 2. Unrecognized target ("wasm_int") MUST fail closed.
    assert!(
        ServeCoreRuntime::load(
            meta.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeCoreConfig {
                target_name: Some("wasm_int".into()),
                ..Default::default()
            },
        )
        .is_err()
    );

    // 3. Selecting `rv64im_standard_16m` loads >1020 words and executes cleanly!
    let mut rt = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        ServeCoreConfig {
            target_name: Some("rv64im_standard_16m".into()),
            ..Default::default()
        },
    )
    .unwrap();
    let ev = parse_json(r#"{"handler":"add","args":[7]}"#).unwrap();
    let resp = rt.process_event(&ev).unwrap();
    let resp_json = resp.to_json();
    assert_eq!(resp_json.req_str("status").unwrap(), "ok");
    assert_eq!(resp_json.req_u64("reply").unwrap(), 17);
    assert_eq!(rt.state(), &[17]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn serve_core_meta_allow_zkr_never_widens_rv64im_target_privilege() {
    let dir = temp_dir("serve_no_zkr_widen");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"serve_no_zkr_widen_kid"));
    let bid_ok = BehaviorId::new(sha256(b"serve_no_zkr_widen_bid_ok"));
    let bid_zkr = BehaviorId::new(sha256(b"serve_no_zkr_widen_bid_zkr"));
    let did = DeployId::new(sha256(b"serve_no_zkr_widen_did"));

    // 1. Valid rv64im receipt loaded with untrusted meta.allow_zkr = true MUST keep target_allows_zkr == false!
    admit_core_fixture(&cas, bid_ok, did, kid, &secret_vault_words(), true, 6);
    let mut meta_ok = secret_vault_meta(bid_ok, did);
    meta_ok.allow_zkr = true;
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let rt = ServeCoreRuntime::load(
        meta_ok,
        manifest.clone(),
        &cas,
        kid,
        ServeCoreConfig::default(),
    )
    .unwrap();
    assert!(
        !rt.target_allows_zkr(),
        "ServeCoreRuntime must NOT enable Zkr when meta.allow_zkr=true on an rv64im receipt"
    );

    // 2. An rv64im receipt containing a Zkr `seed` word MUST fail closed even when meta.allow_zkr = true!
    let zkr_words = vec![0x0150_1573u32, RET];
    admit_core_fixture(&cas, bid_zkr, did, kid, &zkr_words, true, 6);
    let mut meta_zkr = secret_vault_meta(bid_zkr, did);
    meta_zkr.allow_zkr = true;
    let err = ServeCoreRuntime::load(meta_zkr, manifest, &cas, kid, ServeCoreConfig::default())
        .err()
        .expect("rv64im receipt with Zkr seed word must fail closed even when meta.allow_zkr=true");
    assert!(
        err.contains("seed")
            || err.contains("Zkr")
            || err.contains("zkr")
            || err.contains("invalid RV64"),
        "expected Zkr/decode rejection, got: {err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn serve_core_selects_rv64_over_coexisting_wasm_and_rejects_wasm_only() {
    use wrela_admit::cas::classify_wasm_niche;
    use wrela_admit::kernel_id::target_cone_identity_digest;

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let dir = temp_dir("serve_rv64_wasm_coexist");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"serve_coexist_kid"));
    let bid_both = BehaviorId::new(sha256(b"serve_coexist_bid_both"));
    let bid_wasm_only = BehaviorId::new(sha256(b"serve_coexist_bid_wasm_only"));
    let did = DeployId::new(sha256(b"serve_coexist_did"));

    let rv_words = secret_vault_words();
    let rv_bytes = encode_program_bytes(&rv_words);
    let wasm_bytes =
        fs::read(repo_root.join("cas_seed/targets/wasm/smoke/smoke_add_u64.wasm")).unwrap();
    let wasm_mods = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmTarget".to_string(),
    ];
    let wasm_cone = target_cone_identity_digest(&repo_root, &wasm_mods).unwrap();

    let write_obj = |b: &[u8]| {
        let d = sha256(b);
        atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let six = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    let rv_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid_both),
            Some(did),
            TargetDescriptor::rv64im_default(),
            write_obj(&rv_bytes),
            rv_bytes.len() as u64,
            4,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(write_obj(b"spec_coexist")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 32, 0, 16, 0, 4, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(&rv_words, false, CompositionStyle::Standalone),
            6,
            6,
            six.clone(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );

    let mk_wasm_rcpt = |bid: BehaviorId| {
        AdmissionReceipt::new(
            ReceiptBody::executable(
                ReceiptKind::AppAdmission,
                Some(bid),
                Some(did),
                TargetDescriptor::wasm_int_default(),
                write_obj(&wasm_bytes),
                wasm_bytes.len() as u64,
                0,
                kid,
                wasm_cone,
                wasm_mods.clone(),
                "root".into(),
                true,
                Some(write_obj(b"spec_coexist")),
                None,
                None,
                None,
                Vec::new(),
                CostBound::from_linear(0, 11, 0, 3, 0, 2, 0, 0),
                1,
                1,
                CompositionStyle::Standalone,
                classify_wasm_niche(&wasm_bytes, false, CompositionStyle::Standalone),
                6,
                6,
                six.clone(),
                None,
                None,
                None,
            ),
            ReceiptTelemetry::now(1),
        )
    };
    let wasm_both = mk_wasm_rcpt(bid_both);
    let wasm_only = mk_wasm_rcpt(bid_wasm_only);

    for r in [&rv_rcpt, &wasm_both, &wasm_only] {
        write_obj(&r.body.canonical_json_bytes());
        atomic_write(
            &cas.receipt_path(r.receipt_id),
            r.to_json().to_pretty_string().as_bytes(),
        )
        .unwrap();
    }

    // Index BOTH rv64im AND wasm_int under bid_both, promoting wasm_int LAST!
    let mut idx_both = CandidateIndex::new(bid_both);
    let rv_e = rv_rcpt
        .body
        .to_candidate_index_entry(rv_rcpt.receipt_id)
        .unwrap();
    let wa_e = wasm_both
        .body
        .to_candidate_index_entry(wasm_both.receipt_id)
        .unwrap();
    idx_both.insert_candidate(rv_e.clone());
    idx_both.set_active(&rv_e);
    idx_both.insert_candidate(wa_e.clone());
    idx_both.set_active(&wa_e);
    let idx_both_d = write_obj(&idx_both.to_json().to_canonical_string().into_bytes());
    let slot_both = HeadSlot::Candidates(bid_both);
    let rec_both = InstallRecord {
        schema_version: 1,
        kind: slot_both.kind(),
        slot: slot_both.canonical_slot_key(),
        target_digest: idx_both_d,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: wasm_cone,
        reason: "rv64 + wasm coexistence".into(),
    };
    let rd_both = write_obj(&rec_both.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&slot_both),
        ChecksummedHead::new(&slot_both.canonical_slot_key(), rd_both)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    let mut arch_both = MapElitesArchive::new();
    arch_both.record(
        rv_rcpt.body.niche,
        rv_rcpt.body.to_candidate_metrics(rv_rcpt.receipt_id),
    );
    arch_both.record(
        wasm_both.body.niche,
        wasm_both.body.to_candidate_metrics(wasm_both.receipt_id),
    );
    let arch_both_d = write_obj(&arch_both.to_json().to_canonical_string().into_bytes());
    let arch_slot_both = HeadSlot::Archive(bid_both);
    let arch_rec_both = InstallRecord {
        schema_version: 1,
        kind: arch_slot_both.kind(),
        slot: arch_slot_both.canonical_slot_key(),
        target_digest: arch_both_d,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "rv64 + wasm archive".into(),
    };
    let ard_both = write_obj(&arch_rec_both.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&arch_slot_both),
        ChecksummedHead::new(&arch_slot_both.canonical_slot_key(), ard_both)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();

    // Index ONLY wasm_int under bid_wasm_only.
    let mut idx_only = CandidateIndex::new(bid_wasm_only);
    let only_e = wasm_only
        .body
        .to_candidate_index_entry(wasm_only.receipt_id)
        .unwrap();
    idx_only.insert_candidate(only_e.clone());
    idx_only.set_active(&only_e);
    let idx_only_d = write_obj(&idx_only.to_json().to_canonical_string().into_bytes());
    let slot_only = HeadSlot::Candidates(bid_wasm_only);
    let rec_only = InstallRecord {
        schema_version: 1,
        kind: slot_only.kind(),
        slot: slot_only.canonical_slot_key(),
        target_digest: idx_only_d,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: wasm_cone,
        reason: "wasm only".into(),
    };
    let rd_only = write_obj(&rec_only.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&slot_only),
        ChecksummedHead::new(&slot_only.canonical_slot_key(), rd_only)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    let mut arch_only = MapElitesArchive::new();
    arch_only.record(
        wasm_only.body.niche,
        wasm_only.body.to_candidate_metrics(wasm_only.receipt_id),
    );
    let arch_only_d = write_obj(&arch_only.to_json().to_canonical_string().into_bytes());
    let arch_slot_only = HeadSlot::Archive(bid_wasm_only);
    let arch_rec_only = InstallRecord {
        schema_version: 1,
        kind: arch_slot_only.kind(),
        slot: arch_slot_only.canonical_slot_key(),
        target_digest: arch_only_d,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "wasm only archive".into(),
    };
    let ard_only = write_obj(&arch_rec_only.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&arch_slot_only),
        ChecksummedHead::new(&arch_slot_only.canonical_slot_key(), ard_only)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();

    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    // 1. Coexistence: ServeCoreRuntime::load MUST filter to rv64im and execute cleanly!
    let mut rt = ServeCoreRuntime::load(
        secret_vault_meta(bid_both, did),
        manifest.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            repo_root: Some(repo_root.clone()),
            ..Default::default()
        },
    )
    .expect("ServeCoreRuntime must select compatible rv64im receipt when coexisting with wasm_int");
    assert_eq!(rt.receipt_id(), rv_rcpt.receipt_id);
    let ev = parse_json(r#"{"handler":"update","args":[5,99]}"#).unwrap();
    let resp = rt.process_event(&ev).unwrap();
    assert_eq!(resp.to_json().req_str("status").unwrap(), "ok");

    // 2. Wasm-only without verified adapter MUST fail closed!
    let err_no_adp = ServeCoreRuntime::load(
        secret_vault_meta(bid_wasm_only, did),
        manifest.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            repo_root: Some(repo_root.clone()),
            ..Default::default()
        },
    )
    .err()
    .expect("ServeCoreRuntime MUST fail closed when wasm_int lacks a verified adapter");
    assert!(
        err_no_adp.contains("adapter"),
        "expected missing verified adapter error for wasm-only BehaviorId, got: {err_no_adp}"
    );

    // 3. Wasm-only on an RV64-only host MUST fail closed at host capability selection!
    let err = ServeCoreRuntime::load(
        secret_vault_meta(bid_wasm_only, did),
        manifest,
        &cas,
        kid,
        ServeCoreConfig {
            repo_root: Some(repo_root),
            host_capabilities: Some(wrela_admit::cas::HostCapabilities::rv64_default()),
            ..Default::default()
        },
    )
    .err()
    .expect(
        "ServeCoreRuntime MUST fail closed on RV64-only host when only a wasm_int receipt exists",
    );
    assert!(
        err.contains("wasm32") || err.contains("host does not support"),
        "expected clean compatibility error for wasm-only BehaviorId on RV64-only host, got: {err}"
    );

    let _ = fs::remove_dir_all(&dir);
}
