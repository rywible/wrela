use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound,
    CostVec as AdmitCostVec, ReceiptBody, ReceiptKind, ReceiptTelemetry, classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId as AdmitBehaviorId, DeployId as AdmitDeployId, sha256};
use wrela_sidecars::*;
use wrela_spec::{CheckedSpec, check_bytes};

static SERVE_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SERVE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_serve_{tag}_{}_{seq}", std::process::id()));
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
const fn enc_bne(rs1: u32, rs2: u32, imm13: i32) -> u32 {
    let u = (imm13 as u32) & 0x1fff;
    let b12 = (u >> 12) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0x0f;
    let b11 = (u >> 11) & 1;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x1 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}
const fn enc_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}
const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
const RET: u32 = 0x0000_8067;

fn admit_test_machine(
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
            behavior_id: Some(AdmitBehaviorId::new(wrela_admit::sha256::Digest(
                checked.behavior_id.0.0,
            ))),
            deploy_id: Some(AdmitDeployId::new(wrela_admit::sha256::Digest(
                checked.deploy_id.0.0,
            ))),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(sha256(spec_bytes)),
            bin_digest: sha256(&bin_bytes),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::from_linear(0, 32, 0, 16, 0, 4, 0, 0),
            min_n: checked.size_range().0,
            representative_n: checked.representative_n(),
            representative_cost: AdmitCostVec {
                alu: 32,
                mem: 16,
                branch: 4,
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
        let d = sha256(b);
        wrela_admit::cas::atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let write_head = |slot: &wrela_admit::cas::HeadSlot,
                      target: wrela_admit::sha256::Digest,
                      prev: Option<wrela_admit::sha256::Digest>,
                      reason: &str| {
        let rec = wrela_admit::cas::InstallRecord {
            schema_version: 2,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest: target,
            prev_record_digest: prev,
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
        None,
        "fixture archive",
    );
    write_head(
        &wrela_admit::cas::HeadSlot::App(bid),
        receipt.receipt_id,
        None,
        "fixture app",
    );
}

const SERVE_TEST_SPEC: &str = r#"
        machine durable_service {
          state durable count : U64 = 10
          state ephemeral session : U64 = 77
          effect audit(v : U64)
          effect tcp_send(dst : U64, v : U64)
          effect set_timer(delay : U64)
          invariant count >= 0

          on bump(delta : U64, mode : U64) -> Result<U64, Reject> {
            require delta > 0
            next count = count + delta
            next session = session + 1
            emit audit(count)
            reply ok(count)
          }

          on send_net(dst : U64, val : U64) -> Result<U64, Reject> {
            require val > 0
            next count = count + val
            next session = session + 1
            emit tcp_send(dst, val)
            reply ok(count)
          }

          on schedule(delay : U64) -> Result<U64, Reject> {
            require delay > 0
            next count = count + 1
            next session = session + 1
            emit set_timer(delay)
            reply ok(delay)
          }

          budget steps <= 256
          budget effects <= 4
        }
    "#;

fn durable_service_words() -> Vec<u32> {
    let enc_beq = |rs1: u32, rs2: u32, imm13: i32| -> u32 {
        let u = (imm13 as u32) & 0x1fff;
        let b12 = (u >> 12) & 1;
        let b10_5 = (u >> 5) & 0x3f;
        let b4_1 = (u >> 1) & 0x0f;
        let b11 = (u >> 11) & 1;
        (b12 << 31)
            | (b10_5 << 25)
            | ((rs2 & 0x1f) << 20)
            | ((rs1 & 0x1f) << 15)
            | (b4_1 << 8)
            | (b11 << 7)
            | 0x63
    };

    vec![
        enc_ld(5, 10, 0),
        enc_ld(6, 10, 8),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_bne(12, 0, (16 - 4) * 4),
        enc_beq(13, 0, (44 - 5) * 4),
        0x00d2_82b3,
        enc_addi(6, 6, 1),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_sd(17, 0, 0),
        enc_sd(17, 5, 8),
        enc_addi(10, 0, 0),
        enc_addi(11, 5, 0),
        enc_addi(12, 0, 1),
        RET,
        enc_addi(7, 0, 1),
        enc_bne(12, 7, (31 - 17) * 4),
        enc_beq(14, 0, (44 - 18) * 4),
        0x00e2_82b3,
        enc_addi(6, 6, 1),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_sd(17, 7, 0),
        enc_sd(17, 13, 8),
        enc_sd(17, 14, 16),
        enc_addi(10, 0, 0),
        enc_addi(11, 5, 0),
        enc_addi(12, 0, 1),
        RET,
        enc_addi(0, 0, 0),
        enc_addi(7, 0, 2),
        enc_bne(12, 7, (44 - 32) * 4),
        enc_beq(13, 0, (44 - 33) * 4),
        enc_addi(5, 5, 1),
        enc_addi(6, 6, 1),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_sd(17, 7, 0),
        enc_sd(17, 13, 8),
        enc_addi(10, 0, 0),
        enc_addi(11, 13, 0),
        enc_addi(12, 0, 1),
        RET,
        enc_addi(10, 0, 1),
        enc_addi(11, 0, 0),
        enc_addi(12, 0, 0),
        RET,
    ]
}

#[test]
fn capability_manifest_validation_and_loopback_enforcement() {
    let bad_key = parse_json(r#"{"allowed_effects":["audit"],"sneaky":true}"#).unwrap();
    assert!(CapabilityManifest::from_json(&bad_key).is_err());

    let minimal = parse_json(
        r#"{"allowed_effects":["audit","tcp_send","set_timer"],"max_timer_delay_ms":500}"#,
    )
    .unwrap();
    let cap = CapabilityManifest::from_json(&minimal).unwrap();
    assert!(!cap.allow_tcp_send);
    assert_eq!(cap.max_timer_delay_ms, Some(500));

    assert!(cap.validate_tcp_bind("0.0.0.0:8080").is_err());
    assert!(cap.validate_tcp_bind("192.168.1.5:8080").is_err());
    assert!(cap.validate_tcp_bind("127.0.0.1:0").is_ok());
    assert!(cap.validate_tcp_bind("[::1]:0").is_ok());
}

#[test]
fn serve_durable_on_ack_restart_capability_denial_and_reject_rollback() {
    let dir = temp_dir("durable_caps");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"serve_test_kid"));
    let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = durable_service_words();
    admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

    let state_file = dir.join("state.json");
    let out_log = dir.join("effects.ndjson");
    let telemetry_dir = dir.join("telemetry");

    let manifest = CapabilityManifest::from_json(
        &parse_json(
            r#"{"allowed_effects":["audit","tcp_send","set_timer"],"allow_tcp_send":false,"max_timer_delay_ms":100}"#,
        )
        .unwrap(),
    )
    .unwrap();

    let mut rt = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: Some(telemetry_dir.clone()),
            allow_budget_mismatch: false,
        },
    )
    .unwrap();

    // Telemetry run manifest created cleanly under `<telemetry_dir>/runs/`!
    let runs_entries: Vec<_> = fs::read_dir(telemetry_dir.join("runs")).unwrap().collect();
    assert_eq!(runs_entries.len(), 1);

    assert_eq!(rt.state(), &[10, 77]);
    assert_eq!(rt.durable_seq(), 0);

    let ev1 = parse_json(r#"{"handler":"bump","args":[5,0]}"#).unwrap();
    let out1 = rt.process_event(&ev1).unwrap();
    match out1 {
        EventOutcome::Accepted {
            reply,
            durable_seq,
            effects,
            ..
        } => {
            assert_eq!(reply, 15);
            assert_eq!(durable_seq, 1);
            assert_eq!(effects.len(), 1);
            assert_eq!(effects[0].port, "audit");
            assert_eq!(effects[0].args, vec![15]);
        }
        other => panic!("expected Accepted, got {other:?}"),
    }
    assert_eq!(rt.state(), &[15, 78]);

    let ev_rej = parse_json(r#"{"handler":"bump","args":[0,0]}"#).unwrap();
    let out_rej = rt.process_event(&ev_rej).unwrap();
    assert_eq!(out_rej, EventOutcome::Rejected { durable_seq: 1 });
    assert_eq!(rt.state(), &[15, 78]);

    let ev_tcp = parse_json(r#"{"handler":"send_net","args":[1,50]}"#).unwrap();
    let out_tcp = rt.process_event(&ev_tcp).unwrap();
    assert!(matches!(
        out_tcp,
        EventOutcome::CapabilityDenied {
            ref denied_effect,
            durable_seq: 1,
            ..
        } if denied_effect == "tcp_send"
    ));
    assert_eq!(rt.state(), &[15, 78]);

    let ev_timer_bad = parse_json(r#"{"handler":"schedule","args":[500]}"#).unwrap();
    let out_timer_bad = rt.process_event(&ev_timer_bad).unwrap();
    assert!(matches!(
        out_timer_bad,
        EventOutcome::CapabilityDenied {
            ref denied_effect,
            durable_seq: 1,
            ..
        } if denied_effect == "set_timer"
    ));
    assert_eq!(rt.state(), &[15, 78]);
    assert_eq!(rt.summary().capability_denials, 2);

    let log_lines: Vec<String> = fs::read_to_string(&out_log)
        .unwrap()
        .lines()
        .map(str::to_string)
        .collect();
    assert_eq!(log_lines.len(), 1);

    drop(rt);
    let rt2 = ServeRuntime::load(
        checked,
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file),
            init_state: None,
            out_log: Some(out_log),
            telemetry_dir: Some(telemetry_dir),
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    assert_eq!(rt2.durable_seq(), 1);
    assert_eq!(
        rt2.state(),
        &[15, 77],
        "restart must preserve durable count=15 while resetting ephemeral session=77"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn serve_real_loopback_tcp_roundtrip_and_max_events_shutdown() {
    let dir = temp_dir("tcp_roundtrip");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"serve_tcp_kid"));
    let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = durable_service_words();
    admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

    let state_file = dir.join("tcp_state.json");
    let manifest = CapabilityManifest::from_json(
        &parse_json(
            r#"{"allowed_effects":["audit","set_timer"],"max_timer_delay_ms":200,"tcp_bind":"127.0.0.1:0"}"#,
        )
        .unwrap(),
    )
    .unwrap();
    let bind_addr = manifest.validate_tcp_bind("127.0.0.1:0").unwrap();

    let mut rt = ServeRuntime::load(
        checked.clone(),
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();

    let (tx, rx) = mpsc::channel::<SocketAddr>();
    let server_handle = thread::spawn(move || {
        rt.run_tcp_server(bind_addr, Some(2), |addr| {
            tx.send(addr).map_err(|e| e.to_string())
        })?;
        Ok::<ServeSummary, String>(rt.summary())
    });

    let bound_addr = rx.recv().expect("server must send bound loopback address");
    assert!(bound_addr.ip().is_loopback());

    let mut client = TcpStream::connect(bound_addr).expect("TCP client connect must succeed");
    let mut reader = BufReader::new(client.try_clone().unwrap());

    client
        .write_all(b"{\"handler\":\"bump\",\"args\":[3,0]}\n")
        .unwrap();
    client.flush().unwrap();
    let mut resp1 = String::new();
    reader.read_line(&mut resp1).unwrap();
    let j1 = parse_json(resp1.trim()).unwrap();
    assert_eq!(j1.req_str("status").unwrap(), "ok");
    assert_eq!(j1.req_u64("reply").unwrap(), 13);
    assert_eq!(j1.req_u64("durable_seq").unwrap(), 1);
    let effs1 = j1.req_array("dispatched_effects").unwrap();
    assert_eq!(effs1.len(), 1);
    assert_eq!(effs1[0].req_str("port").unwrap(), "audit");
    assert_eq!(effs1[0].req_array("args").unwrap()[0].as_u64(), Some(13));

    client.write_all(b"{\"cmd\":2,\"args\":[50]}\n").unwrap();
    client.flush().unwrap();
    let mut resp2 = String::new();
    reader.read_line(&mut resp2).unwrap();
    let j2 = parse_json(resp2.trim()).unwrap();
    assert_eq!(j2.req_str("status").unwrap(), "ok");
    assert_eq!(j2.req_u64("reply").unwrap(), 50);
    assert_eq!(j2.req_u64("durable_seq").unwrap(), 2);
    let effs2 = j2.req_array("dispatched_effects").unwrap();
    assert_eq!(effs2.len(), 1);
    assert_eq!(effs2[0].req_str("port").unwrap(), "set_timer");

    drop(reader);
    drop(client);

    let summary = server_handle
        .join()
        .expect("server thread must join")
        .expect("server must shut down cleanly after max_events=2");
    assert_eq!(summary.total_events, 2);
    assert_eq!(summary.accepted_events, 2);
    assert_eq!(summary.durable_seq, 2);
    assert_eq!(summary.effects_dispatched, 2);
    assert_eq!(summary.final_state, vec![14, 79]);

    let persisted = DurableStateFile::load_and_verify(
        &state_file,
        AdmitBehaviorId::new(wrela_admit::sha256::Digest(checked.behavior_id.0.0)),
    )
    .unwrap();
    assert_eq!(persisted.seq, 2);
    assert_eq!(persisted.durable_words, vec![14]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_h1_tcp_bind_oversized_line_bad_utf8_and_reset_resilience() {
    let dir = temp_dir("audit_h1_tcp");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"audit_h1_kid"));
    let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = durable_service_words();
    admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

    let strict_manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:45555"}"#).unwrap(),
    )
    .unwrap();
    let mut rt_strict = ServeRuntime::load(
        checked.clone(),
        strict_manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    let bind_err = rt_strict
        .run_tcp_server("127.0.0.1:0".parse().unwrap(), Some(1), |_| Ok(()))
        .expect_err("run_tcp_server must enforce manifest.tcp_bind allowlist");
    assert!(bind_err.contains("tcp_bind"), "got: {bind_err}");

    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:0"}"#).unwrap(),
    )
    .unwrap();
    let mut rt = ServeRuntime::load(
        checked,
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(dir.join("tcp_hardened_state.json")),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();

    let (tx, rx) = mpsc::channel::<SocketAddr>();
    let server_handle = thread::spawn(move || {
        rt.run_tcp_server("127.0.0.1:0".parse().unwrap(), Some(1), |addr| {
            tx.send(addr).map_err(|e| e.to_string())
        })?;
        Ok::<ServeSummary, String>(rt.summary())
    });
    let bound_addr = rx.recv().unwrap();

    {
        let mut c1 = TcpStream::connect(bound_addr).unwrap();
        let oversized = vec![b'A'; MAX_TCP_LINE_BYTES + 4096];
        let _ = c1.write_all(&oversized);
        let _ = c1.flush();
        let mut r1 = BufReader::new(c1);
        let mut resp = String::new();
        r1.read_line(&mut resp).unwrap();
        let j = parse_json(resp.trim()).unwrap();
        assert_eq!(j.req_str("status").unwrap(), "error");
        assert!(
            j.req_str("error").unwrap().contains("maximum allowed size"),
            "got: {j:?}"
        );
    }

    {
        let mut c2 = TcpStream::connect(bound_addr).unwrap();
        c2.write_all(b"\xff\xfe\xfd\n").unwrap();
        c2.flush().unwrap();
        let mut r2 = BufReader::new(c2);
        let mut resp = String::new();
        r2.read_line(&mut resp).unwrap();
        let j = parse_json(resp.trim()).unwrap();
        assert_eq!(j.req_str("status").unwrap(), "error");
        assert!(j.req_str("error").unwrap().contains("UTF-8"), "got: {j:?}");
    }

    {
        let c3 = TcpStream::connect(bound_addr).unwrap();
        drop(c3);
    }

    {
        let mut c4 = TcpStream::connect(bound_addr).unwrap();
        c4.write_all(b"{\"handler\":\"bump\",\"args\":[4,0]}\n")
            .unwrap();
        c4.flush().unwrap();
        let mut r4 = BufReader::new(c4);
        let mut resp = String::new();
        r4.read_line(&mut resp).unwrap();
        let j = parse_json(resp.trim()).unwrap();
        assert_eq!(j.req_str("status").unwrap(), "ok");
        assert_eq!(j.req_u64("reply").unwrap(), 14);
        assert_eq!(j.req_u64("durable_seq").unwrap(), 1);
    }

    let summary = server_handle
        .join()
        .expect("server thread must not panic")
        .expect("server must survive hostile clients and exit cleanly after max_events=1");
    assert_eq!(summary.accepted_events, 1);
    assert_eq!(summary.final_state, vec![14, 78]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_h2_state_domain_evaluator_state_file_hardening_and_seq_overflow() {
    let rl_src = r#"
            machine rl_check {
              param cap : U64 = 10
              state durable tokens : U64 = 10
              state durable active : Bool = true
              state durable mask : Bitset<4> = 0
              invariant tokens <= cap
              invariant (tokens / 0 == 0) && (tokens % 0 == tokens) && ((1 << 64) == 1)
              on tick() -> Result<U64, Reject> {
                reply ok(tokens)
              }
              budget steps <= 64
            }
        "#;
    let rl_checked = check_bytes(rl_src.as_bytes(), DEFAULTS).unwrap();
    assert!(validate_state_domain(&rl_checked.lowered, &[10, 1, 0x0f]).is_ok());
    let err_inv = validate_state_domain(&rl_checked.lowered, &[11, 1, 0])
        .expect_err("tokens=11 must violate tokens <= 10");
    assert!(err_inv.contains("invariant"), "got: {err_inv}");
    let err_bool = validate_state_domain(&rl_checked.lowered, &[5, 2, 0])
        .expect_err("Bool=2 must be rejected");
    assert!(err_bool.contains("Bool"), "got: {err_bool}");
    let err_bs = validate_state_domain(&rl_checked.lowered, &[5, 1, 0x10])
        .expect_err("Bitset<4>=0x10 must be rejected");
    assert!(err_bs.contains("width (4)"), "got: {err_bs}");

    let comp_src = r#"
            machine c_seats {
              param cap : U64 = 4
              state durable taken : Bitset<4> = 0
              effect booked(s : U64)
              invariant popcount(taken) <= cap
              on res() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                emit booked(s)
                reply ok(s)
              }
            }
            machine c_ledger {
              state durable bal : Array<U64>[2]
              invariant sum(bal) <= 1000
              on pay(s : U64) -> Result<Unit, Reject> {
                require bal[0] >= 10
                next bal[0] = bal[0] - 10
                next bal[1] = bal[1] + 10
                reply ok(())
              }
            }
            compose c_gw {
              use seats : c_seats
              use ledger : c_ledger
              route seats.booked(s) -> ledger.pay(s)
              expose on book() -> seats.res()
              invariant ledger.bal[1] == popcount(seats.taken) * 10
              invariant exists k in 0..2: ledger.bal[k] == ledger.bal[k]
              invariant count(j in 0..4: bit(seats.taken, j)) == popcount(seats.taken)
              invariant let c = popcount(seats.taken) in (if c == 0 then ledger.bal[1] == 0 else ledger.bal[1] >= 10)
              budget steps <= 256
            }
        "#;
    let comp_checked = check_bytes(comp_src.as_bytes(), DEFAULTS).unwrap();
    assert!(validate_state_domain(&comp_checked.lowered, &[0b11, 100, 20]).is_ok());
    let err_child = validate_state_domain(&comp_checked.lowered, &[0, 1001, 0])
        .expect_err("child invariant sum(bal) <= 1000 violation must fail");
    assert!(err_child.contains("composeDomain"), "got: {err_child}");
    let err_prod = validate_state_domain(&comp_checked.lowered, &[0b01, 100, 0])
        .expect_err("product invariant bal[1] != popcount(taken)*10 must fail");
    assert!(err_prod.contains("composeDomain"), "got: {err_prod}");

    let bid = rl_checked.behavior_id;
    let bad_ver = parse_json(&format!(
        r#"{{"schema_version":2,"behavior_id":"{bid}","seq":0,"durable_words":[10,1,0]}}"#
    ))
    .unwrap();
    assert!(
        DurableStateFile::from_json(&bad_ver)
            .unwrap_err()
            .contains("schema_version")
    );
    let bad_key = parse_json(&format!(
        r#"{{"schema_version":1,"behavior_id":"{bid}","seq":0,"durable_words":[10,1,0],"extra":1}}"#
    ))
    .unwrap();
    assert!(
        DurableStateFile::from_json(&bad_key)
            .unwrap_err()
            .contains("unknown key")
    );

    let dir = temp_dir("audit_h2_serve");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"audit_h2_kid"));
    let bounded_spec = r#"
            machine bounded_cnt {
              state durable count : U64 = 10
              state ephemeral session : U64 = 77
              effect audit(v : U64)
              effect tcp_send(dst : U64, v : U64)
              effect set_timer(delay : U64)
              invariant count <= 20
              on bump(delta : U64, mode : U64) -> Result<U64, Reject> {
                require delta > 0
                require count + delta <= 20
                next count = count + delta
                next session = session + 1
                emit audit(count)
                reply ok(count)
              }
              budget steps <= 256
              budget effects <= 4
            }
        "#;
    let checked = check_bytes(bounded_spec.as_bytes(), DEFAULTS).unwrap();
    let words = durable_service_words();
    admit_test_machine(&cas, &checked, bounded_spec.as_bytes(), &words, kid);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    let sf_new = dir.join("never_created.json");
    let err_init = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(sf_new.clone()),
            init_state: Some(vec![25, 0]),
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("out-of-domain --init-state must be rejected");
    assert!(err_init.contains("invariant"), "got: {err_init}");
    assert!(!sf_new.exists());

    let sf_bad = dir.join("bad_domain_state.json");
    DurableStateFile {
        schema_version: 1,
        behavior_id: AdmitBehaviorId::new(wrela_admit::sha256::Digest(checked.behavior_id.0.0)),
        seq: 3,
        durable_words: vec![99],
    }
    .save_atomic(&sf_bad)
    .unwrap();
    let err_loaded = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(sf_bad),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("out-of-domain --state-file must be rejected");
    assert!(err_loaded.contains("invariant"), "got: {err_loaded}");

    let sf_existing = dir.join("existing_state.json");
    DurableStateFile {
        schema_version: 1,
        behavior_id: AdmitBehaviorId::new(wrela_admit::sha256::Digest(checked.behavior_id.0.0)),
        seq: u64::MAX,
        durable_words: vec![10],
    }
    .save_atomic(&sf_existing)
    .unwrap();
    let err_conflict = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(sf_existing.clone()),
            init_state: Some(vec![12, 77]),
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("--init-state with existing --state-file must be rejected");
    assert!(err_conflict.contains("--init-state"), "got: {err_conflict}");

    let mut rt_max = ServeRuntime::load(
        checked,
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(sf_existing),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    let err_ovf = rt_max
        .process_command(0, [1, 0, 0])
        .expect_err("seq == u64::MAX must trigger overflow error");
    assert!(err_ovf.contains("overflow"), "got: {err_ovf}");
    assert_eq!(rt_max.state(), &[10, 77]);
    assert_eq!(rt_max.durable_seq(), u64::MAX);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_h3_serve_bare_relative_subprocess_entry() {
    if std::env::var_os("WRELA_SERVE_BARE_REL_TEST").is_none() {
        return;
    }
    let cas_path = PathBuf::from(std::env::var("WRELA_SERVE_BARE_REL_CAS").unwrap());
    let cas = CasStore::new(&cas_path);
    let kid = CoreKernelId::new(sha256(b"audit_h3_bare_rel_kid"));
    let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let mut rt = ServeRuntime::load(
        checked,
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(PathBuf::from("state.json")),
            init_state: None,
            out_log: Some(PathBuf::from("effects.ndjson")),
            telemetry_dir: Some(PathBuf::from("tel_rel")),
            allow_budget_mismatch: false,
        },
    )
    .expect("bare relative --state-file, --out-log, and --telemetry-dir must load cleanly");
    let out = rt.process_command(0, [2, 0, 0]).unwrap();
    assert!(matches!(
        out,
        EventOutcome::Accepted {
            reply: 12,
            durable_seq: 1,
            ..
        }
    ));
}

#[test]
fn audit_h3_symlinks_cas_overlap_telemetry_dir_preopen_and_bare_relative_state() {
    use std::os::unix::fs::symlink;
    use std::process::Command;

    let dir = temp_dir("audit_h3_paths");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"audit_h3_bare_rel_kid"));
    let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = durable_service_words();
    admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    // 1. Symlink --state-file, --out-log, and --telemetry-dir rejected!
    let real_target = dir.join("real_target.json");
    fs::write(&real_target, b"{}").unwrap();
    let sym_state = dir.join("sym_state.json");
    symlink(&real_target, &sym_state).unwrap();
    let err_sym_sf = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(sym_state),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("symlink --state-file must be rejected");
    assert!(err_sym_sf.contains("symlink"), "got: {err_sym_sf}");

    let dangling_log = dir.join("dangling_log.ndjson");
    symlink(dir.join("nonexistent_target"), &dangling_log).unwrap();
    let err_sym_log = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: Some(dangling_log),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("dangling symlink --out-log must be rejected");
    assert!(err_sym_log.contains("symlink"), "got: {err_sym_log}");

    // 2. Non-regular file (directory) for --state-file and --out-log rejected!
    let sub_dir = dir.join("a_dir");
    fs::create_dir_all(&sub_dir).unwrap();
    assert!(
        ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(sub_dir.clone()),
                init_state: None,
                out_log: None,
                telemetry_dir: None,
                allow_budget_mismatch: false,
            },
        )
        .is_err()
    );
    assert!(
        ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: None,
                init_state: None,
                out_log: Some(sub_dir),
                telemetry_dir: None,
                allow_budget_mismatch: false,
            },
        )
        .is_err()
    );

    // 3. Paths inside `cas.root()` (direct AND via symlinked ancestor dir!) rejected
    //    for --state-file, --out-log, AND --telemetry-dir!
    let direct_cas = cas.root().join("evil_state.json");
    let err_ver = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(direct_cas),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("--state-file inside CAS dir must be rejected");
    assert!(err_ver.contains("CAS"), "got: {err_ver}");

    let sym_dir = dir.join("sneaky_link_to_cas");
    symlink(cas.root(), &sym_dir).unwrap();
    let err_ver_sym = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: Some(sym_dir.join("evil_log.ndjson")),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("--out-log under symlinked CAS dir must be rejected");
    assert!(err_ver_sym.contains("CAS"), "got: {err_ver_sym}");

    let err_tel_cas = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(cas.root().join("telemetry_evil")),
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("--telemetry-dir inside CAS dir must be rejected");
    assert!(err_tel_cas.contains("CAS"), "got: {err_tel_cas}");

    let err_tel_sym = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(sym_dir.join("tel_sym_evil")),
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("--telemetry-dir under symlinked CAS dir must be rejected");
    assert!(err_tel_sym.contains("CAS"), "got: {err_tel_sym}");

    // 4. Overlapping --state-file and --out-log rejected!
    let overlap_a = dir.join("same.json");
    let overlap_b = dir.join(".").join("same.json");
    let err_overlap = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(overlap_a),
            init_state: None,
            out_log: Some(overlap_b),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("overlapping --state-file and --out-log must be rejected");
    assert!(err_overlap.contains("overlapping"), "got: {err_overlap}");

    // 5. Unwritable --out-log fails at ServeRuntime::load BEFORE save_atomic writes --state-file!
    let sf_never = dir.join("state_after_bad_log.json");
    let bad_log = real_target.join("cannot_be_child_of_regular_file.ndjson");
    let err_log = ServeRuntime::load(
        checked,
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(sf_never.clone()),
            init_state: None,
            out_log: Some(bad_log),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("unwritable --out-log must fail at startup");
    assert!(err_log.contains("--out-log"), "got: {err_log}");
    assert!(!sf_never.exists());

    // 6. Bare relative `--state-file state.json --out-log effects.ndjson --telemetry-dir tel_rel` works!
    let rel_cwd = dir.join("rel_cwd");
    fs::create_dir_all(&rel_cwd).unwrap();
    let status = Command::new(std::env::current_exe().unwrap())
        .current_dir(&rel_cwd)
        .env("WRELA_SERVE_BARE_REL_TEST", "1")
        .env("WRELA_SERVE_BARE_REL_CAS", cas.root().as_os_str())
        .args([
            "--exact",
            "audit_h3_serve_bare_relative_subprocess_entry",
            "--nocapture",
        ])
        .status()
        .expect("spawn bare relative serve subprocess");
    assert!(status.success(), "bare relative serve subprocess failed");
    assert!(rel_cwd.join("state.json").is_file());
    assert!(rel_cwd.join("effects.ndjson").is_file());
    assert!(rel_cwd.join("tel_rel").join("runs").is_dir());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_l10_unknown_effect_tag_not_masked_by_earlier_capability_denial() {
    let dir = temp_dir("audit_l10_eff_order");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"audit_l10_kid"));
    let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();

    let words = vec![
        enc_ld(5, 10, 0),
        enc_ld(6, 10, 8),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_addi(7, 0, 1),
        enc_sd(17, 7, 0),
        enc_addi(7, 0, 99),
        enc_sd(17, 7, 32),
        enc_addi(10, 0, 0),
        enc_addi(11, 0, 0),
        enc_addi(12, 0, 2),
        RET,
    ];
    admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit","tcp_send"],"allow_tcp_send":false}"#).unwrap(),
    )
    .unwrap();
    let mut rt = ServeRuntime::load(
        checked,
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();

    let err = rt.process_command(0, [1, 0, 0]).expect_err(
        "unknown effect tag 99 MUST NOT be masked by earlier capability denial on tag 1",
    );
    assert!(
        err.contains("CONSTITUTIONAL VIOLATION") && err.contains("99"),
        "unexpected error: {err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn outbox_wal_crash_recovery_advisory_lock_and_telemetry_error_isolation() {
    let dir = temp_dir("outbox_lock_tel_isolation");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"outbox_lock_kid"));
    let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = durable_service_words();
    admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

    let state_file = dir.join("state.json");
    let out_log = dir.join("effects.ndjson");
    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"allow_tcp_send":true}"#).unwrap(),
    )
    .unwrap();

    // 1. Advisory lock rejects concurrent writers on `--state-file` AND `--out-log`!
    let mut rt1 = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();

    let dup_sf_err = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("concurrent ServeRuntime on same --state-file MUST be refused by advisory lock");
    assert!(dup_sf_err.contains("lock"), "got: {dup_sf_err}");

    let dup_log_err = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .err()
    .expect("concurrent ServeRuntime on same --out-log MUST be refused by advisory lock");
    assert!(dup_log_err.contains("lock"), "got: {dup_log_err}");

    // Commit seq=1 cleanly so state_file exists with `0600` permissions on Unix.
    let ev1 = parse_json(r#"{"handler":"bump","args":[5,0]}"#).unwrap();
    let _ = rt1.process_event(&ev1).unwrap();
    assert_eq!(rt1.summary().durable_seq, 1);
    assert!(rt1.pending_outbox_entries().is_empty());

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let sf_mode = fs::metadata(&state_file).unwrap().permissions().mode() & 0o777;
        assert_eq!(
            sf_mode, 0o600,
            "DurableStateFile must be written with 0600 permissions"
        );
        let wal_path = outbox_wal_path(&state_file);
        if wal_path.exists() {
            let wal_mode = fs::metadata(&wal_path).unwrap().permissions().mode() & 0o777;
            assert_eq!(
                wal_mode, 0o600,
                "OutboxWal must be written with 0600 permissions"
            );
        }
    }
    drop(rt1); // releases both locks!

    // 2. Crash simulation:
    //    - Truncate `out_log` to simulate crash right AFTER `state_file` fsync BEFORE `--out-log` write!
    //    - Plant a COMMITTED pending outbox entry (`seq=1`, `out_log_acked=false`, `adapters_required=true`)
    //      AND an UNCOMMITTED outbox entry (`seq=2 > committed_seq=1`) simulating crash BEFORE `state_file` fsync!
    fs::write(&out_log, "").unwrap();
    let wal_path = outbox_wal_path(&state_file);
    let mut simulated_wal = OutboxWal::empty(AdmitBehaviorId::new(wrela_admit::sha256::Digest(
        checked.behavior_id.0.0,
    )));
    simulated_wal.upsert_entry(OutboxEntry {
        seq: 1,
        effects: vec![DispatchedEffect {
            seq: 1,
            index: 0,
            tag: 0,
            port: "audit".to_string(),
            args: vec![15],
            secret_arg_mask: 0,
        }],
        out_log_acked: false,
        adapter_acked_count: 0,
        adapters_required: true,
    });
    simulated_wal.upsert_entry(OutboxEntry {
        seq: 2,
        effects: vec![DispatchedEffect {
            seq: 2,
            index: 0,
            tag: 0,
            port: "audit".to_string(),
            args: vec![999],
            secret_arg_mask: 0,
        }],
        out_log_acked: false,
        adapter_acked_count: 0,
        adapters_required: false,
    });
    simulated_wal.save_atomic(&wal_path).unwrap();

    // Restart: MUST discard uncommitted `seq=2`, immediately drain `--out-log` for committed `seq=1`,
    //          and keep `seq=1` pending ONLY for the adapter until `register_adapter` drains it!
    let mut rt2 = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    let log_after_restart = fs::read_to_string(&out_log).unwrap();
    assert_eq!(
        log_after_restart.lines().count(),
        1,
        "committed seq=1 outbox entry must be drained to --out-log on restart"
    );
    assert!(
        !log_after_restart.contains("999"),
        "uncommitted seq=2 outbox entry must be discarded on restart"
    );
    assert_eq!(rt2.pending_outbox_entries().len(), 1);
    assert!(rt2.pending_outbox_entries()[0].out_log_acked);

    // Register PostgresAdapter bound to `"audit"` -> idempotently drains `seq=1` adapter effect & clears WAL!
    let pg_journal = dir.join("pg_outbox.ndjson");
    let pg = PostgresAdapter::new(&pg_journal).with_ports(vec!["audit".to_string()]);
    rt2.register_adapter(Box::new(pg)).unwrap();
    assert!(
        rt2.pending_outbox_entries().is_empty(),
        "register_adapter must idempotently drain committed outbox entry and clear WAL"
    );
    // Calling `drain_outbox()` again is a 0-op idempotent no-op!
    assert_eq!(rt2.drain_outbox().unwrap(), 0);
    let pg_lines = fs::read_to_string(&pg_journal).unwrap();
    assert_eq!(pg_lines.lines().count(), 1);
    drop(rt2);

    // 2b. Idempotent dedup: if crash happened AFTER `--out-log` write but BEFORE marking `out_log_acked=true`,
    //     restarting MUST NOT duplicate `(seq=1, index=0)` in `--out-log`!
    let mut dup_wal = OutboxWal::empty(AdmitBehaviorId::new(wrela_admit::sha256::Digest(
        checked.behavior_id.0.0,
    )));
    dup_wal.upsert_entry(OutboxEntry {
        seq: 1,
        effects: vec![DispatchedEffect {
            seq: 1,
            index: 0,
            tag: 0,
            port: "audit".to_string(),
            args: vec![15],
            secret_arg_mask: 0,
        }],
        out_log_acked: false,
        adapter_acked_count: 1,
        adapters_required: false,
    });
    dup_wal.save_atomic(&wal_path).unwrap();
    let rt_dedup = ServeRuntime::load(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    assert!(rt_dedup.pending_outbox_entries().is_empty());
    assert_eq!(
        fs::read_to_string(&out_log).unwrap().lines().count(),
        1,
        "idempotent recovery MUST NOT duplicate already-logged (seq=1, index=0) in --out-log"
    );
    drop(rt_dedup);

    // 3. Post-commit telemetry failure isolation:
    //    Point `WrelaCollector` at a guaranteed-closed loopback port with batch_size=1.
    //    `process_event` MUST commit state AND return `Ok(EventOutcome::Accepted)` (NEVER `Err`!),
    //    while incrementing `telemetry_errors()`!
    let ephemeral_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let dead_collector_addr = ephemeral_listener.local_addr().unwrap();
    drop(ephemeral_listener);

    let tel_iso_dir = dir.join("tel_iso");
    let checked_bid = checked.behavior_id;
    let mut rt_iso = ServeRuntime::load_with_options(
        checked,
        manifest,
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: Some(tel_iso_dir),
            allow_budget_mismatch: false,
        })
        .with_telemetry_policy(TelemetryPolicy {
            sink: TelemetrySink::WrelaCollector(dead_collector_addr),
            ..TelemetryPolicy::default()
        }),
    )
    .unwrap();
    rt_iso.set_telemetry_flush_batch_size(1);

    let outcome = rt_iso
        .process_event(&ev1)
        .expect("committed transaction MUST NOT fail because a collector TCP sink is down");
    assert!(matches!(
        outcome,
        EventOutcome::Accepted { durable_seq: 2, .. }
    ));
    assert!(
        rt_iso.telemetry_errors() >= 1,
        "down collector sink failure must be recorded in telemetry_errors()"
    );
    let persisted = DurableStateFile::load_and_verify(
        &state_file,
        AdmitBehaviorId::new(wrela_admit::sha256::Digest(checked_bid.0.0)),
    )
    .unwrap();
    assert_eq!(persisted.seq, 2);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slowloris_tcp_dos_mitigation_streaming_events_and_allow_tcp_send_uniform() {
    let dir = temp_dir("slowloris_allow_tcp");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"slowloris_kid"));
    let checked = check_bytes(SERVE_TEST_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = durable_service_words();
    admit_test_machine(&cas, &checked, SERVE_TEST_SPEC.as_bytes(), &words, kid);

    // 1. Uniform `allow_tcp_send` enforcement across `"tcp_send"`, `"http_post"`, `"http_get"`,
    //    AND `PostgresAdapter` / `RabbitMqAdapter` when configured with `loopback_endpoint`!
    let manifest_no_tcp = CapabilityManifest::from_json(
        &parse_json(
            r#"{"allowed_effects":["audit","tcp_send","http_post","http_get","pg_commit","rmq_ack"],"allow_tcp_send":false}"#,
        )
        .unwrap(),
    )
    .unwrap();
    for port in ["tcp_send", "http_post", "http_get"] {
        let meta = wrela_spec::EffectMeta {
            tag: 1,
            name: port.to_string(),
            arity: 2,
            param_names: vec!["dst".to_string(), "v".to_string()],
        };
        let rec = wrela_admit::elf::EffectRecord {
            tag: 1,
            arg0: 1,
            arg1: 2,
            arg2: 0,
        };
        let err = manifest_no_tcp
            .check_effect_port(&meta.name, &rec)
            .expect_err(&format!("allow_tcp_send=false MUST deny '{port}'"));
        assert!(err.contains("allow_tcp_send"), "port={port}, err={err}");
    }
    let pg_tcp = PostgresAdapter::new(dir.join("pg_no_tcp.ndjson"))
        .with_loopback_endpoint("127.0.0.1:5432")
        .unwrap();
    let mut rt_no_tcp = ServeRuntime::load(
        checked.clone(),
        manifest_no_tcp.clone(),
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    let pg_err = rt_no_tcp
        .register_adapter(Box::new(pg_tcp))
        .expect_err("PostgresAdapter with loopback_endpoint MUST require allow_tcp_send=true");
    assert!(pg_err.contains("allow_tcp_send"), "got: {pg_err}");

    let rmq_tcp = RabbitMqAdapter::new(dir.join("rmq_no_tcp.ndjson"))
        .with_loopback_endpoint("127.0.0.1:5672")
        .unwrap();
    let rmq_err = rt_no_tcp
        .register_adapter(Box::new(rmq_tcp))
        .expect_err("RabbitMqAdapter with loopback_endpoint MUST require allow_tcp_send=true");
    assert!(rmq_err.contains("allow_tcp_send"), "got: {rmq_err}");

    // 2. Streaming `--events` via `BufReader` + symlink rejection!
    let events_path = dir.join("stream.ndjson");
    fs::write(
        &events_path,
        "{\"handler\":\"bump\",\"args\":[3,0]}\n{\"handler\":\"bump\",\"args\":[4,0]}\n",
    )
    .unwrap();
    let resps = rt_no_tcp.run_events_file(&events_path, None).unwrap();
    assert_eq!(resps.len(), 2);
    assert_eq!(rt_no_tcp.state()[0], 17);

    #[cfg(unix)]
    {
        let sym_events = dir.join("sym_events.ndjson");
        std::os::unix::fs::symlink(&events_path, &sym_events).unwrap();
        let sym_err = rt_no_tcp
            .run_events_file(&sym_events, None)
            .expect_err("symlinked --events must be refused");
        assert!(sym_err.contains("symlink"), "got: {sym_err}");
    }

    // 3. Slowloris TCP DoS mitigation:
    //    Client #1 opens a connection, writes partial `"{"` without `\n`, and stalls forever.
    //    Client #2 connects concurrently, sends a valid JSON event + `\n`, and MUST receive
    //    `status: "ok"` immediately (< 350ms, well below the 500ms Slowloris timeout)!
    let tcp_manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:0"}"#).unwrap(),
    )
    .unwrap();
    let mut rt_tcp = ServeRuntime::load(
        checked,
        tcp_manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();

    let (addr_tx, addr_rx) = mpsc::channel::<SocketAddr>();
    let server = thread::spawn(move || {
        rt_tcp
            .run_tcp_server("127.0.0.1:0".parse().unwrap(), Some(1), |addr| {
                addr_tx.send(addr).unwrap();
                Ok(())
            })
            .unwrap();
        rt_tcp
    });

    let addr = addr_rx.recv().unwrap();

    // Slowloris Client #1: partial line, never sends newline!
    let mut slow_client = TcpStream::connect(addr).unwrap();
    slow_client.write_all(b"{\"handler\":\"depos").unwrap();
    slow_client.flush().unwrap();
    thread::sleep(Duration::from_millis(20));

    // Legitimate Client #2: connects concurrently and MUST NOT be blocked by Slowloris Client #1!
    let t0 = Instant::now();
    let mut fast_client = TcpStream::connect(addr).unwrap();
    fast_client
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    fast_client
        .write_all(b"{\"handler\":\"bump\",\"args\":[7,0]}\n")
        .unwrap();
    fast_client.flush().unwrap();
    let mut fast_reader = BufReader::new(fast_client);
    let mut line = String::new();
    fast_reader.read_line(&mut line).unwrap();
    let fast_elapsed = t0.elapsed();
    let parsed = parse_json(line.trim()).unwrap();
    assert_eq!(parsed.req_str("status").unwrap(), "ok");
    assert_eq!(parsed.req_u64("reply").unwrap(), 17);
    assert!(
        fast_elapsed < Duration::from_millis(400),
        "Slowloris client stalled legitimate client for {:?}!",
        fast_elapsed
    );

    // Server shuts down cleanly once Slowloris Client #1 hits TCP_LINE_READ_TIMEOUT (500ms)!
    let rt_done = server.join().unwrap();
    assert_eq!(rt_done.summary().total_events, 1);
    drop(slow_client);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pr4b_event_outcome_to_json_and_regions_zero_leak_and_0600_restart() {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    const SECRET_SPEC: &str = r#"
machine pr4b_secret_vault {
  state durable secret_blob : U64 secret = 0
  state durable pub_count : U64 = 10
  effect audit(v : U64 secret, pub_tag : U64)
  invariant pub_count >= 0

  on update(delta : U64, new_sec : U64 secret) -> Result<U64 secret, Reject> {
    require delta > 0
    next pub_count = pub_count + delta
    next secret_blob = new_sec
    emit audit(new_sec, pub_count)
    reply ok(new_sec)
  }

  budget steps <= 256
  budget effects <= 4
}
"#;
    let dir = temp_dir("pr4b_abi_regions");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"pr4b_abi_kid"));
    let checked = check_bytes(SECRET_SPEC.as_bytes(), DEFAULTS).unwrap();
    assert_eq!(checked.secret_word_indices(), &[0]);

    // Writes secret_blob strictly to SECRET_STATE_BASE (x26) and pub_count strictly to PUBLIC_OUT_BASE (x25).
    let words = vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(5, 10, 0),    // t0 = secret_blob
        enc_ld(6, 10, 8),    // t1 = pub_count
        enc_add(6, 6, 13),   // pub_count += delta (a3)
        enc_sd(25, 6, 0),    // PUBLIC_OUT_BASE[0] = pub_count
        enc_sd(26, 14, 0),   // SECRET_STATE_BASE[0] = new_sec (a4)
        enc_sd(17, 0, 0),    // eff0.tag = 0 (audit)
        enc_sd(17, 14, 8),   // eff0.arg0 = new_sec (secret)
        enc_sd(17, 6, 16),   // eff0.arg1 = pub_count (public)
        enc_addi(10, 0, 0),  // status = 0
        enc_addi(11, 14, 0), // reply = new_sec (secret!)
        enc_addi(12, 0, 1),  // effect_count = 1
        RET,
    ];
    admit_test_machine(&cas, &checked, SECRET_SPEC.as_bytes(), &words, kid);

    let canary: u64 = 0x5EC7_E700_CAFE_BABE;
    let canary_dec = canary.to_string();
    let canary_hex = format!("{canary:x}");

    // OpaqueSecretBlob Debug MUST NEVER print secret bytes!
    let blob = OpaqueSecretBlob::from_secret_words(&[canary]);
    let dbg = format!("{blob:?}");
    assert!(!dbg.contains(&canary_dec) && !dbg.to_ascii_lowercase().contains(&canary_hex));
    assert!(dbg.contains("redacted"));

    let state_file = dir.join("state.json");
    let out_log = dir.join("out.ndjson");
    let tel_dir = dir.join("telemetry");
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    let mut rt = ServeRuntime::load_with_options(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: Some(tel_dir.clone()),
            allow_budget_mismatch: false,
        }),
    )
    .unwrap();

    let outcome = rt
        .process_event(
            &parse_json(&format!(r#"{{"handler":"update","args":[5,{canary}]}}"#)).unwrap(),
        )
        .unwrap();
    let outcome_json = outcome.to_json();
    let outcome_str = outcome_json.to_canonical_string();
    assert!(
        !outcome_str.contains(&canary_dec)
            && !outcome_str.to_ascii_lowercase().contains(&canary_hex),
        "EventOutcome::to_json() leaked secret canary: {outcome_str}"
    );
    assert_eq!(
        outcome_json.req_str("reply").unwrap(),
        REDACTED_SECRET_MARKER
    );
    assert_eq!(
        outcome_json.req_array("effects").unwrap()[0]
            .req_array("args")
            .unwrap()[0]
            .as_str(),
        Some(REDACTED_SECRET_MARKER)
    );
    assert_eq!(
        outcome_json.req_array("effects").unwrap()[0]
            .req_array("args")
            .unwrap()[1]
            .as_u64(),
        Some(15)
    );
    assert_eq!(rt.regions().public_out.words(), &[15]);
    assert_eq!(rt.state(), &[0, 15]);

    let sec_file = rt
        .secret_state_file()
        .expect("SECRET_STATE_BASE file must be configured")
        .to_path_buf();
    assert!(sec_file.exists());
    #[cfg(unix)]
    assert_eq!(
        fs::metadata(&sec_file).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert_eq!(fs::read(&sec_file).unwrap(), canary.to_le_bytes());

    let state_json_text = fs::read_to_string(&state_file).unwrap();
    assert!(!state_json_text.contains(&canary_dec));
    let out_log_text = fs::read_to_string(&out_log).unwrap();
    assert!(!out_log_text.contains(&canary_dec));
    let summary_str = rt
        .summary()
        .to_json(Some(&[outcome_json]))
        .to_canonical_string();
    assert!(!summary_str.contains(&canary_dec));
    drop(rt);

    // Loose permissions on SECRET_STATE_BASE file MUST fail closed on restart!
    #[cfg(unix)]
    {
        fs::set_permissions(&sec_file, fs::Permissions::from_mode(0o644)).unwrap();
        let err = ServeRuntime::load(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeConfig {
                state_file: Some(state_file.clone()),
                init_state: None,
                out_log: None,
                telemetry_dir: None,
                allow_budget_mismatch: false,
            },
        )
        .err()
        .expect("0644 SECRET_STATE_BASE file must be rejected");
        assert!(err.contains("0600"), "unexpected error: {err}");
        fs::set_permissions(&sec_file, fs::Permissions::from_mode(0o600)).unwrap();
    }

    // Restart with 0600 SECRET_STATE_BASE file restores opaque secret blob + public state cleanly!
    let rt2 = ServeRuntime::load(
        checked,
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    assert_eq!(rt2.regions().public_out.words(), &[15]);
    assert!(rt2.regions().secret_state.ct_eq(&blob));
    assert_eq!(rt2.state(), &[0, 15]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pr4b_named_secret_struct_redacts_param_reply_and_effect_zero_leak() {
    const NAMED_SECRET_SPEC: &str = r#"
struct SecretBox {
  key : U64 secret
}

machine pr4b_named_secret_vault {
  state durable saved : SecretBox
  state durable pub_count : U64 = 10
  effect audit(boxed : SecretBox, pub_tag : U64)
  invariant pub_count >= 0

  on update(delta : U64, boxed : SecretBox) -> Result<SecretBox, Reject> {
    require delta > 0
    next pub_count = pub_count + delta
    next saved = boxed
    emit audit(boxed, pub_count)
    reply ok(boxed)
  }

  budget steps <= 256
  budget effects <= 4
}
"#;
    let dir = temp_dir("pr4b_named_secret_struct");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"pr4b_named_secret_kid"));
    let checked = check_bytes(NAMED_SECRET_SPEC.as_bytes(), DEFAULTS).unwrap();
    assert_eq!(checked.secret_word_indices(), &[0]);

    // Writes saved (SecretBox) to SECRET_STATE_BASE (x26) and pub_count to PUBLIC_OUT_BASE (x25).
    let words = vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(6, 10, 8),    // t1 = pub_count
        enc_add(6, 6, 13),   // pub_count += delta (a3)
        enc_sd(25, 6, 0),    // PUBLIC_OUT_BASE[0] = pub_count
        enc_sd(26, 14, 0),   // SECRET_STATE_BASE[0] = boxed.key (a4)
        enc_sd(17, 0, 0),    // eff0.tag = 0 (audit)
        enc_sd(17, 14, 8),   // eff0.arg0 = boxed (SecretBox)
        enc_sd(17, 6, 16),   // eff0.arg1 = pub_count (public)
        enc_addi(10, 0, 0),  // status = 0
        enc_addi(11, 14, 0), // reply = boxed (SecretBox!)
        enc_addi(12, 0, 1),  // effect_count = 1
        RET,
    ];
    admit_test_machine(&cas, &checked, NAMED_SECRET_SPEC.as_bytes(), &words, kid);

    let canary: u64 = 0x5EC7_9900_DEAD_BEEF;
    let canary_dec = canary.to_string();
    let canary_hex = format!("{canary:x}");

    let state_file = dir.join("state.json");
    let out_log = dir.join("out.ndjson");
    let tel_dir = dir.join("telemetry");
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    let mut rt = ServeRuntime::load_with_options(
        checked.clone(),
        manifest,
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: Some(tel_dir.clone()),
            allow_budget_mismatch: false,
        }),
    )
    .unwrap();

    // Verify all three named-struct secrecy channels are detected by SecretScrubber:
    // (1) handler param, (2) handler ok_type reply, (3) effect param.
    let scrubber = rt.secret_scrubber();
    assert!(!scrubber.is_secret_handler_arg_for(0, "update", 0));
    assert!(scrubber.is_secret_handler_arg_for(0, "update", 1));
    assert!(scrubber.is_secret_reply(0, "update"));
    assert!(scrubber.is_secret_effect_arg("audit", 0));
    assert!(!scrubber.is_secret_effect_arg("audit", 1));
    let scrubbed_args = scrubber.scrub_event_args_for_handler(0, "update", &[5, canary, 0], 2);
    assert_eq!(scrubbed_args.as_array().unwrap()[0].as_u64(), Some(5));
    assert_eq!(
        scrubbed_args.as_array().unwrap()[1].as_str(),
        Some(REDACTED_SECRET_MARKER)
    );

    let outcome = rt
        .process_event(
            &parse_json(&format!(r#"{{"handler":"update","args":[5,{canary}]}}"#)).unwrap(),
        )
        .unwrap();
    let outcome_json = outcome.to_json();
    let outcome_str = outcome_json.to_canonical_string();
    assert!(
        !outcome_str.contains(&canary_dec)
            && !outcome_str.to_ascii_lowercase().contains(&canary_hex),
        "EventOutcome::to_json() leaked SecretBox canary: {outcome_str}"
    );
    assert_eq!(
        outcome_json.req_str("reply").unwrap(),
        REDACTED_SECRET_MARKER
    );
    let effs = outcome_json.req_array("effects").unwrap();
    assert_eq!(effs.len(), 1);
    assert_eq!(
        effs[0].req_array("args").unwrap()[0].as_str(),
        Some(REDACTED_SECRET_MARKER)
    );
    assert_eq!(effs[0].req_array("args").unwrap()[1].as_u64(), Some(15));
    if let EventOutcome::Accepted { effects, .. } = &outcome {
        let eff_str = effects[0].to_json().to_canonical_string();
        assert!(
            !eff_str.contains(&canary_dec) && !eff_str.to_ascii_lowercase().contains(&canary_hex),
            "DispatchedEffect::to_json() leaked SecretBox canary: {eff_str}"
        );
    } else {
        panic!("expected Accepted outcome, got {outcome:?}");
    }

    assert!(
        !fs::read_to_string(&state_file)
            .unwrap()
            .contains(&canary_dec)
    );
    assert!(!fs::read_to_string(&out_log).unwrap().contains(&canary_dec));
    assert!(
        !rt.summary()
            .to_json(Some(&[outcome_json]))
            .to_canonical_string()
            .contains(&canary_dec)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pr4b_load_private_0600_rejects_symlink_and_0644_fail_closed() {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let dir = temp_dir("pr4b_load_private_0600");
        let canary_blob = OpaqueSecretBlob::from_secret_words(&[0x1122_3344_5566_7788]);

        // Valid 0600 regular file loads cleanly.
        let good_path = dir.join("good.secret_state");
        canary_blob.save_private_0600(&good_path).unwrap();
        let loaded = OpaqueSecretBlob::load_private_0600(&good_path, 1).unwrap();
        assert!(loaded.ct_eq(&canary_blob));

        // Symlink pointing to a valid 0600 file MUST fail closed (O_NOFOLLOW).
        let link_path = dir.join("link.secret_state");
        symlink(&good_path, &link_path).unwrap();
        let sym_err = OpaqueSecretBlob::load_private_0600(&link_path, 1)
            .expect_err("symlink SECRET_STATE_BASE file must be rejected fail-closed");
        assert!(
            !sym_err.is_empty(),
            "expected non-empty error for symlink rejection"
        );

        // Regular file with 0644 permissions MUST fail closed via fstat on the open fd.
        let loose_path = dir.join("loose.secret_state");
        canary_blob.save_private_0600(&loose_path).unwrap();
        fs::set_permissions(&loose_path, fs::Permissions::from_mode(0o644)).unwrap();
        let perm_err = OpaqueSecretBlob::load_private_0600(&loose_path, 1)
            .expect_err("0644 SECRET_STATE_BASE file must be rejected fail-closed");
        assert!(perm_err.contains("0600"), "unexpected error: {perm_err}");

        // Non-regular file (directory) MUST fail closed.
        let dir_err = OpaqueSecretBlob::load_private_0600(&dir, 1)
            .expect_err("directory SECRET_STATE_BASE path must be rejected fail-closed");
        assert!(
            dir_err.contains("non-regular"),
            "unexpected error for directory: {dir_err}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
