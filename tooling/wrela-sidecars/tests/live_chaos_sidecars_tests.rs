//! Live multi-process chaos, crash-recovery, secrecy, and p99 latency proof for PR-5A:
//! Spawns REAL standalone `wrela-serve-core`, `wrela-shadowd`, `wrela-telemetryd`, and `wrela-adapterd`
//! OS processes communicating strictly over unidirectional non-blocking TCP/pipe `SidecarFrame` streams.

use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Instant;

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, ChecksummedHead, CompositionStyle, CostBound, CostVec, HeadSlot,
    InstallRecord, MapElitesArchive, ReceiptBody, ReceiptKind, ReceiptTelemetry, atomic_write,
    classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId as AdmitBehaviorId, DeployId as AdmitDeployId, sha256};
use wrela_sidecars::*;
use wrela_spec::{CheckedSpec, check_bytes};

static CHAOS_SEQ: AtomicU64 = AtomicU64::new(0);
const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn temp_dir(tag: &str) -> PathBuf {
    let seq = CHAOS_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_pr5a_chaos_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn find_serve_core_bin() -> PathBuf {
    let exe = std::env::current_exe().unwrap();
    let target_dir = exe.parent().unwrap().parent().unwrap();
    let cand = target_dir.join("wrela-serve-core");
    if cand.is_file() {
        return cand;
    }
    let rel_cand = repo_root()
        .join("target")
        .join("debug")
        .join("wrela-serve-core");
    if rel_cand.is_file() {
        return rel_cand;
    }
    let status = Command::new("cargo")
        .args(["build", "--bin", "wrela-serve-core", "--quiet"])
        .current_dir(repo_root())
        .status()
        .expect("spawn cargo build --bin wrela-serve-core");
    assert!(
        status.success(),
        "failed to build wrela-serve-core binary for live chaos test"
    );
    if cand.is_file() {
        return cand;
    }
    assert!(
        rel_cand.is_file(),
        "wrela-serve-core binary not found after build"
    );
    rel_cand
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

const CHAOS_SECRET_SPEC: &str = r#"
machine chaos_vault {
  state durable secret_key : U64 secret = 0
  state durable pub_count : U64 = 10
  effect audit(sec : U64 secret, count : U64)
  invariant pub_count >= 0

  on bump(delta : U64, new_secret : U64 secret) -> Result<U64, Reject> {
    require delta > 0
    next pub_count = pub_count + delta
    next secret_key = new_secret
    emit audit(new_secret, pub_count)
    reply ok(pub_count)
  }

  budget steps <= 256
  budget effects <= 4
}
"#;

fn chaos_vault_words(extra_reply: i32) -> Vec<u32> {
    vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(6, 10, 8),             // pub_count
        enc_add(6, 6, 13),            // pub_count += delta (a3)
        enc_sd(25, 6, 0),             // PUBLIC_OUT_BASE[0] = pub_count
        enc_sd(26, 14, 0),            // SECRET_STATE_BASE[0] = new_secret (a4)
        enc_sd(17, 0, 0),             // eff0.tag = 0 (audit)
        enc_sd(17, 14, 8),            // eff0.arg0 = new_secret (secret)
        enc_sd(17, 6, 16),            // eff0.arg1 = pub_count (public)
        enc_addi(10, 0, 0),           // status = 0
        enc_addi(11, 6, extra_reply), // reply = pub_count + extra_reply
        enc_addi(12, 0, 1),           // effect_count = 1
        RET,
    ]
}

fn admit_spec(
    cas: &CasStore,
    checked: &CheckedSpec,
    spec_bytes: &[u8],
    words: &[u32],
    kid: CoreKernelId,
) -> wrela_admit::sha256::Digest {
    let bin_bytes = encode_program_bytes(words);
    let bid = AdmitBehaviorId::new(wrela_admit::sha256::Digest(checked.behavior_id.0.0));
    let did = AdmitDeployId::new(wrela_admit::sha256::Digest(checked.deploy_id.0.0));
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(bid),
            deploy_id: Some(did),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: Some(sha256(spec_bytes)),
            bin_digest: sha256(&bin_bytes),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec {
                alu: 24,
                mem: 12,
                branch: 2,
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
        },
        ReceiptTelemetry::now(1),
    );
    let write_obj = |b: &[u8]| {
        let d = sha256(b);
        atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let write_head = |slot: &HeadSlot,
                      target: wrela_admit::sha256::Digest,
                      prev: Option<wrela_admit::sha256::Digest>| {
        let rec = InstallRecord {
            schema_version: 2,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest: target,
            prev_record_digest: prev,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "chaos fixture".into(),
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
    write_obj(spec_bytes);
    write_obj(&receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let arch_slot = HeadSlot::Archive(bid);
    let (prev_a, mut arch) = match cas.read_head(&arch_slot).unwrap() {
        Some(h) => {
            let t = cas
                .verify_install_chain(&arch_slot, h.record_digest)
                .unwrap()[0]
                .1
                .target_digest;
            (
                Some(h.record_digest),
                MapElitesArchive::from_json(&cas.get_verified_json_object(t).unwrap()).unwrap(),
            )
        }
        None => (None, MapElitesArchive::new()),
    };
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    write_head(&arch_slot, ab, prev_a);
    let app_slot = HeadSlot::App(bid);
    if cas.read_head(&app_slot).unwrap().is_none() {
        write_head(&app_slot, receipt.receipt_id, None);
    }
    receipt.receipt_id
}

fn read_listening_addr(child: &mut Child, label: &str) -> String {
    let stdout = child.stdout.take().expect("piped stdout");
    let mut br = BufReader::new(stdout);
    let mut line = String::new();
    br.read_line(&mut line).expect("read LISTENING line");
    // Keep stdout drained in background so child never blocks on stdout writes.
    thread::spawn(move || {
        let mut sink = String::new();
        while br.read_line(&mut sink).unwrap_or(0) > 0 {
            sink.clear();
        }
    });
    line.trim()
        .strip_prefix("LISTENING ")
        .unwrap_or_else(|| panic!("{label} did not emit LISTENING line, got: {line:?}"))
        .to_string()
}

fn send_signal(pid: u32, sig: &str) {
    let status = Command::new("kill")
        .args([sig, &pid.to_string()])
        .status()
        .expect("spawn kill");
    assert!(status.success(), "kill {sig} {pid} failed");
}

fn assert_no_canary_in_tree(
    root: &Path,
    canary_dec: &str,
    canary_hex: &str,
    allowed_secret_file: Option<&Path>,
) {
    if !root.exists() {
        return;
    }
    let mut stack = vec![root.to_path_buf()];
    while let Some(cur) = stack.pop() {
        if cur.is_dir() {
            for entry in fs::read_dir(&cur).unwrap() {
                stack.push(entry.unwrap().path());
            }
        } else if cur.is_file() {
            if allowed_secret_file.is_some_and(|sf| sf == cur.as_path()) {
                continue;
            }
            let raw = fs::read(&cur).unwrap();
            let text = String::from_utf8_lossy(&raw);
            assert!(
                !text.contains(canary_dec) && !text.to_ascii_lowercase().contains(canary_hex),
                "SECRET CANARY LEAKED in {}",
                cur.display()
            );
            if cur.extension().and_then(|e| e.to_str()) == Some("zst") {
                let dec = wrela_admit::cas::maybe_decompress_zstd(&raw).unwrap_or(raw);
                let dtext = String::from_utf8_lossy(&dec);
                assert!(
                    !dtext.contains(canary_dec) && !dtext.to_ascii_lowercase().contains(canary_hex),
                    "SECRET CANARY LEAKED in compressed zst {}",
                    cur.display()
                );
            }
        }
    }
}

fn send_tcp_txns(
    addr: &str,
    count: usize,
    start_expected_reply: u64,
    canary: u64,
) -> (Vec<u64>, Vec<String>) {
    let mut sock = TcpStream::connect(addr).expect("connect wrela-serve-core TCP");
    let _ = sock.set_nodelay(true);
    let mut reader = BufReader::new(sock.try_clone().unwrap());
    let mut latencies_us = Vec::with_capacity(count);
    let mut raw_replies = Vec::with_capacity(count);
    for idx in 0..count {
        let t0 = Instant::now();
        writeln!(sock, r#"{{"handler":"bump","args":[1,{canary}]}}"#).unwrap();
        sock.flush().unwrap();
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        let dt_us = t0.elapsed().as_micros() as u64;
        let v = parse_json(line.trim())
            .unwrap_or_else(|e| panic!("bad TCP reply #{idx}: {e} ({line:?})"));
        assert_eq!(
            v.req_str("status").unwrap(),
            "ok",
            "tx #{idx} failed: {line}"
        );
        assert_eq!(
            v.req_u64("reply").unwrap(),
            start_expected_reply + (idx as u64),
            "tx #{idx} reply mismatch"
        );
        latencies_us.push(dt_us);
        raw_replies.push(line);
    }
    (latencies_us, raw_replies)
}

#[test]
fn live_chaos_sigstop_shadowd_sigkill_telemetryd_sigkill_serve_core_50_tx_and_p99_perf() {
    let dir = temp_dir("full_50_tx_chaos");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"pr5a_live_chaos_kid"));

    let checked = check_bytes(CHAOS_SECRET_SPEC.as_bytes(), DEFAULTS).unwrap();
    let spec_path = dir.join("chaos_vault.wrela");
    fs::write(&spec_path, CHAOS_SECRET_SPEC).unwrap();

    let primary_rcpt = admit_spec(
        &cas,
        &checked,
        CHAOS_SECRET_SPEC.as_bytes(),
        &chaos_vault_words(0),
        kid,
    );
    let shadow_rcpt = admit_spec(
        &cas,
        &checked,
        CHAOS_SECRET_SPEC.as_bytes(),
        &chaos_vault_words(1),
        kid,
    );

    let scrubber = SecretScrubber::from_checked_spec(&checked, None);
    let meta = machine_meta_from_checked(&checked, &scrubber);
    let meta_path = dir.join("meta.json");
    fs::write(&meta_path, machine_meta_to_json(&meta).to_pretty_string()).unwrap();

    let caps_path = dir.join("caps.json");
    fs::write(
        &caps_path,
        r#"{"allowed_effects":["audit"],"allow_tcp_send":true,"tcp_bind":"127.0.0.1:0"}"#,
    )
    .unwrap();

    let bin_core = find_serve_core_bin();
    let bin_shadowd = PathBuf::from(env!("CARGO_BIN_EXE_wrela-shadowd"));
    let bin_telemetryd = PathBuf::from(env!("CARGO_BIN_EXE_wrela-telemetryd"));
    let bin_adapterd = PathBuf::from(env!("CARGO_BIN_EXE_wrela-adapterd"));
    let canary: u64 = 0x5EC7_E700_CAFE_BABE;
    let canary_dec = canary.to_string();
    let canary_hex = format!("{canary:x}");

    // =========================================================================
    // PHASE 1: Baseline 50 live TCP transactions WITHOUT SIGSTOP (with live
    //          wrela-shadowd + wrela-telemetryd + wrela-adapterd connected!)
    // =========================================================================
    let base_dir = dir.join("baseline");
    fs::create_dir_all(&base_dir).unwrap();
    let base_sf = base_dir.join("state.json");
    let base_log = base_dir.join("out.ndjson");
    let base_tel = base_dir.join("telemetry");
    let base_shadow_tel = base_dir.join("shadow_telemetry");
    let base_adp_rcpt = base_dir.join("adapter_receipts.ndjson");

    let mut base_tel_proc = Command::new(&bin_telemetryd)
        .args([
            "--telemetry-dir",
            base_tel.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let base_tel_addr = read_listening_addr(&mut base_tel_proc, "wrela-telemetryd");

    let mut base_sh_proc = Command::new(&bin_shadowd)
        .args([
            "--primary-spec",
            spec_path.to_str().unwrap(),
            "--shadow",
            &format!("{}@{}", spec_path.display(), shadow_rcpt.to_hex()),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            repo_root().to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--telemetry-dir",
            base_shadow_tel.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let base_sh_addr = read_listening_addr(&mut base_sh_proc, "wrela-shadowd");

    // Loopback mock sink for wrela-adapterd!
    let mock_adp_sink = TcpListener::bind("127.0.0.1:0").unwrap();
    let mock_adp_addr = mock_adp_sink.local_addr().unwrap();
    let adp_sink_thread = thread::spawn(move || {
        let mut received = Vec::new();
        mock_adp_sink.set_nonblocking(false).unwrap();
        for _ in 0..50 {
            if let Ok((s, _)) = mock_adp_sink.accept() {
                for l in BufReader::new(s).lines().map_while(Result::ok) {
                    received.push(l);
                }
            }
        }
        received
    });

    let mut base_adp_proc = Command::new(&bin_adapterd)
        .args([
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--tcp-target",
            &format!("audit={mock_adp_addr}"),
            "--receipt-log",
            base_adp_rcpt.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let base_adp_addr = read_listening_addr(&mut base_adp_proc, "wrela-adapterd");

    let mut base_core_proc = Command::new(&bin_core)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--receipt",
            &primary_rcpt.to_hex(),
            "--state-file",
            base_sf.to_str().unwrap(),
            "--out-log",
            base_log.to_str().unwrap(),
            "--sidecar-tcp",
            &base_tel_addr,
            "--sidecar-tcp",
            &base_sh_addr,
            "--sidecar-tcp",
            &base_adp_addr,
            "--tcp",
            "127.0.0.1:0",
            "--max-events",
            "50",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let base_core_addr = read_listening_addr(&mut base_core_proc, "wrela-serve-core(base)");

    let (base_lats, base_replies) = send_tcp_txns(&base_core_addr, 50, 11, canary);
    assert!(base_core_proc.wait().unwrap().success());
    assert!(base_tel_proc.wait().unwrap().success());
    assert!(base_sh_proc.wait().unwrap().success());
    assert!(base_adp_proc.wait().unwrap().success());
    let adp_received = adp_sink_thread.join().unwrap();
    assert_eq!(
        adp_received.len(),
        50,
        "wrela-adapterd must deliver all 50 audit effects"
    );
    for l in &adp_received {
        assert!(
            !l.contains(&canary_dec) && !l.to_ascii_lowercase().contains(&canary_hex),
            "wrela-adapterd leaked secret: {l}"
        );
        let v = parse_json(l).unwrap();
        assert_eq!(
            v.req_array("args").unwrap()[0].as_str(),
            Some(REDACTED_SECRET_MARKER)
        );
    }
    for r in &base_replies {
        assert!(!r.contains(&canary_dec) && !r.to_ascii_lowercase().contains(&canary_hex));
    }
    assert_no_canary_in_tree(
        &base_dir,
        &canary_dec,
        &canary_hex,
        Some(&secret_state_path(&base_sf)),
    );
    assert!(
        base_tel.join("metrics.zst").is_file(),
        "wrela-telemetryd must flush metrics.zst"
    );
    assert!(
        base_shadow_tel.join("shadow_diffs.zst").is_file(),
        "wrela-shadowd must flush shadow_diffs.zst"
    );

    // =========================================================================
    // PHASE 2: Apples-to-apples 50-tx p99 comparison WITH identical 3 sidecars
    //          (SIGSTOP on wrela-shadowd + SIGKILL on wrela-telemetryd + live wrela-adapterd!)
    // =========================================================================
    let perf_dir = dir.join("perf_sigstop");
    fs::create_dir_all(&perf_dir).unwrap();
    let perf_sf = perf_dir.join("state.json");
    let perf_log = perf_dir.join("out.ndjson");
    let perf_tel = perf_dir.join("telemetry");
    let perf_sh_tel = perf_dir.join("shadow_telemetry");
    let perf_adp_rcpt = perf_dir.join("adapter_receipts.ndjson");

    let mut perf_tel_proc = Command::new(&bin_telemetryd)
        .args([
            "--telemetry-dir",
            perf_tel.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let perf_tel_addr = read_listening_addr(&mut perf_tel_proc, "wrela-telemetryd(perf)");

    let mut perf_sh_proc = Command::new(&bin_shadowd)
        .args([
            "--primary-spec",
            spec_path.to_str().unwrap(),
            "--shadow",
            &format!("{}@{}", spec_path.display(), shadow_rcpt.to_hex()),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            repo_root().to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--telemetry-dir",
            perf_sh_tel.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let perf_sh_addr = read_listening_addr(&mut perf_sh_proc, "wrela-shadowd(perf)");

    let perf_mock_sink = TcpListener::bind("127.0.0.1:0").unwrap();
    let perf_mock_addr = perf_mock_sink.local_addr().unwrap();
    let perf_adp_thread = thread::spawn(move || {
        let mut received = Vec::new();
        for _ in 0..50 {
            if let Ok((s, _)) = perf_mock_sink.accept() {
                for l in BufReader::new(s).lines().map_while(Result::ok) {
                    received.push(l);
                }
            }
        }
        received
    });

    let mut perf_adp_proc = Command::new(&bin_adapterd)
        .args([
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--tcp-target",
            &format!("audit={perf_mock_addr}"),
            "--receipt-log",
            perf_adp_rcpt.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let perf_adp_addr = read_listening_addr(&mut perf_adp_proc, "wrela-adapterd(perf)");

    let mut perf_core_proc = Command::new(&bin_core)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--receipt",
            &primary_rcpt.to_hex(),
            "--state-file",
            perf_sf.to_str().unwrap(),
            "--out-log",
            perf_log.to_str().unwrap(),
            "--sidecar-tcp",
            &perf_tel_addr,
            "--sidecar-tcp",
            &perf_sh_addr,
            "--sidecar-tcp",
            &perf_adp_addr,
            "--tcp",
            "127.0.0.1:0",
            "--max-events",
            "50",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let perf_core_addr = read_listening_addr(&mut perf_core_proc, "wrela-serve-core(perf)");

    // Freeze wrela-shadowd with SIGSTOP and kill wrela-telemetryd with SIGKILL BEFORE sending 50 txns!
    send_signal(perf_sh_proc.id(), "-STOP");
    send_signal(perf_tel_proc.id(), "-KILL");
    let _ = perf_tel_proc.wait();

    let (sigstop_lats, sigstop_replies) = send_tcp_txns(&perf_core_addr, 50, 11, canary);
    assert!(perf_core_proc.wait().unwrap().success());
    assert!(perf_adp_proc.wait().unwrap().success());
    let perf_adp_received = perf_adp_thread.join().unwrap();
    assert_eq!(
        perf_adp_received.len(),
        50,
        "healthy wrela-adapterd must still deliver all 50/50 effects while sibling sidecars are SIGSTOP/SIGKILL'd"
    );
    for l in &perf_adp_received {
        assert!(!l.contains(&canary_dec) && !l.to_ascii_lowercase().contains(&canary_hex));
        assert_eq!(
            parse_json(l).unwrap().req_array("args").unwrap()[0].as_str(),
            Some(REDACTED_SECRET_MARKER)
        );
    }
    send_signal(perf_sh_proc.id(), "-CONT");
    let _ = perf_sh_proc.wait();

    let base_p50 = nearest_rank_percentile(&base_lats, 50);
    let base_p99 = nearest_rank_percentile(&base_lats, 99);
    let stop_p50 = nearest_rank_percentile(&sigstop_lats, 50);
    let stop_p99 = nearest_rank_percentile(&sigstop_lats, 99);
    let deg_pct = if base_p99 == 0 {
        0.0
    } else {
        ((stop_p99 as f64 - base_p99 as f64) / base_p99 as f64) * 100.0
    };
    eprintln!(
        "[PR-5A PERF] 50 live TCP txns: baseline p50={base_p50}us p99={base_p99}us | SIGSTOP(shadowd)+SIGKILL(telemetryd) p50={stop_p50}us p99={stop_p99}us | p99 delta={deg_pct:+.2}%"
    );
    assert!(
        stop_p99 <= (base_p99 as f64 * 1.15).ceil() as u64,
        "p99 primary TCP latency degraded by {deg_pct:.2}% (> 15% cap): baseline={base_p99}us vs sigstop={stop_p99}us"
    );
    for r in &sigstop_replies {
        assert!(!r.contains(&canary_dec) && !r.to_ascii_lowercase().contains(&canary_hex));
    }
    assert_no_canary_in_tree(
        &perf_dir,
        &canary_dec,
        &canary_hex,
        Some(&secret_state_path(&perf_sf)),
    );

    // =========================================================================
    // PHASE 3: Live Chaos + SIGKILL wrela-serve-core mid-outbox + Restart ->
    //          50/50 transactions committed, 0 lost outbox effects, 0 secret leaks!
    // =========================================================================
    let chaos_dir = dir.join("chaos_crash");
    fs::create_dir_all(&chaos_dir).unwrap();
    let chaos_sf = chaos_dir.join("state.json");
    let chaos_log = chaos_dir.join("out.ndjson");
    let chaos_tel = chaos_dir.join("telemetry");
    let chaos_sh_tel = chaos_dir.join("shadow_telemetry");

    let mut ch_tel_proc = Command::new(&bin_telemetryd)
        .args([
            "--telemetry-dir",
            chaos_tel.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let ch_tel_addr = read_listening_addr(&mut ch_tel_proc, "wrela-telemetryd(chaos)");

    let mut ch_sh_proc = Command::new(&bin_shadowd)
        .args([
            "--primary-spec",
            spec_path.to_str().unwrap(),
            "--shadow",
            &format!("{}@{}", spec_path.display(), shadow_rcpt.to_hex()),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            repo_root().to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--telemetry-dir",
            chaos_sh_tel.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let ch_sh_addr = read_listening_addr(&mut ch_sh_proc, "wrela-shadowd(chaos)");

    let mut ch_core1 = Command::new(&bin_core)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--receipt",
            &primary_rcpt.to_hex(),
            "--state-file",
            chaos_sf.to_str().unwrap(),
            "--out-log",
            chaos_log.to_str().unwrap(),
            "--sidecar-tcp",
            &ch_tel_addr,
            "--sidecar-tcp",
            &ch_sh_addr,
            "--tcp",
            "127.0.0.1:0",
            "--max-events",
            "100",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let ch_core1_addr = read_listening_addr(&mut ch_core1, "wrela-serve-core(chaos1)");

    // Freeze wrela-shadowd + SIGKILL wrela-telemetryd!
    send_signal(ch_sh_proc.id(), "-STOP");
    send_signal(ch_tel_proc.id(), "-KILL");
    let _ = ch_tel_proc.wait();

    // Commit first 25 live TCP transactions!
    let (_, replies_part1) = send_tcp_txns(&ch_core1_addr, 25, 11, canary);
    for r in &replies_part1 {
        assert!(!r.contains(&canary_dec));
    }

    // SIGKILL wrela-serve-core mid-flight!
    send_signal(ch_core1.id(), "-KILL");
    let _ = ch_core1.wait();

    // Simulate crash right AFTER DurableStateFile fsync (seq=25) and BEFORE --out-log write for seq=25,
    // PLUS an uncommitted seq=26 WAL entry left by a pre-commit crash!
    let log_lines: Vec<String> = fs::read_to_string(&chaos_log)
        .unwrap()
        .lines()
        .map(ToOwned::to_owned)
        .collect();
    assert_eq!(log_lines.len(), 25);
    fs::write(&chaos_log, format!("{}\n", log_lines[..24].join("\n"))).unwrap();
    let admit_bid = AdmitBehaviorId::new(wrela_admit::sha256::Digest(checked.behavior_id.0.0));
    let mut mid_wal = OutboxWal::empty(admit_bid);
    mid_wal.upsert_entry(OutboxEntry {
        seq: 25,
        effects: vec![DispatchedEffect {
            seq: 25,
            index: 0,
            tag: 0,
            port: "audit".into(),
            args: vec![0, 35],
            secret_arg_mask: 1,
        }],
        out_log_acked: false,
        adapter_acked_count: 0,
        adapters_required: false,
    });
    mid_wal.upsert_entry(OutboxEntry {
        seq: 26, // UNCOMMITTED (> seq=25) — MUST be discarded on restart!
        effects: vec![DispatchedEffect {
            seq: 26,
            index: 0,
            tag: 0,
            port: "audit".into(),
            args: vec![0, 9999],
            secret_arg_mask: 1,
        }],
        out_log_acked: false,
        adapter_acked_count: 0,
        adapters_required: false,
    });
    mid_wal.save_atomic(&outbox_wal_path(&chaos_sf)).unwrap();

    // Restart wrela-serve-core on the SAME --state-file & --out-log (stale lockfiles from SIGKILL auto-recovered!)
    let mut ch_core2 = Command::new(&bin_core)
        .args([
            "--meta",
            meta_path.to_str().unwrap(),
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--receipt",
            &primary_rcpt.to_hex(),
            "--state-file",
            chaos_sf.to_str().unwrap(),
            "--out-log",
            chaos_log.to_str().unwrap(),
            "--tcp",
            "127.0.0.1:0",
            "--max-events",
            "25",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let ch_core2_addr = read_listening_addr(&mut ch_core2, "wrela-serve-core(chaos2)");

    // Commit remaining 25 live TCP transactions (seqs 26..=50, expected replies 36..=60)!
    let (_, replies_part2) = send_tcp_txns(&ch_core2_addr, 25, 36, canary);
    assert!(ch_core2.wait().unwrap().success());
    send_signal(ch_sh_proc.id(), "-CONT");
    let _ = ch_sh_proc.wait();

    for r in &replies_part2 {
        assert!(!r.contains(&canary_dec) && !r.to_ascii_lowercase().contains(&canary_hex));
    }

    // Verify 50/50 transactions committed, 0 lost effects, 0 duplicates, 0 uncommitted leaks!
    let final_sf = DurableStateFile::load_and_verify(&chaos_sf, admit_bid).unwrap();
    assert_eq!(final_sf.seq, 50, "expected 50/50 committed transactions");
    assert_eq!(
        final_sf.durable_words,
        vec![0, 60],
        "expected public count=60 and masked secret=0 in state.json"
    );

    let mut seen_seqs = BTreeSet::new();
    let final_log = fs::read_to_string(&chaos_log).unwrap();
    for line in final_log.lines() {
        let v = parse_json(line).unwrap();
        let seq = v.req_u64("seq").unwrap();
        assert!(
            seen_seqs.insert(seq),
            "duplicate effect seq={seq} in out_log"
        );
        assert_eq!(v.req_str("port").unwrap(), "audit");
        let args = v.req_array("args").unwrap();
        assert_eq!(args[0].as_str(), Some(REDACTED_SECRET_MARKER));
        assert_eq!(
            args[1].as_u64(),
            Some(10 + seq),
            "out_log seq={seq} had stale/wrong payload (uncommitted leak?)"
        );
    }
    assert_eq!(seen_seqs.len(), 50, "expected exact 50/50 outbox effects");
    for s in 1..=50u64 {
        assert!(seen_seqs.contains(&s), "missing outbox effect for seq={s}");
    }

    // Verify 0 secret bytes leaked anywhere outside the 0600 SECRET_STATE_BASE file!
    let sec_path = secret_state_path(&chaos_sf);
    assert_eq!(fs::read(&sec_path).unwrap(), canary.to_le_bytes());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&sec_path).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }
    assert_no_canary_in_tree(&chaos_dir, &canary_dec, &canary_hex, Some(&sec_path));

    let _ = fs::remove_dir_all(&dir);
}
