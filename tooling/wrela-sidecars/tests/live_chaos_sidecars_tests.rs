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

fn perf_temp_dir(tag: &str) -> PathBuf {
    let seq = CHAOS_SEQ.fetch_add(1, Ordering::Relaxed);
    let base = {
        let shm = Path::new("/dev/shm");
        if shm.is_dir() {
            shm.to_path_buf()
        } else {
            std::env::temp_dir()
        }
    };
    let d = base.join(format!(
        "wrela_pr5a_perf_{tag}_{}_{seq}",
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
    rep_alu: u64,
) -> wrela_admit::sha256::Digest {
    let bin_bytes = encode_program_bytes(words);
    let bid = AdmitBehaviorId::new(wrela_admit::sha256::Digest(checked.behavior_id.0.0));
    let did = AdmitDeployId::new(wrela_admit::sha256::Digest(checked.deploy_id.0.0));
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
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
                alu: rep_alu,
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
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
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
            schema_version: 1,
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
    let prev_app = cas.read_head(&app_slot).unwrap().map(|h| h.record_digest);
    write_head(&app_slot, receipt.receipt_id, prev_app);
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

fn send_tcp_txns_with_warmup(
    addr: &str,
    warmup: usize,
    measured: usize,
    start_expected_reply: u64,
    canary: u64,
) -> (Vec<u64>, Vec<String>) {
    let mut sock = TcpStream::connect(addr).expect("connect wrela-serve-core TCP");
    let _ = sock.set_nodelay(true);
    let mut reader = BufReader::new(sock.try_clone().unwrap());
    let total = warmup + measured;
    let mut latencies_us = Vec::with_capacity(measured);
    let mut raw_replies = Vec::with_capacity(total);
    for idx in 0..total {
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
        if idx >= warmup {
            latencies_us.push(dt_us);
        }
        raw_replies.push(line);
    }
    (latencies_us, raw_replies)
}

fn send_tcp_txns(
    addr: &str,
    count: usize,
    start_expected_reply: u64,
    canary: u64,
) -> (Vec<u64>, Vec<String>) {
    send_tcp_txns_with_warmup(addr, 0, count, start_expected_reply, canary)
}

fn median_u64(vals: &[u64]) -> u64 {
    let mut sorted = vals.to_vec();
    sorted.sort_unstable();
    sorted[sorted.len() / 2]
}

struct PerfTrialParams<'a> {
    trial_dir: &'a Path,
    bin_core: &'a Path,
    bin_shadowd: &'a Path,
    bin_telemetryd: &'a Path,
    bin_adapterd: &'a Path,
    meta_path: &'a Path,
    caps_path: &'a Path,
    spec_path: &'a Path,
    cas_root: &'a Path,
    kid: CoreKernelId,
    primary_rcpt: wrela_admit::sha256::Digest,
    shadow_rcpt: wrela_admit::sha256::Digest,
    warmup_txns: usize,
    measured_txns: usize,
    canary: u64,
    canary_dec: &'a str,
    canary_hex: &'a str,
    inject_chaos: bool,
}

fn run_sidecar_perf_trial(p: &PerfTrialParams<'_>) -> (u64, u64) {
    fs::create_dir_all(p.trial_dir).unwrap();
    let total_txns = p.warmup_txns + p.measured_txns;
    let total_txns_s = total_txns.to_string();
    let sf = p.trial_dir.join("state.json");
    let log = p.trial_dir.join("out.ndjson");
    let tel = p.trial_dir.join("telemetry");
    let sh_tel = p.trial_dir.join("shadow_telemetry");
    let adp_rcpt = p.trial_dir.join("adapter_receipts.ndjson");

    let mut tel_proc = Command::new(p.bin_telemetryd)
        .args([
            "--telemetry-dir",
            tel.to_str().unwrap(),
            "--cas",
            p.cas_root.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let tel_addr = read_listening_addr(&mut tel_proc, "wrela-telemetryd");

    let mut sh_proc = Command::new(p.bin_shadowd)
        .args([
            "--primary-spec",
            p.spec_path.to_str().unwrap(),
            "--shadow",
            &format!("{}@{}", p.spec_path.display(), p.shadow_rcpt.to_hex()),
            "--cas",
            p.cas_root.to_str().unwrap(),
            "--root",
            repo_root().to_str().unwrap(),
            "--kernel-id",
            &p.kid.to_hex(),
            "--telemetry-dir",
            sh_tel.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let sh_addr = read_listening_addr(&mut sh_proc, "wrela-shadowd");

    let mock_sink = TcpListener::bind("127.0.0.1:0").unwrap();
    let mock_addr = mock_sink.local_addr().unwrap();
    let adp_thread = thread::spawn(move || {
        let mut received = Vec::new();
        mock_sink.set_nonblocking(false).unwrap();
        for _ in 0..total_txns {
            if let Ok((s, _)) = mock_sink.accept() {
                for l in BufReader::new(s).lines().map_while(Result::ok) {
                    received.push(l);
                }
            }
        }
        received
    });

    let mut adp_proc = Command::new(p.bin_adapterd)
        .args([
            "--caps",
            p.caps_path.to_str().unwrap(),
            "--cas",
            p.cas_root.to_str().unwrap(),
            "--tcp-target",
            &format!("audit={mock_addr}"),
            "--receipt-log",
            adp_rcpt.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let adp_addr = read_listening_addr(&mut adp_proc, "wrela-adapterd");

    let mut core_proc = Command::new(p.bin_core)
        .args([
            "--meta",
            p.meta_path.to_str().unwrap(),
            "--caps",
            p.caps_path.to_str().unwrap(),
            "--cas",
            p.cas_root.to_str().unwrap(),
            "--kernel-id",
            &p.kid.to_hex(),
            "--receipt",
            &p.primary_rcpt.to_hex(),
            "--state-file",
            sf.to_str().unwrap(),
            "--out-log",
            log.to_str().unwrap(),
            "--sidecar-tcp",
            &tel_addr,
            "--sidecar-tcp",
            &sh_addr,
            "--sidecar-tcp",
            &adp_addr,
            "--tcp",
            "127.0.0.1:0",
            "--max-events",
            &total_txns_s,
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let core_addr = read_listening_addr(&mut core_proc, "wrela-serve-core");

    if p.inject_chaos {
        // Freeze wrela-shadowd with SIGSTOP and kill wrela-telemetryd with SIGKILL BEFORE sending txns!
        send_signal(sh_proc.id(), "-STOP");
        send_signal(tel_proc.id(), "-KILL");
        let _ = tel_proc.wait();
    }

    let (lats, replies) =
        send_tcp_txns_with_warmup(&core_addr, p.warmup_txns, p.measured_txns, 11, p.canary);
    assert!(core_proc.wait().unwrap().success());
    assert!(adp_proc.wait().unwrap().success());
    let adp_received = adp_thread.join().unwrap();
    assert_eq!(
        adp_received.len(),
        total_txns,
        "wrela-adapterd must deliver all {total_txns} audit effects (inject_chaos={})",
        p.inject_chaos
    );
    for l in &adp_received {
        assert!(
            !l.contains(p.canary_dec) && !l.to_ascii_lowercase().contains(p.canary_hex),
            "wrela-adapterd leaked secret: {l}"
        );
        let v = parse_json(l).unwrap();
        assert_eq!(
            v.req_array("args").unwrap()[0].as_str(),
            Some(REDACTED_SECRET_MARKER)
        );
    }
    if p.inject_chaos {
        send_signal(sh_proc.id(), "-CONT");
        let _ = sh_proc.wait();
    } else {
        assert!(tel_proc.wait().unwrap().success());
        assert!(sh_proc.wait().unwrap().success());
        assert!(
            tel.join("metrics.zst").is_file(),
            "wrela-telemetryd must flush metrics.zst"
        );
        assert!(
            sh_tel.join("shadow_diffs.zst").is_file(),
            "wrela-shadowd must flush shadow_diffs.zst"
        );
    }

    for r in &replies {
        assert!(!r.contains(p.canary_dec) && !r.to_ascii_lowercase().contains(p.canary_hex));
    }
    assert_no_canary_in_tree(
        p.trial_dir,
        p.canary_dec,
        p.canary_hex,
        Some(&secret_state_path(&sf)),
    );

    (
        nearest_rank_percentile(&lats, 50),
        nearest_rank_percentile(&lats, 99),
    )
}

#[test]
fn live_chaos_sigstop_shadowd_sigkill_telemetryd_sigkill_serve_core_50_tx_and_p99_perf() {
    let dir = temp_dir("full_50_tx_chaos");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"pr5a_live_chaos_kid"));

    let checked = check_bytes(CHAOS_SECRET_SPEC.as_bytes(), DEFAULTS).unwrap();
    let spec_path = dir.join("chaos_vault.wrela");
    fs::write(&spec_path, CHAOS_SECRET_SPEC).unwrap();

    let shadow_rcpt = admit_spec(
        &cas,
        &checked,
        CHAOS_SECRET_SPEC.as_bytes(),
        &chaos_vault_words(1),
        kid,
        20,
    );
    let primary_rcpt = admit_spec(
        &cas,
        &checked,
        CHAOS_SECRET_SPEC.as_bytes(),
        &chaos_vault_words(0),
        kid,
        24,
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
    // PHASES 1 & 2: Interleaved paired p99 measurement (3 pairs x 5 warmup +
    //               100 measured live durable TCP txns) comparing baseline vs
    //               SIGSTOP(wrela-shadowd) + SIGKILL(wrela-telemetryd) with
    //               live wrela-adapterd, strict <= +15% median-of-3 p99 cap!
    //               Uses tmpfs (/dev/shm) for the perf trials to avoid cloud
    //               ext4 jbd2 journal-checkpoint spikes while still executing
    //               real durable fsyncs & sidecar emits; Phase 3 tests real
    //               ext4 disk fsync + SIGKILL crash recovery below.
    // =========================================================================
    let perf_root = perf_temp_dir("sigstop_p99");
    const WARMUP_TXNS: usize = 5;
    const MEASURED_TXNS: usize = 100;
    const TRIAL_PAIRS: usize = 3;
    let mut base_p50s = Vec::with_capacity(TRIAL_PAIRS);
    let mut base_p99s = Vec::with_capacity(TRIAL_PAIRS);
    let mut stop_p50s = Vec::with_capacity(TRIAL_PAIRS);
    let mut stop_p99s = Vec::with_capacity(TRIAL_PAIRS);

    for pair_idx in 0..TRIAL_PAIRS {
        let base_trial_dir = perf_root.join(format!("baseline_pair_{pair_idx}"));
        let (bp50, bp99) = run_sidecar_perf_trial(&PerfTrialParams {
            trial_dir: &base_trial_dir,
            bin_core: &bin_core,
            bin_shadowd: &bin_shadowd,
            bin_telemetryd: &bin_telemetryd,
            bin_adapterd: &bin_adapterd,
            meta_path: &meta_path,
            caps_path: &caps_path,
            spec_path: &spec_path,
            cas_root: cas.root(),
            kid,
            primary_rcpt,
            shadow_rcpt,
            warmup_txns: WARMUP_TXNS,
            measured_txns: MEASURED_TXNS,
            canary,
            canary_dec: &canary_dec,
            canary_hex: &canary_hex,
            inject_chaos: false,
        });
        base_p50s.push(bp50);
        base_p99s.push(bp99);

        let chaos_trial_dir = perf_root.join(format!("chaos_pair_{pair_idx}"));
        let (sp50, sp99) = run_sidecar_perf_trial(&PerfTrialParams {
            trial_dir: &chaos_trial_dir,
            bin_core: &bin_core,
            bin_shadowd: &bin_shadowd,
            bin_telemetryd: &bin_telemetryd,
            bin_adapterd: &bin_adapterd,
            meta_path: &meta_path,
            caps_path: &caps_path,
            spec_path: &spec_path,
            cas_root: cas.root(),
            kid,
            primary_rcpt,
            shadow_rcpt,
            warmup_txns: WARMUP_TXNS,
            measured_txns: MEASURED_TXNS,
            canary,
            canary_dec: &canary_dec,
            canary_hex: &canary_hex,
            inject_chaos: true,
        });
        stop_p50s.push(sp50);
        stop_p99s.push(sp99);
        eprintln!(
            "[PR-5A PERF pair {pair_idx}] baseline p50={bp50}us p99={bp99}us | chaos p50={sp50}us p99={sp99}us"
        );
    }
    let _ = fs::remove_dir_all(&perf_root);

    let base_p50 = median_u64(&base_p50s);
    let base_p99 = median_u64(&base_p99s);
    let stop_p50 = median_u64(&stop_p50s);
    let stop_p99 = median_u64(&stop_p99s);
    let deg_pct = if base_p99 == 0 {
        0.0
    } else {
        ((stop_p99 as f64 - base_p99 as f64) / base_p99 as f64) * 100.0
    };
    eprintln!(
        "[PR-5A PERF] 3x(5w+100m) live TCP txns median: baseline p50={base_p50}us p99={base_p99}us | SIGSTOP(shadowd)+SIGKILL(telemetryd) p50={stop_p50}us p99={stop_p99}us | p99 delta={deg_pct:+.2}%"
    );
    assert!(
        stop_p99 <= (base_p99 as f64 * 1.15).ceil() as u64,
        "p99 primary TCP latency degraded by {deg_pct:.2}% (> 15% cap): baseline={base_p99}us vs sigstop={stop_p99}us (base_p99s={base_p99s:?}, stop_p99s={stop_p99s:?})"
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

#[cfg(unix)]
#[test]
fn listen_unix_and_pipe_fail_closed_on_regular_files_symlinks_and_cas_paths() {
    let dir = temp_dir("listen_unix_guard");
    let cas_dir = dir.join("custom_cas");
    fs::create_dir_all(&cas_dir).unwrap();
    let dot_cas_dir = dir.join(".cas");
    fs::create_dir_all(&dot_cas_dir).unwrap();

    let victim_file = dir.join("important_user_file.txt");
    let victim_bytes = b"MUST NEVER BE DELETED BY LISTEN_UNIX\n".to_vec();
    fs::write(&victim_file, &victim_bytes).unwrap();

    let symlink_file = dir.join("symlink_to_victim");
    std::os::unix::fs::symlink(&victim_file, &symlink_file).unwrap();

    // 1. Direct API: SidecarInputSource::ListenUnix MUST refuse regular files and symlinks without deleting them!
    let err_reg =
        run_sidecar_input_loop(&SidecarInputSource::ListenUnix(victim_file.clone()), |_| {
            Ok(())
        })
        .expect_err("ListenUnix MUST refuse existing regular file");
    assert!(
        err_reg.contains("not a Unix socket"),
        "expected non-socket error, got: {err_reg}"
    );
    assert!(victim_file.is_file(), "regular file MUST NOT be deleted");
    assert_eq!(fs::read(&victim_file).unwrap(), victim_bytes);

    let err_sym = run_sidecar_input_loop(
        &SidecarInputSource::ListenUnix(symlink_file.clone()),
        |_| Ok(()),
    )
    .expect_err("ListenUnix MUST refuse existing symlink");
    assert!(
        err_sym.contains("not a Unix socket"),
        "expected non-socket error for symlink, got: {err_sym}"
    );
    assert!(
        fs::symlink_metadata(&symlink_file)
            .unwrap()
            .file_type()
            .is_symlink(),
        "symlink MUST NOT be deleted"
    );
    assert_eq!(fs::read(&victim_file).unwrap(), victim_bytes);

    // 2. CLI: `wrela-telemetryd --listen-unix <regular_file>` MUST fail closed & preserve the file!
    let bin_telemetryd = PathBuf::from(env!("CARGO_BIN_EXE_wrela-telemetryd"));
    let bin_shadowd = PathBuf::from(env!("CARGO_BIN_EXE_wrela-shadowd"));
    let bin_adapterd = PathBuf::from(env!("CARGO_BIN_EXE_wrela-adapterd"));
    let tel_dir = dir.join("tel");

    let out_td_reg = Command::new(&bin_telemetryd)
        .args([
            "--telemetry-dir",
            tel_dir.to_str().unwrap(),
            "--listen-unix",
            victim_file.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !out_td_reg.status.success(),
        "wrela-telemetryd --listen-unix <regular_file> MUST fail closed"
    );
    assert!(
        String::from_utf8_lossy(&out_td_reg.stderr).contains("not a Unix socket"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&out_td_reg.stderr)
    );
    assert!(
        victim_file.is_file() && fs::read(&victim_file).unwrap() == victim_bytes,
        "wrela-telemetryd MUST NOT delete or modify regular file"
    );

    // 3. CLI: `--listen-unix` and `--pipe` overlapping `--cas` or `.cas` component MUST fail closed across daemons!
    let out_td_cas = Command::new(&bin_telemetryd)
        .args([
            "--telemetry-dir",
            tel_dir.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--listen-unix",
            cas_dir.join("evil.sock").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out_td_cas.status.success());
    assert!(
        String::from_utf8_lossy(&out_td_cas.stderr).contains("overlapping pure-verified CAS"),
        "got: {}",
        String::from_utf8_lossy(&out_td_cas.stderr)
    );

    let out_td_dot_cas = Command::new(&bin_telemetryd)
        .args([
            "--telemetry-dir",
            tel_dir.to_str().unwrap(),
            "--listen-unix",
            dot_cas_dir.join("evil.sock").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out_td_dot_cas.status.success());
    assert!(
        String::from_utf8_lossy(&out_td_dot_cas.stderr).contains(".cas"),
        "got: {}",
        String::from_utf8_lossy(&out_td_dot_cas.stderr)
    );

    let spec_path = dir.join("s.wrela");
    fs::write(&spec_path, CHAOS_SECRET_SPEC).unwrap();
    let out_sh_pipe = Command::new(&bin_shadowd)
        .args([
            "--primary-spec",
            spec_path.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo_root().to_str().unwrap(),
            "--pipe",
            cas_dir.join("evil.pipe").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out_sh_pipe.status.success());
    assert!(
        String::from_utf8_lossy(&out_sh_pipe.stderr).contains("overlapping pure-verified CAS"),
        "got: {}",
        String::from_utf8_lossy(&out_sh_pipe.stderr)
    );

    let caps_path = dir.join("caps.json");
    fs::write(&caps_path, r#"{"allowed_effects":["audit"]}"#).unwrap();
    let out_adp_unix = Command::new(&bin_adapterd)
        .args([
            "--caps",
            caps_path.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--listen-unix",
            cas_dir.join("adp.sock").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out_adp_unix.status.success());
    assert!(
        String::from_utf8_lossy(&out_adp_unix.stderr).contains("overlapping pure-verified CAS"),
        "got: {}",
        String::from_utf8_lossy(&out_adp_unix.stderr)
    );

    // 4. Positive check: stale Unix socket IS cleanly replaced and rebound!
    let stale_sock = dir.join("stale.sock");
    {
        let _listener = std::os::unix::net::UnixListener::bind(&stale_sock).unwrap();
        // Drop listener, leaving stale socket inode on disk.
    }
    let sock_for_thread = stale_sock.clone();
    let srv = thread::spawn(move || {
        run_sidecar_input_loop(&SidecarInputSource::ListenUnix(sock_for_thread), |_| Ok(()))
    });
    // Wait briefly until server rebinds stale socket, then connect and immediately close.
    let mut connected = false;
    for _ in 0..50 {
        if std::os::unix::net::UnixStream::connect(&stale_sock).is_ok() {
            connected = true;
            break;
        }
        thread::sleep(std::time::Duration::from_millis(20));
    }
    assert!(connected, "failed to connect to rebound stale Unix socket");
    assert_eq!(srv.join().unwrap().unwrap(), 0);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn shadowd_lazily_initializes_telemetry_writer_when_run_start_is_dropped() {
    let dir = temp_dir("shadowd_lazy_init");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"pr5a_shadowd_lazy_kid"));
    let checked = check_bytes(CHAOS_SECRET_SPEC.as_bytes(), DEFAULTS).unwrap();
    let spec_path = dir.join("chaos_vault.wrela");
    fs::write(&spec_path, CHAOS_SECRET_SPEC).unwrap();

    let primary_words = chaos_vault_words(0);
    let primary_bin_digest = sha256(&encode_program_bytes(&primary_words));
    let shadow_rcpt = admit_spec(
        &cas,
        &checked,
        CHAOS_SECRET_SPEC.as_bytes(),
        &chaos_vault_words(3),
        kid,
        20,
    );
    let primary_rcpt = admit_spec(
        &cas,
        &checked,
        CHAOS_SECRET_SPEC.as_bytes(),
        &primary_words,
        kid,
        24,
    );

    let sh_tel = dir.join("shadow_telemetry");
    let bin_shadowd = PathBuf::from(env!("CARGO_BIN_EXE_wrela-shadowd"));
    let mut child = Command::new(&bin_shadowd)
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
            sh_tel.to_str().unwrap(),
            "--stdin",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    // Send ONLY SidecarFrame::Event + RunEnd (NO RunStart!) simulating dropped RunStart under backpressure.
    let admit_bid = AdmitBehaviorId::new(wrela_admit::sha256::Digest(checked.behavior_id.0.0));
    let admit_did = AdmitDeployId::new(wrela_admit::sha256::Digest(checked.deploy_id.0.0));
    let ev_frame = SidecarFrame::Event(Box::new(SidecarEventFrame {
        spec_name: checked.name().to_string(),
        behavior_id: admit_bid,
        deploy_id: admit_did,
        receipt_id: primary_rcpt,
        kernel_id: kid,
        event_seq: 1,
        cmd: 0,
        handler_name: "bump".into(),
        handler_by_name: Some("bump".into()),
        handler_arity: 2,
        public_args: [1, 0, 0],
        redacted_arg_indices: vec![1],
        explicit_entropy_seed: None,
        decision: "ok".into(),
        status: 0,
        reply: 11,
        reply_redacted: false,
        durable_seq: 1,
        public_pre_state: vec![0, 10],
        public_post_state: vec![0, 11],
        redacted_word_indices: vec![0],
        effects: vec![DispatchedEffect {
            seq: 1,
            index: 0,
            tag: 0,
            port: "audit".into(),
            args: vec![0, 11],
            secret_arg_mask: 1,
        }],
        primary_exec_us: 100,
        total_latency_us: 250,
        fsync_us: 150,
    }));
    let end_frame = SidecarFrame::RunEnd {
        spec_name: checked.name().to_string(),
        total_events: 1,
        accepted_events: 1,
        rejected_events: 0,
        capability_denials: 0,
        effects_dispatched: 1,
        durable_seq: 1,
    };

    {
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(ev_frame.to_wire_line().as_bytes()).unwrap();
        stdin
            .write_all(end_frame.to_wire_line().as_bytes())
            .unwrap();
    }
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "wrela-shadowd failed on Event-without-RunStart: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let runs: Vec<PathBuf> = fs::read_dir(sh_tel.join("runs"))
        .expect("shadowd must lazily create runs/ even when RunStart was dropped")
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(runs.len(), 1);
    let manifest = parse_json(&fs::read_to_string(&runs[0]).unwrap()).unwrap();
    assert_eq!(
        manifest.req_str("primary_receipt_id").unwrap(),
        primary_rcpt.to_hex()
    );
    assert_eq!(
        manifest.req_str("primary_bin_digest").unwrap(),
        primary_bin_digest.to_hex()
    );

    let diffs = read_zst_ndjson(&sh_tel.join("shadow_diffs.zst")).unwrap();
    assert_eq!(
        diffs.len(),
        1,
        "expected 1 shadow diff from lazy-init Event"
    );
    assert_eq!(
        diffs[0].get("diverged").and_then(|v| v.as_bool()),
        Some(true)
    );

    let _ = fs::remove_dir_all(&dir);
}
