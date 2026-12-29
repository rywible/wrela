use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound, ReceiptBody,
    ReceiptKind, ReceiptTelemetry, classify_rv64_niche, is_zstd_bytes,
};
use wrela_admit::elf::{EffectRecord, encode_program_bytes};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::sha256 as admit_sha256;
use wrela_obs::{
    CapturedRunEvent, FeedExportOptions, HeldOutSeedAction, HeldOutSeedPolicy, LatencyDeltaSummary,
    MAX_REPLAY_DST_STEPS, REDACTED_SECRET_MARKER, ReplayOptions, ReplaySlice, TelemetryLayout,
    TelemetryRetentionConfig, build_shadow_scorecard, build_top_from_records, cmd_diff_shadow,
    compare_captured_files, compare_captured_streams, compare_live_specs_on_events,
    compare_live_specs_on_events_with_secret_fields, compare_telemetry_runs, compute_top_report,
    derive_procgen_held_out_seeds, export_obs_feed, find_unredacted_secret_leaks, is_secret_key,
    replay_slice, run_obs_subcommand, scrub_secret_fields, verify_no_unredacted_secret_indices,
    verify_no_unredacted_secrets,
};
use wrela_policy::bridge::{
    to_admit_behavior_id, to_admit_cost_vec, to_admit_deploy_id, to_spec_digest,
};
use wrela_sidecars::{
    CapabilityManifest, ReplayCapturePolicy, SecretScrubber, ServeConfig, ServeOptions,
    ServeRuntime, ShadowTarget, TelemetryPolicy,
};
use wrela_spec::{CheckedSpec, CostVec, check_bytes};

static OBS_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn temp_dir(tag: &str) -> PathBuf {
    let seq = OBS_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_obs_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

// ---------------------------------------------------------------------------
// Minimal RV64IM instruction encoders for real qemu-riscv64 verified replay tests
// ---------------------------------------------------------------------------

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
const fn enc_r(funct7: u32, rs2: u32, rs1: u32, funct3: u32, rd: u32) -> u32 {
    ((funct7 & 0x7f) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1f) << 7)
        | 0x33
}
const fn enc_b(funct3: u32, rs1: u32, rs2: u32, imm13: i32) -> u32 {
    let u = (imm13 as u32) & 0x1fff;
    let b12 = (u >> 12) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0x0f;
    let b11 = (u >> 11) & 1;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}
const RET: u32 = 0x0000_8067;

/// Production spec `vault_prod` with an off-by-one bug: `withdraw` rejects `amt == bal` (`amt < bal`).
const VAULT_V1_SPEC: &str = r#"
machine vault_prod {
  state durable bal : U64 = 100
  effect audit(kind : U64, amt : U64, after : U64)
  invariant bal >= 0

  on deposit(amt : U64) -> Result<U64, Reject> {
    require amt > 0
    require bal + amt >= bal
    next bal = bal + amt
    emit audit(1, amt, bal)
    reply ok(bal)
  }

  on withdraw(amt : U64) -> Result<U64, Reject> {
    require amt > 0
    require amt < bal
    next bal = bal - amt
    emit audit(2, amt, bal)
    reply ok(bal)
  }

  budget steps <= 128
  budget effects <= 2
}
"#;

/// Fixed draft spec `vault_draft`: `withdraw` allows draining full balance (`amt <= bal`).
const VAULT_DRAFT_SPEC: &str = r#"
machine vault_draft {
  state durable bal : U64 = 100
  effect audit(kind : U64, amt : U64, after : U64)
  invariant bal >= 0

  on deposit(amt : U64) -> Result<U64, Reject> {
    require amt > 0
    require bal + amt >= bal
    next bal = bal + amt
    emit audit(1, amt, bal)
    reply ok(bal)
  }

  on withdraw(amt : U64) -> Result<U64, Reject> {
    require amt > 0
    require amt <= bal
    next bal = bal - amt
    emit audit(2, amt, bal)
    reply ok(bal)
  }

  budget steps <= 128
  budget effects <= 2
}
"#;

/// Builds real RV64IM machine code for `vault_prod` (`strict_lt = true`) or `vault_draft` (`strict_lt = false`).
/// ABI:
/// - a0 (x10) = IN_BASE (`bal` at offset 0)
/// - a2 (x12) = cmd (0 = deposit, 1 = withdraw)
/// - a3 (x13) = amt
/// - a6 (x16) = OUT_BASE
/// - a7 (x17) = EFFECT_BASE
///
/// Returns: `a0 = status (0 ok, 1 reject)`, `a1 = reply (new bal)`, `a2 = effect_count`.
fn vault_words(strict_lt: bool) -> Vec<u32> {
    let add = |rd, rs1, rs2| enc_r(0x00, rs2, rs1, 0x0, rd);
    let sub = |rd, rs1, rs2| enc_r(0x20, rs2, rs1, 0x0, rd);
    let beq = |rs1, rs2, off| enc_b(0x0, rs1, rs2, off);
    let bne = |rs1, rs2, off| enc_b(0x1, rs1, rs2, off);
    let bltu = |rs1, rs2, off| enc_b(0x6, rs1, rs2, off);
    let bgeu = |rs1, rs2, off| enc_b(0x7, rs1, rs2, off);

    let withdraw_idx: i32 = 16;
    let reject_idx: i32 = 31;

    let cmp_branch = if strict_lt {
        // Buggy v1: reject if amt >= bal (i.e. bgeu(amt=x13, bal=x5))
        bgeu(13, 5, (reject_idx - 19) * 4)
    } else {
        // Fixed v2: reject if bal < amt (i.e. bltu(bal=x5, amt=x13))
        bltu(5, 13, (reject_idx - 19) * 4)
    };

    let p = vec![
        // --- Prolog & deposit (0..16) ---
        enc_ld(5, 10, 0),                   // 0: t0 = bal
        enc_sd(16, 5, 0),                   // 1: OUT_BASE[0] = bal
        bne(12, 0, (withdraw_idx - 2) * 4), // 2: if cmd != 0 -> withdraw
        beq(13, 0, (reject_idx - 3) * 4),   // 3: if amt == 0 -> reject
        add(6, 5, 13),                      // 4: t1 = bal + amt
        bltu(6, 5, (reject_idx - 5) * 4),   // 5: overflow -> reject
        enc_sd(16, 6, 0),                   // 6: OUT_BASE[0] = t1
        enc_sd(17, 0, 0),                   // 7: eff.tag = 0
        enc_addi(7, 0, 1),                  // 8: t2 = 1 (deposit kind)
        enc_sd(17, 7, 8),                   // 9: eff.arg0 = 1
        enc_sd(17, 13, 16),                 // 10: eff.arg1 = amt
        enc_sd(17, 6, 24),                  // 11: eff.arg2 = new bal
        enc_addi(10, 0, 0),                 // 12: status = 0
        enc_addi(11, 6, 0),                 // 13: reply = new bal
        enc_addi(12, 0, 1),                 // 14: effect_count = 1
        RET,                                // 15
        // --- withdraw (16..31) ---
        enc_addi(7, 0, 1),                 // 16: t2 = 1
        bne(12, 7, (reject_idx - 17) * 4), // 17: if cmd != 1 -> reject
        beq(13, 0, (reject_idx - 18) * 4), // 18: if amt == 0 -> reject
        cmp_branch,                        // 19: balance guard
        sub(6, 5, 13),                     // 20: t1 = bal - amt
        enc_sd(16, 6, 0),                  // 21: OUT_BASE[0] = t1
        enc_sd(17, 0, 0),                  // 22: eff.tag = 0
        enc_addi(7, 0, 2),                 // 23: t2 = 2 (withdraw kind)
        enc_sd(17, 7, 8),                  // 24: eff.arg0 = 2
        enc_sd(17, 13, 16),                // 25: eff.arg1 = amt
        enc_sd(17, 6, 24),                 // 26: eff.arg2 = new bal
        enc_addi(10, 0, 0),                // 27: status = 0
        enc_addi(11, 6, 0),                // 28: reply = new bal
        enc_addi(12, 0, 1),                // 29: effect_count = 1
        RET,                               // 30
        // --- reject (31..35) ---
        enc_addi(10, 0, 1), // 31: status = 1 (reject)
        enc_addi(11, 0, 0), // 32: reply = 0
        enc_addi(12, 0, 0), // 33: effect_count = 0
        RET,                // 34
    ];

    assert_eq!(p.len(), 35);
    p
}

fn admit_binary(
    cas: &CasStore,
    checked: &CheckedSpec,
    spec_bytes: &[u8],
    words: &[u32],
    kid: CoreKernelId,
    rep_cost: CostVec,
) -> wrela_spec::Digest {
    let bin_bytes = encode_program_bytes(words);
    let mut body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(to_admit_behavior_id(checked.behavior_id)),
        Some(to_admit_deploy_id(checked.deploy_id)),
        wrela_admit::cas::TargetDescriptor::rv64im_default(),
        admit_sha256(&bin_bytes),
        bin_bytes.len() as u64,
        checked.max_effects(),
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "root".to_string(),
        true,
        Some(admit_sha256(spec_bytes)),
        None,
        None,
        None,
        Vec::new(),
        AdmitCostBound::from_linear(
            0,
            rep_cost.alu.max(16),
            0,
            rep_cost.mem.max(8),
            0,
            rep_cost.branch.max(4),
            0,
            rep_cost.mul_div,
        ),
        checked.size_range().0,
        checked.representative_n(),
        CompositionStyle::Standalone,
        classify_rv64_niche(words, false, CompositionStyle::Standalone),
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
    );
    body.representative_cost = to_admit_cost_vec(rep_cost);
    let receipt = AdmissionReceipt::new(body, ReceiptTelemetry::now(1));
    let receipt_id = to_spec_digest(receipt.receipt_id);
    let write_obj = |b: &[u8]| {
        let d = admit_sha256(b);
        wrela_admit::cas::atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let write_head = |slot: &wrela_admit::cas::HeadSlot,
                      target: wrela_admit::sha256::Digest,
                      prev: Option<wrela_admit::sha256::Digest>,
                      reason: &str| {
        let rec = wrela_admit::cas::InstallRecord {
            schema_version: 1,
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
    let arch_slot = wrela_admit::cas::HeadSlot::Archive(bid);
    let (prev_a, mut arch) = match cas.read_head(&arch_slot).unwrap() {
        Some(h) => {
            let t = cas
                .verify_install_chain(&arch_slot, h.record_digest)
                .unwrap()[0]
                .1
                .target_digest;
            (
                Some(h.record_digest),
                wrela_admit::cas::MapElitesArchive::from_json(
                    &cas.get_verified_json_object(t).unwrap(),
                )
                .unwrap(),
            )
        }
        None => (None, wrela_admit::cas::MapElitesArchive::new()),
    };
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    write_head(&arch_slot, ab, prev_a, "fixture archive");
    let cand_slot = wrela_admit::cas::HeadSlot::Candidates(bid);
    let (prev_idx, mut idx) = match cas.read_candidate_index(bid).unwrap() {
        Some((rd, _, idx)) => (Some(rd), idx),
        None => (None, wrela_admit::cas::CandidateIndex::new(bid)),
    };
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    if idx.active_for_scope(&entry.scope_key()).is_none() {
        idx.set_active(&entry);
    }
    let ib = write_obj(&idx.to_json().to_canonical_string().into_bytes());
    write_head(&cand_slot, ib, prev_idx, "fixture candidates");
    receipt_id
}

// ---------------------------------------------------------------------------
// 1. Existing layout & zstd/scrubbing/tamper baseline tests (backward compat)
// ---------------------------------------------------------------------------

#[test]
fn telemetry_layout_rejects_cas_overlap_and_symlinks() {
    let dir = temp_dir("layout_guard");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();

    // Direct inside `.cas/` or equal to `.cas/` rejected!
    assert!(TelemetryLayout::validated(cas_root.join("telemetry"), &cas_root).is_err());
    assert!(TelemetryLayout::validated(&cas_root, &cas_root).is_err());
    // Ancestor containing `.cas/` rejected!
    assert!(TelemetryLayout::validated(&dir, &cas_root).is_err());

    // Symlink to directory rejected!
    let target = dir.join("real_tel");
    fs::create_dir_all(&target).unwrap();
    let sym = dir.join("sym_tel");
    std::os::unix::fs::symlink(&target, &sym).unwrap();
    assert!(
        TelemetryLayout::validated(&sym, &cas_root)
            .unwrap_err()
            .contains("symlink")
    );

    // Symlink ancestor pointing into `.cas/` rejected!
    let sym_cas = dir.join("sym_to_cas");
    std::os::unix::fs::symlink(&cas_root, &sym_cas).unwrap();
    assert!(TelemetryLayout::validated(sym_cas.join("tel"), &cas_root).is_err());

    // Valid sibling directory outside `.cas/` succeeds!
    let valid_dir = dir.join(".wrela-runtime").join("telemetry");
    let layout = TelemetryLayout::validated(&valid_dir, &cas_root).unwrap();
    layout.ensure_layout().unwrap();
    assert!(layout.runs_dir().is_dir());
    assert!(layout.replays_dir().is_dir());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn telemetry_zstd_metrics_diffs_replays_scrubbing_and_tamper_detection() {
    let dir = temp_dir("zstd_replays");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    // 1. Run manifest roundtrip.
    let manifest = JsonValue::object(vec![
        ("run_id", JsonValue::from("run_1")),
        ("spec", JsonValue::from("ledger")),
        ("api_token", JsonValue::from("super_secret_token")),
    ]);
    layout
        .write_run_manifest("run_1", &scrub_secret_fields(&manifest))
        .unwrap();
    let runs = layout.list_run_manifests().unwrap();
    assert_eq!(runs.len(), 1);
    assert_eq!(runs[0].0, "run_1");
    assert_eq!(runs[0].1.req_str("api_token").unwrap(), "[REDACTED]");

    // 2. Metrics & shadow diffs stored as zstd-compressed NDJSON!
    let metrics = vec![
        JsonValue::object(vec![
            ("handler", JsonValue::from("transfer")),
            ("p99_us", JsonValue::Uint(42)),
            ("password", JsonValue::from("hunter2")),
        ]),
        JsonValue::object(vec![
            ("handler", JsonValue::from("deposit")),
            ("p99_us", JsonValue::Uint(18)),
        ]),
    ];
    layout.write_metrics_ndjson(&metrics).unwrap();
    let raw_metrics = fs::read(layout.metrics_path()).unwrap();
    assert!(
        is_zstd_bytes(&raw_metrics),
        "metrics.zst must be zstd-compressed"
    );
    let parsed_metrics = layout.read_metrics_ndjson().unwrap();
    assert_eq!(parsed_metrics.len(), 2);
    assert_eq!(parsed_metrics[0].req_str("handler").unwrap(), "transfer");

    let diffs = vec![JsonValue::object(vec![
        ("event_seq", JsonValue::Uint(7)),
        ("primary_reply", JsonValue::Uint(100)),
        ("shadow_reply", JsonValue::Uint(101)),
        ("secret_key", JsonValue::from("leak_me_not")),
    ])];
    layout.write_shadow_diffs_ndjson(&diffs).unwrap();
    assert!(is_zstd_bytes(
        &fs::read(layout.shadow_diffs_path()).unwrap()
    ));
    assert_eq!(layout.read_shadow_diffs_ndjson().unwrap().len(), 1);

    // 3. Content-addressed replay slice verifies SHA-256 and catches 1-byte tamper!
    let slice = JsonValue::object(vec![
        ("seed", JsonValue::Uint(4242)),
        ("steps", JsonValue::Uint(10)),
        ("auth_bearer", JsonValue::from("top_secret")),
    ]);
    let digest = layout.put_replay_slice(&slice).unwrap();
    let loaded = layout.get_replay_slice(digest).unwrap();
    assert_eq!(loaded.req_u64("seed").unwrap(), 4242);

    let replay_file = layout.replay_path(digest);
    let orig = fs::read(&replay_file).unwrap();
    fs::write(&replay_file, b"{\"seed\":9999}").unwrap();
    assert!(
        layout
            .get_replay_slice(digest)
            .unwrap_err()
            .contains("corrupt replay slice")
    );
    fs::write(&replay_file, &orig).unwrap();
    assert!(layout.get_replay_slice(digest).is_ok());

    // 4. `wrela obs` subcommand dispatch: top, diffs, replay, feed (--out and ephemeral .scratch/)!
    let cas = CasStore::new(&cas_root);
    let run_obs = |args: &[&str]| {
        let owned: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
        run_obs_subcommand(&owned, &dir, &cas)
    };
    let tel_str = tel_dir.to_str().unwrap();
    let dig_hex = digest.to_hex();

    run_obs(&["top", "--telemetry-dir", tel_str, "--json"]).unwrap();
    run_obs(&["diffs", "--telemetry-dir", tel_str, "--json"]).unwrap();
    run_obs(&["replay", &dig_hex, "--telemetry-dir", tel_str, "--json"]).unwrap();

    // `obs feed --out <dir>` writes scrubbed `obs_feed.json` (secrets redacted!).
    let feed_out = dir.join("feed_export");
    run_obs(&[
        "feed",
        "--out",
        feed_out.to_str().unwrap(),
        "--telemetry-dir",
        tel_str,
        "--json",
    ])
    .unwrap();
    let feed_txt = fs::read_to_string(feed_out.join("obs_feed.json")).unwrap();
    assert!(!feed_txt.contains("top_secret"));
    assert!(!feed_txt.contains("leak_me_not"));
    let feed_json = parse_json(&feed_txt).unwrap();
    assert_eq!(feed_json.req_array("replays").unwrap().len(), 1);
    assert_eq!(feed_json.req_array("diffs").unwrap().len(), 1);

    // `obs feed` without `--out` stages in `.scratch/` and cleans up `.scratch/` completely on exit!
    run_obs(&["feed", "--telemetry-dir", tel_str, "--json"]).unwrap();
    assert!(
        !dir.join(".scratch").exists(),
        ".scratch/ must be cleanly removed after ephemeral `obs feed`"
    );

    // Reject `--out` inside `.cas/`!
    assert!(
        run_obs(&[
            "feed",
            "--out",
            cas_root.join("bad_feed").to_str().unwrap(),
            "--telemetry-dir",
            tel_str,
        ])
        .is_err()
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 2. Real zstd & plain NDJSON roundtrip + `wrela obs top` p50/p95/p99 + CostBound headroom
// ---------------------------------------------------------------------------

#[test]
fn obs_top_exact_percentiles_fsync_cost_bound_headroom_effects_and_plain_zstd() {
    let dir = temp_dir("obs_top_math");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    // Write run manifest with default CostBound (`alu=100, mem=40, branch=20, mul_div=0` => total=160).
    layout
        .write_run_manifest(
            "run_top_1",
            &JsonValue::object(vec![
                ("run_id", JsonValue::from("run_top_1")),
                ("spec", JsonValue::from("vault_draft")),
                ("started_unix_secs", JsonValue::Uint(1_700_000_000)),
                (
                    "cost_bound",
                    JsonValue::object(vec![
                        ("alu", JsonValue::Uint(100)),
                        ("mem", JsonValue::Uint(40)),
                        ("branch", JsonValue::Uint(20)),
                        ("mul_div", JsonValue::Uint(0)),
                    ]),
                ),
            ]),
        )
        .unwrap();

    // Build 100 exact samples for `transfer` (latencies 1..=100us, fsync 10..=1000us, 80 ok / 20 reject,
    // 2 effects per ok = 160 effects, max CostVec = {alu: 25, mem: 20, branch: 5, mul_div: 0} => total 50 vs 160)
    // and 4 samples for `withdraw` exceeding budget (alu=120 > 100).
    let mut records = Vec::with_capacity(104);
    for i in 1u64..=100 {
        let is_ok = i <= 80;
        records.push(JsonValue::object(vec![
            ("run_id", JsonValue::from("run_top_1")),
            ("handler", JsonValue::from("transfer")),
            (
                "status",
                JsonValue::from(if is_ok { "ok" } else { "reject" }),
            ),
            ("latency_us", JsonValue::Uint(i)),
            ("fsync_us", JsonValue::Uint(i * 10)),
            ("effects", JsonValue::Uint(if is_ok { 2 } else { 0 })),
            (
                "cost_vec",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(if i == 100 { 25 } else { 15 })),
                    ("mem", JsonValue::Uint(if i == 100 { 20 } else { 10 })),
                    ("branch", JsonValue::Uint(if i == 100 { 5 } else { 4 })),
                    ("mul_div", JsonValue::Uint(0)),
                ]),
            ),
        ]));
    }
    for lat in [200u64, 300, 400, 500] {
        records.push(JsonValue::object(vec![
            ("run_id", JsonValue::from("run_top_1")),
            ("handler", JsonValue::from("withdraw")),
            ("status", JsonValue::from("ok")),
            ("latency_us", JsonValue::Uint(lat)),
            ("fsync_us", JsonValue::Uint(50)),
            ("effects", JsonValue::Uint(1)),
            (
                "cost_vec",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(120)),
                    ("mem", JsonValue::Uint(10)),
                    ("branch", JsonValue::Uint(4)),
                    ("mul_div", JsonValue::Uint(0)),
                ]),
            ),
            (
                "cost_bound",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(100)),
                    ("mem", JsonValue::Uint(40)),
                    ("branch", JsonValue::Uint(20)),
                    ("mul_div", JsonValue::Uint(0)),
                ]),
            ),
        ]));
    }

    // Write real zstd-compressed metrics.zst and confirm magic header!
    layout.write_metrics_ndjson(&records).unwrap();
    let zst_bytes = fs::read(layout.metrics_path()).unwrap();
    assert!(is_zstd_bytes(&zst_bytes));

    let retention = TelemetryRetentionConfig {
        retention_secs: 3600,
        max_size_bytes: 1_048_576,
    };
    let report = compute_top_report(&layout, retention).unwrap();
    assert_eq!(report.metric_record_count, 104);
    assert_eq!(report.handlers.len(), 2);

    let tr = report
        .handlers
        .iter()
        .find(|h| h.handler == "transfer")
        .unwrap();
    assert_eq!(tr.ok_count, 80);
    assert_eq!(tr.reject_count, 20);
    assert_eq!(tr.total_events, 100);
    assert_eq!(tr.acceptance_rate_bps, 8_000); // 80.00%
    assert_eq!(tr.latency.p50_us, 50);
    assert_eq!(tr.latency.p95_us, 95);
    assert_eq!(tr.latency.p99_us, 99);
    assert_eq!(tr.latency.min_us, 1);
    assert_eq!(tr.latency.max_us, 100);
    assert_eq!(tr.fsync.p50_us, 500);
    assert_eq!(tr.fsync.p95_us, 950);
    assert_eq!(tr.fsync.p99_us, 990);
    assert_eq!(tr.total_effects, 160);
    assert_eq!(tr.effects_per_1000_events, 1600);
    assert_eq!(tr.effects_per_1000_ok, 2000);
    // CostVec max = (25, 20, 5, 0) total=50 vs bound (100, 40, 20, 0) total=160
    // Total headroom = (160 - 50) * 10000 / 160 = 6875 bps (68.75%)
    // Per-axis: alu=(100-25)/100=7500, mem=(40-20)/40=5000, branch=(20-5)/20=7500 -> min_axis=5000 (50.00%)
    assert!(tr.cost_headroom.has_bound);
    assert!(!tr.cost_headroom.budget_exceeded);
    assert_eq!(tr.cost_headroom.observed_max_total, 50);
    assert_eq!(tr.cost_headroom.bound_total, 160);
    assert_eq!(tr.cost_headroom.total_headroom_bps, 6875);
    assert_eq!(tr.cost_headroom.alu_headroom_bps, Some(7500));
    assert_eq!(tr.cost_headroom.mem_headroom_bps, Some(5000));
    assert_eq!(tr.cost_headroom.branch_headroom_bps, Some(7500));
    assert_eq!(tr.cost_headroom.min_axis_headroom_bps, 5000);

    let wd = report
        .handlers
        .iter()
        .find(|h| h.handler == "withdraw")
        .unwrap();
    assert_eq!(wd.ok_count, 4);
    assert_eq!(wd.latency.p50_us, 300);
    assert_eq!(wd.latency.p99_us, 500);
    assert!(wd.cost_headroom.budget_exceeded);
    assert_eq!(wd.cost_headroom.alu_headroom_bps, Some(0));
    assert_eq!(wd.cost_headroom.min_axis_headroom_bps, 0);
    // Global TOTAL must surface the tightest bounded handler headroom and budget_exceeded!
    assert!(report.totals.cost_headroom.budget_exceeded);
    assert_eq!(report.totals.cost_headroom.min_axis_headroom_bps, 0);

    // Disk usage > 0 and <= cap.
    assert!(report.disk_usage.total_bytes > 0);
    assert!(report.disk_usage.total_bytes < retention.max_size_bytes);

    // Table & JSON formatting sanity checks.
    let table = report.format_table();
    assert!(table.contains("HANDLER"));
    assert!(table.contains("transfer"));
    assert!(table.contains("68.75%"));
    assert!(table.contains("TOTAL"));
    let json_val = report.to_json();
    assert_eq!(json_val.req_str("command").unwrap(), "top");
    assert_eq!(json_val.req_array("handlers").unwrap().len(), 2);

    // Now overwrite `metrics.zst` with PLAIN uncompressed NDJSON and verify transparent read yields identical report!
    let mut plain = String::new();
    for rec in &records {
        plain.push_str(&rec.to_canonical_string());
        plain.push('\n');
    }
    fs::write(layout.metrics_path(), plain.as_bytes()).unwrap();
    assert!(!is_zstd_bytes(&fs::read(layout.metrics_path()).unwrap()));
    let plain_report = compute_top_report(&layout, retention).unwrap();
    assert_eq!(plain_report.handlers, report.handlers);
    assert_eq!(plain_report.totals, report.totals);

    // Corrupt zstd stream (magic header + garbage) must fail closed!
    fs::write(layout.metrics_path(), [0x28, 0xB5, 0x2F, 0xFD, 0x00, 0xFF]).unwrap();
    assert!(layout.read_metrics_ndjson().is_err());

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 3. `TelemetryRetentionConfig` TTL + max_size_bytes pruning utility (`wrela obs prune`)
// ---------------------------------------------------------------------------

#[test]
fn telemetry_retention_prunes_by_ttl_and_max_size_bytes() {
    let dir = temp_dir("retention_prune");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    let now: u64 = 1_700_010_000;
    // Write 1 expired run (age 10_000s) and 2 fresh runs (ages 500s and 100s).
    for (id, ts) in [
        ("run_old", now - 10_000),
        ("run_mid", now - 500),
        ("run_new", now - 100),
    ] {
        layout
            .write_run_manifest(
                id,
                &JsonValue::object(vec![
                    ("run_id", JsonValue::from(id)),
                    ("started_unix_secs", JsonValue::Uint(ts)),
                    ("padding", JsonValue::Str("x".repeat(400))),
                ]),
            )
            .unwrap();
    }

    // Write 1 expired replay and 2 fresh replays.
    let old_replay = layout
        .put_replay_slice_json(&JsonValue::object(vec![
            ("captured_unix_secs", JsonValue::Uint(now - 9_000)),
            ("seed", JsonValue::Uint(10)),
            ("payload", JsonValue::Str("a".repeat(300))),
        ]))
        .unwrap();
    let mid_replay = layout
        .put_replay_slice_json(&JsonValue::object(vec![
            ("captured_unix_secs", JsonValue::Uint(now - 400)),
            ("seed", JsonValue::Uint(11)),
            ("payload", JsonValue::Str("b".repeat(300))),
        ]))
        .unwrap();
    let new_replay = layout
        .put_replay_slice_json(&JsonValue::object(vec![
            ("captured_unix_secs", JsonValue::Uint(now - 50)),
            ("seed", JsonValue::Uint(12)),
            ("payload", JsonValue::Str("c".repeat(300))),
        ]))
        .unwrap();

    // Write metrics.zst with 2 expired records and 3 fresh records.
    let metrics = vec![
        JsonValue::object(vec![
            ("handler", JsonValue::from("op")),
            ("timestamp_secs", JsonValue::Uint(now - 8_000)),
            ("latency_us", JsonValue::Uint(10)),
        ]),
        JsonValue::object(vec![
            ("handler", JsonValue::from("op")),
            ("timestamp_secs", JsonValue::Uint(now - 7_500)),
            ("latency_us", JsonValue::Uint(12)),
        ]),
        JsonValue::object(vec![
            ("handler", JsonValue::from("op")),
            ("timestamp_secs", JsonValue::Uint(now - 300)),
            ("latency_us", JsonValue::Uint(15)),
        ]),
        JsonValue::object(vec![
            ("handler", JsonValue::from("op")),
            ("timestamp_secs", JsonValue::Uint(now - 200)),
            ("latency_us", JsonValue::Uint(16)),
        ]),
        JsonValue::object(vec![
            ("handler", JsonValue::from("op")),
            ("timestamp_secs", JsonValue::Uint(now - 100)),
            ("latency_us", JsonValue::Uint(17)),
        ]),
    ];
    layout.write_metrics_ndjson(&metrics).unwrap();

    // Dry-run TTL prune (retention = 3600s) must report removals without mutating disk!
    let ttl_cfg = TelemetryRetentionConfig {
        retention_secs: 3600,
        max_size_bytes: 10 * 1024 * 1024,
    };
    let dry = layout.prune(ttl_cfg, now, true).unwrap();
    assert!(dry.dry_run);
    assert_eq!(dry.files_removed, 2); // run_old + old_replay
    assert_eq!(dry.records_pruned, 2);
    assert_eq!(layout.list_run_manifests().unwrap().len(), 3);
    assert_eq!(layout.list_replay_digests().unwrap().len(), 3);

    // Real TTL prune removes expired files & records while keeping fresh ones.
    let real_ttl = layout.prune(ttl_cfg, now, false).unwrap();
    assert_eq!(real_ttl.files_removed, 2);
    assert_eq!(real_ttl.records_pruned, 2);
    assert!(real_ttl.within_cap);
    assert!(layout.get_replay_slice(old_replay).is_err());
    assert!(layout.get_replay_slice(mid_replay).is_ok());
    assert!(layout.get_replay_slice(new_replay).is_ok());
    assert_eq!(layout.read_metrics_ndjson().unwrap().len(), 3);
    assert_eq!(layout.list_run_manifests().unwrap().len(), 2);

    // Stage 2: Tight `max_size_bytes` cap evicts oldest surviving files until within cap!
    let cap_cfg = TelemetryRetentionConfig {
        retention_secs: 3600,
        max_size_bytes: 600,
    };
    let capped = layout.prune(cap_cfg, now, false).unwrap();
    assert!(capped.within_cap);
    assert!(capped.bytes_after <= 600);
    assert!(capped.bytes_reclaimed > 0);
    assert!(layout.disk_usage().unwrap().total_bytes <= 600);

    // CLI `wrela obs prune --dry-run --json` dispatch works cleanly.
    let cas = CasStore::new(&cas_root);
    let args: Vec<String> = [
        "prune",
        "--retention-secs",
        "7d",
        "--max-size-bytes",
        "2GiB",
        "--dry-run",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--json",
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();
    run_obs_subcommand(&args, &dir, &cas).unwrap();

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 4. `wrela obs diffs` & `cmd_diff_shadow` scorecard across ALL divergence axes
// ---------------------------------------------------------------------------

#[test]
fn obs_diffs_and_diff_shadow_scorecard_covers_decision_effect_order_state_latency_cost_critic() {
    let dir = temp_dir("shadow_scorecard");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    let diff_records = vec![
        // Event 0: Exact semantic match, EXCEPT secret field in state differs (MUST NOT count as public state divergence!),
        // shadow is faster (-20us), strictly dominates CostVec, and wins [CRITIC] (+150).
        JsonValue::object(vec![
            ("event_seq", JsonValue::Uint(0)),
            ("primary_id", JsonValue::from("vault_prod")),
            ("shadow_id", JsonValue::from("vault_draft")),
            ("primary_status", JsonValue::from("ok")),
            ("shadow_status", JsonValue::from("ok")),
            ("primary_reply", JsonValue::Uint(150)),
            ("shadow_reply", JsonValue::Uint(150)),
            (
                "primary_effects",
                JsonValue::Array(vec![
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(0)),
                        ("arg0", JsonValue::Uint(1)),
                        ("arg1", JsonValue::Uint(50)),
                        ("arg2", JsonValue::Uint(150)),
                    ]),
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(1)),
                        ("arg0", JsonValue::Uint(9)),
                        ("arg1", JsonValue::Uint(0)),
                        ("arg2", JsonValue::Uint(0)),
                    ]),
                ]),
            ),
            (
                "shadow_effects",
                JsonValue::Array(vec![
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(0)),
                        ("arg0", JsonValue::Uint(1)),
                        ("arg1", JsonValue::Uint(50)),
                        ("arg2", JsonValue::Uint(150)),
                    ]),
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(1)),
                        ("arg0", JsonValue::Uint(9)),
                        ("arg1", JsonValue::Uint(0)),
                        ("arg2", JsonValue::Uint(0)),
                    ]),
                ]),
            ),
            (
                "primary_state",
                JsonValue::object(vec![
                    ("bal", JsonValue::Uint(150)),
                    ("secret_nonce", JsonValue::from("nonce_primary_secret")),
                    (
                        "bid",
                        JsonValue::object(vec![
                            ("grade", JsonValue::from("secret")),
                            ("value", JsonValue::Uint(999)),
                        ]),
                    ),
                ]),
            ),
            (
                "shadow_state",
                JsonValue::object(vec![
                    ("bal", JsonValue::Uint(150)),
                    ("secret_nonce", JsonValue::from("nonce_shadow_different")),
                    (
                        "bid",
                        JsonValue::object(vec![
                            ("grade", JsonValue::from("secret")),
                            ("value", JsonValue::Uint(111)),
                        ]),
                    ),
                ]),
            ),
            ("primary_latency_us", JsonValue::Uint(100)),
            ("shadow_latency_us", JsonValue::Uint(80)),
            (
                "primary_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(40)),
                    ("mem", JsonValue::Uint(20)),
                    ("branch", JsonValue::Uint(10)),
                    ("mul_div", JsonValue::Uint(2)),
                ]),
            ),
            (
                "shadow_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(30)),
                    ("mem", JsonValue::Uint(16)),
                    ("branch", JsonValue::Uint(8)),
                    ("mul_div", JsonValue::Uint(2)),
                ]),
            ),
            ("primary_critic_score", JsonValue::Int(700)),
            ("shadow_critic_score", JsonValue::Int(850)),
        ]),
        // Event 1: Effect ORDER-ONLY swap (`[tag0, tag1]` vs `[tag1, tag0]`) — catches exact_effect_order violation!
        JsonValue::object(vec![
            ("event_seq", JsonValue::Uint(1)),
            ("primary_id", JsonValue::from("vault_prod")),
            ("shadow_id", JsonValue::from("vault_draft")),
            ("primary_status", JsonValue::from("ok")),
            ("shadow_status", JsonValue::from("ok")),
            ("primary_reply", JsonValue::Uint(200)),
            ("shadow_reply", JsonValue::Uint(200)),
            (
                "primary_effects",
                JsonValue::Array(vec![
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(0)),
                        ("arg0", JsonValue::Uint(1)),
                        ("arg1", JsonValue::Uint(2)),
                        ("arg2", JsonValue::Uint(3)),
                    ]),
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(1)),
                        ("arg0", JsonValue::Uint(4)),
                        ("arg1", JsonValue::Uint(5)),
                        ("arg2", JsonValue::Uint(6)),
                    ]),
                ]),
            ),
            (
                "shadow_effects",
                JsonValue::Array(vec![
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(1)),
                        ("arg0", JsonValue::Uint(4)),
                        ("arg1", JsonValue::Uint(5)),
                        ("arg2", JsonValue::Uint(6)),
                    ]),
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(0)),
                        ("arg0", JsonValue::Uint(1)),
                        ("arg1", JsonValue::Uint(2)),
                        ("arg2", JsonValue::Uint(3)),
                    ]),
                ]),
            ),
            (
                "primary_state",
                JsonValue::Array(vec![JsonValue::Uint(200)]),
            ),
            ("shadow_state", JsonValue::Array(vec![JsonValue::Uint(200)])),
            ("primary_latency_us", JsonValue::Uint(120)),
            ("shadow_latency_us", JsonValue::Uint(90)),
            (
                "primary_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(40)),
                    ("mem", JsonValue::Uint(20)),
                    ("branch", JsonValue::Uint(10)),
                    ("mul_div", JsonValue::Uint(2)),
                ]),
            ),
            (
                "shadow_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(30)),
                    ("mem", JsonValue::Uint(16)),
                    ("branch", JsonValue::Uint(8)),
                    ("mul_div", JsonValue::Uint(2)),
                ]),
            ),
            ("primary_critic_score", JsonValue::Int(750)),
            ("shadow_critic_score", JsonValue::Int(800)),
        ]),
        // Event 2: Decision divergence (`reject` vs `ok`), reply divergence, effect divergence, AND public state divergence!
        JsonValue::object(vec![
            ("event_seq", JsonValue::Uint(2)),
            ("primary_id", JsonValue::from("vault_prod")),
            ("shadow_id", JsonValue::from("vault_draft")),
            ("primary_status", JsonValue::from("reject")),
            ("shadow_status", JsonValue::from("ok")),
            ("primary_reply", JsonValue::Uint(0)),
            ("shadow_reply", JsonValue::Uint(0)),
            ("primary_effects", JsonValue::Array(vec![])),
            (
                "shadow_effects",
                JsonValue::Array(vec![JsonValue::object(vec![
                    ("tag", JsonValue::Uint(0)),
                    ("arg0", JsonValue::Uint(2)),
                    ("arg1", JsonValue::Uint(150)),
                    ("arg2", JsonValue::Uint(0)),
                ])]),
            ),
            (
                "primary_state",
                JsonValue::Array(vec![JsonValue::Uint(150)]),
            ),
            ("shadow_state", JsonValue::Array(vec![JsonValue::Uint(0)])),
            ("primary_latency_us", JsonValue::Uint(200)),
            ("shadow_latency_us", JsonValue::Uint(150)),
            (
                "primary_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(40)),
                    ("mem", JsonValue::Uint(20)),
                    ("branch", JsonValue::Uint(10)),
                    ("mul_div", JsonValue::Uint(2)),
                ]),
            ),
            (
                "shadow_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(30)),
                    ("mem", JsonValue::Uint(16)),
                    ("branch", JsonValue::Uint(8)),
                    ("mul_div", JsonValue::Uint(2)),
                ]),
            ),
            ("primary_critic_score", JsonValue::Int(600)),
            ("shadow_critic_score", JsonValue::Int(900)),
        ]),
        // Event 3: Reply-only divergence (`100` vs `101`) with `primary_ok_shadow_reject` on a second shadow `vault_alt`.
        JsonValue::object(vec![
            ("event_seq", JsonValue::Uint(3)),
            ("primary_id", JsonValue::from("vault_prod")),
            ("shadow_id", JsonValue::from("vault_alt")),
            ("primary_status", JsonValue::from("ok")),
            ("shadow_status", JsonValue::from("reject")),
            ("primary_reply", JsonValue::Uint(100)),
            ("shadow_reply", JsonValue::Uint(101)),
            ("primary_latency_us", JsonValue::Uint(100)),
            ("shadow_latency_us", JsonValue::Uint(250)),
            ("primary_critic_score", JsonValue::Int(800)),
            ("shadow_critic_score", JsonValue::Int(500)),
        ]),
    ];

    layout.write_shadow_diffs_ndjson(&diff_records).unwrap();
    assert!(is_zstd_bytes(
        &fs::read(layout.shadow_diffs_path()).unwrap()
    ));

    let loaded = layout.read_shadow_diffs_ndjson().unwrap();
    let sc = build_shadow_scorecard(&loaded, None).unwrap();
    assert_eq!(sc.total_events_compared, 4);
    assert_eq!(sc.total_divergent_events, 3);
    assert_eq!(sc.decision_divergences, 2);
    assert_eq!(sc.reply_divergences, 1);
    assert_eq!(sc.effect_sequence_divergences, 2);
    assert_eq!(sc.effect_order_only_divergences, 1);
    assert_eq!(sc.state_divergences, 1);
    assert_eq!(sc.shadows.len(), 2);

    let v2 = sc
        .shadows
        .iter()
        .find(|s| s.shadow_id == "vault_draft")
        .unwrap();
    assert_eq!(v2.total_events_compared, 3);
    assert_eq!(v2.matching_events, 1); // Event 0 matched after secret scrubbing!
    assert_eq!(v2.divergent_events, 2);
    assert_eq!(v2.decision_divergences, 1);
    assert_eq!(v2.primary_reject_shadow_ok, 1);
    assert_eq!(v2.primary_ok_shadow_reject, 0);
    assert_eq!(v2.effect_sequence_divergences, 2);
    assert_eq!(v2.effect_order_only_divergences, 1);
    assert_eq!(v2.state_divergences, 1);
    // Latencies: primary [100, 120, 200] (p50=120, p99=200), shadow [80, 90, 150] (p50=90, p99=150)
    assert_eq!(v2.latency.primary_p50_us, 120);
    assert_eq!(v2.latency.shadow_p50_us, 90);
    assert_eq!(v2.latency.delta_p50_us, -30);
    assert_eq!(v2.latency.primary_p99_us, 200);
    assert_eq!(v2.latency.shadow_p99_us, 150);
    assert_eq!(v2.latency.delta_p99_us, -50);
    // CostVec: primary (40,20,10,2=72) vs shadow (30,16,8,2=56) -> delta=-16, shadow_dominates!
    assert_eq!(v2.cost.delta_avg_alu, -10);
    assert_eq!(v2.cost.delta_avg_mem, -4);
    assert_eq!(v2.cost.delta_avg_branch, -2);
    assert_eq!(v2.cost.delta_avg_mul_div, 0);
    assert_eq!(v2.cost.delta_avg_total, -16);
    assert_eq!(v2.cost.dominance, "shadow_dominates");
    // [CRITIC]: primary mean (700+750+600)/3=683, shadow mean (850+800+900)/3=850 -> shadow_better, 3 wins!
    assert_eq!(v2.critic.samples, 3);
    assert_eq!(v2.critic.primary_mean, 683);
    assert_eq!(v2.critic.shadow_mean, 850);
    assert_eq!(v2.critic.delta_mean, 167);
    assert_eq!(v2.critic.shadow_wins, 3);
    assert_eq!(v2.critic.primary_wins, 0);
    assert_eq!(v2.critic.verdict, "shadow_better");

    // Verify secrets never leak into scorecard JSON!
    let sc_json = sc.to_json();
    let sc_str = sc_json.to_pretty_string();
    assert!(!sc_str.contains("nonce_primary_secret"));
    assert!(!sc_str.contains("nonce_shadow_different"));
    verify_no_unredacted_secrets(&sc_json).unwrap();

    // Verify human-readable table includes all scorecard axes.
    let table = sc.format_table();
    assert!(table.contains("vault_draft"));
    assert!(table.contains("shadow_dominates"));
    assert!(table.contains("[CRITIC]"));
    assert!(table.contains("shadow_better"));

    // Verify `cmd_diff_shadow` works both in offline telemetry mode and two-run comparison mode!
    let cas = CasStore::new(&cas_root);
    let tel_str = tel_dir.to_str().unwrap();
    cmd_diff_shadow(
        &[
            "--telemetry-dir".into(),
            tel_str.into(),
            "--shadow".into(),
            "vault_draft".into(),
            "--json".into(),
        ],
        &dir,
        &cas,
    )
    .unwrap();

    // Compare two separate telemetry runs (`run_a` vs `run_b`) AND two captured NDJSON files.
    let run_a = TelemetryLayout::validated(dir.join("run_a"), &cas_root).unwrap();
    let run_b = TelemetryLayout::validated(dir.join("run_b"), &cas_root).unwrap();
    run_a
        .write_metrics_ndjson(&[
            JsonValue::object(vec![
                ("event_seq", JsonValue::Uint(0)),
                ("status", JsonValue::from("ok")),
                ("reply", JsonValue::Uint(10)),
                ("latency_us", JsonValue::Uint(50)),
                ("critic_score", JsonValue::Int(100)),
            ]),
            JsonValue::object(vec![
                ("event_seq", JsonValue::Uint(1)),
                ("status", JsonValue::from("reject")),
                ("reply", JsonValue::Uint(0)),
                ("latency_us", JsonValue::Uint(60)),
                ("critic_score", JsonValue::Int(80)),
            ]),
        ])
        .unwrap();
    run_b
        .write_metrics_ndjson(&[
            JsonValue::object(vec![
                ("event_seq", JsonValue::Uint(0)),
                ("status", JsonValue::from("ok")),
                ("reply", JsonValue::Uint(10)),
                ("latency_us", JsonValue::Uint(40)),
                ("critic_score", JsonValue::Int(120)),
            ]),
            JsonValue::object(vec![
                ("event_seq", JsonValue::Uint(1)),
                ("status", JsonValue::from("ok")),
                ("reply", JsonValue::Uint(5)),
                ("latency_us", JsonValue::Uint(45)),
                ("critic_score", JsonValue::Int(140)),
            ]),
        ])
        .unwrap();
    let run_sc = compare_telemetry_runs(&run_a, &run_b).unwrap();
    assert_eq!(run_sc.total_events_compared, 2);
    assert_eq!(run_sc.decision_divergences, 1);
    assert_eq!(run_sc.reply_divergences, 1);
    assert_eq!(run_sc.shadows[0].critic.verdict, "shadow_better");

    let file_sc = compare_captured_files(&run_a.metrics_path(), &run_b.metrics_path()).unwrap();
    assert_eq!(file_sc.decision_divergences, 1);

    cmd_diff_shadow(
        &[
            "--primary-run".into(),
            run_a.root().to_str().unwrap().into(),
            "--shadow-run".into(),
            run_b.root().to_str().unwrap().into(),
            "--json".into(),
        ],
        &dir,
        &cas,
    )
    .unwrap();

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 5. Real RV64IM `qemu-riscv64` deterministic `wrela obs replay` + live `diff-shadow`
// ---------------------------------------------------------------------------

#[test]
fn obs_replay_real_rv64im_qemu_deterministic_bugfix_diff_prefix_and_tamper_rejection() {
    let dir = temp_dir("obs_replay_qemu");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    let repo_root = workspace_root();
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    // Check & admit BOTH real RV64IM verified binaries:
    //   - vault_prod (production binary with strict `<` off-by-one bug)
    //   - vault_draft (candidate fix allowing full drain `amt <= bal`)
    let prod_checked = check_bytes(VAULT_V1_SPEC.as_bytes(), DEFAULTS).unwrap();
    let draft_checked = check_bytes(VAULT_DRAFT_SPEC.as_bytes(), DEFAULTS).unwrap();
    assert_ne!(prod_checked.behavior_id, draft_checked.behavior_id);

    let prod_words = vault_words(true);
    let draft_words = vault_words(false);
    let prod_receipt = admit_binary(
        &cas,
        &prod_checked,
        VAULT_V1_SPEC.as_bytes(),
        &prod_words,
        kid,
        CostVec {
            alu: 24,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );
    let _v2_receipt = admit_binary(
        &cas,
        &draft_checked,
        VAULT_DRAFT_SPEC.as_bytes(),
        &draft_words,
        kid,
        CostVec {
            alu: 20,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );

    // Write draft `vault_draft.wrela` on disk for `--spec <alt.wrela>` testing.
    let draft_spec_path = dir.join("vault_draft.wrela");
    fs::write(&draft_spec_path, VAULT_DRAFT_SPEC).unwrap();

    // Store content-addressed production incident replay slice at `replays/<sha256>.json`:
    //   pre_state = [100]
    //   event 0: deposit(50)  -> ok, reply=150, post_state=[150], effect audit(1, 50, 150)
    //   event 1: withdraw(150)-> production vault_prod REJECTS (off-by-one bug!), post_state=[150]
    let incident_slice = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("spec_name", JsonValue::from("vault_prod")),
        (
            "behavior_id",
            JsonValue::Str(prod_checked.behavior_id.to_hex()),
        ),
        ("receipt_id", JsonValue::Str(prod_receipt.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        ("entropy_seed", JsonValue::Uint(777)),
        ("pre_state", JsonValue::Array(vec![JsonValue::Uint(100)])),
        ("max_effects", JsonValue::Uint(2)),
        (
            "events",
            JsonValue::Array(vec![
                JsonValue::object(vec![
                    ("handler", JsonValue::from("deposit")),
                    ("args", JsonValue::Array(vec![JsonValue::Uint(50)])),
                    (
                        "recorded",
                        JsonValue::object(vec![
                            ("status", JsonValue::Uint(0)),
                            ("reply", JsonValue::Uint(150)),
                            ("post_state", JsonValue::Array(vec![JsonValue::Uint(150)])),
                            (
                                "effects",
                                JsonValue::Array(vec![JsonValue::object(vec![
                                    ("tag", JsonValue::Uint(0)),
                                    ("arg0", JsonValue::Uint(1)),
                                    ("arg1", JsonValue::Uint(50)),
                                    ("arg2", JsonValue::Uint(150)),
                                ])]),
                            ),
                        ]),
                    ),
                ]),
                JsonValue::object(vec![
                    ("handler", JsonValue::from("withdraw")),
                    ("args", JsonValue::Array(vec![JsonValue::Uint(150)])),
                    (
                        "recorded",
                        JsonValue::object(vec![
                            ("status", JsonValue::Uint(1)),
                            ("reply", JsonValue::Uint(0)),
                            ("post_state", JsonValue::Array(vec![JsonValue::Uint(150)])),
                            ("effects", JsonValue::Array(vec![])),
                        ]),
                    ),
                ]),
            ]),
        ),
        (
            "expected_final_state",
            JsonValue::Array(vec![JsonValue::Uint(150)]),
        ),
    ]);

    let slice_digest = layout.put_replay_slice_json(&incident_slice).unwrap();
    let json_path = layout.replay_json_path(slice_digest);
    assert!(json_path.is_file(), "replays/<sha256>.json must exist");

    // 1. Replay by UNIQUE PREFIX (`12` hex chars) twice -> bit-exact deterministic replay_digest!
    let full_hex = slice_digest.to_hex();
    let prefix = &full_hex[..12];

    let rep1 = replay_slice(&layout, prefix, &repo_root, &cas, &ReplayOptions::default()).unwrap();
    let rep2 = replay_slice(
        &layout,
        &full_hex,
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .unwrap();

    assert!(rep1.verified_sha256);
    assert_eq!(rep1.slice_digest, slice_digest);
    let orig1 = rep1.original_run.as_ref().unwrap();
    let orig2 = rep2.original_run.as_ref().unwrap();
    assert_eq!(orig1.replay_digest, orig2.replay_digest);
    assert_eq!(orig1.final_state, vec![150]);
    assert_eq!(orig1.accepted_count, 1);
    assert_eq!(orig1.rejected_count, 1);
    assert_eq!(orig1.effects_count, 1);
    assert_eq!(orig1.matches_recorded_production, Some(true));
    assert_eq!(
        orig1.steps[0].effects,
        vec![EffectRecord {
            tag: 0,
            arg0: 1,
            arg1: 50,
            arg2: 150,
        }]
    );
    assert!(orig1.steps[1].effects.is_empty());

    // 2. Side-by-side replay against fixed `--spec vault_draft.wrela` proves bug fix resolves incident!
    let cmp_rep = replay_slice(
        &layout,
        prefix,
        &repo_root,
        &cas,
        &ReplayOptions {
            spec_path: Some(draft_spec_path.clone()),
            ..ReplayOptions::default()
        },
    )
    .unwrap();
    let orig_run = cmp_rep.original_run.as_ref().unwrap();
    let cand_run = cmp_rep.candidate_run.as_ref().unwrap();
    let cmp = cmp_rep.comparison.as_ref().unwrap();

    assert_eq!(orig_run.final_state, vec![150]);
    assert_eq!(cand_run.final_state, vec![0]);
    assert_eq!(cand_run.accepted_count, 2);
    assert_eq!(cand_run.rejected_count, 0);
    assert_eq!(cand_run.effects_count, 2);
    assert!(!cmp.identical);
    assert_eq!(cmp.steps_compared, 2);
    assert_eq!(cmp.decision_diffs, 1);
    assert_eq!(cmp.effect_diffs, 1);
    assert_eq!(cmp.state_diffs, 1);
    assert!(cmp.final_state_diverged);
    assert_eq!(cmp.step_diffs.len(), 1);
    assert_eq!(cmp.step_diffs[0].index, 1);
    assert_eq!(cmp.step_diffs[0].original_status, 1);
    assert_eq!(cmp.step_diffs[0].candidate_status, 0);
    assert_eq!(cmp.step_diffs[0].candidate_post_state, vec![0]);
    assert_eq!(
        cmp.step_diffs[0].candidate_effects,
        vec![EffectRecord {
            tag: 0,
            arg0: 2,
            arg1: 150,
            arg2: 0,
        }]
    );
    assert_ne!(cmp.original_replay_digest, cmp.candidate_replay_digest);
    assert!(
        cmp_rep
            .format_human()
            .contains("diff (original vs candidate)")
    );

    // 3. CLI `wrela obs replay <prefix> --spec vault_draft.wrela --json` works end-to-end!
    let cli_args: Vec<String> = [
        "replay",
        prefix,
        "--spec",
        draft_spec_path.to_str().unwrap(),
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--json",
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();
    run_obs_subcommand(&cli_args, &repo_root, &cas).unwrap();

    // 4. Live zero-side-effect `compare_live_specs_on_events` AND CLI `cmd_diff_shadow --primary-spec --shadow-spec --events`!
    let live_events = vec![
        JsonValue::object(vec![
            ("handler", JsonValue::from("deposit")),
            ("args", JsonValue::Array(vec![JsonValue::Uint(50)])),
        ]),
        JsonValue::object(vec![
            ("handler", JsonValue::from("withdraw")),
            ("args", JsonValue::Array(vec![JsonValue::Uint(150)])),
        ]),
    ];
    let live_sc = compare_live_specs_on_events(
        &prod_checked,
        &draft_checked,
        &cas,
        kid,
        &live_events,
        Some(&[100]),
        false,
    )
    .unwrap();
    assert_eq!(live_sc.source, "live_verified_binaries");
    assert_eq!(live_sc.total_events_compared, 2);
    assert_eq!(live_sc.total_divergent_events, 1);
    assert_eq!(live_sc.decision_divergences, 1);
    assert_eq!(live_sc.effect_sequence_divergences, 1);
    assert_eq!(live_sc.state_divergences, 1);
    assert_eq!(live_sc.shadows[0].cost.dominance, "shadow_dominates");

    let prod_spec_path = dir.join("vault_prod.wrela");
    fs::write(&prod_spec_path, VAULT_V1_SPEC).unwrap();
    let events_file = dir.join("live_events.ndjson");
    let mut ev_txt = String::new();
    for ev in &live_events {
        ev_txt.push_str(&ev.to_canonical_string());
        ev_txt.push('\n');
    }
    fs::write(&events_file, ev_txt).unwrap();
    cmd_diff_shadow(
        &[
            "--primary-spec".into(),
            prod_spec_path.to_str().unwrap().into(),
            "--shadow-spec".into(),
            draft_spec_path.to_str().unwrap().into(),
            "--events".into(),
            events_file.to_str().unwrap().into(),
            "--init-state".into(),
            "100".into(),
            "--json".into(),
        ],
        &repo_root,
        &cas,
    )
    .unwrap();

    // 5. Prefix validation: too-short prefix rejected, unknown prefix rejected!
    assert!(
        replay_slice(&layout, "ab", &repo_root, &cas, &ReplayOptions::default())
            .unwrap_err()
            .contains("too short")
    );
    assert!(
        replay_slice(
            &layout,
            "deadbeef0000",
            &repo_root,
            &cas,
            &ReplayOptions::default()
        )
        .unwrap_err()
        .contains("no replay slice found")
    );

    // 6. Corruption rejection: tampering 1 byte in `replays/<sha256>.json` fails closed BEFORE execution!
    let orig_bytes = fs::read(&json_path).unwrap();
    let mut tampered = orig_bytes.clone();
    let last_idx = tampered.len() - 1;
    tampered[last_idx] = if tampered[last_idx] == b'}' {
        b' '
    } else {
        b'}'
    };
    fs::write(&json_path, &tampered).unwrap();
    let tamper_err =
        replay_slice(&layout, prefix, &repo_root, &cas, &ReplayOptions::default()).unwrap_err();
    assert!(
        tamper_err.contains("corrupt replay slice"),
        "expected corrupt replay slice error, got: {tamper_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 6. `wrela obs feed`: secret scrubbing verifier, held-out seed isolation, `.cas/` rejection
// ---------------------------------------------------------------------------

#[test]
fn obs_feed_scrubbing_held_out_seed_isolation_and_cas_rejection() {
    let dir = temp_dir("obs_feed_isolation");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    // Clean production diff + replay (containing both secret-named keys AND Core #3 grade="secret" objects!).
    let clean_diff = JsonValue::object(vec![
        ("event_seq", JsonValue::Uint(1)),
        ("primary_status", JsonValue::from("ok")),
        ("shadow_status", JsonValue::from("reject")),
        ("entropy_seed", JsonValue::Uint(42)),
        ("secret_token", JsonValue::from("prod_secret_abc")),
        (
            "auction_bid",
            JsonValue::object(vec![
                ("grade", JsonValue::from("secret")),
                ("value", JsonValue::from("classified_bid_9999")),
            ]),
        ),
    ]);
    let clean_replay_dig = layout
        .put_replay_slice_json(&JsonValue::object(vec![
            ("entropy_seed", JsonValue::Uint(42)),
            ("pre_state", JsonValue::Array(vec![JsonValue::Uint(10)])),
            ("password", JsonValue::from("p@ssw0rd")),
        ]))
        .unwrap();
    layout
        .write_shadow_diffs_ndjson(std::slice::from_ref(&clean_diff))
        .unwrap();

    // 1. Clean export writes `obs_feed.json`, `divergences.ndjson`, `replays.ndjson`, `probe_fixtures.json`,
    //    tags every slice `held_out_isolated: true`, and redacts every secret!
    let out_dir = dir.join("export_clean");
    let rep = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(out_dir.clone()),
            ..FeedExportOptions::default()
        },
    )
    .unwrap();
    assert!(rep.held_out_isolated);
    assert!(rep.scrubbing_verified);
    assert_eq!(rep.diff_count, 1);
    assert_eq!(rep.replay_count, 1);
    assert!(rep.bundle_path.is_file());
    assert!(rep.divergences_ndjson_path.is_file());
    assert!(rep.replays_ndjson_path.is_file());
    assert!(rep.probe_fixtures_path.is_file());

    let bundle_txt = fs::read_to_string(&rep.bundle_path).unwrap();
    assert!(!bundle_txt.contains("prod_secret_abc"));
    assert!(!bundle_txt.contains("classified_bid_9999"));
    assert!(!bundle_txt.contains("p@ssw0rd"));
    let bundle_json = parse_json(&bundle_txt).unwrap();
    assert!(bundle_json.req_bool("held_out_isolated").unwrap());
    assert!(bundle_json.req_bool("scrubbing_verified").unwrap());
    assert!(
        bundle_json.req_array("diffs").unwrap()[0]
            .req_bool("held_out_isolated")
            .unwrap()
    );
    assert!(
        bundle_json.req_array("replays").unwrap()[0]
            .req_bool("held_out_isolated")
            .unwrap()
    );
    assert_eq!(
        bundle_json.req_array("replays").unwrap()[0]
            .req_str("digest")
            .unwrap(),
        clean_replay_dig.to_hex()
    );

    // 2. Held-out `eval-compiler` default seed (`2026`) MUST be rejected by default!
    let held_out_replay = layout
        .put_replay_slice_json(&JsonValue::object(vec![
            ("entropy_seed", JsonValue::Uint(2026)),
            ("pre_state", JsonValue::Array(vec![JsonValue::Uint(99)])),
        ]))
        .unwrap();
    let err_2026 = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(dir.join("export_fail_2026")),
            ..FeedExportOptions::default()
        },
    )
    .unwrap_err();
    assert!(
        err_2026.contains("held-out") && err_2026.contains("2026"),
        "expected held-out seed 2026 rejection, got: {err_2026}"
    );

    // 3. Reserved held-out band (`0x7E1D_0042`) AND held-out dataset marker in diff MUST be rejected!
    let held_out_diff = JsonValue::object(vec![
        ("event_seq", JsonValue::Uint(2)),
        ("dataset", JsonValue::from("held_out_scorer_eval")),
        ("promotion_seed", JsonValue::Uint(0x7E1D_0042)),
        ("primary_reply", JsonValue::Uint(1)),
        ("shadow_reply", JsonValue::Uint(2)),
    ]);
    layout
        .write_shadow_diffs_ndjson(&[clean_diff.clone(), held_out_diff])
        .unwrap();
    let err_diff_ho = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(dir.join("export_fail_dataset")),
            ..FeedExportOptions::default()
        },
    )
    .unwrap_err();
    assert!(
        err_diff_ho.contains("held-out"),
        "expected held-out dataset rejection, got: {err_diff_ho}"
    );

    // 4. With `HeldOutSeedAction::Strip` (`--strip-held-out`), held-out slices are cleanly stripped
    //    and ONLY isolated production slices are exported!
    let stripped_out = dir.join("export_stripped");
    let strip_rep = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(stripped_out.clone()),
            policy: HeldOutSeedPolicy::default()
                .with_extra_seeds([55_555])
                .with_action(HeldOutSeedAction::Strip),
            ..FeedExportOptions::default()
        },
    )
    .unwrap();
    assert_eq!(strip_rep.diff_count, 1);
    assert_eq!(strip_rep.replay_count, 1);
    assert_eq!(strip_rep.stripped_held_out_diffs, 1);
    assert_eq!(strip_rep.stripped_held_out_replays, 1);
    assert!(strip_rep.held_out_isolated);
    let stripped_txt = fs::read_to_string(&strip_rep.bundle_path).unwrap();
    assert!(!stripped_txt.contains("held_out_scorer_eval"));
    assert!(!stripped_txt.contains(&held_out_replay.to_hex()));

    // Remove the held-out replay so we can test custom `--held-out-seeds` and raw secret-marker rejection.
    fs::remove_file(layout.replay_json_path(held_out_replay)).unwrap();

    // 5. Custom reserved held-out seed (`55555`) via CLI `--held-out-seeds` fails closed!
    layout
        .write_shadow_diffs_ndjson(&[JsonValue::object(vec![
            ("event_seq", JsonValue::Uint(9)),
            ("seed", JsonValue::Uint(55_555)),
        ])])
        .unwrap();
    let err_custom = run_obs_subcommand(
        &[
            "feed".into(),
            "--held-out-seeds".into(),
            "55555,77777".into(),
            "--out".into(),
            dir.join("export_custom_fail").to_str().unwrap().into(),
            "--telemetry-dir".into(),
            tel_dir.to_str().unwrap().into(),
        ],
        &dir,
        &cas,
    )
    .unwrap_err();
    assert!(err_custom.contains("55555"));

    // 6. Unredacted raw secret marker smuggled in an ordinary `"note"` field fails closed!
    layout
        .write_shadow_diffs_ndjson(&[JsonValue::object(vec![
            ("event_seq", JsonValue::Uint(10)),
            ("note", JsonValue::from("leaked sk_live_9876543210abcdef")),
        ])])
        .unwrap();
    let err_secret_leak = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(dir.join("export_secret_fail")),
            ..FeedExportOptions::default()
        },
    )
    .unwrap_err();
    assert!(
        err_secret_leak.contains("secret redaction verification failed")
            && err_secret_leak.contains("sk_live_"),
        "expected secret leak rejection, got: {err_secret_leak}"
    );
    assert!(
        !dir.join("export_secret_fail").exists(),
        "failed secret verification must not write export dir"
    );

    // 7. Restore clean diff and verify `.cas/` path rejections for `--out` and `--scratch-dir`, plus symlink `--out`!
    layout.write_shadow_diffs_ndjson(&[clean_diff]).unwrap();
    assert!(
        export_obs_feed(
            &layout,
            &dir,
            &cas,
            &FeedExportOptions {
                out_dir: Some(cas_root.join("inside_cas")),
                ..FeedExportOptions::default()
            }
        )
        .is_err()
    );
    assert!(
        export_obs_feed(
            &layout,
            &dir,
            &cas,
            &FeedExportOptions {
                out_dir: Some(cas_root.clone()),
                ..FeedExportOptions::default()
            }
        )
        .is_err()
    );
    assert!(
        export_obs_feed(
            &layout,
            &dir,
            &cas,
            &FeedExportOptions {
                scratch_dir: Some(cas_root.join("bad_scratch")),
                ..FeedExportOptions::default()
            }
        )
        .is_err()
    );
    let sym_target = dir.join("real_out");
    fs::create_dir_all(&sym_target).unwrap();
    let sym_out = dir.join("sym_out");
    std::os::unix::fs::symlink(&sym_target, &sym_out).unwrap();
    assert!(
        export_obs_feed(
            &layout,
            &dir,
            &cas,
            &FeedExportOptions {
                out_dir: Some(sym_out),
                ..FeedExportOptions::default()
            }
        )
        .unwrap_err()
        .contains("symlink")
    );

    // 8. Ephemeral `.scratch/obs_feed_<ts>_...` cleans `.scratch/` cleanly on exit!
    let eph = export_obs_feed(&layout, &dir, &cas, &FeedExportOptions::default()).unwrap();
    assert!(eph.ephemeral_scratch);
    assert!(eph.export_dir.to_string_lossy().contains("obs_feed_"));
    assert!(!dir.join(".scratch").exists());

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 7. Audit-F Regression Suite (C1, C2, C3, H2, M1, M2, M6, L2)
// ---------------------------------------------------------------------------

/// Two-word stateful spec with a secret PIN word and bounded invariant (`bal <= 10000`)
/// used to test C1 secret-redacted replay overrides and M6 domain validation.
const SECRET_VAULT_SPEC: &str = r#"
machine secret_vault {
  state durable bal : U64 = 100
  state durable pin : U64 = 777
  effect audit(kind : U64, amt : U64, after : U64)
  invariant bal <= 10000

  on deposit(amt : U64, supplied_pin : U64) -> Result<U64, Reject> {
    require amt > 0
    require supplied_pin == pin
    require bal + amt <= 10000
    next bal = bal + amt
    emit audit(1, amt, bal)
    reply ok(bal)
  }

  budget steps <= 128
  budget effects <= 2
}
"#;

/// Builds real RV64IM machine code for `secret_vault`:
/// - `IN_BASE[0] = bal`, `IN_BASE[1] = pin`
/// - `cmd = 0 (deposit)`, `a3 = amt`, `a4 = supplied_pin`
fn secret_vault_words() -> Vec<u32> {
    let add = |rd, rs1, rs2| enc_r(0x00, rs2, rs1, 0x0, rd);
    let beq = |rs1, rs2, off| enc_b(0x0, rs1, rs2, off);
    let bne = |rs1, rs2, off| enc_b(0x1, rs1, rs2, off);
    let bltu = |rs1, rs2, off| enc_b(0x6, rs1, rs2, off);

    // 10000 = (2000 * 5) -> build via addi/add in registers:
    // Use cap = 10000 = 2000 + 2000 + 2000 + 2000 + 2000? Even simpler: 10000 = (1250 << 3),
    // and 1250 fits in 12-bit signed immediate!
    let slli = |rd: u32, rs1: u32, shamt: u32| {
        ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x13
    };

    let reject_idx: i32 = 22;
    let p = vec![
        enc_ld(5, 10, 0),                   // 0: t0 = bal
        enc_ld(6, 10, 8),                   // 1: t1 = pin
        enc_sd(16, 5, 0),                   // 2: OUT[0] = bal
        enc_sd(16, 6, 8),                   // 3: OUT[1] = pin
        bne(12, 0, (reject_idx - 4) * 4),   // 4: cmd != 0 -> reject
        beq(13, 0, (reject_idx - 5) * 4),   // 5: amt == 0 -> reject
        bne(14, 6, (reject_idx - 6) * 4),   // 6: supplied_pin != pin -> reject
        add(7, 5, 13),                      // 7: t2 = bal + amt
        bltu(7, 5, (reject_idx - 8) * 4),   // 8: overflow -> reject
        enc_addi(28, 0, 1250),              // 9: t3 = 1250
        slli(28, 28, 3),                    // 10: t3 = 10000
        bltu(28, 7, (reject_idx - 11) * 4), // 11: 10000 < new_bal -> reject
        enc_sd(16, 7, 0),                   // 12: OUT[0] = new_bal
        enc_sd(17, 0, 0),                   // 13: eff.tag = 0
        enc_addi(29, 0, 1),                 // 14: t4 = 1
        enc_sd(17, 29, 8),                  // 15: eff.arg0 = 1
        enc_sd(17, 13, 16),                 // 16: eff.arg1 = amt
        enc_sd(17, 7, 24),                  // 17: eff.arg2 = new_bal
        enc_addi(10, 0, 0),                 // 18: status = 0
        enc_addi(11, 7, 0),                 // 19: reply = new_bal
        enc_addi(12, 0, 1),                 // 20: effect_count = 1
        RET,                                // 21
        // --- reject (22..26) ---
        enc_addi(10, 0, 1), // 22: status = 1
        enc_addi(11, 0, 0), // 23: reply = 0
        enc_addi(12, 0, 0), // 24: effect_count = 0
        RET,                // 25
    ];
    assert_eq!(p.len(), 26);
    p
}

#[test]
fn audit_f_c1_singular_wrela_serve_replay_slice_and_secret_redacted_overrides() {
    let dir = temp_dir("audit_f_c1");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();
    let repo_root = workspace_root();
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    let checked = check_bytes(SECRET_VAULT_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = secret_vault_words();
    let _receipt = admit_binary(
        &cas,
        &checked,
        SECRET_VAULT_SPEC.as_bytes(),
        &words,
        kid,
        CostVec {
            alu: 18,
            mem: 8,
            branch: 4,
            mul_div: 0,
        },
    );

    // 1. Canonical `"events": [...]` + top-level `"primary_outcome"` slice WITH
    //    secret-redacted `pre_state` (`[100, "[REDACTED_SECRET]"]`), secret-redacted event arg
    //    (`[50, "[REDACTED_SECRET]"]`), and `redacted_word_indices: [1]`.
    let serve_style_slice = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
        ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        ("entropy_seed", JsonValue::Uint(9001)),
        ("steps", JsonValue::Uint(1)),
        (
            "pre_state",
            JsonValue::Array(vec![
                JsonValue::Uint(100),
                JsonValue::from(REDACTED_SECRET_MARKER),
            ]),
        ),
        (
            "events",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd", JsonValue::Uint(0)),
                ("handler", JsonValue::from("deposit")),
                (
                    "args",
                    JsonValue::Array(vec![
                        JsonValue::Uint(50),
                        JsonValue::from(REDACTED_SECRET_MARKER),
                    ]),
                ),
            ])]),
        ),
        (
            "primary_outcome",
            JsonValue::object(vec![
                ("decision", JsonValue::from("ok")),
                ("status", JsonValue::Uint(0)),
                ("reply", JsonValue::Uint(150)),
                ("durable_seq", JsonValue::Uint(1)),
                (
                    "effects",
                    JsonValue::Array(vec![JsonValue::object(vec![
                        ("index", JsonValue::Uint(0)),
                        ("tag", JsonValue::Uint(0)),
                        ("port", JsonValue::from("audit")),
                        (
                            "args",
                            JsonValue::Array(vec![
                                JsonValue::Uint(1),
                                JsonValue::Uint(50),
                                JsonValue::Uint(150),
                            ]),
                        ),
                        (
                            "raw",
                            JsonValue::object(vec![
                                ("tag", JsonValue::Uint(0)),
                                ("arg0", JsonValue::Uint(1)),
                                ("arg1", JsonValue::Uint(50)),
                                ("arg2", JsonValue::Uint(150)),
                            ]),
                        ),
                    ])]),
                ),
                (
                    "post_state",
                    JsonValue::Array(vec![
                        JsonValue::Uint(150),
                        JsonValue::from(REDACTED_SECRET_MARKER),
                    ]),
                ),
            ]),
        ),
        ("shadow_outcomes", JsonValue::Array(Vec::new())),
        ("diverged", JsonValue::Bool(false)),
        (
            "redacted_word_indices",
            JsonValue::Array(vec![JsonValue::Uint(1)]),
        ),
    ]);

    let dig = layout.put_replay_slice(&serve_style_slice).unwrap();
    let dig_hex = dig.to_hex();

    // `verify_only: true` MUST succeed cleanly even with redacted slots!
    let verify_rep = replay_slice(
        &layout,
        &dig_hex,
        &repo_root,
        &cas,
        &ReplayOptions {
            verify_only: true,
            ..ReplayOptions::default()
        },
    )
    .unwrap();
    assert!(verify_rep.verified_sha256);
    assert!(verify_rep.original_run.is_none());

    // Executing WITHOUT overrides MUST fail closed naming redacted pre_state word index `1`!
    let err_missing_state = replay_slice(
        &layout,
        &dig_hex,
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .unwrap_err();
    assert!(
        err_missing_state.contains("[1]") && err_missing_state.contains("secret-redacted"),
        "expected redacted pre_state diagnostic naming [1], got: {err_missing_state}"
    );

    // Providing only pre_state override MUST still fail closed naming redacted event arg index `[1]`!
    let mut state_only = BTreeMap::new();
    state_only.insert(1usize, 777u64);
    let err_missing_arg = replay_slice(
        &layout,
        &dig_hex,
        &repo_root,
        &cas,
        &ReplayOptions {
            secret_overrides: state_only.clone(),
            ..ReplayOptions::default()
        },
    )
    .unwrap_err();
    assert!(
        err_missing_arg.contains("event #0") && err_missing_arg.contains("[1]"),
        "expected redacted arg diagnostic naming event #0 [1], got: {err_missing_arg}"
    );

    // Providing BOTH state & arg overrides executes deterministically and matches `primary_outcome`!
    let mut arg_ov = BTreeMap::new();
    arg_ov.insert((0usize, 1usize), 777u64);
    let ok_rep = replay_slice(
        &layout,
        &dig_hex,
        &repo_root,
        &cas,
        &ReplayOptions {
            secret_overrides: state_only,
            arg_secret_overrides: arg_ov,
            ..ReplayOptions::default()
        },
    )
    .unwrap();
    let orig = ok_rep.original_run.as_ref().unwrap();
    assert_eq!(orig.accepted_count, 1);
    assert_eq!(orig.final_state, vec![150, 777]);
    assert_eq!(orig.matches_recorded_production, Some(true));

    // CLI `--secret-override` flag (both state `1=777` and arg `arg:1=777`) works end-to-end!
    run_obs_subcommand(
        &[
            "replay".into(),
            dig_hex.clone(),
            "--secret-override".into(),
            "1=777".into(),
            "--secret-override".into(),
            "arg:1=777".into(),
            "--telemetry-dir".into(),
            tel_dir.to_str().unwrap().into(),
            "--json".into(),
        ],
        &repo_root,
        &cas,
    )
    .unwrap();

    // 2. Also verify `"[REDACTED]"` marker + `"redacted_arg_indices"` metadata works identically.
    let redacted_alt = JsonValue::object(vec![
        ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        (
            "pre_state",
            JsonValue::Array(vec![JsonValue::Uint(100), JsonValue::from("[REDACTED]")]),
        ),
        (
            "events",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd", JsonValue::Uint(0)),
                (
                    "args",
                    JsonValue::Array(vec![JsonValue::Uint(25), JsonValue::Uint(0)]),
                ),
                (
                    "redacted_arg_indices",
                    JsonValue::Array(vec![JsonValue::Uint(1)]),
                ),
            ])]),
        ),
    ]);
    let parsed_alt = ReplaySlice::from_json(&redacted_alt).unwrap();
    assert_eq!(parsed_alt.pre_state, Some(vec![Some(100), None]));
    assert_eq!(parsed_alt.redacted_word_indices, vec![1]);
    assert_eq!(parsed_alt.events.len(), 1);
    assert_eq!(parsed_alt.events[0].args, [Some(25), None, Some(0)]);
    assert_eq!(parsed_alt.events[0].redacted_arg_indices, vec![1]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_f_c2_wrela_serve_shadow_diff_schema_capability_denied_and_only_divergences() {
    let dir = temp_dir("audit_f_c2");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    let cost_headroom = |alu: u64, mem: u64, br: u64, md: u64| {
        JsonValue::object(vec![
            ("representative_n", JsonValue::Uint(1)),
            (
                "cost_vec",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(alu)),
                    ("mem", JsonValue::Uint(mem)),
                    ("branch", JsonValue::Uint(br)),
                    ("mul_div", JsonValue::Uint(md)),
                    ("total", JsonValue::Uint(alu + mem + br + md)),
                ]),
            ),
            (
                "cost_bound",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(100)),
                    ("mem", JsonValue::Uint(40)),
                    ("branch", JsonValue::Uint(20)),
                    ("mul_div", JsonValue::Uint(0)),
                    ("total_steps", JsonValue::Uint(160)),
                ]),
            ),
        ])
    };

    // Exact `wrela-serve` `ShadowDiffRecord::to_json` fixtures!
    let records = vec![
        // Record 0: `capability_denied` with `primary_status: 0` vs shadow `ok` with `shadow_status: 0`!
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("run_id", JsonValue::from("run_serve_1")),
            ("event_seq", JsonValue::Uint(1)),
            ("timestamp_unix_secs", JsonValue::Uint(1_700_000_001)),
            ("handler", JsonValue::from("withdraw")),
            ("cmd", JsonValue::Uint(1)),
            ("shadow_id", JsonValue::from("shadow_0_vault_draft")),
            ("shadow_mode", JsonValue::from("CAPTURE_ONLY")),
            ("diverged", JsonValue::Bool(true)),
            ("decision_diff", JsonValue::Bool(true)),
            ("primary_decision", JsonValue::from("capability_denied")),
            ("shadow_decision", JsonValue::from("ok")),
            ("primary_status", JsonValue::Uint(0)),
            ("shadow_status", JsonValue::Uint(0)),
            ("reply_diff", JsonValue::Bool(false)),
            ("primary_reply", JsonValue::Uint(0)),
            ("shadow_reply", JsonValue::Uint(0)),
            (
                "effect_sequence_diff",
                JsonValue::object(vec![
                    ("diverged", JsonValue::Bool(false)),
                    ("primary_effects", JsonValue::Array(Vec::new())),
                    ("shadow_effects", JsonValue::Array(Vec::new())),
                ]),
            ),
            ("state_diff_diverged", JsonValue::Bool(false)),
            ("state_diff", JsonValue::Array(Vec::new())),
            (
                "latency_us",
                JsonValue::object(vec![
                    ("primary", JsonValue::Uint(120)),
                    ("shadow", JsonValue::Uint(90)),
                    ("delta", JsonValue::Int(-30)),
                ]),
            ),
            ("primary_cost_headroom", cost_headroom(40, 20, 10, 0)),
            ("shadow_cost_headroom", cost_headroom(30, 16, 8, 0)),
            (
                "critic",
                JsonValue::object(vec![
                    ("primary_score", JsonValue::Int(500)),
                    ("shadow_score", JsonValue::Int(800)),
                    ("delta", JsonValue::Int(300)),
                ]),
            ),
            ("error", JsonValue::Null),
        ]),
        // Record 1: Nested `effect_sequence_diff` order-only swap + nested `state_diff`!
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("run_id", JsonValue::from("run_serve_1")),
            ("event_seq", JsonValue::Uint(2)),
            ("timestamp_unix_secs", JsonValue::Uint(1_700_000_002)),
            ("handler", JsonValue::from("deposit")),
            ("cmd", JsonValue::Uint(0)),
            ("shadow_id", JsonValue::from("shadow_0_vault_draft")),
            ("shadow_mode", JsonValue::from("CAPTURE_ONLY")),
            ("diverged", JsonValue::Bool(true)),
            ("decision_diff", JsonValue::Bool(false)),
            ("primary_decision", JsonValue::from("ok")),
            ("shadow_decision", JsonValue::from("ok")),
            ("primary_status", JsonValue::Uint(0)),
            ("shadow_status", JsonValue::Uint(0)),
            ("reply_diff", JsonValue::Bool(false)),
            ("primary_reply", JsonValue::Uint(150)),
            ("shadow_reply", JsonValue::Uint(150)),
            (
                "effect_sequence_diff",
                JsonValue::object(vec![
                    ("diverged", JsonValue::Bool(true)),
                    ("order_only_diff", JsonValue::Bool(true)),
                    (
                        "primary_effects",
                        JsonValue::Array(vec![
                            JsonValue::object(vec![
                                ("index", JsonValue::Uint(0)),
                                ("tag", JsonValue::Uint(0)),
                                ("port", JsonValue::from("audit")),
                                ("args", JsonValue::Array(vec![JsonValue::Uint(1)])),
                            ]),
                            JsonValue::object(vec![
                                ("index", JsonValue::Uint(1)),
                                ("tag", JsonValue::Uint(1)),
                                ("port", JsonValue::from("notify")),
                                ("args", JsonValue::Array(vec![JsonValue::Uint(2)])),
                            ]),
                        ]),
                    ),
                    (
                        "shadow_effects",
                        JsonValue::Array(vec![
                            JsonValue::object(vec![
                                ("index", JsonValue::Uint(0)),
                                ("tag", JsonValue::Uint(1)),
                                ("port", JsonValue::from("notify")),
                                ("args", JsonValue::Array(vec![JsonValue::Uint(2)])),
                            ]),
                            JsonValue::object(vec![
                                ("index", JsonValue::Uint(1)),
                                ("tag", JsonValue::Uint(0)),
                                ("port", JsonValue::from("audit")),
                                ("args", JsonValue::Array(vec![JsonValue::Uint(1)])),
                            ]),
                        ]),
                    ),
                ]),
            ),
            ("state_diff_diverged", JsonValue::Bool(true)),
            (
                "state_diff",
                JsonValue::Array(vec![JsonValue::object(vec![
                    ("word_index", JsonValue::Uint(0)),
                    ("field", JsonValue::from("bal")),
                    ("redacted", JsonValue::Bool(false)),
                    ("diverged", JsonValue::Bool(true)),
                    ("primary", JsonValue::Uint(150)),
                    ("shadow", JsonValue::Uint(151)),
                ])]),
            ),
            (
                "latency_us",
                JsonValue::object(vec![
                    ("primary", JsonValue::Uint(200)),
                    ("shadow", JsonValue::Uint(150)),
                    ("delta", JsonValue::Int(-50)),
                ]),
            ),
            ("primary_cost_headroom", cost_headroom(40, 20, 10, 0)),
            ("shadow_cost_headroom", cost_headroom(30, 16, 8, 0)),
            (
                "critic",
                JsonValue::object(vec![
                    ("primary_score", JsonValue::Int(700)),
                    ("shadow_score", JsonValue::Int(900)),
                    ("delta", JsonValue::Int(200)),
                ]),
            ),
            ("error", JsonValue::Null),
        ]),
        // Record 2: Purely state-divergent record via `state_diff` only (no flat fields).
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("run_id", JsonValue::from("run_serve_1")),
            ("event_seq", JsonValue::Uint(3)),
            ("timestamp_unix_secs", JsonValue::Uint(1_700_000_003)),
            ("shadow_id", JsonValue::from("shadow_0_vault_draft")),
            ("diverged", JsonValue::Bool(true)),
            ("decision_diff", JsonValue::Bool(false)),
            ("primary_decision", JsonValue::from("ok")),
            ("shadow_decision", JsonValue::from("ok")),
            ("primary_status", JsonValue::Uint(0)),
            ("shadow_status", JsonValue::Uint(0)),
            ("reply_diff", JsonValue::Bool(false)),
            ("primary_reply", JsonValue::Uint(5)),
            ("shadow_reply", JsonValue::Uint(5)),
            ("state_diff_diverged", JsonValue::Bool(true)),
            (
                "state_diff",
                JsonValue::Array(vec![JsonValue::object(vec![
                    ("word_index", JsonValue::Uint(1)),
                    ("field", JsonValue::from("secret_pin")),
                    ("redacted", JsonValue::Bool(true)),
                    ("diverged", JsonValue::Bool(true)),
                    ("primary", JsonValue::from(REDACTED_SECRET_MARKER)),
                    ("shadow", JsonValue::from(REDACTED_SECRET_MARKER)),
                ])]),
            ),
        ]),
        // Record 3: Matching non-divergent `wrela-serve` record.
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("run_id", JsonValue::from("run_serve_1")),
            ("event_seq", JsonValue::Uint(4)),
            ("timestamp_unix_secs", JsonValue::Uint(1_700_000_004)),
            ("shadow_id", JsonValue::from("shadow_0_vault_draft")),
            ("diverged", JsonValue::Bool(false)),
            ("decision_diff", JsonValue::Bool(false)),
            ("primary_decision", JsonValue::from("ok")),
            ("shadow_decision", JsonValue::from("ok")),
            ("primary_status", JsonValue::Uint(0)),
            ("shadow_status", JsonValue::Uint(0)),
            ("reply_diff", JsonValue::Bool(false)),
            ("primary_reply", JsonValue::Uint(10)),
            ("shadow_reply", JsonValue::Uint(10)),
            (
                "effect_sequence_diff",
                JsonValue::object(vec![
                    ("diverged", JsonValue::Bool(false)),
                    ("primary_effects", JsonValue::Array(Vec::new())),
                    ("shadow_effects", JsonValue::Array(Vec::new())),
                ]),
            ),
            ("state_diff_diverged", JsonValue::Bool(false)),
            ("state_diff", JsonValue::Array(Vec::new())),
        ]),
    ];

    layout.write_shadow_diffs_ndjson(&records).unwrap();
    let loaded = layout.read_shadow_diffs_ndjson().unwrap();
    let sc = build_shadow_scorecard(&loaded, None).unwrap();

    assert_eq!(sc.total_events_compared, 4);
    assert_eq!(sc.total_divergent_events, 3);
    assert_eq!(sc.decision_divergences, 1); // `capability_denied` vs `ok` caught despite both status=0!
    assert_eq!(sc.effect_sequence_divergences, 1);
    assert_eq!(sc.effect_order_only_divergences, 1);
    assert_eq!(sc.state_divergences, 2);

    let pair = &sc.shadows[0];
    assert_eq!(pair.primary_reject_shadow_ok, 1);
    assert_eq!(pair.matching_events, 1);
    assert_eq!(pair.latency.samples, 2);
    assert_eq!(pair.latency.primary_p50_us, 120);
    assert_eq!(pair.latency.shadow_p50_us, 90);
    assert_eq!(pair.latency.delta_p50_us, -30);
    assert_eq!(pair.latency.primary_p99_us, 200);
    assert_eq!(pair.latency.shadow_p99_us, 150);
    assert_eq!(pair.cost.samples, 2);
    assert_eq!(pair.cost.dominance, "shadow_dominates");
    assert_eq!(pair.cost.delta_avg_total, -16);
    assert_eq!(pair.critic.samples, 2);
    assert_eq!(pair.critic.primary_mean, 600);
    assert_eq!(pair.critic.shadow_mean, 850);
    assert_eq!(pair.critic.verdict, "shadow_better");

    // `obs feed --only-divergences` MUST export ALL 3 divergent `wrela-serve` records and drop Record 3!
    let feed_out = dir.join("feed_only_div");
    let feed = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(feed_out),
            only_divergences: true,
            ..FeedExportOptions::default()
        },
    )
    .unwrap();
    assert_eq!(feed.diff_count, 3);
    assert!(feed.scrubbing_verified);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_f_c3_m1_obs_top_serve_metrics_zero_axis_and_tightest_bound_merge() {
    let dir = temp_dir("audit_f_c3_m1");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    // Run manifest using nested `primary.cost_bound` (C3).
    layout
        .write_run_manifest(
            "run_manifest_bound",
            &JsonValue::object(vec![
                ("run_id", JsonValue::from("run_manifest_bound")),
                ("started_unix_secs", JsonValue::Uint(1_700_000_000)),
                (
                    "primary",
                    JsonValue::object(vec![(
                        "cost_bound",
                        JsonValue::object(vec![
                            ("alu", JsonValue::Uint(100)),
                            ("mem", JsonValue::Uint(40)),
                            ("branch", JsonValue::Uint(20)),
                            ("mul_div", JsonValue::Uint(0)),
                            ("total_steps", JsonValue::Uint(160)),
                        ]),
                    )]),
                ),
            ]),
        )
        .unwrap();

    // Exact `wrela-serve` `metrics.zst` records!
    let metrics = vec![
        // Handler `serve_op`: uses `latency_p50_us`, `latency_p99_us`, `latency_max_us`,
        // `fsync_p50_us`, `fsync_p99_us`, `outbound_effect_count`, and nested `cost_headroom`.
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("run_id", JsonValue::from("run_serve_2")),
            ("timestamp_unix_secs", JsonValue::Uint(1_700_000_050)),
            ("handler", JsonValue::from("serve_op")),
            ("ok_count", JsonValue::Uint(8)),
            ("reject_count", JsonValue::Uint(2)),
            ("capability_denied_count", JsonValue::Uint(0)),
            ("total_count", JsonValue::Uint(10)),
            ("latency_p50_us", JsonValue::Uint(45)),
            ("latency_p99_us", JsonValue::Uint(120)),
            ("latency_max_us", JsonValue::Uint(150)),
            ("fsync_p50_us", JsonValue::Uint(300)),
            ("fsync_p99_us", JsonValue::Uint(800)),
            ("fsync_total_us", JsonValue::Uint(3200)),
            ("outbound_effect_count", JsonValue::Uint(16)),
            (
                "cost_headroom",
                JsonValue::object(vec![
                    ("representative_n", JsonValue::Uint(1)),
                    (
                        "cost_vec",
                        JsonValue::object(vec![
                            ("alu", JsonValue::Uint(25)),
                            ("mem", JsonValue::Uint(10)),
                            ("branch", JsonValue::Uint(5)),
                            ("mul_div", JsonValue::Uint(0)),
                            ("total", JsonValue::Uint(40)),
                        ]),
                    ),
                    (
                        "cost_bound",
                        JsonValue::object(vec![
                            ("alu", JsonValue::Uint(100)),
                            ("mem", JsonValue::Uint(40)),
                            ("branch", JsonValue::Uint(20)),
                            ("mul_div", JsonValue::Uint(0)),
                            ("total_steps", JsonValue::Uint(160)),
                        ]),
                    ),
                ]),
            ),
        ]),
        // Handler `zero_mul_div_violator` (M1): total 26 <= 160, BUT `mul_div = 1 > bound.mul_div = 0`!
        JsonValue::object(vec![
            ("run_id", JsonValue::from("run_manifest_bound")),
            ("handler", JsonValue::from("zero_mul_div_violator")),
            ("ok_count", JsonValue::Uint(1)),
            ("latency_p50_us", JsonValue::Uint(10)),
            ("latency_p99_us", JsonValue::Uint(10)),
            (
                "cost_vec",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(10)),
                    ("mem", JsonValue::Uint(10)),
                    ("branch", JsonValue::Uint(5)),
                    ("mul_div", JsonValue::Uint(1)),
                ]),
            ),
        ]),
        // Handler `tightened_handler` (M1): older looser bound (alu=200), then newer tighter bound (alu=50),
        // observed alu=80 -> componentwise `min()` MUST select bound.alu=50 and flag budget_exceeded!
        JsonValue::object(vec![
            ("handler", JsonValue::from("tightened_handler")),
            ("ok_count", JsonValue::Uint(1)),
            ("latency_us", JsonValue::Uint(20)),
            (
                "cost_vec",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(80)),
                    ("mem", JsonValue::Uint(10)),
                    ("branch", JsonValue::Uint(5)),
                    ("mul_div", JsonValue::Uint(0)),
                ]),
            ),
            (
                "cost_bound",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(200)),
                    ("mem", JsonValue::Uint(100)),
                    ("branch", JsonValue::Uint(50)),
                    ("mul_div", JsonValue::Uint(10)),
                ]),
            ),
        ]),
        JsonValue::object(vec![
            ("handler", JsonValue::from("tightened_handler")),
            ("ok_count", JsonValue::Uint(1)),
            ("latency_us", JsonValue::Uint(25)),
            (
                "cost_vec",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(40)),
                    ("mem", JsonValue::Uint(10)),
                    ("branch", JsonValue::Uint(5)),
                    ("mul_div", JsonValue::Uint(0)),
                ]),
            ),
            (
                "cost_bound",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(50)),
                    ("mem", JsonValue::Uint(40)),
                    ("branch", JsonValue::Uint(20)),
                    ("mul_div", JsonValue::Uint(0)),
                ]),
            ),
        ]),
        // Handler `scalar_bound_only` (M1): scalar-only bound (no per-axis bound) MUST NOT trigger
        // false zero-axis violation when observed `mul_div = 5` and total = 30 <= 160!
        JsonValue::object(vec![
            ("handler", JsonValue::from("scalar_bound_only")),
            ("ok_count", JsonValue::Uint(1)),
            ("latency_us", JsonValue::Uint(15)),
            (
                "cost_vec",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(10)),
                    ("mem", JsonValue::Uint(10)),
                    ("branch", JsonValue::Uint(5)),
                    ("mul_div", JsonValue::Uint(5)),
                ]),
            ),
            ("cost_bound", JsonValue::Uint(160)),
        ]),
    ];

    layout.write_metrics_ndjson(&metrics).unwrap();
    let report = compute_top_report(&layout, TelemetryRetentionConfig::default()).unwrap();

    // Check `serve_op` (C3):
    let serve_op = report
        .handlers
        .iter()
        .find(|h| h.handler == "serve_op")
        .unwrap();
    assert_eq!(serve_op.ok_count, 8);
    assert_eq!(serve_op.reject_count, 2);
    assert_eq!(serve_op.latency.p50_us, 45);
    assert_eq!(serve_op.latency.p99_us, 120);
    assert_eq!(serve_op.latency.max_us, 150);
    assert_eq!(serve_op.fsync.p50_us, 300);
    assert_eq!(serve_op.fsync.p99_us, 800);
    assert_eq!(serve_op.fsync.total_us, 3200);
    assert_eq!(serve_op.total_effects, 16);
    assert_eq!(serve_op.effects_per_1000_events, 1600);
    assert!(serve_op.cost_headroom.has_bound);
    assert!(!serve_op.cost_headroom.budget_exceeded);
    assert_eq!(serve_op.cost_headroom.observed_max_total, 40);
    assert_eq!(serve_op.cost_headroom.bound_total, 160);
    assert_eq!(serve_op.cost_headroom.total_headroom_bps, 7500);

    // Check `zero_mul_div_violator` (M1):
    let zmd = report
        .handlers
        .iter()
        .find(|h| h.handler == "zero_mul_div_violator")
        .unwrap();
    assert!(zmd.cost_headroom.has_bound);
    assert!(
        zmd.cost_headroom.budget_exceeded,
        "observed mul_div=1 > bound mul_div=0 must trigger budget_exceeded"
    );
    assert_eq!(zmd.cost_headroom.mul_div_headroom_bps, Some(0));
    assert_eq!(zmd.cost_headroom.min_axis_headroom_bps, 0);

    // Check `tightened_handler` (M1 tightest `min()` bound merge):
    let tight = report
        .handlers
        .iter()
        .find(|h| h.handler == "tightened_handler")
        .unwrap();
    assert_eq!(tight.cost_headroom.bound.alu, 50);
    assert_eq!(tight.cost_headroom.bound.mem, 40);
    assert_eq!(tight.cost_headroom.bound.branch, 20);
    assert_eq!(tight.cost_headroom.bound.mul_div, 0);
    assert_eq!(tight.cost_headroom.bound_total, 110);
    assert!(
        tight.cost_headroom.budget_exceeded,
        "tighter bound (alu=50) must not be masked by older looser bound (alu=200)"
    );
    assert_eq!(tight.cost_headroom.alu_headroom_bps, Some(0));

    // Check `scalar_bound_only` (M1):
    let scalar_only = build_top_from_records(
        "mem",
        Vec::new(),
        std::slice::from_ref(&metrics[4]),
        0,
        0,
        Default::default(),
        TelemetryRetentionConfig::default(),
    )
    .unwrap();
    let sc_h = &scalar_only.handlers[0];
    assert!(sc_h.cost_headroom.has_bound);
    assert!(!sc_h.cost_headroom.budget_exceeded);
    assert_eq!(sc_h.cost_headroom.mul_div_headroom_bps, None);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_f_h2_c3_l2_secret_keys_graded_payloads_multi_akia_and_ttl_ge() {
    // 1. H2: compose-flattened keys & array-indexed keys!
    for key in [
        "auth.secret_nonce",
        "vault.password",
        "api_secret[0]",
        "password[0]",
        "vault.secrets[0]",
        "auth[0].client_secret[2]",
        "svc.sub.auth_token[1]",
    ] {
        assert!(
            is_secret_key(key),
            "expected '{key}' to be classified secret"
        );
    }
    for key in ["bal", "vault.bal[0]", "is_secret", "handler"] {
        assert!(
            !is_secret_key(key),
            "expected '{key}' NOT to be classified as a secret payload key"
        );
    }

    // 2. H2: graded secret objects redact EVERY non-metadata key (`words`, `val`, `amount`, `primary`, `shadow`)!
    let graded_doc = JsonValue::object(vec![
        ("auth.secret_nonce", JsonValue::from("raw_nonce_123")),
        ("vault.password", JsonValue::from("hunter2")),
        ("api_secret[0]", JsonValue::from("k_raw_0")),
        ("password[0]", JsonValue::from("pw_0")),
        (
            "sealed_bid",
            JsonValue::object(vec![
                ("grade", JsonValue::from("secret")),
                ("field", JsonValue::from("bid")),
                ("type", JsonValue::from("U64")),
                ("name", JsonValue::from("sealed_bid")),
                (
                    "words",
                    JsonValue::Array(vec![JsonValue::Uint(42), JsonValue::Uint(99)]),
                ),
                ("val", JsonValue::Uint(1234)),
                ("amount", JsonValue::Uint(5000)),
                ("primary", JsonValue::Uint(10)),
                ("shadow", JsonValue::Uint(20)),
            ]),
        ),
        (
            "flagged_secret",
            JsonValue::object(vec![
                ("is_secret", JsonValue::Bool(true)),
                ("words", JsonValue::Array(vec![JsonValue::Uint(777)])),
                ("amount", JsonValue::Uint(888)),
            ]),
        ),
    ]);
    let raw_leaks = find_unredacted_secret_leaks(&graded_doc);
    assert!(raw_leaks.iter().any(|l| l.contains("auth.secret_nonce")));
    assert!(raw_leaks.iter().any(|l| l.contains("vault.password")));
    assert!(raw_leaks.iter().any(|l| l.contains("api_secret[0]")));
    assert!(raw_leaks.iter().any(|l| l.contains("password[0]")));
    assert!(raw_leaks.iter().any(|l| l.contains("sealed_bid.words")));
    assert!(raw_leaks.iter().any(|l| l.contains("sealed_bid.val")));
    assert!(raw_leaks.iter().any(|l| l.contains("sealed_bid.amount")));
    assert!(raw_leaks.iter().any(|l| l.contains("sealed_bid.primary")));
    assert!(raw_leaks.iter().any(|l| l.contains("sealed_bid.shadow")));
    assert!(raw_leaks.iter().any(|l| l.contains("flagged_secret")));

    // Non-secret outer key containing an `is_secret: true` graded object tests per-field redaction directly!
    let flagged_obj = JsonValue::object(vec![(
        "graded_entry",
        JsonValue::object(vec![
            ("is_secret", JsonValue::Bool(true)),
            ("words", JsonValue::Array(vec![JsonValue::Uint(777)])),
            ("amount", JsonValue::Uint(888)),
        ]),
    )]);
    let flagged_leaks = find_unredacted_secret_leaks(&flagged_obj);
    assert!(
        flagged_leaks
            .iter()
            .any(|l| l.contains("graded_entry.words"))
    );
    assert!(
        flagged_leaks
            .iter()
            .any(|l| l.contains("graded_entry.amount"))
    );
    let scrubbed_flagged = scrub_secret_fields(&flagged_obj);
    verify_no_unredacted_secrets(&scrubbed_flagged).unwrap();
    assert!(
        scrubbed_flagged
            .get("graded_entry")
            .unwrap()
            .req_bool("is_secret")
            .unwrap()
    );
    assert_eq!(
        scrubbed_flagged
            .get("graded_entry")
            .unwrap()
            .req_str("words")
            .unwrap(),
        "[REDACTED]"
    );

    let scrubbed = scrub_secret_fields(&graded_doc);
    verify_no_unredacted_secrets(&scrubbed).unwrap();
    let scrubbed_str = scrubbed.to_pretty_string();
    for forbidden in [
        "raw_nonce_123",
        "hunter2",
        "k_raw_0",
        "pw_0",
        "1234",
        "5000",
        "777",
        "888",
    ] {
        assert!(
            !scrubbed_str.contains(forbidden),
            "scrubbed output leaked '{forbidden}': {scrubbed_str}"
        );
    }
    // Metadata keys preserved!
    assert_eq!(
        scrubbed
            .get("sealed_bid")
            .unwrap()
            .req_str("grade")
            .unwrap(),
        "secret"
    );
    assert_eq!(
        scrubbed
            .get("sealed_bid")
            .unwrap()
            .req_str("field")
            .unwrap(),
        "bid"
    );

    // 3. C3: `verify_no_unredacted_secrets` accepts BOTH `"[REDACTED]"` AND `"[REDACTED_SECRET]"`!
    let serve_redacted = JsonValue::object(vec![
        ("password", JsonValue::from(REDACTED_SECRET_MARKER)),
        ("api_secret[0]", JsonValue::from("[REDACTED]")),
        ("authorization", JsonValue::from(REDACTED_SECRET_MARKER)),
        ("note", JsonValue::from("Bearer [REDACTED_SECRET]")),
        (
            "sealed_bid",
            JsonValue::object(vec![
                ("grade", JsonValue::from("secret")),
                ("primary", JsonValue::from(REDACTED_SECRET_MARKER)),
                ("shadow", JsonValue::from(REDACTED_SECRET_MARKER)),
            ]),
        ),
    ]);
    verify_no_unredacted_secrets(&serve_redacted).unwrap();
    assert!(
        verify_no_unredacted_secrets(&JsonValue::object(vec![(
            "note",
            JsonValue::from("Bearer unredacted_jwt_token")
        )]))
        .is_err()
    );

    // 4. L2: multi-match `"AKIA"` scanner catches a valid key AFTER an earlier false-positive `"AKIA"`
    //    (including multi-byte UTF-8 after the first `"AKIA"` without panicking)!
    let multi_akia = JsonValue::object(vec![(
        "note",
        JsonValue::from("decoy AKIA_short and AKIAéééééééééééééééé real AKIAIOSFODNN7EXAMPLE end"),
    )]);
    let akia_err = verify_no_unredacted_secrets(&multi_akia).unwrap_err();
    assert!(
        akia_err.contains("AKIA"),
        "expected multi-match AKIA detection, got: {akia_err}"
    );

    // 5. C3 + L2: `timestamp_unix_secs` recognized AND TTL `age >= retention_secs` boundary!
    let dir = temp_dir("audit_f_ttl_ge");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    let now: u64 = 1_700_010_000;
    let retention: u64 = 3_600;
    // Exact boundary `age == retention` MUST expire; `age == retention - 1` MUST survive!
    layout
        .write_run_manifest(
            "run_exact_boundary",
            &JsonValue::object(vec![
                ("run_id", JsonValue::from("run_exact_boundary")),
                ("timestamp_unix_secs", JsonValue::Uint(now - retention)),
            ]),
        )
        .unwrap();
    layout
        .write_run_manifest(
            "run_fresh_one_sec",
            &JsonValue::object(vec![
                ("run_id", JsonValue::from("run_fresh_one_sec")),
                ("timestamp_unix_secs", JsonValue::Uint(now - retention + 1)),
            ]),
        )
        .unwrap();
    layout
        .write_metrics_ndjson(&[
            JsonValue::object(vec![
                ("handler", JsonValue::from("op")),
                ("timestamp_unix_secs", JsonValue::Uint(now - retention)),
                ("latency_p50_us", JsonValue::Uint(10)),
            ]),
            JsonValue::object(vec![
                ("handler", JsonValue::from("op")),
                ("timestamp_unix_secs", JsonValue::Uint(now - retention + 1)),
                ("latency_p50_us", JsonValue::Uint(20)),
            ]),
        ])
        .unwrap();

    let prune_rep = layout
        .prune(
            TelemetryRetentionConfig {
                retention_secs: retention,
                max_size_bytes: 10 * 1024 * 1024,
            },
            now,
            false,
        )
        .unwrap();
    assert_eq!(prune_rep.files_removed, 1);
    assert_eq!(prune_rep.records_pruned, 1);
    let remaining_runs = layout.list_run_manifests().unwrap();
    assert_eq!(remaining_runs.len(), 1);
    assert_eq!(remaining_runs[0].0, "run_fresh_one_sec");
    let remaining_metrics = layout.read_metrics_ndjson().unwrap();
    assert_eq!(remaining_metrics.len(), 1);
    assert_eq!(remaining_metrics[0].req_u64("latency_p50_us").unwrap(), 20);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_f_m2_held_out_string_hex_array_seeds_run_manifest_crosscheck_and_keep_scratch() {
    let policy = HeldOutSeedPolicy::default();

    // 1. Decimal string, hex string, and plural seed arrays MUST ALL be caught!
    for (label, doc) in [
        (
            "decimal_str",
            JsonValue::object(vec![("seed", JsonValue::from("2026"))]),
        ),
        (
            "hex_str",
            JsonValue::object(vec![("entropy_seed", JsonValue::from("0x7e1d0001"))]),
        ),
        (
            "seeds_array",
            JsonValue::object(vec![(
                "seeds",
                JsonValue::Array(vec![JsonValue::Uint(42), JsonValue::Uint(2026)]),
            )]),
        ),
        (
            "eval_seeds_hex_array",
            JsonValue::object(vec![(
                "eval_seeds",
                JsonValue::Array(vec![JsonValue::from("0x7E1D0005")]),
            )]),
        ),
        (
            "held_out_seeds_array",
            JsonValue::object(vec![(
                "held_out_seeds",
                JsonValue::Array(vec![JsonValue::from("2027")]),
            )]),
        ),
    ] {
        let violations = policy.find_violations(&doc);
        assert!(
            !violations.is_empty(),
            "expected held-out seed violation for case '{label}'"
        );
    }

    // 2. Cross-check `runs/*.json` manifests referenced by exported diffs/replays!
    let dir = temp_dir("audit_f_m2");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    let clean_bid = "11".repeat(32);
    let tainted_bid = "22".repeat(32);

    layout
        .write_run_manifest(
            "run_clean",
            &JsonValue::object(vec![
                ("run_id", JsonValue::from("run_clean")),
                ("primary_behavior_id", JsonValue::Str(clean_bid.clone())),
                ("dataset", JsonValue::from("production")),
            ]),
        )
        .unwrap();
    layout
        .write_run_manifest(
            "run_tainted",
            &JsonValue::object(vec![
                ("run_id", JsonValue::from("run_tainted")),
                ("primary_behavior_id", JsonValue::Str(tainted_bid.clone())),
                ("dataset", JsonValue::from("held_out_promotion_suite")),
            ]),
        )
        .unwrap();

    // Clean diff referencing `run_clean`, plus innocent-looking diff referencing `run_tainted`!
    let diff_clean = JsonValue::object(vec![
        ("run_id", JsonValue::from("run_clean")),
        ("event_seq", JsonValue::Uint(1)),
        ("diverged", JsonValue::Bool(true)),
    ]);
    let diff_from_tainted_run = JsonValue::object(vec![
        ("run_id", JsonValue::from("run_tainted")),
        ("event_seq", JsonValue::Uint(2)),
        ("diverged", JsonValue::Bool(true)),
    ]);
    layout
        .write_shadow_diffs_ndjson(&[diff_clean.clone(), diff_from_tainted_run])
        .unwrap();

    // Replay without `run_id` matching `tainted_bid`, plus clean replay matching `clean_bid`.
    let _clean_replay = layout
        .put_replay_slice(&JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(clean_bid)),
            ("entropy_seed", JsonValue::Uint(100)),
        ]))
        .unwrap();
    let _tainted_replay = layout
        .put_replay_slice(&JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(tainted_bid)),
            ("entropy_seed", JsonValue::Uint(101)),
        ]))
        .unwrap();

    // Default `Reject` MUST fail closed on referenced tainted run manifest!
    let err_tainted = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(dir.join("out_reject")),
            ..FeedExportOptions::default()
        },
    )
    .unwrap_err();
    assert!(
        err_tainted.contains("run_tainted"),
        "expected error referencing tainted run manifest, got: {err_tainted}"
    );

    // `Strip` mode MUST strip BOTH the tainted-run diff AND the tainted-run replay, exporting ONLY clean ones!
    let stripped = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(dir.join("out_strip")),
            policy: HeldOutSeedPolicy::default().with_action(HeldOutSeedAction::Strip),
            ..FeedExportOptions::default()
        },
    )
    .unwrap();
    assert_eq!(stripped.diff_count, 1);
    assert_eq!(stripped.replay_count, 1);
    assert_eq!(stripped.stripped_held_out_diffs, 1);
    assert_eq!(stripped.stripped_held_out_replays, 1);

    // 3. `--keep-scratch`: symlink `scratch_root` rejected AND rapid same-second calls never collide!
    let real_scratch = dir.join("real_scratch");
    fs::create_dir_all(&real_scratch).unwrap();
    let sym_scratch = dir.join("sym_scratch");
    std::os::unix::fs::symlink(&real_scratch, &sym_scratch).unwrap();
    let sym_err = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            scratch_dir: Some(sym_scratch),
            keep_scratch: true,
            policy: HeldOutSeedPolicy::default().with_action(HeldOutSeedAction::Strip),
            ..FeedExportOptions::default()
        },
    )
    .unwrap_err();
    assert!(
        sym_err.contains("symlink"),
        "expected symlink rejection on --keep-scratch scratch_root, got: {sym_err}"
    );

    let keep1 = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            scratch_dir: Some(real_scratch.clone()),
            keep_scratch: true,
            policy: HeldOutSeedPolicy::default().with_action(HeldOutSeedAction::Strip),
            ..FeedExportOptions::default()
        },
    )
    .unwrap();
    let keep2 = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            scratch_dir: Some(real_scratch),
            keep_scratch: true,
            policy: HeldOutSeedPolicy::default().with_action(HeldOutSeedAction::Strip),
            ..FeedExportOptions::default()
        },
    )
    .unwrap();
    assert_ne!(
        keep1.export_dir, keep2.export_dir,
        "rapid same-second --keep-scratch calls must produce unique directories"
    );
    assert!(keep1.bundle_path.is_file());
    assert!(keep2.bundle_path.is_file());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_f_m6_stream_mismatch_latency_truncation_domain_validation_and_steps_cap() {
    // 1. `compare_captured_streams`: unmatched trailing events MUST count as divergences!
    let make_ev = |seq: u64| CapturedRunEvent {
        seq,
        handler: Some("op".to_string()),
        status: "ok".to_string(),
        reply: JsonValue::Uint(seq),
        effects: Vec::new(),
        state: JsonValue::Array(vec![JsonValue::Uint(seq)]),
        latency_us: Some(10),
        cost: None,
        critic_score: None,
        replay_digest: None,
    };
    let p_stream = vec![make_ev(0), make_ev(1), make_ev(2)];
    let s_stream = vec![make_ev(0)];
    let sc = compare_captured_streams("p", "s", &p_stream, &s_stream);
    assert_eq!(sc.total_events_compared, 3);
    assert_eq!(sc.total_divergent_events, 2);
    assert_eq!(sc.decision_divergences, 2);
    assert_eq!(sc.shadows[0].matching_events, 1);
    assert_eq!(sc.shadows[0].divergent_events, 2);
    assert!(
        sc.shadows[0].sample_divergences[0]
            .req_bool("stream_length_mismatch")
            .unwrap()
    );

    // 2. `LatencyDeltaSummary::from_pairs`: MUST slice both sides to `samples`!
    let lat = LatencyDeltaSummary::from_pairs(&[10, 20, 999_999], &[10, 20]);
    assert_eq!(lat.samples, 2);
    assert_eq!(lat.primary_p99_us, 20);
    assert_eq!(lat.shadow_p99_us, 20);
    assert_eq!(lat.delta_p99_us, 0);

    // 3. `ReplaySlice::from_json`: cap `steps <= MAX_REPLAY_DST_STEPS` (100_000)!
    let over_cap = JsonValue::object(vec![
        ("seed", JsonValue::Uint(7)),
        ("steps", JsonValue::Uint((MAX_REPLAY_DST_STEPS as u64) + 1)),
    ]);
    let cap_err = ReplaySlice::from_json(&over_cap).unwrap_err();
    assert!(
        cap_err.contains("steps") && cap_err.contains("100000"),
        "expected steps cap error, got: {cap_err}"
    );
    let at_cap = JsonValue::object(vec![
        ("seed", JsonValue::Uint(7)),
        ("steps", JsonValue::Uint(MAX_REPLAY_DST_STEPS as u64)),
    ]);
    assert_eq!(
        ReplaySlice::from_json(&at_cap).unwrap().steps,
        Some(MAX_REPLAY_DST_STEPS)
    );

    // 4. `compare_live_specs_on_events` shadow `init_state` length mismatch + domain validation
    //    AND `execute_verified_replay` `pre_state` domain validation!
    let dir = temp_dir("audit_f_m6");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();
    let repo_root = workspace_root();
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    let prod_checked = check_bytes(VAULT_V1_SPEC.as_bytes(), DEFAULTS).unwrap();
    let sv_checked = check_bytes(SECRET_VAULT_SPEC.as_bytes(), DEFAULTS).unwrap();
    let _ = admit_binary(
        &cas,
        &prod_checked,
        VAULT_V1_SPEC.as_bytes(),
        &vault_words(true),
        kid,
        CostVec {
            alu: 24,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );
    let _ = admit_binary(
        &cas,
        &sv_checked,
        SECRET_VAULT_SPEC.as_bytes(),
        &secret_vault_words(),
        kid,
        CostVec {
            alu: 18,
            mem: 8,
            branch: 4,
            mul_div: 0,
        },
    );

    // Shadow (`secret_vault`) has 2 state words while primary (`vault_prod`) has 1:
    // passing 1-word `--init-state` MUST fail explicitly (never silently fall back to defaults)!
    let mismatch_err = compare_live_specs_on_events(
        &prod_checked,
        &sv_checked,
        &cas,
        kid,
        &[],
        Some(&[100]),
        false,
    )
    .unwrap_err();
    assert!(
        mismatch_err.contains("shadow") && mismatch_err.contains("state_word_count"),
        "expected shadow init_state length mismatch error, got: {mismatch_err}"
    );

    // Domain validation in `compare_live_specs_on_events`: `bal = 50000` violates `invariant bal <= 10000`!
    let domain_err = compare_live_specs_on_events(
        &sv_checked,
        &sv_checked,
        &cas,
        kid,
        &[],
        Some(&[50_000, 777]),
        false,
    )
    .unwrap_err();
    assert!(
        domain_err.contains("domain") || domain_err.contains("invariant"),
        "expected domain invariant rejection, got: {domain_err}"
    );

    // Domain validation in `execute_verified_replay`: `pre_state = [50000, 777]` violates `bal <= 10000`!
    let bad_domain_slice = JsonValue::object(vec![
        (
            "behavior_id",
            JsonValue::Str(sv_checked.behavior_id.to_hex()),
        ),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        (
            "pre_state",
            JsonValue::Array(vec![JsonValue::Uint(50_000), JsonValue::Uint(777)]),
        ),
        (
            "events",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd", JsonValue::Uint(0)),
                (
                    "args",
                    JsonValue::Array(vec![JsonValue::Uint(1), JsonValue::Uint(777)]),
                ),
            ])]),
        ),
    ]);
    let bad_dig = layout.put_replay_slice(&bad_domain_slice).unwrap();
    let replay_dom_err = replay_slice(
        &layout,
        &bad_dig.to_hex(),
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .unwrap_err();
    assert!(
        replay_dom_err.contains("domain") || replay_dom_err.contains("invariant"),
        "expected replay pre_state domain validation error, got: {replay_dom_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_f_end_to_end_live_wrela_serve_to_wrela_obs_pipeline() {
    let dir = temp_dir("audit_f_e2e_serve_obs");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let repo_root = workspace_root();
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    let prod_checked = check_bytes(VAULT_V1_SPEC.as_bytes(), DEFAULTS).unwrap();
    let draft_checked = check_bytes(VAULT_DRAFT_SPEC.as_bytes(), DEFAULTS).unwrap();
    let _ = admit_binary(
        &cas,
        &prod_checked,
        VAULT_V1_SPEC.as_bytes(),
        &vault_words(true),
        kid,
        CostVec {
            alu: 24,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );
    let _ = admit_binary(
        &cas,
        &draft_checked,
        VAULT_DRAFT_SPEC.as_bytes(),
        &vault_words(false),
        kid,
        CostVec {
            alu: 20,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );

    // Deny `audit` capability so primary hits `capability_denied` while `CAPTURE_ONLY` shadow succeeds!
    let deny_manifest = CapabilityManifest {
        allowed_effects: Vec::new(),
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };
    let tel_policy = TelemetryPolicy {
        replays: ReplayCapturePolicy::Always,
        ..TelemetryPolicy::default()
    };

    let opts = ServeOptions::from_config(ServeConfig {
        state_file: None,
        init_state: Some(vec![100]),
        out_log: None,
        telemetry_dir: Some(tel_dir.clone()),
        allow_budget_mismatch: false,
    })
    .with_shadow(ShadowTarget::new(draft_checked.clone()).with_init_state(vec![100]))
    .with_telemetry_policy(tel_policy)
    .with_secret_scrubber(SecretScrubber::new());

    let mut runtime =
        ServeRuntime::load_with_options(prod_checked.clone(), deny_manifest, &cas, kid, opts)
            .unwrap();
    let _ = runtime
        .process_event(&JsonValue::object(vec![
            ("handler", JsonValue::from("deposit")),
            ("args", JsonValue::Array(vec![JsonValue::Uint(50)])),
        ]))
        .unwrap();
    let _ = runtime.flush_telemetry().unwrap();

    // Now consume `wrela-serve`'s ACTUAL on-disk artifacts with EVERY `wrela-obs` engine!
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    // 1. `obs top`: reads `runs/*.json` and `metrics.zst` cleanly!
    let top = compute_top_report(&layout, TelemetryRetentionConfig::default()).unwrap();
    assert_eq!(top.runs.len(), 1);
    assert_eq!(top.handlers.len(), 1);
    assert_eq!(top.handlers[0].handler, "deposit");
    assert_eq!(top.handlers[0].capability_denied_count, 1);
    assert!(top.handlers[0].cost_headroom.has_cost_data);
    assert!(top.handlers[0].cost_headroom.has_bound);

    // 2. `obs diffs`: catches `capability_denied` vs shadow `ok` as a decision divergence!
    let diffs = layout.read_shadow_diffs_ndjson().unwrap();
    assert_eq!(diffs.len(), 1);
    let sc = build_shadow_scorecard(&diffs, None).unwrap();
    assert_eq!(sc.total_events_compared, 1);
    assert_eq!(sc.total_divergent_events, 1);
    assert_eq!(sc.decision_divergences, 1);
    assert_eq!(sc.shadows[0].cost.dominance, "shadow_dominates");

    // 3. `obs replay`: replays `wrela-serve`'s ACTUAL singular-`event` replay slice!
    let replay_dig = runtime.last_replay_digest().unwrap();
    let rep = replay_slice(
        &layout,
        &replay_dig.to_hex(),
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .unwrap();
    assert!(rep.verified_sha256);
    let orig = rep.original_run.as_ref().unwrap();
    assert_eq!(orig.steps.len(), 1);
    assert_eq!(orig.steps[0].cmd, 0);
    assert_eq!(orig.steps[0].args, [50, 0, 0]);
    assert_eq!(orig.final_state, vec![150]);

    // 4. `obs feed --only-divergences`: retains `wrela-serve`'s divergence and verifies scrubbing!
    let feed_out = dir.join("feed_e2e");
    let feed = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: Some(feed_out),
            only_divergences: true,
            ..FeedExportOptions::default()
        },
    )
    .unwrap();
    assert_eq!(feed.diff_count, 1);
    assert_eq!(feed.replay_count, 1);
    assert!(feed.scrubbing_verified);

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// Audit Closure Regression Tests (Items 1-5 + Live Serve -> Obs E2E)
// ===========================================================================

#[test]
fn p0_live_diff_shadow_never_leaks_secret_words_and_no_1bit_oracle() {
    const SECRET_VAL: u64 = 0xDEAD_BEEF_CAFE_BABE;
    const SECRET_DELTA_SHADOW: u64 = 0xFEED_FACE_1234_5678;

    let dir = temp_dir("p0_live_diff_shadow_secret");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let repo_root = workspace_root();
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    // Primary declares `vault_secret : U64 secret = 0`; Shadow declares same with mutated state/reply!
    const PRIMARY_SECRET_SPEC: &str = r#"
machine live_sec_primary {
  state durable bal : U64 = 100
  state durable vault_secret : U64 secret = 0
  effect audit(kind : U64, amt : U64, after : U64)
  invariant bal <= 10000

  on deposit(amt : U64) -> Result<U64, Reject> {
    require amt > 0
    require bal + amt <= 10000
    next bal = bal + amt
    emit audit(1, amt, bal)
    reply ok(bal)
  }

  budget steps <= 128
  budget effects <= 2
}
"#;
    const SHADOW_SECRET_SPEC: &str = r#"
machine live_sec_shadow {
  state durable bal : U64 = 100
  state durable vault_secret : U64 secret = 0
  effect audit(kind : U64, amt : U64, after : U64)
  invariant bal <= 10000

  on deposit(amt : U64) -> Result<U64, Reject> {
    require amt > 5
    require bal + amt <= 10000
    next bal = bal + amt
    emit audit(1, amt, bal)
    reply ok(bal)
  }

  budget steps <= 128
  budget effects <= 2
}
"#;

    let p_checked = check_bytes(PRIMARY_SECRET_SPEC.as_bytes(), DEFAULTS).unwrap();
    let s_checked = check_bytes(SHADOW_SECRET_SPEC.as_bytes(), DEFAULTS).unwrap();
    assert!(
        p_checked.secret_word_indices().contains(&1),
        "primary secret_word_indices must contain word 1"
    );
    assert!(
        s_checked.secret_word_indices().contains(&1),
        "shadow secret_word_indices must contain word 1"
    );

    // Build RV64IM binaries:
    // Primary: accepts amt > 0, bal += amt, leaves word 1 (vault_secret) intact.
    // Shadow: accepts amt > 5, bal += amt, AND mutates word 1 (vault_secret += 99) so even on
    //         an accepted event raw secret words diverge!
    let build_live_sec_words = |min_amt: i32, secret_add: i32| -> Vec<u32> {
        let add = |rd, rs1, rs2| enc_r(0x00, rs2, rs1, 0x0, rd);
        let bltu = |rs1, rs2, off| enc_b(0x6, rs1, rs2, off);
        let bne = |rs1, rs2, off| enc_b(0x1, rs1, rs2, off);
        let reject_idx: i32 = 17;
        vec![
            enc_ld(5, 10, 0),                  // 0: t0 = bal
            enc_ld(6, 10, 8),                  // 1: t1 = vault_secret
            enc_sd(16, 5, 0),                  // 2: OUT[0] = bal
            enc_sd(16, 6, 8),                  // 3: OUT[1] = vault_secret
            bne(12, 0, (reject_idx - 4) * 4),  // 4: cmd != 0 -> reject
            enc_addi(7, 0, min_amt),           // 5: t2 = min_amt
            bltu(13, 7, (reject_idx - 6) * 4), // 6: amt < min_amt -> reject
            add(5, 5, 13),                     // 7: bal += amt
            enc_addi(6, 6, secret_add),        // 8: vault_secret += secret_add
            enc_sd(16, 5, 0),                  // 9: OUT[0] = new bal
            enc_sd(16, 6, 8),                  // 10: OUT[1] = new vault_secret
            enc_sd(17, 0, 0),                  // 11: eff.tag = 0
            enc_addi(7, 0, 1),                 // 12
            enc_sd(17, 7, 8),                  // 13: eff.arg0 = 1
            enc_sd(17, 13, 16),                // 14: eff.arg1 = amt
            enc_sd(17, 5, 24),                 // 15: eff.arg2 = new bal
            enc_addi(10, 0, 0),                // 16 -> patched below
            enc_addi(10, 0, 1),                // 17: reject
            enc_addi(11, 0, 0),                // 18
            enc_addi(12, 0, 0),                // 19
            RET,                               // 20
        ]
    };
    let finish_ok = |mut w: Vec<u32>| -> Vec<u32> {
        // Patch index 16 to return ok cleanly (insert ok sequence before reject).
        w.truncate(16);
        let reject_idx: i32 = 20;
        w[4] = enc_b(0x1, 12, 0, (reject_idx - 4) * 4);
        w[6] = enc_b(0x6, 13, 7, (reject_idx - 6) * 4);
        w.push(enc_addi(10, 0, 0)); // 16: status = 0
        w.push(enc_addi(11, 5, 0)); // 17: reply = new bal
        w.push(enc_addi(12, 0, 1)); // 18: effect_count = 1
        w.push(RET); // 19
        w.push(enc_addi(10, 0, 1)); // 20: reject
        w.push(enc_addi(11, 0, 0)); // 21
        w.push(enc_addi(12, 0, 0)); // 22
        w.push(RET); // 23
        w
    };

    let p_words = finish_ok(build_live_sec_words(1, 0));
    let s_words = finish_ok(build_live_sec_words(6, 99));
    let _ = admit_binary(
        &cas,
        &p_checked,
        PRIMARY_SECRET_SPEC.as_bytes(),
        &p_words,
        kid,
        CostVec {
            alu: 20,
            mem: 8,
            branch: 4,
            mul_div: 0,
        },
    );
    let _ = admit_binary(
        &cas,
        &s_checked,
        SHADOW_SECRET_SPEC.as_bytes(),
        &s_words,
        kid,
        CostVec {
            alu: 20,
            mem: 8,
            branch: 4,
            mul_div: 0,
        },
    );

    // Case 1: Event causes public divergence (amt=2: primary accepts, shadow rejects) ->
    //         `sample_divergences` emits `primary_state`/`shadow_state`, which MUST redact word 1!
    let ev_diverge = vec![parse_json(r#"{"handler":"deposit","args":[2]}"#).unwrap()];
    let sc_div = compare_live_specs_on_events(
        &p_checked,
        &s_checked,
        &cas,
        kid,
        &ev_diverge,
        Some(&[100, SECRET_VAL]),
        false,
    )
    .unwrap();
    assert_eq!(sc_div.total_divergent_events, 1);
    let sc_json_text = sc_div.to_json().to_pretty_string();
    let sc_table_text = sc_div.format_table();
    let forbidden = [
        SECRET_VAL.to_string(),
        SECRET_VAL.wrapping_add(99).to_string(),
        SECRET_DELTA_SHADOW.to_string(),
    ];
    for needle in &forbidden {
        assert!(
            !sc_json_text.contains(needle),
            "P0 SECRET LEAK: raw secret '{needle}' leaked in live diff-shadow JSON:\n{sc_json_text}"
        );
        assert!(
            !sc_table_text.contains(needle),
            "P0 SECRET LEAK: raw secret '{needle}' leaked in live diff-shadow table:\n{sc_table_text}"
        );
    }
    let sample = &sc_div.shadows[0].sample_divergences[0];
    assert_eq!(
        sample.req_array("primary_state").unwrap()[1].as_str(),
        Some(REDACTED_SECRET_MARKER)
    );
    assert_eq!(
        sample.req_array("shadow_state").unwrap()[1].as_str(),
        Some(REDACTED_SECRET_MARKER)
    );

    // Case 2: Event where BOTH accept (amt=10), public bal=110 matches, ONLY secret word 1 differs
    //         (SECRET_VAL vs SECRET_VAL + 99) -> ZERO 1-bit secret equality oracle (`divergent_events == 0`)!
    let ev_sec_only = vec![parse_json(r#"{"handler":"deposit","args":[10]}"#).unwrap()];
    let sc_sec_only = compare_live_specs_on_events(
        &p_checked,
        &s_checked,
        &cas,
        kid,
        &ev_sec_only,
        Some(&[100, SECRET_VAL]),
        false,
    )
    .unwrap();
    assert_eq!(
        sc_sec_only.total_divergent_events, 0,
        "secret-only state difference must NOT act as a 1-bit equality oracle"
    );
    assert_eq!(sc_sec_only.state_divergences, 0);
    assert!(
        !sc_sec_only
            .to_json()
            .to_pretty_string()
            .contains(&SECRET_VAL.to_string())
    );
    assert!(
        !sc_sec_only
            .to_json()
            .to_pretty_string()
            .contains(&SECRET_VAL.wrapping_add(99).to_string())
    );

    // Case 3: Explicit `--secret-fields` on a spec without `secret` keyword (`SECRET_VAULT_SPEC`)
    //         ALSO prevents secret leakage via `compare_live_specs_on_events_with_secret_fields`!
    let sv_checked = check_bytes(SECRET_VAULT_SPEC.as_bytes(), DEFAULTS).unwrap();
    let _ = admit_binary(
        &cas,
        &sv_checked,
        SECRET_VAULT_SPEC.as_bytes(),
        &secret_vault_words(),
        kid,
        CostVec {
            alu: 18,
            mem: 8,
            branch: 4,
            mul_div: 0,
        },
    );
    let sc_extra = compare_live_specs_on_events_with_secret_fields(
        &sv_checked,
        &sv_checked,
        &cas,
        kid,
        &[parse_json(&format!(
            r#"{{"handler":"deposit","args":[5,{SECRET_DELTA_SHADOW}]}}"#
        ))
        .unwrap()],
        Some(&[100, SECRET_DELTA_SHADOW]),
        false,
        &[1],
    )
    .unwrap();
    assert!(
        !sc_extra
            .to_json()
            .to_pretty_string()
            .contains(&SECRET_DELTA_SHADOW.to_string()),
        "explicit --secret-fields word leaked in live diff-shadow"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn compare_telemetry_runs_is_non_vacuous_and_rejects_aggregate_metrics_only() {
    let dir = temp_dir("non_vacuous_compare_runs");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();

    // 1. Run A accepts 100% (3 events in `events.zst`), Run B rejects 100% (3 events in `events.zst`)
    //    -> `compare_telemetry_runs` MUST report `divergent_events == 3` (> 0)!
    let run_a = TelemetryLayout::validated(dir.join("run_a"), &cas_root).unwrap();
    let run_b = TelemetryLayout::validated(dir.join("run_b"), &cas_root).unwrap();
    let a_events: Vec<JsonValue> = (0..3u64)
        .map(|seq| {
            JsonValue::object(vec![
                ("event_seq", JsonValue::Uint(seq)),
                ("handler", JsonValue::from("deposit")),
                ("decision", JsonValue::from("ok")),
                ("status", JsonValue::Uint(0)),
                ("reply", JsonValue::Uint(100 + (seq + 1) * 10)),
                (
                    "state",
                    JsonValue::Array(vec![JsonValue::Uint(100 + (seq + 1) * 10)]),
                ),
                ("latency_us", JsonValue::Uint(20)),
            ])
        })
        .collect();
    let b_events: Vec<JsonValue> = (0..3u64)
        .map(|seq| {
            JsonValue::object(vec![
                ("event_seq", JsonValue::Uint(seq)),
                ("handler", JsonValue::from("deposit")),
                ("decision", JsonValue::from("reject")),
                ("status", JsonValue::Uint(1)),
                ("reply", JsonValue::Uint(0)),
                ("state", JsonValue::Array(vec![JsonValue::Uint(100)])),
                ("latency_us", JsonValue::Uint(15)),
            ])
        })
        .collect();
    run_a.write_events_ndjson(&a_events).unwrap();
    run_b.write_events_ndjson(&b_events).unwrap();

    let sc = compare_telemetry_runs(&run_a, &run_b).unwrap();
    assert_eq!(sc.source, "telemetry_runs");
    assert_eq!(sc.total_events_compared, 3);
    assert_eq!(
        sc.total_divergent_events, 3,
        "Run A (100% accept) vs Run B (100% reject) MUST have divergent_events == 3!"
    );
    assert_eq!(sc.decision_divergences, 3);
    assert!(sc.shadows[0].divergent_events > 0);

    // 2. Run directories containing ONLY aggregate `metrics.zst` rollups (NO `events.zst`, NO `replays/`)
    //    MUST fail loudly instead of silently fabricating `status="ok"` and `divergent_events == 0`!
    let agg_a = TelemetryLayout::validated(dir.join("agg_a"), &cas_root).unwrap();
    let agg_b = TelemetryLayout::validated(dir.join("agg_b"), &cas_root).unwrap();
    agg_a
        .write_metrics_ndjson(&[JsonValue::object(vec![
            ("run_id", JsonValue::from("r_a")),
            ("handler", JsonValue::from("deposit")),
            ("ok_count", JsonValue::Uint(3)),
            ("reject_count", JsonValue::Uint(0)),
            ("total_count", JsonValue::Uint(3)),
        ])])
        .unwrap();
    agg_b
        .write_metrics_ndjson(&[JsonValue::object(vec![
            ("run_id", JsonValue::from("r_b")),
            ("handler", JsonValue::from("deposit")),
            ("ok_count", JsonValue::Uint(0)),
            ("reject_count", JsonValue::Uint(3)),
            ("total_count", JsonValue::Uint(3)),
        ])])
        .unwrap();
    let agg_err = compare_telemetry_runs(&agg_a, &agg_b)
        .expect_err("aggregate metrics.zst without per-event records MUST fail loudly");
    assert!(
        agg_err.contains("aggregate") && agg_err.contains("fabricate 0 divergences"),
        "unexpected error: {agg_err}"
    );

    // 3. Empty run directory MUST ALSO fail loudly!
    let empty_a = TelemetryLayout::validated(dir.join("empty_a"), &cas_root).unwrap();
    let empty_err = compare_telemetry_runs(&empty_a, &run_b)
        .expect_err("empty telemetry run without per-event records MUST fail loudly");
    assert!(
        empty_err.contains("no per-event records"),
        "unexpected error: {empty_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn obs_feed_ephemeral_json_includes_bundle_derived_procgen_seeds_and_secret_word_indices() {
    let dir = temp_dir("obs_feed_hardening");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();
    let repo_root = workspace_root();
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    // 1. Default ephemeral `--out: None` export cleans `.scratch/` on exit AND returns the
    //    complete serialized `"bundle"` directly in `FeedExportReport::to_json()`!
    layout
        .write_shadow_diffs_ndjson(&[JsonValue::object(vec![
            ("shadow_id", JsonValue::from("shad_1")),
            ("event_seq", JsonValue::Uint(1)),
            ("diverged", JsonValue::Bool(true)),
            ("decision_diff", JsonValue::Bool(true)),
            ("entropy_seed", JsonValue::Uint(424242)),
        ])])
        .unwrap();
    let replay_dig = layout
        .put_replay_slice(&JsonValue::object(vec![
            ("spec_name", JsonValue::from("demo")),
            ("entropy_seed", JsonValue::Uint(424242)),
            ("pre_state", JsonValue::Array(vec![JsonValue::Uint(10)])),
        ]))
        .unwrap();

    let eph_report = export_obs_feed(
        &layout,
        &dir,
        &cas,
        &FeedExportOptions {
            out_dir: None,
            keep_scratch: false,
            ..FeedExportOptions::default()
        },
    )
    .unwrap();
    assert!(eph_report.ephemeral_scratch);
    assert!(
        !eph_report.export_dir.exists(),
        "ephemeral .scratch dir must be deleted on exit"
    );
    let eph_json = eph_report.to_json();
    let bundle = eph_json
        .req_object("bundle")
        .expect("default ephemeral obs feed --json MUST include complete serialized 'bundle'");
    assert_eq!(bundle.req_array("diffs").unwrap().len(), 1);
    assert_eq!(bundle.req_array("replays").unwrap().len(), 1);
    assert_eq!(
        bundle.req_array("replays").unwrap()[0]
            .req_str("digest")
            .unwrap(),
        replay_dig.to_hex()
    );

    // 2. Derived `procgen::SplitMix64` held-out seeds (beyond the old hardcoded 6-seed list!)
    //    AND configurable ranges MUST be rejected!
    let derived_2026 = derive_procgen_held_out_seeds(2026, 32);
    let derived_non_trivial = *derived_2026
        .iter()
        .find(|&&s| s > 1_000_000)
        .expect("SplitMix64 derived seed from 2026 must exist");
    let tel_procgen = TelemetryLayout::validated(dir.join("tel_procgen"), &cas_root).unwrap();
    tel_procgen
        .write_shadow_diffs_ndjson(&[JsonValue::object(vec![
            ("shadow_id", JsonValue::from("s")),
            ("entropy_seed", JsonValue::Uint(derived_non_trivial)),
        ])])
        .unwrap();
    let pg_err = export_obs_feed(&tel_procgen, &dir, &cas, &FeedExportOptions::default())
        .expect_err("SplitMix64 derived procgen held-out seed MUST be rejected by default policy");
    assert!(
        pg_err.contains("held-out"),
        "expected held-out seed rejection, got: {pg_err}"
    );

    // Configurable custom range (`50_000..=50_099`) and custom procgen base (`9001`).
    let tel_range = TelemetryLayout::validated(dir.join("tel_range"), &cas_root).unwrap();
    tel_range
        .write_shadow_diffs_ndjson(&[JsonValue::object(vec![
            ("shadow_id", JsonValue::from("s")),
            ("entropy_seed", JsonValue::Uint(50_042)),
        ])])
        .unwrap();
    let range_err = export_obs_feed(
        &tel_range,
        &dir,
        &cas,
        &FeedExportOptions {
            policy: HeldOutSeedPolicy::default().with_extra_range(50_000, 50_099),
            ..FeedExportOptions::default()
        },
    )
    .expect_err("custom held-out seed range MUST reject 50_042");
    assert!(range_err.contains("50042"), "got: {range_err}");

    // 3. `.wrela` `secret_word_indices` verification INSIDE integer state arrays (NOT only English JSON keys)!
    const SEC_IDX_SPEC: &str = r#"
machine sec_idx_feed {
  state durable pub_slot : U64 = 10
  state durable opaque_slot : U64 secret = 0
  invariant pub_slot >= 0
  on noop() -> Result<U64, Reject> {
    reply ok(pub_slot)
  }
  budget steps <= 64
  budget effects <= 1
}
"#;
    let sec_checked = check_bytes(SEC_IDX_SPEC.as_bytes(), DEFAULTS).unwrap();
    assert!(sec_checked.secret_word_indices().contains(&1));
    let sec_words = vec![
        enc_ld(5, 10, 0),
        enc_ld(6, 10, 8),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_addi(10, 0, 0),
        enc_addi(11, 5, 0),
        enc_addi(12, 0, 0),
        RET,
    ];
    let sec_receipt = admit_binary(
        &cas,
        &sec_checked,
        SEC_IDX_SPEC.as_bytes(),
        &sec_words,
        kid,
        CostVec {
            alu: 8,
            mem: 4,
            branch: 1,
            mul_div: 0,
        },
    );

    // Replay slice has NO English secret key names — just `"pre_state": [10, 999888777]` with raw
    // integer at secret word index 1! `obs feed` MUST resolve `.wrela` `secret_word_indices` from CAS
    // and FAIL CLOSED!
    let tel_sec_leak = TelemetryLayout::validated(dir.join("tel_sec_leak"), &cas_root).unwrap();
    tel_sec_leak
        .put_replay_slice(&JsonValue::object(vec![
            (
                "behavior_id",
                JsonValue::Str(sec_checked.behavior_id.to_hex()),
            ),
            ("receipt_id", JsonValue::Str(sec_receipt.to_hex())),
            ("entropy_seed", JsonValue::Uint(111)),
            (
                "pre_state",
                JsonValue::Array(vec![JsonValue::Uint(10), JsonValue::Uint(999_888_777)]),
            ),
        ]))
        .unwrap();
    let sec_err = export_obs_feed(
        &tel_sec_leak,
        &repo_root,
        &cas,
        &FeedExportOptions::default(),
    )
    .expect_err("unredacted raw integer at .wrela secret_word_index 1 MUST fail obs feed");
    assert!(
        sec_err.contains("secret") && sec_err.contains("index 1"),
        "expected secret index 1 leak rejection, got: {sec_err}"
    );

    // Direct helper check + scrubbed version succeeds cleanly!
    let extra_set: BTreeSet<usize> = [1usize].into_iter().collect();
    let scrubbed_slice = JsonValue::object(vec![(
        "pre_state",
        JsonValue::Array(vec![
            JsonValue::Uint(10),
            JsonValue::from(REDACTED_SECRET_MARKER),
        ]),
    )]);
    verify_no_unredacted_secret_indices(&scrubbed_slice, &extra_set, &BTreeSet::new()).unwrap();

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn obs_top_full_stream_latency_per_run_cost_bound_total_consistency_and_watch() {
    let dir = temp_dir("obs_top_hardening");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();

    // 1. Full-stream latency summary (500 events with early outlier max=9999 + trailing 256 low samples=10):
    //    `obs top` MUST preserve exact count=500, min=5, max=9999, p99>=8500 — NEVER silently truncating to 256!
    let trailing_256: Vec<JsonValue> = (0..256).map(|_| JsonValue::Uint(10)).collect();
    let full_stream_rec = JsonValue::object(vec![
        ("run_id", JsonValue::from("run_full")),
        ("handler", JsonValue::from("deposit")),
        ("ok_count", JsonValue::Uint(500)),
        ("reject_count", JsonValue::Uint(0)),
        ("total_count", JsonValue::Uint(500)),
        ("latency_count", JsonValue::Uint(500)),
        ("latency_min_us", JsonValue::Uint(5)),
        ("latency_p50_us", JsonValue::Uint(15)),
        ("latency_p95_us", JsonValue::Uint(50)),
        ("latency_p99_us", JsonValue::Uint(8500)),
        ("latency_max_us", JsonValue::Uint(9999)),
        ("latency_total_us", JsonValue::Uint(150_000)),
        ("latency_samples_us", JsonValue::Array(trailing_256)),
    ]);
    let rep_lat = build_top_from_records(
        "mem",
        Vec::new(),
        &[full_stream_rec],
        0,
        0,
        Default::default(),
        TelemetryRetentionConfig::default(),
    )
    .unwrap();
    assert_eq!(rep_lat.handlers.len(), 1);
    let lat = rep_lat.handlers[0].latency;
    assert_eq!(
        lat.samples, 500,
        "latency count must reflect all 500 samples, not 256"
    );
    assert_eq!(lat.min_us, 5);
    assert_eq!(
        lat.max_us, 9999,
        "early max outlier must NEVER be lost to 256-sample tail"
    );
    assert!(
        lat.p99_us >= 8500,
        "p99 must reflect full stream, got {}",
        lat.p99_us
    );

    // 2. Per-run `CostBound` comparison:
    //    - `run_large`: observed alu=80 vs bound alu=100 (20% headroom -> WITHIN budget!)
    //    - `run_small`: observed alu=20 vs bound alu=50 (60% headroom -> WITHIN budget!)
    //    Old cross-run bug compared max_obs(80) vs min_bound(50) and falsely set `budget_exceeded=true`!
    let make_run_rec = |run_id: &str, handler: &str, obs_alu: u64, bound_alu: u64| -> JsonValue {
        JsonValue::object(vec![
            ("run_id", JsonValue::from(run_id)),
            ("handler", JsonValue::from(handler)),
            ("ok_count", JsonValue::Uint(10)),
            ("reject_count", JsonValue::Uint(0)),
            ("total_count", JsonValue::Uint(10)),
            (
                "cost_headroom",
                JsonValue::object(vec![
                    (
                        "cost_vec",
                        JsonValue::object(vec![
                            ("alu", JsonValue::Uint(obs_alu)),
                            ("mem", JsonValue::Uint(0)),
                            ("branch", JsonValue::Uint(0)),
                            ("mul_div", JsonValue::Uint(0)),
                            ("total", JsonValue::Uint(obs_alu)),
                        ]),
                    ),
                    (
                        "cost_bound",
                        JsonValue::object(vec![
                            ("alu", JsonValue::Uint(bound_alu)),
                            ("mem", JsonValue::Uint(0)),
                            ("branch", JsonValue::Uint(0)),
                            ("mul_div", JsonValue::Uint(0)),
                            ("total", JsonValue::Uint(bound_alu)),
                        ]),
                    ),
                ]),
            ),
        ])
    };
    let records_within = vec![
        make_run_rec("run_large", "deposit", 80, 100),
        make_run_rec("run_small", "deposit", 20, 50),
        make_run_rec("run_other", "withdraw", 10, 40),
    ];
    let rep_within = build_top_from_records(
        "mem",
        Vec::new(),
        &records_within,
        0,
        0,
        Default::default(),
        TelemetryRetentionConfig::default(),
    )
    .unwrap();
    let dep = rep_within
        .handlers
        .iter()
        .find(|h| h.handler == "deposit")
        .unwrap();
    assert!(
        !dep.cost_headroom.budget_exceeded,
        "each run is within its OWN cost_bound; cross-run false budget_exceeded MUST NOT fire!"
    );
    assert_eq!(dep.cost_headroom.total_headroom_bps, 2000); // tightest run: (100-80)/100 = 20%
    assert_eq!(dep.cost_headroom.observed_max_total, 80);
    assert_eq!(dep.cost_headroom.bound_total, 100);

    // Verify `TOTAL` JSON is 100% internally self-consistent (`observed_max <= bound`, exact bps)!
    let tot_json = rep_within.to_json();
    let tot_ch = tot_json
        .req_object("totals")
        .unwrap()
        .req_object("cost_headroom")
        .unwrap();
    assert!(!tot_ch.req_bool("budget_exceeded").unwrap());
    assert_eq!(tot_ch.req_u64("observed_max_total").unwrap(), 80);
    assert_eq!(tot_ch.req_u64("bound_total").unwrap(), 100);
    assert_eq!(tot_ch.req_u64("total_headroom_bps").unwrap(), 2000);

    // When `run_small` genuinely exceeds its OWN bound (60 > 50), `budget_exceeded` MUST fire!
    let records_over = vec![
        make_run_rec("run_large", "deposit", 80, 100),
        make_run_rec("run_small", "deposit", 60, 50),
    ];
    let rep_over = build_top_from_records(
        "mem",
        Vec::new(),
        &records_over,
        0,
        0,
        Default::default(),
        TelemetryRetentionConfig::default(),
    )
    .unwrap();
    assert!(rep_over.handlers[0].cost_headroom.budget_exceeded);
    assert!(rep_over.totals.cost_headroom.budget_exceeded);

    // 3. `--watch` / `--interval-ms` / `--watch-iterations` CLI support!
    layout.write_metrics_ndjson(&records_within).unwrap();
    let watch_args: Vec<String> = vec![
        "top",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--watch",
        "--interval-ms",
        "25",
        "--watch-iterations",
        "2",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    run_obs_subcommand(&watch_args, &dir, &cas).unwrap();

    // Interval below minimum (25ms) fails closed!
    let bad_watch_args: Vec<String> = vec![
        "top",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--watch",
        "--interval-ms",
        "5",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let bad_err = run_obs_subcommand(&bad_watch_args, &dir, &cas)
        .expect_err("interval below MIN_WATCH_INTERVAL_MS must fail");
    assert!(bad_err.contains("--interval-ms"), "got: {bad_err}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn obs_replay_dst_replay_verified_unified_retention_tmp_prune_and_entropy_seed() {
    let dir = temp_dir("obs_replay_retention_hardening");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let tel_dir = dir.join("telemetry");
    let layout = TelemetryLayout::validated(&tel_dir, &cas_root).unwrap();
    let repo_root = workspace_root();
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    let draft_checked = check_bytes(VAULT_DRAFT_SPEC.as_bytes(), DEFAULTS).unwrap();
    let _ = admit_binary(
        &cas,
        &draft_checked,
        VAULT_DRAFT_SPEC.as_bytes(),
        &vault_words(false),
        kid,
        CostVec {
            alu: 20,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );

    // 1. Event-based `replay_slice` populates `dst_replay` cleanly with `"verified": true`
    //    (fixing Pillar `extended` `dst_replay: null` breakage!), and passes `entropy_seed` deterministically!
    let matching_slice = JsonValue::object(vec![
        (
            "behavior_id",
            JsonValue::Str(draft_checked.behavior_id.to_hex()),
        ),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        ("entropy_seed", JsonValue::Uint(777_123)),
        ("pre_state", JsonValue::Array(vec![JsonValue::Uint(100)])),
        (
            "events",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd", JsonValue::Uint(0)),
                ("args", JsonValue::Array(vec![JsonValue::Uint(25)])),
                (
                    "recorded",
                    JsonValue::object(vec![
                        ("decision", JsonValue::from("ok")),
                        ("status", JsonValue::Uint(0)),
                        ("reply", JsonValue::Uint(125)),
                        ("post_state", JsonValue::Array(vec![JsonValue::Uint(125)])),
                    ]),
                ),
            ])]),
        ),
    ]);
    let ok_dig = layout.put_replay_slice(&matching_slice).unwrap();
    let rep_ok = replay_slice(
        &layout,
        &ok_dig.to_hex(),
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .unwrap();
    let rep_ok_json = rep_ok.to_json();
    let dst_ok = rep_ok_json
        .req_object("dst_replay")
        .expect("event-based obs replay MUST populate non-null dst_replay object");
    assert!(dst_ok.req_bool("verified").unwrap());
    assert_eq!(dst_ok.req_u64("seed").unwrap(), 777_123);

    // Replaying again yields bit-identical deterministic `trace_digest`!
    let rep_ok_2 = replay_slice(
        &layout,
        &ok_dig.to_hex(),
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .unwrap();
    assert_eq!(
        rep_ok.dst_report.as_ref().unwrap().trace_digest,
        rep_ok_2.dst_report.as_ref().unwrap().trace_digest
    );

    // Mismatched recorded outcome sets `dst_replay.verified == false`!
    let mismatch_slice = JsonValue::object(vec![
        (
            "behavior_id",
            JsonValue::Str(draft_checked.behavior_id.to_hex()),
        ),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        ("entropy_seed", JsonValue::Uint(777_123)),
        ("pre_state", JsonValue::Array(vec![JsonValue::Uint(100)])),
        (
            "events",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd", JsonValue::Uint(0)),
                ("args", JsonValue::Array(vec![JsonValue::Uint(25)])),
                (
                    "recorded",
                    JsonValue::object(vec![
                        ("decision", JsonValue::from("ok")),
                        ("status", JsonValue::Uint(0)),
                        ("reply", JsonValue::Uint(999)), // wrong recorded reply!
                        ("post_state", JsonValue::Array(vec![JsonValue::Uint(999)])),
                    ]),
                ),
            ])]),
        ),
    ]);
    let bad_dig = layout.put_replay_slice(&mismatch_slice).unwrap();
    let rep_bad = replay_slice(
        &layout,
        &bad_dig.to_hex(),
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .unwrap();
    let dst_bad = rep_bad.to_json().req_object("dst_replay").unwrap().clone();
    assert!(
        !dst_bad.req_bool("verified").unwrap(),
        "mismatched recorded production outcome MUST report dst_replay.verified == false"
    );

    // 2. Zkr hardware `seed` instruction rejected on deterministic replay!
    const ZKR_SPEC: &str = r#"
machine zkr_test {
  state durable val : U64 = 0
  invariant val >= 0
  on tick() -> Result<U64, Reject> {
    reply ok(val)
  }
  budget steps <= 64
  budget effects <= 1
}
"#;
    let zkr_checked = check_bytes(ZKR_SPEC.as_bytes(), DEFAULTS).unwrap();
    // `csrrw x10, 0x015, x0` (Zkr `seed` CSR 0x015, funct3=001, opcode=0x73)
    let zkr_seed_insn: u32 = (0x015u32 << 20) | (0x1 << 12) | (10 << 7) | 0x73;
    let _ = admit_binary(
        &cas,
        &zkr_checked,
        ZKR_SPEC.as_bytes(),
        &[zkr_seed_insn, RET],
        kid,
        CostVec {
            alu: 2,
            mem: 0,
            branch: 0,
            mul_div: 0,
        },
    );
    let zkr_slice = JsonValue::object(vec![
        (
            "behavior_id",
            JsonValue::Str(zkr_checked.behavior_id.to_hex()),
        ),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        ("pre_state", JsonValue::Array(vec![JsonValue::Uint(0)])),
        (
            "events",
            JsonValue::Array(vec![JsonValue::object(vec![("cmd", JsonValue::Uint(0))])]),
        ),
    ]);
    let zkr_dig = layout.put_replay_slice(&zkr_slice).unwrap();
    let zkr_err = replay_slice(
        &layout,
        &zkr_dig.to_hex(),
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .expect_err("binary executing Zkr hardware `seed` must fail deterministic replay");
    assert!(
        zkr_err.contains("Zkr") || zkr_err.contains("seed"),
        "got: {zkr_err}"
    );

    // 3. Unified retention bounds from `runs/*.json` `telemetry_config` AND `.tmp` accounting/pruning!
    layout
        .write_run_manifest(
            "run_cfg",
            &JsonValue::object(vec![
                ("run_id", JsonValue::from("run_cfg")),
                (
                    "telemetry_config",
                    JsonValue::object(vec![
                        ("retention_secs", JsonValue::Uint(300)),
                        ("max_size_bytes", JsonValue::Uint(4096)),
                    ]),
                ),
            ]),
        )
        .unwrap();
    let eff = layout.effective_retention_config(None, None).unwrap();
    assert_eq!(eff.retention_secs, 300);
    assert_eq!(eff.max_size_bytes, 4096);
    let eff_override = layout
        .effective_retention_config(Some(900), Some(8192))
        .unwrap();
    assert_eq!(eff_override.retention_secs, 900);
    assert_eq!(eff_override.max_size_bytes, 8192);

    // Plant orphan `.tmp` files -> `disk_usage()` MUST count them and `prune()` MUST evict them first!
    let tmp_root = tel_dir.join("metrics.zst.tmp");
    let tmp_replays = tel_dir.join("replays").join("orphan.tmp");
    fs::write(&tmp_root, vec![b'x'; 2048]).unwrap();
    fs::write(&tmp_replays, vec![b'y'; 2048]).unwrap();
    let usage_before = layout.disk_usage().unwrap();
    assert!(
        usage_before.total_bytes >= 4096,
        "disk_usage must account for orphan .tmp files (got {})",
        usage_before.total_bytes
    );
    let prune_rep = layout
        .prune(
            TelemetryRetentionConfig {
                retention_secs: 86_400,
                max_size_bytes: 2048,
            },
            wrela_obs::current_unix_secs(),
            false,
        )
        .unwrap();
    assert!(
        !tmp_root.exists() && !tmp_replays.exists(),
        "prune must evict orphan .tmp files when over max_size_bytes"
    );
    assert!(prune_rep.bytes_before.saturating_sub(prune_rep.bytes_after) >= 4096);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn e2e_live_wrela_serve_to_wrela_obs_full_pipeline_with_secrets_events_replay_digest() {
    const SENTINEL_SEC: u64 = 0xCAFE_BABE_1234_9999;

    let dir = temp_dir("e2e_live_serve_obs_full");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(&cas_root);
    let repo_root = workspace_root();
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    let prod_checked = check_bytes(VAULT_V1_SPEC.as_bytes(), DEFAULTS).unwrap();
    let draft_checked = check_bytes(VAULT_DRAFT_SPEC.as_bytes(), DEFAULTS).unwrap();
    let _ = admit_binary(
        &cas,
        &prod_checked,
        VAULT_V1_SPEC.as_bytes(),
        &vault_words(true), // buggy withdraw rejects amt == bal
        kid,
        CostVec {
            alu: 24,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );
    let _ = admit_binary(
        &cas,
        &draft_checked,
        VAULT_DRAFT_SPEC.as_bytes(),
        &vault_words(false), // fixed withdraw accepts amt == bal
        kid,
        CostVec {
            alu: 20,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );

    let manifest = CapabilityManifest {
        allowed_effects: vec!["audit".to_string()],
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };

    // Run 1 (Primary v1 + Shadow v2, state_file + out_log + telemetry_dir)
    let tel_primary = dir.join("tel_primary");
    let state_file = dir.join("primary.state.json");
    let out_log = dir.join("primary.effects.ndjson");
    let events_file = dir.join("events.ndjson");
    fs::write(
        &events_file,
        "{\"handler\":\"deposit\",\"args\":[50],\"entropy_seed\":4242}\n\
         {\"handler\":\"withdraw\",\"args\":[150],\"entropy_seed\":4243}\n",
    )
    .unwrap();

    let opts_p = ServeOptions::from_config(ServeConfig {
        state_file: Some(state_file.clone()),
        init_state: Some(vec![100]),
        out_log: Some(out_log.clone()),
        telemetry_dir: Some(tel_primary.clone()),
        allow_budget_mismatch: false,
    })
    .with_shadow(
        ShadowTarget::new(draft_checked.clone())
            .with_id("shadow_draft")
            .with_init_state(vec![100]),
    )
    .with_telemetry_policy(TelemetryPolicy {
        retention_secs: 600,
        max_size_bytes: 8 * 1024 * 1024,
        replays: ReplayCapturePolicy::OnDivergenceOrReject,
        ..TelemetryPolicy::default()
    });
    let mut rt_p =
        ServeRuntime::load_with_options(prod_checked.clone(), manifest.clone(), &cas, kid, opts_p)
            .unwrap();
    let resps = rt_p.run_events_file(&events_file, None).unwrap();
    assert_eq!(resps.len(), 2);
    let _ = rt_p.flush_telemetry().unwrap();
    drop(rt_p);

    // Run 2 (Standalone v2 on the exact same events file for `compare_telemetry_runs`)
    let tel_shadow = dir.join("tel_shadow");
    let opts_s = ServeOptions::from_config(ServeConfig {
        state_file: None,
        init_state: Some(vec![100]),
        out_log: None,
        telemetry_dir: Some(tel_shadow.clone()),
        allow_budget_mismatch: false,
    });
    let mut rt_s =
        ServeRuntime::load_with_options(draft_checked.clone(), manifest, &cas, kid, opts_s)
            .unwrap();
    let _ = rt_s.run_events_file(&events_file, None).unwrap();
    let _ = rt_s.flush_telemetry().unwrap();
    drop(rt_s);

    // Verify EVERY wrela-obs subcommand against live wrela-serve output!
    let layout_p = TelemetryLayout::validated(&tel_primary, &cas_root).unwrap();
    let layout_s = TelemetryLayout::validated(&tel_shadow, &cas_root).unwrap();

    // 1. `obs top` + unified retention config from `runs/*.json`!
    let eff_cfg = layout_p.effective_retention_config(None, None).unwrap();
    assert_eq!(eff_cfg.retention_secs, 600);
    assert_eq!(eff_cfg.max_size_bytes, 8 * 1024 * 1024);
    let top = compute_top_report(&layout_p, eff_cfg).unwrap();
    assert_eq!(top.totals.ok_count, 1);
    assert_eq!(top.totals.reject_count, 1);

    // 2. `obs diffs`: `shadow_diffs.zst` carries REAL non-empty `replay_digest` pointers!
    let diffs = layout_p.read_shadow_diffs_ndjson().unwrap();
    let sc_diffs = build_shadow_scorecard(&diffs, Some("shadow_draft")).unwrap();
    assert_eq!(sc_diffs.total_events_compared, 2);
    assert_eq!(sc_diffs.total_divergent_events, 1);
    assert_eq!(sc_diffs.decision_divergences, 1);
    assert!(
        !sc_diffs.shadows[0].replay_digests.is_empty(),
        "shadow_diffs.zst MUST carry real non-empty replay_digest pointers for `wrela obs diffs`!"
    );

    // 3. `obs replay` using the EXACT `replay_digest` extracted from `shadow_diffs.zst`!
    let diff_replay_hex = &sc_diffs.shadows[0].replay_digests[0];
    let rep = replay_slice(
        &layout_p,
        diff_replay_hex,
        &repo_root,
        &cas,
        &ReplayOptions::default(),
    )
    .unwrap();
    assert!(rep.verified_sha256);
    assert!(
        rep.to_json()
            .req_object("dst_replay")
            .unwrap()
            .req_bool("verified")
            .unwrap()
    );

    // 4. `obs diff-shadow --primary-run --shadow-run` reads live `events.zst` (non-vacuous!)
    let run_cmp = compare_telemetry_runs(&layout_p, &layout_s).unwrap();
    assert_eq!(run_cmp.total_events_compared, 2);
    assert_eq!(run_cmp.total_divergent_events, 1);
    assert_eq!(run_cmp.decision_divergences, 1);

    // 5. `obs feed` default ephemeral returns complete `"bundle"` in JSON and cleans `.scratch`!
    let feed = export_obs_feed(&layout_p, &dir, &cas, &FeedExportOptions::default()).unwrap();
    assert!(feed.ephemeral_scratch);
    assert!(!feed.export_dir.exists());
    assert!(feed.to_json().req_object("bundle").is_ok());
    assert!(
        !feed
            .to_json()
            .to_pretty_string()
            .contains(&SENTINEL_SEC.to_string())
    );

    let _ = fs::remove_dir_all(&dir);
}
