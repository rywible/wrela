use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_gate::cas::CasStore;
use wrela_gate::json::{JsonValue, parse_json};
use wrela_gate::zstd_codec::is_zstd_bytes;
use wrela_obs::{TelemetryLayout, run_obs_subcommand, scrub_secret_fields};

static OBS_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let seq = OBS_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_obs_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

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
    assert!(is_zstd_bytes(&raw_metrics), "metrics.zst must be zstd-compressed");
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
    assert!(is_zstd_bytes(&fs::read(layout.shadow_diffs_path()).unwrap()));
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

    // `obs feed --out <dir>` writes scrubbed `feed.json` (secrets redacted!).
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
