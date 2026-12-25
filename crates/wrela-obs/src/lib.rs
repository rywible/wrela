#![forbid(unsafe_code)]

//! Non-TCB Built-In Content-Addressed Observability & Shadow Diffing Engine (`wrela obs` / `wrela diff-shadow`).
//!
//! Strictly excluded from `kernel_id` (`crates/wrela-obs/`).
//! Owns the bounded runtime telemetry directory layout (default `.wrela-runtime/telemetry/`,
//! strictly rejected if overlapping `.cas/`):
//! - `runs/<run_id>.json`      — `(kernel_id, primary & shadow BehaviorIds, DeployIds, bin_hashes)`
//! - `metrics.zst`             — zstd-compressed (or plain) NDJSON per-handler metrics & `CostBound` headroom
//! - `shadow_diffs.zst`        — zstd-compressed (or plain) NDJSON Primary vs. Shadow structured diffs
//! - `replays/<sha256>[.json]` — content-addressed SHA-256 verified deterministic replay slices
//!
//! Subcommands:
//! - `wrela obs top`
//! - `wrela obs diffs` & `wrela diff-shadow` (`cmd_diff_shadow`)
//! - `wrela obs replay <sha256>`
//! - `wrela obs feed`
//! - `wrela obs prune`

pub mod diff;
pub mod feed;
pub mod replay;
pub mod storage;
pub mod top;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use wrela_gate::cas::CasStore;
use wrela_gate::json::JsonValue;
use wrela_serve::DEFAULT_TELEMETRY_DIR;
use wrela_spec::Digest;

pub use diff::{
    CapturedEffect, CapturedRunEvent, CostVecDeltaSummary, CriticScoreSummary,
    LatencyDeltaSummary, ShadowPairScorecard, ShadowScorecard, build_shadow_scorecard,
    cmd_diff_shadow, compare_captured_files, compare_captured_streams,
    compare_live_specs_on_events, compare_telemetry_runs,
};
pub use feed::{
    DEFAULT_RESERVED_HELD_OUT_SEEDS, FeedExportOptions, FeedExportReport, HeldOutSeedAction,
    HeldOutSeedPolicy, RESERVED_HELD_OUT_SEED_RANGE, export_obs_feed,
};
pub use replay::{
    MAX_REPLAY_DST_STEPS, REPLAY_TRACE_DOMAIN, RecordedStepOutcome, ReplayComparison, ReplayEvent,
    ReplayOptions, ReplayReport, ReplayRunResult, ReplaySlice, ReplayStepDiff, ReplayStepResult,
    compare_replay_runs, execute_verified_replay, execute_verified_replay_with_overrides,
    replay_slice,
};
pub use storage::{
    DEFAULT_MAX_SIZE_BYTES, DEFAULT_RETENTION_SECS, PruneReport, REDACTED_MARKER,
    REDACTED_SECRET_MARKER, TelemetryDiskUsage, TelemetryLayout, TelemetryRetentionConfig,
    current_unix_secs, find_unredacted_secret_leaks, format_bps_pct, format_bytes_human,
    is_redacted_marker, is_secret_key, parse_u64_csv, parse_u64_token, percentile_nearest_rank,
    read_ndjson_file, scrub_and_verify_secrets, scrub_secret_fields, verify_no_unredacted_secrets,
    write_zst_ndjson_file,
};
pub use top::{
    CostHeadroomSummary, HandlerMetricsSummary, LatencyStats, TopReport, build_top_from_records,
    compute_top_report,
};

/// Prints usage for `wrela obs`.
pub fn obs_usage() -> &'static str {
    "\
wrela obs — Built-in content-addressed telemetry, shadow diffing, and deterministic replay

USAGE:
  wrela obs <top|diffs|diff-shadow|replay|feed|prune> [OPTIONS]

SUBCOMMANDS:
  top [--telemetry-dir <dir>] [--max-size-bytes <size>] [--retention-secs <dur>]
      [--cas <dir>] [--root <dir>] [--json]
      Aggregate runs/*.json + metrics.zst: per-handler ok/reject, p50/p95/p99 latency,
      fsync overhead, CostVec vs. CostBound headroom, effect rates, and disk usage vs. cap.
  diffs [--telemetry-dir <dir>] [--shadow <id>]
      [--primary-run <dir|file> --shadow-run <dir|file>]
      [--primary-spec <spec.wrela> --shadow-spec <spec.wrela> --events <events.ndjson>]
      [--init-state <csv>] [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Build a structured Primary vs. Shadow scorecard across decisions, replies, EffectRecord
      sequences, scrubbed state, p50/p99 latency deltas, CostVec deltas, and [CRITIC] scores.
  diff-shadow [same options as diffs]
      Alias for `wrela diff-shadow` live/offline Primary vs. Shadow scorecard comparison.
  replay <sha256_or_prefix> [--spec <alt.wrela>] [--primary-spec <orig.wrela>]
      [--receipt <sha256>] [--secret-override <idx=u64>] [--verify-only] [--allow-budget-mismatch]
      [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Verify SHA-256 integrity of replays/<sha256>[.json] and replay deterministically against
      the verified RV64IM binary in .cas/ (and optionally side-by-side against --spec <alt.wrela>).
  feed [--out <dir> | --scratch-dir <dir>] [--keep-scratch] [--held-out-seeds <csv>]
      [--strip-held-out] [--only-divergences] [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Export scrubbed, held-out-isolated divergence & replay fixtures to --out or ephemeral .scratch/.
  prune [--retention-secs <dur>] [--max-size-bytes <size>] [--dry-run]
      [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Enforce TelemetryRetentionConfig (TTL + hard disk size cap) on --telemetry-dir."
}

pub(crate) struct ObsFlags {
    pub(crate) positionals: Vec<String>,
    values: BTreeMap<String, String>,
    multi_values: BTreeMap<String, Vec<String>>,
    bools: BTreeMap<String, bool>,
}

impl ObsFlags {
    pub(crate) fn parse(
        args: &[String],
        value_flags: &[&str],
        bool_flags: &[&str],
    ) -> Result<Self, String> {
        let mut positionals = Vec::new();
        let mut values = BTreeMap::new();
        let mut multi_values: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut bools = BTreeMap::new();
        let mut i = 0usize;
        while i < args.len() {
            let arg = &args[i];
            if let Some(eq_idx) = arg.find('=')
                && arg.starts_with("--")
            {
                let flag = &arg[..eq_idx];
                let val = &arg[eq_idx + 1..];
                if value_flags.contains(&flag) {
                    values.insert(flag.to_string(), val.to_string());
                    multi_values
                        .entry(flag.to_string())
                        .or_default()
                        .push(val.to_string());
                    i += 1;
                    continue;
                }
                return Err(format!("unknown flag '{flag}'"));
            }
            if bool_flags.contains(&arg.as_str()) {
                bools.insert(arg.clone(), true);
                i += 1;
                continue;
            }
            if value_flags.contains(&arg.as_str()) {
                let Some(val) = args.get(i + 1) else {
                    return Err(format!("flag '{arg}' requires a value"));
                };
                values.insert(arg.clone(), val.clone());
                multi_values
                    .entry(arg.clone())
                    .or_default()
                    .push(val.clone());
                i += 2;
                continue;
            }
            if arg.starts_with("--") {
                return Err(format!("unknown flag '{arg}'"));
            }
            positionals.push(arg.clone());
            i += 1;
        }
        Ok(Self {
            positionals,
            values,
            multi_values,
            bools,
        })
    }

    pub(crate) fn flag_str(&self, k: &str) -> Option<&str> {
        self.values.get(k).map(String::as_str)
    }

    pub(crate) fn flag_strs(&self, k: &str) -> &[String] {
        self.multi_values.get(k).map_or(&[], Vec::as_slice)
    }

    pub(crate) fn flag_bool(&self, k: &str) -> bool {
        self.bools.get(k).copied().unwrap_or(false)
    }
}

fn resolve_layout(
    f: &ObsFlags,
    repo_root: &Path,
    cas: &CasStore,
) -> Result<TelemetryLayout, String> {
    let dir = f
        .flag_str("--telemetry-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root.join(DEFAULT_TELEMETRY_DIR));
    TelemetryLayout::validated(dir, cas.root())
}

fn parse_retention_flags(f: &ObsFlags) -> Result<TelemetryRetentionConfig, String> {
    let mut cfg = TelemetryRetentionConfig::default();
    if let Some(raw) = f.flag_str("--retention-secs") {
        cfg.retention_secs = TelemetryRetentionConfig::parse_duration_secs(raw)?;
    }
    if let Some(raw) = f.flag_str("--max-size-bytes") {
        cfg.max_size_bytes = TelemetryRetentionConfig::parse_byte_size(raw)?;
    }
    Ok(cfg)
}

/// Dispatches `wrela obs <top|diffs|diff-shadow|replay|feed|prune>`.
pub fn run_obs_subcommand(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let Some(sub) = args.first().map(String::as_str) else {
        println!("{}", obs_usage());
        return Ok(());
    };
    if matches!(sub, "-h" | "--help" | "help") {
        println!("{}", obs_usage());
        return Ok(());
    }
    let rest = &args[1..];
    match sub {
        "top" => cmd_obs_top(rest, repo_root, cas),
        "diffs" => cmd_obs_diffs(rest, repo_root, cas),
        "diff-shadow" => cmd_diff_shadow(rest, repo_root, cas),
        "replay" => cmd_obs_replay(rest, repo_root, cas),
        "feed" => cmd_obs_feed(rest, repo_root, cas),
        "prune" => cmd_obs_prune(rest, repo_root, cas),
        other => Err(format!(
            "unknown `wrela obs` subcommand '{other}' (expected top, diffs, diff-shadow, replay, feed, or prune)"
        )),
    }
}

fn cmd_obs_top(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(
        args,
        &[
            "--telemetry-dir",
            "--max-size-bytes",
            "--retention-secs",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    let layout = resolve_layout(&f, repo_root, cas)?;
    let retention = parse_retention_flags(&f)?;
    let report = compute_top_report(&layout, retention)?;

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        print!("{}", report.format_table());
    }
    Ok(())
}

fn cmd_obs_diffs(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(
        args,
        &[
            "--telemetry-dir",
            "--shadow",
            "--primary-run",
            "--shadow-run",
            "--primary-spec",
            "--shadow-spec",
            "--events",
            "--init-state",
            "--cas",
            "--root",
        ],
        &["--allow-budget-mismatch", "--json"],
    )?;

    if f.flag_str("--primary-run").is_some()
        || f.flag_str("--shadow-run").is_some()
        || f.flag_str("--primary-spec").is_some()
        || f.flag_str("--shadow-spec").is_some()
    {
        return cmd_diff_shadow(args, repo_root, cas);
    }

    let layout = resolve_layout(&f, repo_root, cas)?;
    let diffs = layout.read_shadow_diffs_ndjson()?;
    let scrubbed_diffs: Vec<JsonValue> = diffs.iter().map(scrub_secret_fields).collect();
    let scorecard = build_shadow_scorecard(&scrubbed_diffs, f.flag_str("--shadow"))?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("command", JsonValue::from("diffs")),
            (
                "telemetry_dir",
                JsonValue::Str(layout.root().display().to_string()),
            ),
            ("diff_count", JsonValue::from(scrubbed_diffs.len())),
            ("scorecard", scorecard.to_json()),
            ("diffs", JsonValue::Array(scrubbed_diffs)),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        print!("{}", scorecard.format_table());
    }
    Ok(())
}

struct ParsedSecretOverrides {
    state: BTreeMap<usize, u64>,
    args: BTreeMap<(usize, usize), u64>,
}

fn parse_secret_overrides(raw_flags: &[String]) -> Result<ParsedSecretOverrides, String> {
    let mut state_overrides = BTreeMap::new();
    let mut arg_overrides = BTreeMap::new();
    for raw in raw_flags {
        for entry in raw.split(',') {
            let trimmed = entry.trim();
            if trimmed.is_empty() {
                continue;
            }
            let Some((lhs, rhs)) = trimmed.split_once('=') else {
                return Err(format!(
                    "invalid --secret-override '{trimmed}' (expected <idx=u64> or arg:<event_idx>:<arg_idx>=<u64>)"
                ));
            };
            let val = parse_u64_token(rhs).map_err(|e| {
                format!("invalid value in --secret-override '{trimmed}': {e}")
            })?;
            let lhs_trim = lhs.trim();
            if let Some(arg_spec) = lhs_trim.strip_prefix("arg:") {
                let (ev_idx, arg_idx) = if let Some((ev_s, arg_s)) = arg_spec.split_once(':') {
                    let ev = ev_s.trim().parse::<usize>().map_err(|e| {
                        format!("invalid event index in --secret-override '{trimmed}': {e}")
                    })?;
                    let ai = arg_s.trim().parse::<usize>().map_err(|e| {
                        format!("invalid arg index in --secret-override '{trimmed}': {e}")
                    })?;
                    (ev, ai)
                } else {
                    let ai = arg_spec.trim().parse::<usize>().map_err(|e| {
                        format!("invalid arg index in --secret-override '{trimmed}': {e}")
                    })?;
                    (0usize, ai)
                };
                if arg_idx >= 3 {
                    return Err(format!(
                        "invalid arg index {arg_idx} in --secret-override '{trimmed}' (must be 0, 1, or 2)"
                    ));
                }
                arg_overrides.insert((ev_idx, arg_idx), val);
            } else {
                let idx = lhs_trim.parse::<usize>().map_err(|e| {
                    format!("invalid word index in --secret-override '{trimmed}': {e}")
                })?;
                state_overrides.insert(idx, val);
            }
        }
    }
    Ok(ParsedSecretOverrides {
        state: state_overrides,
        args: arg_overrides,
    })
}

fn cmd_obs_replay(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(
        args,
        &[
            "--spec",
            "--primary-spec",
            "--receipt",
            "--secret-override",
            "--telemetry-dir",
            "--cas",
            "--root",
        ],
        &["--allow-budget-mismatch", "--verify-only", "--json"],
    )?;
    let hash_arg = f.positionals.first().ok_or_else(|| {
        "usage: wrela obs replay <sha256_or_prefix> [--spec <alt.wrela>] [--secret-override <idx=u64>] [--telemetry-dir <dir>] [--json]"
            .to_string()
    })?;
    let layout = resolve_layout(&f, repo_root, cas)?;
    let receipt_override = f
        .flag_str("--receipt")
        .map(|h| Digest::from_hex(h).map_err(|e| format!("invalid --receipt digest: {e}")))
        .transpose()?;
    let overrides = parse_secret_overrides(f.flag_strs("--secret-override"))?;
    let opts = ReplayOptions {
        spec_path: f.flag_str("--spec").map(PathBuf::from),
        primary_spec_path: f.flag_str("--primary-spec").map(PathBuf::from),
        receipt_override,
        kernel_id_override: None,
        allow_budget_mismatch: f.flag_bool("--allow-budget-mismatch"),
        verify_only: f.flag_bool("--verify-only"),
        secret_overrides: overrides.state,
        arg_secret_overrides: overrides.args,
    };
    let report = replay_slice(&layout, hash_arg, repo_root, cas, &opts)?;

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        print!("{}", report.format_human());
    }
    Ok(())
}

fn cmd_obs_feed(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(
        args,
        &[
            "--out",
            "--scratch-dir",
            "--held-out-seeds",
            "--telemetry-dir",
            "--cas",
            "--root",
        ],
        &["--keep-scratch", "--strip-held-out", "--only-divergences", "--json"],
    )?;
    let layout = resolve_layout(&f, repo_root, cas)?;

    let mut policy = HeldOutSeedPolicy::default();
    if let Some(raw_seeds) = f.flag_str("--held-out-seeds") {
        let extra = parse_u64_csv(raw_seeds)?;
        policy = policy.with_extra_seeds(extra);
    }
    if f.flag_bool("--strip-held-out") {
        policy = policy.with_action(HeldOutSeedAction::Strip);
    }

    let opts = FeedExportOptions {
        out_dir: f.flag_str("--out").map(PathBuf::from),
        scratch_dir: f.flag_str("--scratch-dir").map(PathBuf::from),
        keep_scratch: f.flag_bool("--keep-scratch"),
        policy,
        only_divergences: f.flag_bool("--only-divergences"),
    };
    let report = export_obs_feed(&layout, repo_root, cas, &opts)?;

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        println!(
            "Exported scrubbed obs feed (held_out_isolated={}, stripped_diffs={}, stripped_replays={}): {} diff(s), {} replay slice(s) -> {}{}",
            report.held_out_isolated,
            report.stripped_held_out_diffs,
            report.stripped_held_out_replays,
            report.diff_count,
            report.replay_count,
            report.bundle_path.display(),
            if report.ephemeral_scratch {
                " (ephemeral .scratch cleaned on exit)"
            } else {
                ""
            }
        );
    }
    Ok(())
}

fn cmd_obs_prune(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(
        args,
        &[
            "--retention-secs",
            "--max-size-bytes",
            "--telemetry-dir",
            "--cas",
            "--root",
        ],
        &["--dry-run", "--json"],
    )?;
    let layout = resolve_layout(&f, repo_root, cas)?;
    let retention = parse_retention_flags(&f)?;
    let report = layout.prune_now(retention, f.flag_bool("--dry-run"))?;

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        println!("{}", report.format_summary());
    }
    Ok(())
}
