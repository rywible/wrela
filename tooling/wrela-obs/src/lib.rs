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

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::Duration;

use wrela_admit::cas::CasStore;
use wrela_admit::json::JsonValue;
use wrela_sidecars::DEFAULT_TELEMETRY_DIR;
use wrela_spec::Digest;

/// Default refresh interval for `wrela obs top --watch` (1 second).
pub const DEFAULT_WATCH_INTERVAL_MS: u64 = 1_000;
/// Minimum allowed refresh interval for `wrela obs top --watch` (25 ms).
pub const MIN_WATCH_INTERVAL_MS: u64 = 25;

pub use diff::{
    CapturedEffect, CapturedRunEvent, CostVecDeltaSummary, CriticScoreSummary, LatencyDeltaSummary,
    ShadowPairScorecard, ShadowScorecard, build_shadow_scorecard, cmd_diff_shadow,
    compare_captured_files, compare_captured_streams, compare_live_specs_on_events,
    compare_live_specs_on_events_with_secret_fields, compare_telemetry_runs,
};
pub use feed::{
    DEFAULT_DERIVED_PROCGEN_SEED_COUNT, DEFAULT_RESERVED_HELD_OUT_SEEDS, FeedExportOptions,
    FeedExportReport, HeldOutSeedAction, HeldOutSeedPolicy, RESERVED_HELD_OUT_SEED_RANGE,
    derive_procgen_held_out_seeds, export_obs_feed,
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
    current_unix_secs, find_unredacted_secret_index_leaks, find_unredacted_secret_leaks,
    format_bps_pct, format_bytes_human, is_redacted_marker, is_secret_key, parse_u64_csv,
    parse_u64_token, percentile_nearest_rank, read_ndjson_file, scrub_and_verify_secrets,
    scrub_secret_fields, verify_no_unredacted_secret_indices, verify_no_unredacted_secrets,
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
      [--watch] [--interval-ms <ms>] [--watch-iterations <n>]
      [--cas <dir>] [--root <dir>] [--json]
      Aggregate runs/*.json + metrics.zst: per-handler ok/reject, full-stream p50/p95/p99
      latency, fsync overhead, per-run CostVec vs. CostBound headroom, effect rates, and disk usage.
  diffs [--telemetry-dir <dir>] [--shadow <id>]
      [--primary-run <dir|file> --shadow-run <dir|file>]
      [--primary-spec <spec.wrela> --shadow-spec <spec.wrela> --events <events.ndjson>]
      [--init-state <csv>] [--secret-fields <idx_csv>] [--allow-budget-mismatch]
      [--cas <dir>] [--root <dir>] [--json]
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
      [--held-out-seed-range <lo..hi>] [--held-out-procgen-base <seed[:count]>]
      [--secret-fields <idx_csv>] [--strip-held-out] [--only-divergences]
      [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Export scrubbed, held-out-isolated divergence & replay fixtures to --out or ephemeral .scratch/.
      When --out is omitted with --json, the complete serialized \"bundle\" is included in JSON output.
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

fn parse_retention_flags(
    f: &ObsFlags,
    layout: &TelemetryLayout,
) -> Result<TelemetryRetentionConfig, String> {
    let retention_override = f
        .flag_str("--retention-secs")
        .map(TelemetryRetentionConfig::parse_duration_secs)
        .transpose()?;
    let max_size_override = f
        .flag_str("--max-size-bytes")
        .map(TelemetryRetentionConfig::parse_byte_size)
        .transpose()?;
    layout.effective_retention_config(retention_override, max_size_override)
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
            "--interval-ms",
            "--watch-iterations",
            "--cas",
            "--root",
        ],
        &["--watch", "--json"],
    )?;
    let layout = resolve_layout(&f, repo_root, cas)?;
    let retention = parse_retention_flags(&f, &layout)?;

    let interval_ms = match f.flag_str("--interval-ms") {
        Some(raw) => {
            let parsed = raw
                .trim()
                .parse::<u64>()
                .map_err(|e| format!("invalid --interval-ms '{raw}': {e}"))?;
            if parsed < MIN_WATCH_INTERVAL_MS {
                return Err(format!(
                    "--interval-ms must be at least {MIN_WATCH_INTERVAL_MS} ms (got {parsed})"
                ));
            }
            parsed
        }
        None => DEFAULT_WATCH_INTERVAL_MS,
    };
    let watch_iterations = match f.flag_str("--watch-iterations") {
        Some(raw) => {
            let parsed = raw
                .trim()
                .parse::<u64>()
                .map_err(|e| format!("invalid --watch-iterations '{raw}': {e}"))?;
            if parsed == 0 {
                return Err("--watch-iterations must be >= 1".to_string());
            }
            Some(parsed)
        }
        None => None,
    };
    let watch = f.flag_bool("--watch") || f.flag_str("--interval-ms").is_some();

    let emit_once = |iteration: u64, is_watch: bool| -> Result<(), String> {
        let report = compute_top_report(&layout, retention)?;
        if f.flag_bool("--json") {
            if is_watch {
                // Emit one compact NDJSON object per watch tick so callers can stream updates.
                println!("{}", report.to_json().to_compact_string());
            } else {
                println!("{}", report.to_json().to_pretty_string());
            }
        } else {
            if is_watch && iteration > 0 {
                println!("---");
            }
            print!("{}", report.format_table());
        }
        let _ = std::io::stdout().flush();
        Ok(())
    };

    if !watch {
        return emit_once(0, false);
    }

    let max_iters = watch_iterations.unwrap_or(u64::MAX);
    for iter in 0..max_iters {
        emit_once(iter, true)?;
        if iter + 1 >= max_iters {
            break;
        }
        thread::sleep(Duration::from_millis(interval_ms));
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
            "--secret-fields",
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
            let val = parse_u64_token(rhs)
                .map_err(|e| format!("invalid value in --secret-override '{trimmed}': {e}"))?;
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

fn parse_seed_range(raw: &str) -> Result<(u64, u64), String> {
    let s = raw.trim();
    let (lhs, rhs) = if let Some(pair) = s.split_once("..=") {
        pair
    } else if let Some(pair) = s.split_once("..") {
        pair
    } else if let Some(pair) = s.split_once('-') {
        pair
    } else {
        return Err(format!(
            "invalid --held-out-seed-range '{raw}' (expected <lo>..<hi> or <lo>..=<hi>)"
        ));
    };
    let lo = parse_u64_token(lhs)
        .map_err(|e| format!("invalid lower bound in --held-out-seed-range '{raw}': {e}"))?;
    let hi = parse_u64_token(rhs)
        .map_err(|e| format!("invalid upper bound in --held-out-seed-range '{raw}': {e}"))?;
    Ok((lo, hi))
}

fn parse_procgen_base_spec(raw: &str) -> Result<(u64, usize), String> {
    let s = raw.trim();
    let (base_s, count) = match s.split_once(':') {
        Some((b, c)) => {
            let cnt = c
                .trim()
                .parse::<usize>()
                .map_err(|e| format!("invalid count in --held-out-procgen-base '{raw}': {e}"))?;
            if cnt == 0 {
                return Err(format!(
                    "--held-out-procgen-base '{raw}' count must be >= 1"
                ));
            }
            (b, cnt)
        }
        None => (s, DEFAULT_DERIVED_PROCGEN_SEED_COUNT),
    };
    let base = parse_u64_token(base_s)
        .map_err(|e| format!("invalid seed in --held-out-procgen-base '{raw}': {e}"))?;
    Ok((base, count))
}

fn parse_usize_csv(raw: &str) -> Result<BTreeSet<usize>, String> {
    let mut out = BTreeSet::new();
    for tok in raw.split(',') {
        let trimmed = tok.trim();
        if trimmed.is_empty() {
            continue;
        }
        let idx = trimmed
            .parse::<usize>()
            .map_err(|e| format!("invalid secret word index '{trimmed}': {e}"))?;
        out.insert(idx);
    }
    Ok(out)
}

fn cmd_obs_feed(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(
        args,
        &[
            "--out",
            "--scratch-dir",
            "--held-out-seeds",
            "--held-out-seed-range",
            "--held-out-procgen-base",
            "--secret-fields",
            "--telemetry-dir",
            "--cas",
            "--root",
        ],
        &[
            "--keep-scratch",
            "--strip-held-out",
            "--only-divergences",
            "--json",
        ],
    )?;
    let layout = resolve_layout(&f, repo_root, cas)?;

    let mut policy = HeldOutSeedPolicy::from_env_and_defaults();
    for raw_seeds in f.flag_strs("--held-out-seeds") {
        let extra = parse_u64_csv(raw_seeds)?;
        policy = policy.with_extra_seeds(extra);
    }
    for raw_range in f.flag_strs("--held-out-seed-range") {
        let (lo, hi) = parse_seed_range(raw_range)?;
        policy = policy.with_extra_range(lo, hi);
    }
    for raw_base in f.flag_strs("--held-out-procgen-base") {
        let (base, count) = parse_procgen_base_spec(raw_base)?;
        policy = policy.with_procgen_base_seed(base, count);
    }
    if f.flag_bool("--strip-held-out") {
        policy = policy.with_action(HeldOutSeedAction::Strip);
    }

    let mut extra_secret_word_indices = BTreeSet::new();
    for raw_sf in f.flag_strs("--secret-fields") {
        extra_secret_word_indices.extend(parse_usize_csv(raw_sf)?);
    }

    let opts = FeedExportOptions {
        out_dir: f.flag_str("--out").map(PathBuf::from),
        scratch_dir: f.flag_str("--scratch-dir").map(PathBuf::from),
        keep_scratch: f.flag_bool("--keep-scratch"),
        policy,
        only_divergences: f.flag_bool("--only-divergences"),
        extra_secret_word_indices,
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
    let retention = parse_retention_flags(&f, &layout)?;
    let report = layout.prune_now(retention, f.flag_bool("--dry-run"))?;

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        println!("{}", report.format_summary());
    }
    Ok(())
}
