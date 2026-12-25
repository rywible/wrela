#![forbid(unsafe_code)]

//! Non-TCB Observability & Replay library (`wrela obs`).
//!
//! Strictly excluded from `kernel_id` (`crates/wrela-obs/`).
//! Owns the bounded runtime telemetry directory layout (default `.wrela-runtime/telemetry/`,
//! strictly rejected if overlapping `.cas/`):
//! - `runs/<run_id>.json` — `(kernel_id, primary & shadow BehaviorIds, DeployIds, bin_hashes)`
//! - `metrics.zst`        — zstd-compressed NDJSON per-handler metrics & `CostBound` headroom
//! - `shadow_diffs.zst`   — zstd-compressed NDJSON Primary vs. Shadow structured diffs
//! - `replays/<sha256>`   — content-addressed deterministic replay slices
//!
//! Also provides initial `wrela obs <top|diffs|replay|feed>` subcommand dispatch.

use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use wrela_dst::{DstConfig, run_dst};
use wrela_gate::cas::{CasStore, atomic_write};
use wrela_gate::json::{JsonValue, parse_json};
use wrela_gate::kernel_id::kernel_identity_digest;
use wrela_gate::scratch::{TempDirGuard, reject_path_overlapping_cas};
use wrela_gate::zstd_codec::{maybe_decompress_zstd, zstd_compress};
use wrela_serve::DEFAULT_TELEMETRY_DIR;
use wrela_spec::{Digest, check_bytes, sha256};

/// Telemetry directory layout handle for `--telemetry-dir` (strictly outside `.cas/`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TelemetryLayout {
    root: PathBuf,
}

impl TelemetryLayout {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    /// Constructs a `TelemetryLayout` strictly validated not to overlap `cas_root` or be a symlink.
    pub fn validated(root: impl Into<PathBuf>, cas_root: &Path) -> Result<Self, String> {
        let root_pb = root.into();
        if root_pb.as_os_str().is_empty() {
            return Err("invalid empty --telemetry-dir path".to_string());
        }
        match fs::symlink_metadata(&root_pb) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "refusing symlink for --telemetry-dir {}",
                        root_pb.display()
                    ));
                }
                if !meta.file_type().is_dir() {
                    return Err(format!(
                        "refusing non-directory path for --telemetry-dir {}",
                        root_pb.display()
                    ));
                }
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => {
                return Err(format!(
                    "failed to inspect --telemetry-dir {}: {e}",
                    root_pb.display()
                ));
            }
        }
        let _ = reject_path_overlapping_cas(&root_pb, "--telemetry-dir", cas_root, true)?;
        Ok(Self { root: root_pb })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn runs_dir(&self) -> PathBuf {
        self.root.join("runs")
    }

    pub fn metrics_path(&self) -> PathBuf {
        self.root.join("metrics.zst")
    }

    pub fn shadow_diffs_path(&self) -> PathBuf {
        self.root.join("shadow_diffs.zst")
    }

    pub fn replays_dir(&self) -> PathBuf {
        self.root.join("replays")
    }

    pub fn replay_path(&self, digest: Digest) -> PathBuf {
        self.replays_dir().join(digest.to_hex())
    }

    /// Creates the canonical telemetry subdirectories (`runs/`, `replays/`).
    pub fn ensure_layout(&self) -> Result<(), String> {
        for dir in [self.runs_dir(), self.replays_dir()] {
            fs::create_dir_all(&dir).map_err(|e| {
                format!(
                    "failed to create telemetry directory {}: {e}",
                    dir.display()
                )
            })?;
        }
        Ok(())
    }

    /// Atomically writes one run manifest at `runs/<run_id>.json`.
    pub fn write_run_manifest(&self, run_id: &str, manifest: &JsonValue) -> Result<PathBuf, String> {
        if run_id.is_empty()
            || run_id.contains('/')
            || run_id.contains('\\')
            || run_id.contains("..")
        {
            return Err(format!("invalid run_id '{run_id}'"));
        }
        self.ensure_layout()?;
        let path = self.runs_dir().join(format!("{run_id}.json"));
        atomic_write(&path, manifest.to_pretty_string().as_bytes())
            .map_err(|e| format!("failed to write run manifest {}: {e}", path.display()))?;
        Ok(path)
    }

    /// Lists and parses all run manifests under `runs/*.json` in deterministic sorted order.
    pub fn list_run_manifests(&self) -> Result<Vec<(String, JsonValue)>, String> {
        let dir = self.runs_dir();
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        let mut files = Vec::new();
        for entry_res in fs::read_dir(&dir)
            .map_err(|e| format!("failed to read telemetry runs dir {}: {e}", dir.display()))?
        {
            let entry = entry_res
                .map_err(|e| format!("failed to read telemetry runs entry: {e}"))?;
            let path = entry.path();
            if !path.is_file() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if let Some(stem) = name.strip_suffix(".json") {
                files.push((stem.to_string(), path));
            }
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));

        let mut out = Vec::with_capacity(files.len());
        for (run_id, path) in files {
            let text = fs::read_to_string(&path)
                .map_err(|e| format!("failed to read run manifest {}: {e}", path.display()))?;
            let val = parse_json(&text)
                .map_err(|e| format!("malformed run manifest {}: {e}", path.display()))?;
            out.push((run_id, val));
        }
        Ok(out)
    }

    /// Compresses `records` as NDJSON using `/usr/bin/zstd -q -3` and atomically writes `metrics.zst`.
    pub fn write_metrics_ndjson(&self, records: &[JsonValue]) -> Result<(), String> {
        write_zst_ndjson(&self.metrics_path(), records)
    }

    /// Reads and parses all NDJSON records from `metrics.zst` (returns empty vec if absent).
    pub fn read_metrics_ndjson(&self) -> Result<Vec<JsonValue>, String> {
        read_zst_ndjson(&self.metrics_path())
    }

    /// Compresses `records` as NDJSON using `/usr/bin/zstd -q -3` and atomically writes `shadow_diffs.zst`.
    pub fn write_shadow_diffs_ndjson(&self, records: &[JsonValue]) -> Result<(), String> {
        write_zst_ndjson(&self.shadow_diffs_path(), records)
    }

    /// Reads and parses all NDJSON records from `shadow_diffs.zst` (returns empty vec if absent).
    pub fn read_shadow_diffs_ndjson(&self) -> Result<Vec<JsonValue>, String> {
        read_zst_ndjson(&self.shadow_diffs_path())
    }

    /// Stores a content-addressed deterministic replay slice under `replays/<sha256>`.
    /// Automatically scrubs any field named `"secret"` before persisting.
    pub fn put_replay_slice(&self, slice: &JsonValue) -> Result<Digest, String> {
        self.ensure_layout()?;
        let scrubbed = scrub_secret_fields(slice);
        let bytes = scrubbed.to_canonical_string().into_bytes();
        let digest = sha256(&bytes);
        let path = self.replay_path(digest);
        atomic_write(&path, &bytes)
            .map_err(|e| format!("failed to write replay slice {}: {e}", path.display()))?;
        Ok(digest)
    }

    /// Reads and SHA-256 verifies a content-addressed replay slice from `replays/<sha256>`.
    pub fn get_replay_slice(&self, digest: Digest) -> Result<JsonValue, String> {
        let path = self.replay_path(digest);
        if !path.is_file() {
            return Err(format!(
                "replay slice {digest} not found at {}",
                path.display()
            ));
        }
        let bytes = fs::read(&path)
            .map_err(|e| format!("failed to read replay slice {}: {e}", path.display()))?;
        let actual = sha256(&bytes);
        if actual != digest {
            return Err(format!(
                "corrupt replay slice {}: expected SHA-256 {digest}, found {actual}",
                path.display()
            ));
        }
        let text = std::str::from_utf8(&bytes)
            .map_err(|e| format!("replay slice {digest} is not valid UTF-8: {e}"))?;
        parse_json(text).map_err(|e| format!("malformed replay slice {digest}: {e}"))
    }

    /// Lists all content-addressed replay slice digests under `replays/`.
    pub fn list_replay_digests(&self) -> Result<Vec<Digest>, String> {
        let dir = self.replays_dir();
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for entry_res in fs::read_dir(&dir)
            .map_err(|e| format!("failed to read replays dir {}: {e}", dir.display()))?
        {
            let entry = entry_res.map_err(|e| format!("failed to read replays entry: {e}"))?;
            let path = entry.path();
            if !path.is_file() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.ends_with(".tmp") {
                continue;
            }
            if let Ok(d) = Digest::from_hex(&name) {
                out.push(d);
            }
        }
        out.sort();
        Ok(out)
    }
}

/// Recursively redacts any JSON object key whose name marks a `secret`-graded or credential
/// field (`secret`, `secret_*`, `*_secret`, `password`, `*_password`, `token`, `*_token`,
/// `auth_*`) so secrets never leak into telemetry or exported feed bundles.
pub fn scrub_secret_fields(val: &JsonValue) -> JsonValue {
    match val {
        JsonValue::Array(items) => {
            JsonValue::Array(items.iter().map(scrub_secret_fields).collect())
        }
        JsonValue::Object(entries) => JsonValue::Object(
            entries
                .iter()
                .map(|(k, v)| {
                    let lower = k.to_ascii_lowercase();
                    let is_secret = lower == "secret"
                        || lower.starts_with("secret_")
                        || lower.ends_with("_secret")
                        || lower == "password"
                        || lower.ends_with("_password")
                        || lower == "token"
                        || lower.ends_with("_token")
                        || lower.starts_with("auth_");
                    if is_secret {
                        (k.clone(), JsonValue::from("[REDACTED]"))
                    } else {
                        (k.clone(), scrub_secret_fields(v))
                    }
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

fn write_zst_ndjson(path: &Path, records: &[JsonValue]) -> Result<(), String> {
    let mut raw = String::new();
    for rec in records {
        raw.push_str(&scrub_secret_fields(rec).to_canonical_string());
        raw.push('\n');
    }
    let compressed =
        zstd_compress(raw.as_bytes()).map_err(|e| format!("zstd compression failed: {e}"))?;
    atomic_write(path, &compressed)
        .map_err(|e| format!("failed to write {}: {e}", path.display()))
}

fn read_zst_ndjson(path: &Path) -> Result<Vec<JsonValue>, String> {
    if !path.is_file() {
        return Ok(Vec::new());
    }
    let raw_bytes = fs::read(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let decompressed = maybe_decompress_zstd(&raw_bytes)
        .map_err(|e| format!("failed to decompress {}: {e}", path.display()))?;
    let text = std::str::from_utf8(&decompressed)
        .map_err(|e| format!("{} is not valid UTF-8: {e}", path.display()))?;
    let mut out = Vec::new();
    for (idx, line) in text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = parse_json(trimmed).map_err(|e| {
            format!(
                "malformed NDJSON record in {} line {}: {e}",
                path.display(),
                idx + 1
            )
        })?;
        out.push(val);
    }
    Ok(out)
}

/// Prints usage for `wrela obs`.
pub fn obs_usage() -> &'static str {
    "\
wrela obs — Built-in telemetry & deterministic replay inspection

USAGE:
  wrela obs <top|diffs|replay|feed> [OPTIONS]

SUBCOMMANDS:
  top [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Summarize runs/, metrics.zst, and stored replay slices.
  diffs [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Display Primary vs. Shadow divergence records from shadow_diffs.zst.
  replay <sha256> [--spec <spec.wrela>] [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Verify a content-addressed replay slice from replays/<sha256> (and optionally replay via wrela-dst).
  feed [--out <dir> | --scratch-dir <dir>] [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Export scrubbed replay/divergence slices to --out or ephemeral .scratch/."
}

struct ObsFlags {
    positionals: Vec<String>,
    values: BTreeMap<String, String>,
    bools: BTreeMap<String, bool>,
}

impl ObsFlags {
    fn parse(args: &[String], value_flags: &[&str], bool_flags: &[&str]) -> Result<Self, String> {
        let mut positionals = Vec::new();
        let mut values = BTreeMap::new();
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
            bools,
        })
    }

    fn flag_str(&self, k: &str) -> Option<&str> {
        self.values.get(k).map(String::as_str)
    }

    fn flag_bool(&self, k: &str) -> bool {
        self.bools.get(k).copied().unwrap_or(false)
    }
}

fn resolve_layout(f: &ObsFlags, repo_root: &Path, cas: &CasStore) -> Result<TelemetryLayout, String> {
    let dir = f
        .flag_str("--telemetry-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root.join(DEFAULT_TELEMETRY_DIR));
    TelemetryLayout::validated(dir, cas.root())
}

/// Dispatches `wrela obs <top|diffs|replay|feed>`.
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
        "replay" => cmd_obs_replay(rest, repo_root, cas),
        "feed" => cmd_obs_feed(rest, repo_root, cas),
        other => Err(format!(
            "unknown `wrela obs` subcommand '{other}' (expected top, diffs, replay, or feed)"
        )),
    }
}

fn cmd_obs_top(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(args, &["--telemetry-dir", "--cas", "--root"], &["--json"])?;
    let layout = resolve_layout(&f, repo_root, cas)?;
    let runs = layout.list_run_manifests()?;
    let metrics = layout.read_metrics_ndjson()?;
    let diffs = layout.read_shadow_diffs_ndjson()?;
    let replays = layout.list_replay_digests()?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("command", JsonValue::from("top")),
            (
                "telemetry_dir",
                JsonValue::Str(layout.root().display().to_string()),
            ),
            ("run_count", JsonValue::from(runs.len())),
            ("metric_records", JsonValue::from(metrics.len())),
            ("shadow_diff_records", JsonValue::from(diffs.len())),
            ("replay_slices", JsonValue::from(replays.len())),
            (
                "runs",
                JsonValue::Array(
                    runs.into_iter()
                        .map(|(id, manifest)| {
                            JsonValue::object(vec![
                                ("run_id", JsonValue::Str(id)),
                                ("manifest", manifest),
                            ])
                        })
                        .collect(),
                ),
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Telemetry ({}): runs={} metrics={} shadow_diffs={} replays={}",
            layout.root().display(),
            runs.len(),
            metrics.len(),
            diffs.len(),
            replays.len()
        );
    }
    Ok(())
}

fn cmd_obs_diffs(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(args, &["--telemetry-dir", "--cas", "--root"], &["--json"])?;
    let layout = resolve_layout(&f, repo_root, cas)?;
    let diffs = layout.read_shadow_diffs_ndjson()?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("command", JsonValue::from("diffs")),
            (
                "telemetry_dir",
                JsonValue::Str(layout.root().display().to_string()),
            ),
            ("diff_count", JsonValue::from(diffs.len())),
            ("diffs", JsonValue::Array(diffs)),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Shadow diffs ({}): {} divergence record(s)",
            layout.shadow_diffs_path().display(),
            diffs.len()
        );
    }
    Ok(())
}

fn cmd_obs_replay(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(
        args,
        &["--spec", "--telemetry-dir", "--cas", "--root"],
        &["--allow-budget-mismatch", "--json"],
    )?;
    let hash_arg = f.positionals.first().ok_or_else(|| {
        "usage: wrela obs replay <sha256> [--spec <spec.wrela>] [--telemetry-dir <dir>] [--json]"
            .to_string()
    })?;
    let digest =
        Digest::from_hex(hash_arg).map_err(|e| format!("invalid replay slice sha256: {e}"))?;
    let layout = resolve_layout(&f, repo_root, cas)?;
    let slice = layout.get_replay_slice(digest)?;

    let dst_report = if let Some(spec_arg) = f.flag_str("--spec") {
        let defaults_bytes = fs::read(repo_root.join("wrela").join("defaults.wrela"))
            .map_err(|e| format!("failed to read wrela/defaults.wrela: {e}"))?;
        let spec_bytes = fs::read(spec_arg)
            .map_err(|e| format!("failed to read spec {spec_arg}: {e}"))?;
        let checked = check_bytes(&spec_bytes, &defaults_bytes)
            .map_err(|e| format!("spec check failed for {spec_arg}: {e}"))?;
        let kid = kernel_identity_digest(repo_root).map_err(|e| e.to_string())?;
        let seed = slice
            .get("entropy_seed")
            .and_then(JsonValue::as_u64)
            .or_else(|| slice.get("seed").and_then(JsonValue::as_u64))
            .unwrap_or(1);
        let steps = slice
            .get("steps")
            .and_then(JsonValue::as_u64)
            .map(|s| s.max(1) as usize)
            .unwrap_or(10);
        let init_state = slice
            .get("pre_state")
            .and_then(JsonValue::as_array)
            .map(|arr| {
                arr.iter()
                    .map(|v| {
                        v.as_u64()
                            .ok_or_else(|| "replay pre_state entries must be u64".to_string())
                    })
                    .collect::<Result<Vec<u64>, String>>()
            })
            .transpose()?;
        let cfg = DstConfig {
            seed,
            steps,
            init_state,
            allow_budget_mismatch: f.flag_bool("--allow-budget-mismatch"),
            ..DstConfig::default()
        };
        Some(run_dst(&checked, cas, kid, &cfg)?)
    } else {
        None
    };

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("command", JsonValue::from("replay")),
            ("replay_digest", JsonValue::Str(digest.to_hex())),
            ("verified_sha256", JsonValue::Bool(true)),
            ("slice", slice),
            (
                "dst_replay",
                match &dst_report {
                    Some(rep) => rep.to_json(),
                    None => JsonValue::Null,
                },
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else if let Some(rep) = dst_report {
        println!(
            "Replayed slice {} via wrela-dst on '{}': trace={}",
            digest, rep.spec_name, rep.trace_digest
        );
    } else {
        println!("Verified replay slice {digest} (SHA-256 intact)");
    }
    Ok(())
}

fn cmd_obs_feed(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = ObsFlags::parse(
        args,
        &["--out", "--scratch-dir", "--telemetry-dir", "--cas", "--root"],
        &["--json"],
    )?;
    let layout = resolve_layout(&f, repo_root, cas)?;
    let diffs = layout.read_shadow_diffs_ndjson()?;
    let replay_digests = layout.list_replay_digests()?;

    let mut replays = Vec::with_capacity(replay_digests.len());
    for dig in &replay_digests {
        let slice = layout.get_replay_slice(*dig)?;
        replays.push(JsonValue::object(vec![
            ("digest", JsonValue::Str(dig.to_hex())),
            ("slice", scrub_secret_fields(&slice)),
        ]));
    }
    let scrubbed_diffs: Vec<JsonValue> = diffs.iter().map(scrub_secret_fields).collect();
    let bundle = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("diffs", JsonValue::Array(scrubbed_diffs)),
        ("replays", JsonValue::Array(replays)),
    ]);

    let (export_dir, _scratch_guard, ephemeral) = if let Some(out_s) = f.flag_str("--out") {
        let out_pb = PathBuf::from(out_s);
        let _ = reject_path_overlapping_cas(&out_pb, "--out", cas.root(), true)?;
        fs::create_dir_all(&out_pb)
            .map_err(|e| format!("failed to create --out dir {}: {e}", out_pb.display()))?;
        (out_pb, None, false)
    } else {
        let scratch_root = f
            .flag_str("--scratch-dir")
            .map(PathBuf::from)
            .unwrap_or_else(|| repo_root.join(".scratch"));
        let guard = TempDirGuard::create_in_scratch(&scratch_root, "obs_feed", cas.root())?;
        let p = guard.path().to_path_buf();
        (p, Some(guard), true)
    };

    let bundle_path = export_dir.join("obs_feed.json");
    atomic_write(&bundle_path, bundle.to_pretty_string().as_bytes())
        .map_err(|e| format!("failed to write obs feed bundle {}: {e}", bundle_path.display()))?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("command", JsonValue::from("feed")),
            ("ephemeral_scratch", JsonValue::Bool(ephemeral)),
            ("bundle_path", JsonValue::Str(bundle_path.display().to_string())),
            ("diff_count", JsonValue::from(diffs.len())),
            ("replay_count", JsonValue::from(replay_digests.len())),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Exported scrubbed obs feed: {} diff(s), {} replay slice(s) -> {}{}",
            diffs.len(),
            replay_digests.len(),
            bundle_path.display(),
            if ephemeral {
                " (ephemeral .scratch cleaned on exit)"
            } else {
                ""
            }
        );
    }
    Ok(())
}
