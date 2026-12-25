//! `wrela obs feed` — scrubbed divergence & replay export to ephemeral `.scratch/obs_feed_<ts>/`
//! (or explicit `--out` strictly outside `.cas/`) with anti-Goodharting held-out promotion
//! seed isolation and strict secret redaction verification.

use std::collections::BTreeSet;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use wrela_gate::cas::{CasStore, atomic_write};
use wrela_gate::json::JsonValue;
use wrela_gate::scratch::{TempDirGuard, reject_path_overlapping_cas};

use crate::storage::{
    TelemetryLayout, current_unix_secs, scrub_and_verify_secrets, verify_no_unredacted_secrets,
};

/// Default reserved `eval-compiler` and statistical promotion seeds that MUST NEVER leak into
/// exported `obs feed` bundles (includes `2026`, the canonical `wrela eval-compiler` default seed).
pub const DEFAULT_RESERVED_HELD_OUT_SEEDS: &[u64] = &[2026, 2027, 2028, 314_159, 271_828, 999_999];

/// Inclusive reserved seed band (`0x7E1D_0000..=0x7E1D_FFFF`, mnemonic "HELD") dedicated to
/// held-out promotion evaluation suites.
pub const RESERVED_HELD_OUT_SEED_RANGE: (u64, u64) = (0x7E1D_0000, 0x7E1D_FFFF);

/// Policy action when a telemetry slice matches a reserved held-out promotion seed or dataset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum HeldOutSeedAction {
    /// Fail closed and reject the entire export (default).
    #[default]
    Reject,
    /// Strip/omit matching held-out slices while exporting only isolated production slices.
    Strip,
}

/// Anti-Goodharting isolation policy preventing held-out `eval-compiler` and statistical
/// promotion seeds from feeding back into `wrela probe` or external CAS optimizers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeldOutSeedPolicy {
    pub reserved_seeds: BTreeSet<u64>,
    pub reserved_ranges: Vec<(u64, u64)>,
    pub reject_held_out_markers: bool,
    pub action: HeldOutSeedAction,
}

impl Default for HeldOutSeedPolicy {
    fn default() -> Self {
        Self {
            reserved_seeds: DEFAULT_RESERVED_HELD_OUT_SEEDS.iter().copied().collect(),
            reserved_ranges: vec![RESERVED_HELD_OUT_SEED_RANGE],
            reject_held_out_markers: true,
            action: HeldOutSeedAction::Reject,
        }
    }
}

impl HeldOutSeedPolicy {
    /// Appends additional operator-specified reserved held-out seeds.
    pub fn with_extra_seeds(mut self, seeds: impl IntoIterator<Item = u64>) -> Self {
        self.reserved_seeds.extend(seeds);
        self
    }

    pub fn with_action(mut self, action: HeldOutSeedAction) -> Self {
        self.action = action;
        self
    }

    /// Returns `true` when `seed` belongs to the reserved held-out set or ranges.
    pub fn is_seed_reserved(&self, seed: u64) -> bool {
        self.reserved_seeds.contains(&seed)
            || self
                .reserved_ranges
                .iter()
                .any(|&(lo, hi)| seed >= lo && seed <= hi)
    }

    /// Recursively inspects `val` for any reserved held-out promotion seed or held-out dataset marker.
    pub fn find_violations(&self, val: &JsonValue) -> Vec<String> {
        let mut out = Vec::new();
        self.collect_violations(val, "$", &mut out);
        out
    }

    fn collect_violations(&self, val: &JsonValue, path: &str, out: &mut Vec<String>) {
        match val {
            JsonValue::Array(items) => {
                for (idx, item) in items.iter().enumerate() {
                    self.collect_violations(item, &format!("{path}[{idx}]"), out);
                }
            }
            JsonValue::Object(entries) => {
                for (k, v) in entries {
                    let child_path = format!("{path}.{k}");
                    let lower = k.to_ascii_lowercase();
                    let is_seed_key = matches!(
                        lower.as_str(),
                        "seed"
                            | "entropy_seed"
                            | "eval_seed"
                            | "promotion_seed"
                            | "rng_seed"
                            | "held_out_seed"
                    );
                    if is_seed_key && let Some(seed) = v.as_u64() {
                        if self.is_seed_reserved(seed) {
                            out.push(format!(
                                "{child_path}: matches reserved held-out promotion/eval-compiler seed {seed}"
                            ));
                        }
                        continue;
                    }
                    if self.reject_held_out_markers {
                        let is_dataset_key = matches!(
                            lower.as_str(),
                            "dataset" | "eval_dataset" | "split" | "partition" | "source_dataset"
                        );
                        if is_dataset_key && let Some(s) = v.as_str() {
                            let sl = s.to_ascii_lowercase();
                            if sl.starts_with("held_out")
                                || sl == "promotion_eval"
                                || sl == "eval_compiler_held_out"
                            {
                                out.push(format!(
                                    "{child_path}: references held-out dataset '{s}'"
                                ));
                                continue;
                            }
                        }
                        if matches!(lower.as_str(), "held_out" | "is_held_out")
                            && v.as_bool() == Some(true)
                        {
                            out.push(format!("{child_path}: explicitly marked held_out=true"));
                            continue;
                        }
                    }
                    self.collect_violations(v, &child_path, out);
                }
            }
            _ => {}
        }
    }
}

/// Options governing `export_obs_feed` / `wrela obs feed`.
#[derive(Debug, Clone, Default)]
pub struct FeedExportOptions {
    /// Persistent export directory (strictly outside `.cas/`). When `None`, exports into
    /// ephemeral `.scratch/obs_feed_<ts>/`.
    pub out_dir: Option<PathBuf>,
    /// Override `.scratch/` root when `out_dir` is `None`.
    pub scratch_dir: Option<PathBuf>,
    /// Keep the `.scratch/obs_feed_<ts>/` staging directory after return (default `false`: cleaned on exit).
    pub keep_scratch: bool,
    /// Anti-Goodharting held-out seed isolation policy.
    pub policy: HeldOutSeedPolicy,
    /// When `true`, export only semantically divergent shadow diff records.
    pub only_divergences: bool,
}

/// Structured report returned by `export_obs_feed`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedExportReport {
    pub ephemeral_scratch: bool,
    pub export_dir: PathBuf,
    pub bundle_path: PathBuf,
    pub divergences_ndjson_path: PathBuf,
    pub replays_ndjson_path: PathBuf,
    pub probe_fixtures_path: PathBuf,
    pub diff_count: usize,
    pub replay_count: usize,
    pub stripped_held_out_diffs: usize,
    pub stripped_held_out_replays: usize,
    pub held_out_isolated: bool,
    pub scrubbing_verified: bool,
    pub bundle: JsonValue,
}

impl FeedExportReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("command", JsonValue::from("feed")),
            ("ephemeral_scratch", JsonValue::Bool(self.ephemeral_scratch)),
            (
                "export_dir",
                JsonValue::Str(self.export_dir.display().to_string()),
            ),
            (
                "bundle_path",
                JsonValue::Str(self.bundle_path.display().to_string()),
            ),
            (
                "divergences_ndjson_path",
                JsonValue::Str(self.divergences_ndjson_path.display().to_string()),
            ),
            (
                "replays_ndjson_path",
                JsonValue::Str(self.replays_ndjson_path.display().to_string()),
            ),
            (
                "probe_fixtures_path",
                JsonValue::Str(self.probe_fixtures_path.display().to_string()),
            ),
            ("diff_count", JsonValue::from(self.diff_count)),
            ("replay_count", JsonValue::from(self.replay_count)),
            (
                "stripped_held_out_diffs",
                JsonValue::from(self.stripped_held_out_diffs),
            ),
            (
                "stripped_held_out_replays",
                JsonValue::from(self.stripped_held_out_replays),
            ),
            ("held_out_isolated", JsonValue::Bool(self.held_out_isolated)),
            (
                "scrubbing_verified",
                JsonValue::Bool(self.scrubbing_verified),
            ),
        ])
    }
}

/// Exports scrubbed, held-out-isolated divergence slices and content-addressed replay fixtures
/// to `--out` or ephemeral `.scratch/obs_feed_<ts>/` (strictly outside `.cas/`).
pub fn export_obs_feed(
    layout: &TelemetryLayout,
    repo_root: &Path,
    cas: &CasStore,
    opts: &FeedExportOptions,
) -> Result<FeedExportReport, String> {
    let raw_diffs = layout.read_shadow_diffs_ndjson()?;
    let replay_digests = layout.list_replay_digests()?;

    let mut exported_diffs: Vec<JsonValue> = Vec::with_capacity(raw_diffs.len());
    let mut stripped_held_out_diffs = 0usize;

    for (idx, diff) in raw_diffs.iter().enumerate() {
        if opts.only_divergences && !is_divergent_diff_record(diff) {
            continue;
        }
        let violations = opts.policy.find_violations(diff);
        if !violations.is_empty() {
            match opts.policy.action {
                HeldOutSeedAction::Reject => {
                    return Err(format!(
                        "held-out seed isolation violation in shadow_diffs[{idx}]: {}",
                        violations.join("; ")
                    ));
                }
                HeldOutSeedAction::Strip => {
                    stripped_held_out_diffs += 1;
                    continue;
                }
            }
        }
        let scrubbed = scrub_and_verify_secrets(diff)
            .map_err(|e| format!("shadow_diffs[{idx}] failed secret verification: {e}"))?;
        exported_diffs.push(tag_held_out_isolated(scrubbed));
    }

    let mut exported_replays: Vec<JsonValue> = Vec::with_capacity(replay_digests.len());
    let mut stripped_held_out_replays = 0usize;

    for dig in &replay_digests {
        let slice = layout.get_replay_slice(*dig)?;
        let violations = opts.policy.find_violations(&slice);
        if !violations.is_empty() {
            match opts.policy.action {
                HeldOutSeedAction::Reject => {
                    return Err(format!(
                        "held-out seed isolation violation in replay slice {dig}: {}",
                        violations.join("; ")
                    ));
                }
                HeldOutSeedAction::Strip => {
                    stripped_held_out_replays += 1;
                    continue;
                }
            }
        }
        let scrubbed_slice = scrub_and_verify_secrets(&slice)
            .map_err(|e| format!("replay slice {dig} failed secret verification: {e}"))?;
        let tagged_slice = tag_held_out_isolated(scrubbed_slice);
        exported_replays.push(JsonValue::object(vec![
            ("digest", JsonValue::Str(dig.to_hex())),
            ("held_out_isolated", JsonValue::Bool(true)),
            ("slice", tagged_slice),
        ]));
    }

    let now_ts = current_unix_secs();
    let bundle = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("held_out_isolated", JsonValue::Bool(true)),
        ("scrubbing_verified", JsonValue::Bool(true)),
        ("exported_unix_secs", JsonValue::Uint(now_ts)),
        (
            "reserved_held_out_seed_count",
            JsonValue::from(opts.policy.reserved_seeds.len()),
        ),
        (
            "stripped_held_out_diffs",
            JsonValue::from(stripped_held_out_diffs),
        ),
        (
            "stripped_held_out_replays",
            JsonValue::from(stripped_held_out_replays),
        ),
        ("diffs", JsonValue::Array(exported_diffs.clone())),
        ("replays", JsonValue::Array(exported_replays.clone())),
    ]);

    // Defense-in-depth post-assembly verification before writing a single byte to disk.
    verify_no_unredacted_secrets(&bundle)?;
    let post_violations = opts.policy.find_violations(&bundle);
    if !post_violations.is_empty() {
        return Err(format!(
            "internal held-out isolation check failed: {}",
            post_violations.join("; ")
        ));
    }

    let probe_fixtures = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("format", JsonValue::from("wrela_probe_fixtures")),
        ("held_out_isolated", JsonValue::Bool(true)),
        ("scrubbing_verified", JsonValue::Bool(true)),
        ("exported_unix_secs", JsonValue::Uint(now_ts)),
        ("divergences", JsonValue::Array(exported_diffs.clone())),
        ("replays", JsonValue::Array(exported_replays.clone())),
    ]);

    // Resolve output directory strictly outside `.cas/`.
    let (export_dir, _scratch_guard, ephemeral_scratch) = if let Some(ref out_pb) = opts.out_dir {
        reject_symlink_out_dir(out_pb)?;
        let _ = reject_path_overlapping_cas(out_pb, "--out", cas.root(), true)?;
        fs::create_dir_all(out_pb)
            .map_err(|e| format!("failed to create --out dir {}: {e}", out_pb.display()))?;
        (out_pb.clone(), None, false)
    } else {
        let scratch_root = opts
            .scratch_dir
            .clone()
            .unwrap_or_else(|| repo_root.join(".scratch"));
        let prefix = format!("obs_feed_{now_ts}");
        if opts.keep_scratch {
            let _ = reject_path_overlapping_cas(&scratch_root, "--scratch-dir", cas.root(), true)?;
            let dir = scratch_root.join(format!("{prefix}_{}", std::process::id()));
            fs::create_dir_all(&dir).map_err(|e| {
                format!(
                    "failed to create persistent scratch dir {}: {e}",
                    dir.display()
                )
            })?;
            (dir, None, false)
        } else {
            let guard = TempDirGuard::create_in_scratch(&scratch_root, &prefix, cas.root())?;
            let p = guard.path().to_path_buf();
            (p, Some(guard), true)
        }
    };

    let bundle_path = export_dir.join("obs_feed.json");
    let divergences_ndjson_path = export_dir.join("divergences.ndjson");
    let replays_ndjson_path = export_dir.join("replays.ndjson");
    let probe_fixtures_path = export_dir.join("probe_fixtures.json");

    atomic_write(&bundle_path, bundle.to_pretty_string().as_bytes())
        .map_err(|e| format!("failed to write obs feed bundle {}: {e}", bundle_path.display()))?;
    atomic_write(
        &divergences_ndjson_path,
        encode_ndjson_lines(&exported_diffs).as_bytes(),
    )
    .map_err(|e| {
        format!(
            "failed to write {}: {e}",
            divergences_ndjson_path.display()
        )
    })?;
    atomic_write(
        &replays_ndjson_path,
        encode_ndjson_lines(&exported_replays).as_bytes(),
    )
    .map_err(|e| format!("failed to write {}: {e}", replays_ndjson_path.display()))?;
    atomic_write(
        &probe_fixtures_path,
        probe_fixtures.to_pretty_string().as_bytes(),
    )
    .map_err(|e| format!("failed to write {}: {e}", probe_fixtures_path.display()))?;

    Ok(FeedExportReport {
        ephemeral_scratch,
        export_dir,
        bundle_path,
        divergences_ndjson_path,
        replays_ndjson_path,
        probe_fixtures_path,
        diff_count: exported_diffs.len(),
        replay_count: exported_replays.len(),
        stripped_held_out_diffs,
        stripped_held_out_replays,
        held_out_isolated: true,
        scrubbing_verified: true,
        bundle,
    })
}

fn reject_symlink_out_dir(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("refusing symlink for --out {}", path.display()));
            }
            if !meta.file_type().is_dir() {
                return Err(format!(
                    "refusing non-directory path for --out {}",
                    path.display()
                ));
            }
            Ok(())
        }
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("failed to inspect --out {}: {e}", path.display())),
    }
}

fn tag_held_out_isolated(val: JsonValue) -> JsonValue {
    match val {
        JsonValue::Object(mut entries) => {
            entries.retain(|(k, _)| k != "held_out_isolated");
            entries.push(("held_out_isolated".to_string(), JsonValue::Bool(true)));
            JsonValue::Object(entries)
        }
        other => JsonValue::object(vec![
            ("held_out_isolated", JsonValue::Bool(true)),
            ("value", other),
        ]),
    }
}

fn encode_ndjson_lines(records: &[JsonValue]) -> String {
    let mut out = String::new();
    for rec in records {
        out.push_str(&rec.to_canonical_string());
        out.push('\n');
    }
    out
}

fn is_divergent_diff_record(rec: &JsonValue) -> bool {
    if rec.get("decision_diverged").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("reply_diverged").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("effects_diverged").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("state_diverged").and_then(JsonValue::as_bool) == Some(true)
    {
        return true;
    }
    if let (Some(a), Some(b)) = (rec.get("primary_status"), rec.get("shadow_status"))
        && a.to_canonical_string() != b.to_canonical_string()
    {
        return true;
    }
    if let (Some(a), Some(b)) = (rec.get("primary_reply"), rec.get("shadow_reply"))
        && a.to_canonical_string() != b.to_canonical_string()
    {
        return true;
    }
    if let (Some(a), Some(b)) = (rec.get("primary_effects"), rec.get("shadow_effects"))
        && a.to_canonical_string() != b.to_canonical_string()
    {
        return true;
    }
    if let (Some(a), Some(b)) = (rec.get("primary_state"), rec.get("shadow_state"))
        && a.to_canonical_string() != b.to_canonical_string()
    {
        return true;
    }
    false
}
