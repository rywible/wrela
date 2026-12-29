//! `wrela obs feed` — scrubbed divergence & replay export to ephemeral `.scratch/obs_feed_<ts>/`
//! (or explicit `--out` strictly outside `.cas/`) with anti-Goodharting held-out promotion
//! seed isolation and strict secret redaction verification.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use wrela_admit::cas::{CasStore, atomic_write};
use wrela_admit::json::JsonValue;
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_digest};
use wrela_policy::procgen::SplitMix64;
use wrela_policy::scratch::{TempDirGuard, next_scratch_seq, reject_path_overlapping_cas};
use wrela_spec::{BehaviorId, Digest, check_bytes};

use crate::storage::{
    TelemetryLayout, current_unix_secs, parse_u64_csv, parse_u64_token, scrub_and_verify_secrets,
    scrub_secret_fields, verify_no_unredacted_secret_indices, verify_no_unredacted_secrets,
};

/// Default reserved `eval-compiler` and statistical promotion base seeds that MUST NEVER leak
/// into exported `obs feed` bundles (includes `2026`, the canonical `wrela eval-compiler` default seed).
pub const DEFAULT_RESERVED_HELD_OUT_SEEDS: &[u64] = &[2026, 2027, 2028, 314_159, 271_828, 999_999];

/// Default number of derived `procgen::SplitMix64` held-out seeds reserved per base seed.
pub const DEFAULT_DERIVED_PROCGEN_SEED_COUNT: usize = 32;

/// Inclusive reserved seed band (`0x7E1D_0000..=0x7E1D_FFFF`, mnemonic "HELD") dedicated to
/// held-out promotion evaluation suites.
pub const RESERVED_HELD_OUT_SEED_RANGE: (u64, u64) = (0x7E1D_0000, 0x7E1D_FFFF);

/// Derives the deterministic family of held-out seeds associated with a `procgen` / `policy`
/// `base_seed` (matching `wrela_policy::procgen::generate_specs` and `generate_pure_test_inputs`
/// `SplitMix64` XOR salt streams plus consecutive seed offsets `base_seed..base_seed + count`).
pub fn derive_procgen_held_out_seeds(base_seed: u64, count: usize) -> Vec<u64> {
    let mut out = BTreeSet::new();
    out.insert(base_seed);
    for offset in 0..count as u64 {
        out.insert(base_seed.wrapping_add(offset));
    }
    let mut spec_rng = SplitMix64::new(base_seed ^ 0xa5a5_5a5a_f00d_cafe);
    let mut input_rng = SplitMix64::new(base_seed ^ 0x1234_5678_9abc_def0);
    for _ in 0..count {
        out.insert(spec_rng.next_u64());
        out.insert(input_rng.next_u64());
    }
    out.into_iter().collect()
}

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
        let mut reserved_seeds: BTreeSet<u64> =
            DEFAULT_RESERVED_HELD_OUT_SEEDS.iter().copied().collect();
        // Reserve derived `procgen::SplitMix64` held-out seeds matching `wrela eval-compiler`!
        reserved_seeds.extend(derive_procgen_held_out_seeds(
            2026,
            DEFAULT_DERIVED_PROCGEN_SEED_COUNT,
        ));
        Self {
            reserved_seeds,
            reserved_ranges: vec![RESERVED_HELD_OUT_SEED_RANGE],
            reject_held_out_markers: true,
            action: HeldOutSeedAction::Reject,
        }
    }
}

impl HeldOutSeedPolicy {
    /// Constructs a `HeldOutSeedPolicy` augmented with optional `WRELA_HELD_OUT_SEEDS` (CSV)
    /// and `WRELA_HELD_OUT_PROCGEN_BASE` (`"<seed>[:<count>]"`) environment configuration.
    pub fn from_env_and_defaults() -> Self {
        let mut policy = Self::default();
        if let Ok(csv) = std::env::var("WRELA_HELD_OUT_SEEDS")
            && let Ok(seeds) = parse_u64_csv(&csv)
        {
            policy.reserved_seeds.extend(seeds);
        }
        if let Ok(raw) = std::env::var("WRELA_HELD_OUT_PROCGEN_BASE") {
            for entry in raw.split(',') {
                let trimmed = entry.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let (base_s, count) = match trimmed.split_once(':') {
                    Some((b, c)) => (
                        b.trim(),
                        c.trim()
                            .parse::<usize>()
                            .unwrap_or(DEFAULT_DERIVED_PROCGEN_SEED_COUNT),
                    ),
                    None => (trimmed, DEFAULT_DERIVED_PROCGEN_SEED_COUNT),
                };
                if let Ok(base) = parse_u64_token(base_s) {
                    policy
                        .reserved_seeds
                        .extend(derive_procgen_held_out_seeds(base, count));
                }
            }
        }
        policy
    }

    /// Appends additional operator-specified reserved held-out seeds.
    pub fn with_extra_seeds(mut self, seeds: impl IntoIterator<Item = u64>) -> Self {
        self.reserved_seeds.extend(seeds);
        self
    }

    /// Appends an inclusive reserved held-out seed range `(lo, hi)`.
    pub fn with_extra_range(mut self, lo: u64, hi: u64) -> Self {
        if lo <= hi {
            self.reserved_ranges.push((lo, hi));
        } else {
            self.reserved_ranges.push((hi, lo));
        }
        self
    }

    /// Appends all `procgen::SplitMix64` held-out seeds derived from `(base_seed, count)`.
    pub fn with_procgen_base_seed(mut self, base_seed: u64, count: usize) -> Self {
        self.reserved_seeds
            .extend(derive_procgen_held_out_seeds(base_seed, count));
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

    fn check_seed_container(&self, v: &JsonValue, path: &str, out: &mut Vec<String>) {
        match v {
            JsonValue::Uint(seed) => {
                if self.is_seed_reserved(*seed) {
                    out.push(format!(
                        "{path}: matches reserved held-out promotion/eval-compiler seed {seed}"
                    ));
                }
            }
            JsonValue::Int(n) => {
                if let Ok(seed) = u64::try_from(*n)
                    && self.is_seed_reserved(seed)
                {
                    out.push(format!(
                        "{path}: matches reserved held-out promotion/eval-compiler seed {seed}"
                    ));
                }
            }
            JsonValue::Str(s) => {
                let trimmed = s.trim();
                if let Ok(seed) = parse_u64_token(trimmed) {
                    if self.is_seed_reserved(seed) {
                        out.push(format!(
                            "{path}: matches reserved held-out promotion/eval-compiler seed {seed} (from string '{trimmed}')"
                        ));
                    }
                } else if trimmed.contains(',') {
                    for (idx, part) in trimmed.split(',').enumerate() {
                        if let Ok(seed) = parse_u64_token(part)
                            && self.is_seed_reserved(seed)
                        {
                            out.push(format!(
                                "{path}[{idx}]: matches reserved held-out promotion/eval-compiler seed {seed} (from csv '{}')",
                                part.trim()
                            ));
                        }
                    }
                }
            }
            JsonValue::Array(items) => {
                for (idx, item) in items.iter().enumerate() {
                    let item_path = format!("{path}[{idx}]");
                    match item {
                        JsonValue::Object(_) => self.collect_violations(item, &item_path, out),
                        _ => self.check_seed_container(item, &item_path, out),
                    }
                }
            }
            JsonValue::Object(_) => self.collect_violations(v, path, out),
            JsonValue::Null | JsonValue::Bool(_) => {}
        }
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
                            | "seeds"
                            | "eval_seeds"
                            | "held_out_seeds"
                            | "promotion_seeds"
                            | "entropy_seeds"
                            | "rng_seeds"
                    );
                    if is_seed_key {
                        self.check_seed_container(v, &child_path, out);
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
    /// Additional Core #3 secret word indices verified across integer state arrays.
    pub extra_secret_word_indices: BTreeSet<usize>,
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
            ("bundle", self.bundle.clone()),
        ])
    }
}

struct TaintedBehaviorRun {
    run_id: String,
    behavior_id: String,
    deploy_id: Option<String>,
    violations: Vec<String>,
}

struct TaintedRunIndex {
    by_run_id: BTreeMap<String, Vec<String>>,
    by_replay_digest: BTreeMap<String, Vec<(String, Vec<String>)>>,
    by_behavior: Vec<TaintedBehaviorRun>,
}

impl TaintedRunIndex {
    fn build(runs: &[(String, JsonValue)], policy: &HeldOutSeedPolicy) -> Self {
        let mut by_run_id: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut by_replay_digest: BTreeMap<String, Vec<(String, Vec<String>)>> = BTreeMap::new();
        let mut by_behavior: Vec<TaintedBehaviorRun> = Vec::new();

        for (stem, manifest) in runs {
            let violations = policy.find_violations(manifest);
            if violations.is_empty() {
                continue;
            }
            let manifest_run_id = manifest
                .get("run_id")
                .and_then(JsonValue::as_str)
                .unwrap_or(stem.as_str());
            by_run_id.insert(stem.clone(), violations.clone());
            if manifest_run_id != stem.as_str() {
                by_run_id.insert(manifest_run_id.to_string(), violations.clone());
            }

            for list_key in ["replay_digests", "replays"] {
                if let Some(arr) = manifest.get(list_key).and_then(JsonValue::as_array) {
                    for item in arr {
                        let dig_opt = item
                            .as_str()
                            .or_else(|| item.get("digest").and_then(JsonValue::as_str));
                        if let Some(dig) = dig_opt {
                            by_replay_digest
                                .entry(dig.to_ascii_lowercase())
                                .or_default()
                                .push((stem.clone(), violations.clone()));
                        }
                    }
                }
            }

            let bid = manifest
                .get("primary_behavior_id")
                .or_else(|| manifest.get("behavior_id"))
                .and_then(JsonValue::as_str);
            if let Some(b) = bid {
                let deploy_id = manifest
                    .get("primary_deploy_id")
                    .or_else(|| manifest.get("deploy_id"))
                    .and_then(JsonValue::as_str)
                    .map(|s| s.to_ascii_lowercase());
                by_behavior.push(TaintedBehaviorRun {
                    run_id: stem.clone(),
                    behavior_id: b.to_ascii_lowercase(),
                    deploy_id,
                    violations,
                });
            }
        }

        Self {
            by_run_id,
            by_replay_digest,
            by_behavior,
        }
    }

    fn violations_for_record(
        &self,
        rec: &JsonValue,
        replay_digest_hex: Option<&str>,
    ) -> Vec<String> {
        let mut out = Vec::new();
        let mut referenced_runs = BTreeSet::new();
        collect_referenced_run_ids(rec, &mut referenced_runs);

        for rid in &referenced_runs {
            if let Some(vs) = self.by_run_id.get(rid) {
                for v in vs {
                    out.push(format!("referenced run manifest runs/{rid}.json ({v})"));
                }
            }
        }

        if let Some(dig) = replay_digest_hex
            && let Some(entries) = self.by_replay_digest.get(&dig.to_ascii_lowercase())
        {
            for (rid, vs) in entries {
                if !referenced_runs.contains(rid) {
                    for v in vs {
                        out.push(format!("referenced run manifest runs/{rid}.json ({v})"));
                    }
                }
            }
        }

        // If a record/replay does not carry an explicit `run_id` (such as `wrela-serve` replay slices),
        // cross-check tainted run manifests matching its `(behavior_id, deploy_id)` identity.
        if referenced_runs.is_empty()
            && let Some(bid) = rec
                .get("behavior_id")
                .or_else(|| rec.get("primary_behavior_id"))
                .and_then(JsonValue::as_str)
        {
            let bid_lower = bid.to_ascii_lowercase();
            let rec_did = rec
                .get("deploy_id")
                .or_else(|| rec.get("primary_deploy_id"))
                .and_then(JsonValue::as_str)
                .map(|s| s.to_ascii_lowercase());
            for tainted in &self.by_behavior {
                if tainted.behavior_id != bid_lower {
                    continue;
                }
                let deploy_matches = match (&tainted.deploy_id, &rec_did) {
                    (Some(a), Some(b)) => a == b,
                    _ => true,
                };
                if deploy_matches {
                    for v in &tainted.violations {
                        out.push(format!(
                            "matching run manifest runs/{}.json ({v})",
                            tainted.run_id
                        ));
                    }
                }
            }
        }

        out
    }
}

fn collect_referenced_run_ids(val: &JsonValue, out: &mut BTreeSet<String>) {
    match val {
        JsonValue::Array(items) => {
            for item in items {
                collect_referenced_run_ids(item, out);
            }
        }
        JsonValue::Object(entries) => {
            for (k, v) in entries {
                if matches!(
                    k.to_ascii_lowercase().as_str(),
                    "run_id" | "primary_run_id" | "shadow_run_id"
                ) && let Some(s) = v.as_str()
                    && !s.is_empty()
                {
                    out.insert(s.to_string());
                } else {
                    collect_referenced_run_ids(v, out);
                }
            }
        }
        _ => {}
    }
}

struct SecretWordIndexRegistry {
    by_run_id: BTreeMap<String, BTreeSet<usize>>,
    by_behavior_id: BTreeMap<String, BTreeSet<usize>>,
    global: BTreeSet<usize>,
    cas_defaults: Option<Vec<u8>>,
}

impl SecretWordIndexRegistry {
    fn build(
        runs: &[(String, JsonValue)],
        repo_root: &Path,
        cas: &CasStore,
        extra: &BTreeSet<usize>,
    ) -> Self {
        let cas_defaults = fs::read(repo_root.join("wrela").join("defaults.wrela")).ok();
        let mut reg = Self {
            by_run_id: BTreeMap::new(),
            by_behavior_id: BTreeMap::new(),
            global: extra.clone(),
            cas_defaults,
        };

        for (stem, manifest) in runs {
            let mut run_indices = BTreeSet::new();
            collect_usize_field(manifest, "redacted_word_indices", &mut run_indices);
            collect_usize_field(manifest, "secret_word_indices", &mut run_indices);

            for bid_key in ["primary_behavior_id", "behavior_id"] {
                if let Some(bid_hex) = manifest.get(bid_key).and_then(JsonValue::as_str) {
                    let rcpt_hex = manifest
                        .get("primary_receipt_id")
                        .or_else(|| manifest.get("receipt_id"))
                        .and_then(JsonValue::as_str);
                    reg.load_cas_spec_secret_indices(cas, bid_hex, rcpt_hex);
                    if let Some(cas_set) = reg.by_behavior_id.get(&bid_hex.to_ascii_lowercase()) {
                        run_indices.extend(cas_set.iter().copied());
                    }
                    reg.by_behavior_id
                        .entry(bid_hex.to_ascii_lowercase())
                        .or_default()
                        .extend(run_indices.iter().copied());
                }
            }
            if let Some(shadows) = manifest.get("shadows").and_then(JsonValue::as_array) {
                for sh in shadows {
                    if let Some(bid_hex) = sh.get("behavior_id").and_then(JsonValue::as_str) {
                        let rcpt_hex = sh.get("receipt_id").and_then(JsonValue::as_str);
                        reg.load_cas_spec_secret_indices(cas, bid_hex, rcpt_hex);
                    }
                }
            }
            if !run_indices.is_empty() {
                reg.by_run_id.insert(stem.clone(), run_indices.clone());
                if let Some(rid) = manifest.get("run_id").and_then(JsonValue::as_str) {
                    reg.by_run_id.insert(rid.to_string(), run_indices);
                }
            }
        }
        reg
    }

    fn load_cas_spec_secret_indices(
        &mut self,
        cas: &CasStore,
        bid_hex: &str,
        receipt_hex: Option<&str>,
    ) {
        let key = bid_hex.to_ascii_lowercase();
        let Some(ref defaults_bytes) = self.cas_defaults else {
            return;
        };
        let receipt_opt = receipt_hex
            .and_then(|h| Digest::from_hex(h).ok())
            .and_then(|d| cas.get_verified_receipt(to_admit_digest(d)).ok())
            .or_else(|| {
                let bid = BehaviorId::from_hex(bid_hex).ok()?;
                let (_, _, idx) = cas.read_candidate_index(to_admit_behavior_id(bid)).ok()??;
                let rid = idx
                    .active_scopes
                    .values()
                    .next()
                    .map(|s| s.active_receipt_id)
                    .or_else(|| idx.candidates.keys().next().copied())?;
                cas.get_verified_receipt(rid).ok()
            });
        let Some(receipt) = receipt_opt else {
            return;
        };
        let Some(spec_digest) = receipt.body.spec_digest else {
            return;
        };
        let Ok(spec_bytes) = cas.get_verified_object(spec_digest) else {
            return;
        };
        let Ok(checked) = check_bytes(&spec_bytes, defaults_bytes) else {
            return;
        };
        let spec_src = String::from_utf8(spec_bytes).ok();
        let scrubber =
            wrela_sidecars::SecretScrubber::from_checked_spec(&checked, spec_src.as_deref());
        let mut set = BTreeSet::new();
        set.extend(checked.secret_word_indices().iter().copied());
        set.extend(scrubber.secret_word_indices());
        if !set.is_empty() {
            self.by_behavior_id.entry(key).or_default().extend(set);
        }
    }

    fn indices_for_record(
        &mut self,
        rec: &JsonValue,
        cas: &CasStore,
    ) -> (BTreeSet<usize>, BTreeSet<usize>) {
        let mut words = self.global.clone();
        let mut args = BTreeSet::new();
        collect_usize_field(rec, "redacted_word_indices", &mut words);
        collect_usize_field(rec, "secret_word_indices", &mut words);
        collect_usize_field(rec, "redacted_arg_indices", &mut args);

        let mut referenced_runs = BTreeSet::new();
        collect_referenced_run_ids(rec, &mut referenced_runs);
        for rid in &referenced_runs {
            if let Some(set) = self.by_run_id.get(rid) {
                words.extend(set.iter().copied());
            }
        }
        for (bid_key, rcpt_key) in [
            ("behavior_id", "receipt_id"),
            ("primary_behavior_id", "primary_receipt_id"),
            ("shadow_behavior_id", "shadow_receipt_id"),
        ] {
            if let Some(bid_hex) = rec.get(bid_key).and_then(JsonValue::as_str) {
                let low = bid_hex.to_ascii_lowercase();
                if !self.by_behavior_id.contains_key(&low) {
                    let rcpt_hex = rec.get(rcpt_key).and_then(JsonValue::as_str);
                    self.load_cas_spec_secret_indices(cas, bid_hex, rcpt_hex);
                }
                if let Some(set) = self.by_behavior_id.get(&low) {
                    words.extend(set.iter().copied());
                }
            }
        }
        (words, args)
    }
}

fn collect_usize_field(val: &JsonValue, key: &str, out: &mut BTreeSet<usize>) {
    if let Some(arr) = val.get(key).and_then(JsonValue::as_array) {
        for item in arr {
            if let Some(n) = item.as_u64()
                && let Ok(idx) = usize::try_from(n)
            {
                out.insert(idx);
            }
        }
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
    let run_manifests = layout.list_run_manifests()?;
    let tainted_runs = TaintedRunIndex::build(&run_manifests, &opts.policy);
    let mut secret_index_reg = SecretWordIndexRegistry::build(
        &run_manifests,
        repo_root,
        cas,
        &opts.extra_secret_word_indices,
    );
    let raw_diffs = layout.read_shadow_diffs_ndjson()?;
    let replay_digests = layout.list_replay_digests()?;

    let mut exported_diffs: Vec<JsonValue> = Vec::with_capacity(raw_diffs.len());
    let mut stripped_held_out_diffs = 0usize;

    for (idx, diff) in raw_diffs.iter().enumerate() {
        if opts.only_divergences && !is_divergent_diff_record(diff) {
            continue;
        }
        let mut violations = opts.policy.find_violations(diff);
        violations.extend(tainted_runs.violations_for_record(diff, None));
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
        let (sec_words, sec_args) = secret_index_reg.indices_for_record(&scrubbed, cas);
        verify_no_unredacted_secret_indices(&scrubbed, &sec_words, &sec_args)
            .map_err(|e| format!("shadow_diffs[{idx}] failed secret index verification: {e}"))?;
        exported_diffs.push(tag_held_out_isolated(scrubbed));
    }

    let mut exported_replays: Vec<JsonValue> = Vec::with_capacity(replay_digests.len());
    let mut stripped_held_out_replays = 0usize;

    for dig in &replay_digests {
        let slice = layout.get_replay_slice(*dig)?;
        let dig_hex = dig.to_hex();
        let mut violations = opts.policy.find_violations(&slice);
        violations.extend(tainted_runs.violations_for_record(&slice, Some(&dig_hex)));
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
        let (sec_words, sec_args) = secret_index_reg.indices_for_record(&scrubbed_slice, cas);
        verify_no_unredacted_secret_indices(&scrubbed_slice, &sec_words, &sec_args)
            .map_err(|e| format!("replay slice {dig} failed secret index verification: {e}"))?;
        let tagged_slice = tag_held_out_isolated(scrubbed_slice);
        exported_replays.push(JsonValue::object(vec![
            ("digest", JsonValue::Str(dig_hex)),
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
        reject_symlink_dir(out_pb, "--out")?;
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
        reject_symlink_dir(&scratch_root, "--scratch-dir")?;
        if opts.keep_scratch {
            let _ = reject_path_overlapping_cas(&scratch_root, "--scratch-dir", cas.root(), true)?;
            fs::create_dir_all(&scratch_root).map_err(|e| {
                format!(
                    "failed to create persistent scratch root {}: {e}",
                    scratch_root.display()
                )
            })?;
            let mut allocated = None;
            for _ in 0..64 {
                let seq = next_scratch_seq();
                let candidate = scratch_root.join(format!("{prefix}_{}_{seq}", std::process::id()));
                match fs::create_dir(&candidate) {
                    Ok(()) => {
                        allocated = Some(candidate);
                        break;
                    }
                    Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        return Err(format!(
                            "failed to create persistent scratch dir {}: {e}",
                            candidate.display()
                        ));
                    }
                }
            }
            let dir = allocated.ok_or_else(|| {
                format!(
                    "failed to allocate unique persistent scratch dir under {}",
                    scratch_root.display()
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

    atomic_write(&bundle_path, bundle.to_pretty_string().as_bytes()).map_err(|e| {
        format!(
            "failed to write obs feed bundle {}: {e}",
            bundle_path.display()
        )
    })?;
    atomic_write(
        &divergences_ndjson_path,
        encode_ndjson_lines(&exported_diffs).as_bytes(),
    )
    .map_err(|e| format!("failed to write {}: {e}", divergences_ndjson_path.display()))?;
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

fn reject_symlink_dir(path: &Path, label: &str) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("refusing symlink for {label} {}", path.display()));
            }
            if !meta.file_type().is_dir() {
                return Err(format!(
                    "refusing non-directory path for {label} {}",
                    path.display()
                ));
            }
            Ok(())
        }
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("failed to inspect {label} {}: {e}", path.display())),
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
    if rec.get("diverged").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("decision_diff").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("decision_diverged").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("reply_diff").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("reply_diverged").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("effects_diverged").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("state_diff_diverged").and_then(JsonValue::as_bool) == Some(true)
        || rec.get("state_diverged").and_then(JsonValue::as_bool) == Some(true)
    {
        return true;
    }
    if rec
        .get("error")
        .is_some_and(|v| !matches!(v, JsonValue::Null))
    {
        return true;
    }
    if let Some(eff_diff) = rec.get("effect_sequence_diff") {
        if eff_diff.get("diverged").and_then(JsonValue::as_bool) == Some(true) {
            return true;
        }
        if let (Some(a), Some(b)) = (
            eff_diff.get("primary_effects"),
            eff_diff.get("shadow_effects"),
        ) && a.to_canonical_string() != b.to_canonical_string()
        {
            return true;
        }
    }
    if let Some(arr) = rec.get("state_diff").and_then(JsonValue::as_array)
        && arr.iter().any(|entry| {
            let is_redacted = entry.get("redacted").and_then(JsonValue::as_bool) == Some(true);
            if is_redacted {
                return false;
            }
            entry
                .get("diverged")
                .and_then(JsonValue::as_bool)
                .unwrap_or(true)
        })
    {
        return true;
    }
    if let (Some(a), Some(b)) = (rec.get("primary_decision"), rec.get("shadow_decision"))
        && a.to_canonical_string() != b.to_canonical_string()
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
    if let (Some(a), Some(b)) = (
        rec.get("primary_state")
            .or_else(|| rec.get("primary_post_state")),
        rec.get("shadow_state")
            .or_else(|| rec.get("shadow_post_state")),
    ) && scrub_secret_fields(a).to_canonical_string()
        != scrub_secret_fields(b).to_canonical_string()
    {
        return true;
    }
    false
}
