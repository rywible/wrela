//! Content-addressed telemetry storage, transparent zstd/plain NDJSON codec,
//! secret scrubbing verification, disk usage accounting, and `TelemetryRetentionConfig` pruning.

use std::collections::BTreeSet;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_admit::cas::{
    atomic_write, maybe_decompress_zstd, reject_path_overlapping_cas, zstd_compress,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_spec::{Digest, sha256};

/// Default retention window matching `deploy { telemetry { retention = 7 days } }`.
pub const DEFAULT_RETENTION_SECS: u64 = 7 * 24 * 60 * 60;

/// Default hard disk cap matching `deploy { telemetry { max_size = 2 GiB } }`.
pub const DEFAULT_MAX_SIZE_BYTES: u64 = 2 * 1024 * 1024 * 1024;

/// Canonical redaction replacement written for scrubbed `secret` fields.
pub const REDACTED_MARKER: &str = "[REDACTED]";

/// Canonical redaction replacement written by `wrela-serve` for Core #3 `secret` fields.
pub const REDACTED_SECRET_MARKER: &str = wrela_sidecars::REDACTED_SECRET_MARKER;

/// Returns `true` when `s` is a recognized canonical redaction marker
/// (`"[REDACTED]"` or `"[REDACTED_SECRET]"`).
pub fn is_redacted_marker(s: &str) -> bool {
    s == REDACTED_MARKER || s == REDACTED_SECRET_MARKER
}

/// Operational retention and hard disk-size bounds mirroring `deploy { telemetry { ... } }`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TelemetryRetentionConfig {
    /// Maximum age in seconds before old telemetry artifacts are eligible for pruning.
    pub retention_secs: u64,
    /// Hard total disk-usage ceiling in bytes across `--telemetry-dir`.
    pub max_size_bytes: u64,
}

impl Default for TelemetryRetentionConfig {
    fn default() -> Self {
        Self {
            retention_secs: DEFAULT_RETENTION_SECS,
            max_size_bytes: DEFAULT_MAX_SIZE_BYTES,
        }
    }
}

impl TelemetryRetentionConfig {
    pub fn to_json(self) -> JsonValue {
        JsonValue::object(vec![
            ("retention_secs", JsonValue::Uint(self.retention_secs)),
            ("max_size_bytes", JsonValue::Uint(self.max_size_bytes)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let retention_secs = match val.get("retention_secs") {
            Some(v) => v
                .as_u64()
                .ok_or_else(|| "field 'retention_secs' must be a u64".to_string())?,
            None => DEFAULT_RETENTION_SECS,
        };
        let max_size_bytes = match val.get("max_size_bytes") {
            Some(v) => v
                .as_u64()
                .ok_or_else(|| "field 'max_size_bytes' must be a u64".to_string())?,
            None => DEFAULT_MAX_SIZE_BYTES,
        };
        Ok(Self {
            retention_secs,
            max_size_bytes,
        })
    }

    /// Parses a duration string in seconds or suffixed units (`s`, `m`, `h`, `d`).
    pub fn parse_duration_secs(raw: &str) -> Result<u64, String> {
        let s = raw.trim();
        if s.is_empty() {
            return Err("empty retention duration".to_string());
        }
        let lower = s.to_ascii_lowercase();
        let (num_str, mult): (&str, u64) = if let Some(n) = lower.strip_suffix("days") {
            (n.trim(), 86_400)
        } else if let Some(n) = lower.strip_suffix("day") {
            (n.trim(), 86_400)
        } else if let Some(n) = lower.strip_suffix('d') {
            (n.trim(), 86_400)
        } else if let Some(n) = lower.strip_suffix("hours") {
            (n.trim(), 3_600)
        } else if let Some(n) = lower.strip_suffix("hour") {
            (n.trim(), 3_600)
        } else if let Some(n) = lower.strip_suffix('h') {
            (n.trim(), 3_600)
        } else if let Some(n) = lower.strip_suffix("mins") {
            (n.trim(), 60)
        } else if let Some(n) = lower.strip_suffix("min") {
            (n.trim(), 60)
        } else if let Some(n) = lower.strip_suffix('m') {
            (n.trim(), 60)
        } else if let Some(n) = lower.strip_suffix("secs") {
            (n.trim(), 1)
        } else if let Some(n) = lower.strip_suffix("sec") {
            (n.trim(), 1)
        } else if let Some(n) = lower.strip_suffix('s') {
            (n.trim(), 1)
        } else {
            (lower.as_str(), 1)
        };
        let n = num_str
            .parse::<u64>()
            .map_err(|e| format!("invalid retention duration '{raw}': {e}"))?;
        n.checked_mul(mult)
            .ok_or_else(|| format!("retention duration '{raw}' overflows u64"))
    }

    /// Parses a byte size in plain bytes or IEC/SI units (`B`, `KiB`, `MiB`, `GiB`, `KB`, `MB`, `GB`).
    pub fn parse_byte_size(raw: &str) -> Result<u64, String> {
        let s = raw.trim();
        if s.is_empty() {
            return Err("empty byte size".to_string());
        }
        let lower = s.to_ascii_lowercase();
        let suffixes: &[(&str, u64)] = &[
            ("gib", 1024 * 1024 * 1024),
            ("mib", 1024 * 1024),
            ("kib", 1024),
            ("gb", 1_000 * 1_000 * 1_000),
            ("mb", 1_000 * 1_000),
            ("kb", 1_000),
            ("b", 1),
        ];
        let mut num_str = lower.as_str();
        let mut mult = 1u64;
        for &(suf, m) in suffixes {
            if let Some(prefix) = lower.strip_suffix(suf) {
                num_str = prefix.trim();
                mult = m;
                break;
            }
        }
        let n = num_str
            .parse::<u64>()
            .map_err(|e| format!("invalid byte size '{raw}': {e}"))?;
        n.checked_mul(mult)
            .ok_or_else(|| format!("byte size '{raw}' overflows u64"))
    }
}

/// Breakdown of disk usage across `--telemetry-dir`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct TelemetryDiskUsage {
    pub total_bytes: u64,
    pub runs_bytes: u64,
    pub metrics_bytes: u64,
    pub shadow_diffs_bytes: u64,
    pub events_bytes: u64,
    pub replays_bytes: u64,
    pub other_bytes: u64,
    pub file_count: usize,
}

impl TelemetryDiskUsage {
    pub fn usage_bps(&self, max_size_bytes: u64) -> u64 {
        if max_size_bytes == 0 {
            if self.total_bytes == 0 { 0 } else { 10_000 }
        } else {
            let scaled =
                (self.total_bytes as u128).saturating_mul(10_000) / (max_size_bytes as u128);
            u64::try_from(scaled).unwrap_or(u64::MAX)
        }
    }

    pub fn headroom_bps(&self, max_size_bytes: u64) -> u64 {
        if max_size_bytes == 0 || self.total_bytes >= max_size_bytes {
            0
        } else {
            let rem = (max_size_bytes - self.total_bytes) as u128;
            let scaled = rem.saturating_mul(10_000) / (max_size_bytes as u128);
            u64::try_from(scaled).unwrap_or(10_000)
        }
    }

    pub fn to_json(&self, max_size_bytes: u64) -> JsonValue {
        let usage_bps = self.usage_bps(max_size_bytes);
        let headroom_bps = self.headroom_bps(max_size_bytes);
        JsonValue::object(vec![
            ("total_bytes", JsonValue::Uint(self.total_bytes)),
            ("max_size_bytes", JsonValue::Uint(max_size_bytes)),
            ("usage_bps", JsonValue::Uint(usage_bps)),
            ("usage_pct", JsonValue::Str(format_bps_pct(usage_bps))),
            ("headroom_bps", JsonValue::Uint(headroom_bps)),
            ("headroom_pct", JsonValue::Str(format_bps_pct(headroom_bps))),
            (
                "over_cap",
                JsonValue::Bool(self.total_bytes > max_size_bytes),
            ),
            ("runs_bytes", JsonValue::Uint(self.runs_bytes)),
            ("metrics_bytes", JsonValue::Uint(self.metrics_bytes)),
            (
                "shadow_diffs_bytes",
                JsonValue::Uint(self.shadow_diffs_bytes),
            ),
            ("events_bytes", JsonValue::Uint(self.events_bytes)),
            ("replays_bytes", JsonValue::Uint(self.replays_bytes)),
            ("other_bytes", JsonValue::Uint(self.other_bytes)),
            ("file_count", JsonValue::from(self.file_count)),
        ])
    }
}

/// Summary returned by `TelemetryLayout::prune` and `wrela obs prune`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PruneReport {
    pub dry_run: bool,
    pub retention_secs: u64,
    pub max_size_bytes: u64,
    pub bytes_before: u64,
    pub bytes_after: u64,
    pub bytes_reclaimed: u64,
    pub files_removed: usize,
    pub records_pruned: usize,
    pub removed_paths: Vec<String>,
    pub within_cap: bool,
}

impl PruneReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("command", JsonValue::from("prune")),
            ("dry_run", JsonValue::Bool(self.dry_run)),
            ("retention_secs", JsonValue::Uint(self.retention_secs)),
            ("max_size_bytes", JsonValue::Uint(self.max_size_bytes)),
            ("bytes_before", JsonValue::Uint(self.bytes_before)),
            ("bytes_after", JsonValue::Uint(self.bytes_after)),
            ("bytes_reclaimed", JsonValue::Uint(self.bytes_reclaimed)),
            ("files_removed", JsonValue::from(self.files_removed)),
            ("records_pruned", JsonValue::from(self.records_pruned)),
            (
                "removed_paths",
                JsonValue::Array(
                    self.removed_paths
                        .iter()
                        .map(|p| JsonValue::Str(p.clone()))
                        .collect(),
                ),
            ),
            ("within_cap", JsonValue::Bool(self.within_cap)),
        ])
    }

    pub fn format_summary(&self) -> String {
        format!(
            "Telemetry prune{}: {} -> {} (reclaimed {}, files_removed={}, records_pruned={}, within_cap={})",
            if self.dry_run { " [dry-run]" } else { "" },
            format_bytes_human(self.bytes_before),
            format_bytes_human(self.bytes_after),
            format_bytes_human(self.bytes_reclaimed),
            self.files_removed,
            self.records_pruned,
            self.within_cap
        )
    }
}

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

    pub fn events_path(&self) -> PathBuf {
        self.root.join("events.zst")
    }

    pub fn replays_dir(&self) -> PathBuf {
        self.root.join("replays")
    }

    /// Resolves effective `TelemetryRetentionConfig` by reading `deploy telemetry` bounds
    /// persisted in `runs/*.json` (`telemetry_config`), selecting the tightest configured
    /// bounds across active run manifests, and applying any explicit CLI flag overrides on top.
    pub fn effective_retention_config(
        &self,
        cli_retention_secs: Option<u64>,
        cli_max_size_bytes: Option<u64>,
    ) -> Result<TelemetryRetentionConfig, String> {
        let mut cfg = TelemetryRetentionConfig::default();
        let mut manifest_retention: Option<u64> = None;
        let mut manifest_max_bytes: Option<u64> = None;

        if self.runs_dir().is_dir() {
            for (_, manifest) in self.list_run_manifests()? {
                if let Some(tc) = manifest.get("telemetry_config")
                    && let Ok(parsed) = TelemetryRetentionConfig::from_json(tc)
                {
                    if parsed.retention_secs > 0 {
                        manifest_retention = Some(match manifest_retention {
                            Some(cur) => cur.min(parsed.retention_secs),
                            None => parsed.retention_secs,
                        });
                    }
                    if parsed.max_size_bytes > 0 {
                        manifest_max_bytes = Some(match manifest_max_bytes {
                            Some(cur) => cur.min(parsed.max_size_bytes),
                            None => parsed.max_size_bytes,
                        });
                    }
                }
            }
        }

        if let Some(r) = manifest_retention {
            cfg.retention_secs = r;
        }
        if let Some(m) = manifest_max_bytes {
            cfg.max_size_bytes = m;
        }
        if let Some(r) = cli_retention_secs {
            cfg.retention_secs = r;
        }
        if let Some(m) = cli_max_size_bytes {
            cfg.max_size_bytes = m;
        }
        Ok(cfg)
    }

    /// Canonical content-addressed replay slice path (`replays/<sha256>`).
    pub fn replay_path(&self, digest: Digest) -> PathBuf {
        self.replays_dir().join(digest.to_hex())
    }

    /// `.json`-suffixed content-addressed replay slice path (`replays/<sha256>.json`).
    pub fn replay_json_path(&self, digest: Digest) -> PathBuf {
        self.replays_dir().join(format!("{}.json", digest.to_hex()))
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

    /// Atomically writes one run manifest at `runs/<run_id>.json` (scrubbing secrets).
    pub fn write_run_manifest(
        &self,
        run_id: &str,
        manifest: &JsonValue,
    ) -> Result<PathBuf, String> {
        if run_id.is_empty()
            || run_id.contains('/')
            || run_id.contains('\\')
            || run_id.contains("..")
        {
            return Err(format!("invalid run_id '{run_id}'"));
        }
        self.ensure_layout()?;
        let scrubbed = scrub_secret_fields(manifest);
        let path = self.runs_dir().join(format!("{run_id}.json"));
        atomic_write(&path, scrubbed.to_pretty_string().as_bytes())
            .map_err(|e| format!("failed to write run manifest {}: {e}", path.display()))?;
        Ok(path)
    }

    /// Lists and parses all run manifests under `runs/*.json` in deterministic sorted order.
    pub fn list_run_manifests(&self) -> Result<Vec<(String, JsonValue)>, String> {
        let dir = self.runs_dir();
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        reject_symlink_dir(&dir, "telemetry runs directory")?;
        let mut files = Vec::new();
        for entry_res in fs::read_dir(&dir)
            .map_err(|e| format!("failed to read telemetry runs dir {}: {e}", dir.display()))?
        {
            let entry =
                entry_res.map_err(|e| format!("failed to read telemetry runs entry: {e}"))?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("failed to inspect run manifest {}: {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink in telemetry runs directory: {}",
                    path.display()
                ));
            }
            if !meta.file_type().is_file() {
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
        self.ensure_layout()?;
        write_zst_ndjson_file(&self.metrics_path(), records)
    }

    /// Transparently reads zstd-compressed OR plain NDJSON records from `metrics.zst`
    /// (returns empty vec if absent).
    pub fn read_metrics_ndjson(&self) -> Result<Vec<JsonValue>, String> {
        read_ndjson_file(&self.metrics_path())
    }

    /// Compresses `records` as NDJSON using `/usr/bin/zstd -q -3` and atomically writes `shadow_diffs.zst`.
    pub fn write_shadow_diffs_ndjson(&self, records: &[JsonValue]) -> Result<(), String> {
        self.ensure_layout()?;
        write_zst_ndjson_file(&self.shadow_diffs_path(), records)
    }

    /// Transparently reads zstd-compressed OR plain NDJSON records from `shadow_diffs.zst`
    /// (returns empty vec if absent).
    pub fn read_shadow_diffs_ndjson(&self) -> Result<Vec<JsonValue>, String> {
        read_ndjson_file(&self.shadow_diffs_path())
    }

    /// Compresses `records` as NDJSON using `/usr/bin/zstd -q -3` and atomically writes `events.zst`.
    pub fn write_events_ndjson(&self, records: &[JsonValue]) -> Result<(), String> {
        self.ensure_layout()?;
        write_zst_ndjson_file(&self.events_path(), records)
    }

    /// Transparently reads zstd-compressed OR plain NDJSON per-event records from `events.zst`
    /// (returns empty vec if absent).
    pub fn read_events_ndjson(&self) -> Result<Vec<JsonValue>, String> {
        read_ndjson_file(&self.events_path())
    }

    /// Stores a content-addressed deterministic replay slice under `replays/<sha256>`.
    /// Automatically scrubs any `secret` fields before persisting.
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

    /// Stores a content-addressed deterministic replay slice under `replays/<sha256>.json`.
    /// Automatically scrubs any `secret` fields before persisting.
    pub fn put_replay_slice_json(&self, slice: &JsonValue) -> Result<Digest, String> {
        self.ensure_layout()?;
        let scrubbed = scrub_secret_fields(slice);
        let bytes = scrubbed.to_canonical_string().into_bytes();
        let digest = sha256(&bytes);
        let path = self.replay_json_path(digest);
        atomic_write(&path, &bytes)
            .map_err(|e| format!("failed to write replay slice {}: {e}", path.display()))?;
        Ok(digest)
    }

    /// Resolves either a full 64-hex SHA-256 digest OR a unique hex prefix (`>= 4` chars)
    /// against both `replays/<sha256>` and `replays/<sha256>.json`.
    pub fn resolve_replay_digest(&self, query: &str) -> Result<(Digest, PathBuf), String> {
        let q = query.trim();
        if q.is_empty()
            || q.contains('/')
            || q.contains('\\')
            || q.contains("..")
            || !q.bytes().all(|b| b.is_ascii_hexdigit())
        {
            return Err(format!(
                "invalid replay slice hash or prefix '{query}' (expected hexadecimal SHA-256 or prefix)"
            ));
        }
        let lower = q.to_ascii_lowercase();
        if lower.len() > 64 {
            return Err(format!(
                "invalid replay slice hash '{query}': length {} exceeds 64 hex chars",
                lower.len()
            ));
        }

        if lower.len() == 64 {
            let digest = Digest::from_hex(&lower)
                .map_err(|e| format!("invalid replay slice sha256: {e}"))?;
            let path = self.locate_replay_file(digest)?;
            return Ok((digest, path));
        }

        if lower.len() < 4 {
            return Err(format!(
                "replay slice prefix '{query}' is too short (minimum 4 hex characters)"
            ));
        }

        let candidates = self.list_replay_digests()?;
        let matches: Vec<Digest> = candidates
            .into_iter()
            .filter(|d| d.to_hex().starts_with(&lower))
            .collect();

        match matches.len() {
            0 => Err(format!(
                "no replay slice found matching prefix '{query}' in {}",
                self.replays_dir().display()
            )),
            1 => {
                let digest = matches[0];
                let path = self.locate_replay_file(digest)?;
                Ok((digest, path))
            }
            n => {
                let preview: Vec<String> = matches.iter().take(4).map(Digest::to_hex).collect();
                Err(format!(
                    "ambiguous replay slice prefix '{query}' matches {n} slices: {}",
                    preview.join(", ")
                ))
            }
        }
    }

    fn locate_replay_file(&self, digest: Digest) -> Result<PathBuf, String> {
        let bare = self.replay_path(digest);
        let json = self.replay_json_path(digest);
        let mut found = Vec::new();
        for candidate in [&bare, &json] {
            match fs::symlink_metadata(candidate) {
                Ok(meta) => {
                    if meta.file_type().is_symlink() {
                        return Err(format!(
                            "refusing symlink for replay slice {}",
                            candidate.display()
                        ));
                    }
                    if meta.file_type().is_file() {
                        found.push(candidate.clone());
                    }
                }
                Err(e) if e.kind() == ErrorKind::NotFound => continue,
                Err(e) => {
                    return Err(format!(
                        "failed to inspect replay slice {}: {e}",
                        candidate.display()
                    ));
                }
            }
        }
        if found.is_empty() {
            return Err(format!(
                "replay slice {digest} not found at {} or {}",
                bare.display(),
                json.display()
            ));
        }
        // If both `replays/<sha256>` and `replays/<sha256>.json` exist, verify neither is tampered.
        for dup in found.iter().skip(1) {
            let _ = read_verified_replay_file(digest, dup)?;
        }
        Ok(found.swap_remove(0))
    }

    /// Reads and SHA-256 verifies a content-addressed replay slice from `replays/<sha256>`
    /// or `replays/<sha256>.json` (transparently decoding zstd or plain JSON).
    pub fn get_replay_slice(&self, digest: Digest) -> Result<JsonValue, String> {
        let path = self.locate_replay_file(digest)?;
        read_verified_replay_file(digest, &path)
    }

    /// Resolves a full hash or unique prefix, verifies its SHA-256 integrity, and returns
    /// `(full_digest, path, parsed_json)`.
    pub fn get_replay_slice_by_prefix(
        &self,
        query: &str,
    ) -> Result<(Digest, PathBuf, JsonValue), String> {
        let (digest, path) = self.resolve_replay_digest(query)?;
        let val = read_verified_replay_file(digest, &path)?;
        Ok((digest, path, val))
    }

    /// Lists all content-addressed replay slice digests under `replays/` (supporting both
    /// `replays/<sha256>` and `replays/<sha256>.json`).
    pub fn list_replay_digests(&self) -> Result<Vec<Digest>, String> {
        let dir = self.replays_dir();
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        reject_symlink_dir(&dir, "telemetry replays directory")?;
        let mut set = BTreeSet::new();
        for entry_res in fs::read_dir(&dir)
            .map_err(|e| format!("failed to read replays dir {}: {e}", dir.display()))?
        {
            let entry = entry_res.map_err(|e| format!("failed to read replays entry: {e}"))?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("failed to inspect replay entry {}: {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink in telemetry replays directory: {}",
                    path.display()
                ));
            }
            if !meta.file_type().is_file() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.ends_with(".tmp") {
                continue;
            }
            let hex_part = name.strip_suffix(".json").unwrap_or(&name);
            if let Ok(d) = Digest::from_hex(hex_part) {
                set.insert(d);
            }
        }
        Ok(set.into_iter().collect())
    }

    /// Computes exact byte footprint across all files under `--telemetry-dir`.
    pub fn disk_usage(&self) -> Result<TelemetryDiskUsage, String> {
        let mut usage = TelemetryDiskUsage::default();
        if !self.root.exists() {
            return Ok(usage);
        }
        if let Some(sz) = regular_file_size(&self.metrics_path())? {
            usage.metrics_bytes = sz;
            usage.total_bytes = usage.total_bytes.saturating_add(sz);
            usage.file_count += 1;
        }
        if let Some(sz) = regular_file_size(&self.shadow_diffs_path())? {
            usage.shadow_diffs_bytes = sz;
            usage.total_bytes = usage.total_bytes.saturating_add(sz);
            usage.file_count += 1;
        }
        if let Some(sz) = regular_file_size(&self.events_path())? {
            usage.events_bytes = sz;
            usage.total_bytes = usage.total_bytes.saturating_add(sz);
            usage.file_count += 1;
        }
        let (runs_b, runs_n) = dir_regular_bytes(&self.runs_dir())?;
        usage.runs_bytes = runs_b;
        usage.total_bytes = usage.total_bytes.saturating_add(runs_b);
        usage.file_count += runs_n;

        let (replays_b, replays_n) = dir_regular_bytes(&self.replays_dir())?;
        usage.replays_bytes = replays_b;
        usage.total_bytes = usage.total_bytes.saturating_add(replays_b);
        usage.file_count += replays_n;

        // Account for any other regular files and subdirectories in telemetry root (including `.tmp`).
        if self.root.is_dir() {
            for entry_res in fs::read_dir(&self.root)
                .map_err(|e| format!("failed to read telemetry dir {}: {e}", self.root.display()))?
            {
                let entry =
                    entry_res.map_err(|e| format!("failed to read telemetry entry: {e}"))?;
                let path = entry.path();
                let name = entry.file_name().to_string_lossy().into_owned();
                if matches!(
                    name.as_str(),
                    "metrics.zst" | "shadow_diffs.zst" | "events.zst" | "runs" | "replays"
                ) {
                    continue;
                }
                let meta = fs::symlink_metadata(&path)
                    .map_err(|e| format!("failed to inspect {}: {e}", path.display()))?;
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "refusing symlink in telemetry directory: {}",
                        path.display()
                    ));
                }
                if meta.file_type().is_file() {
                    let sz = meta.len();
                    usage.other_bytes = usage.other_bytes.saturating_add(sz);
                    usage.total_bytes = usage.total_bytes.saturating_add(sz);
                    usage.file_count += 1;
                } else if meta.file_type().is_dir() {
                    let (sub_b, sub_n) = dir_regular_bytes(&path)?;
                    usage.other_bytes = usage.other_bytes.saturating_add(sub_b);
                    usage.total_bytes = usage.total_bytes.saturating_add(sub_b);
                    usage.file_count += sub_n;
                }
            }
        }
        Ok(usage)
    }

    /// Enforces `TelemetryRetentionConfig` (`retention_secs` TTL + `max_size_bytes` hard cap)
    /// deterministically relative to `now_unix_secs`, accounting for `.tmp` files, stray
    /// subdirectories, and `events.zst`/`shadow_diffs.zst`/`metrics.zst`.
    pub fn prune(
        &self,
        config: TelemetryRetentionConfig,
        now_unix_secs: u64,
        dry_run: bool,
    ) -> Result<PruneReport, String> {
        let before = self.disk_usage()?.total_bytes;
        let mut removed_paths: Vec<String> = Vec::new();
        let mut files_removed = 0usize;
        let mut records_pruned = 0usize;
        let mut simulated_bytes = before;

        if !self.root.exists() {
            return Ok(PruneReport {
                dry_run,
                retention_secs: config.retention_secs,
                max_size_bytes: config.max_size_bytes,
                bytes_before: 0,
                bytes_after: 0,
                bytes_reclaimed: 0,
                files_removed: 0,
                records_pruned: 0,
                removed_paths,
                within_cap: true,
            });
        }

        // Stage 1: Age-based TTL pruning (`now_unix_secs - ts >= retention_secs`) across
        // `runs/`, `replays/`, orphan `.tmp` files, and any stray root/subdir files.
        // Tuple: `(is_tmp, ts, rel_path, full_path, size)`.
        let mut survivors: Vec<(bool, u64, String, PathBuf, u64)> = Vec::new();
        for (dir, kind_label) in [(self.runs_dir(), "runs"), (self.replays_dir(), "replays")] {
            if !dir.is_dir() {
                continue;
            }
            reject_symlink_dir(&dir, kind_label)?;
            let mut entries = Vec::new();
            for entry_res in
                fs::read_dir(&dir).map_err(|e| format!("failed to read {}: {e}", dir.display()))?
            {
                let entry = entry_res.map_err(|e| format!("failed to read dir entry: {e}"))?;
                let path = entry.path();
                let meta = fs::symlink_metadata(&path)
                    .map_err(|e| format!("failed to inspect {}: {e}", path.display()))?;
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "refusing symlink in telemetry directory: {}",
                        path.display()
                    ));
                }
                if !meta.file_type().is_file() {
                    continue;
                }
                let name = entry.file_name().to_string_lossy().into_owned();
                let is_tmp = name.ends_with(".tmp");
                let size = meta.len();
                let ts = if is_tmp {
                    file_mtime_secs(&meta)
                } else {
                    extract_file_timestamp(&path, &meta)
                };
                let rel = format!("{kind_label}/{name}");
                entries.push((is_tmp, ts, rel, path, size));
            }
            entries.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.2.cmp(&b.2)));

            for (is_tmp, ts, rel, path, size) in entries {
                let expired = now_unix_secs.saturating_sub(ts) >= config.retention_secs;
                if expired {
                    if !dry_run {
                        fs::remove_file(&path).map_err(|e| {
                            format!(
                                "failed to remove expired telemetry file {}: {e}",
                                path.display()
                            )
                        })?;
                    }
                    files_removed += 1;
                    removed_paths.push(rel);
                    simulated_bytes = simulated_bytes.saturating_sub(size);
                } else {
                    survivors.push((is_tmp, ts, rel, path, size));
                }
            }
        }

        // Collect stray root files (`.tmp`, etc.) and files in any unexpected subdirectories.
        if self.root.is_dir() {
            let mut extra_entries = Vec::new();
            for entry_res in fs::read_dir(&self.root)
                .map_err(|e| format!("failed to read {}: {e}", self.root.display()))?
            {
                let entry = entry_res.map_err(|e| format!("failed to read dir entry: {e}"))?;
                let path = entry.path();
                let name = entry.file_name().to_string_lossy().into_owned();
                if matches!(
                    name.as_str(),
                    "runs" | "replays" | "metrics.zst" | "shadow_diffs.zst" | "events.zst"
                ) {
                    continue;
                }
                let meta = fs::symlink_metadata(&path)
                    .map_err(|e| format!("failed to inspect {}: {e}", path.display()))?;
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "refusing symlink in telemetry directory: {}",
                        path.display()
                    ));
                }
                if meta.file_type().is_file() {
                    let is_tmp = name.ends_with(".tmp");
                    let ts = file_mtime_secs(&meta);
                    extra_entries.push((is_tmp, ts, name, path, meta.len()));
                } else if meta.file_type().is_dir() {
                    collect_extra_subdir_files(&path, &name, &mut extra_entries)?;
                }
            }
            extra_entries.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.2.cmp(&b.2)));
            for (is_tmp, ts, rel, path, size) in extra_entries {
                let expired = now_unix_secs.saturating_sub(ts) >= config.retention_secs;
                if expired {
                    if !dry_run {
                        fs::remove_file(&path).map_err(|e| {
                            format!(
                                "failed to remove expired telemetry file {}: {e}",
                                path.display()
                            )
                        })?;
                    }
                    files_removed += 1;
                    removed_paths.push(rel);
                    simulated_bytes = simulated_bytes.saturating_sub(size);
                } else {
                    survivors.push((is_tmp, ts, rel, path, size));
                }
            }
        }

        // Age-prune timestamped NDJSON records inside `events.zst`, `metrics.zst`, and `shadow_diffs.zst`.
        let mut ndjson_phase1_state: Vec<(&str, PathBuf, u64, Vec<JsonValue>)> = Vec::new();
        for (path, rel_name) in [
            (self.events_path(), "events.zst"),
            (self.metrics_path(), "metrics.zst"),
            (self.shadow_diffs_path(), "shadow_diffs.zst"),
        ] {
            if let Some(old_size) = regular_file_size(&path)? {
                let recs = read_ndjson_file(&path)?;
                let mut any_ts = false;
                let mut kept = Vec::with_capacity(recs.len());
                let mut pruned_here = 0usize;
                for rec in &recs {
                    if let Some(ts) = extract_json_timestamp(rec) {
                        any_ts = true;
                        if now_unix_secs.saturating_sub(ts) >= config.retention_secs {
                            pruned_here += 1;
                            continue;
                        }
                    }
                    kept.push(rec.clone());
                }
                if any_ts && pruned_here > 0 {
                    records_pruned += pruned_here;
                    if kept.is_empty() {
                        if !dry_run {
                            fs::remove_file(&path).map_err(|e| {
                                format!("failed to remove emptied {}: {e}", path.display())
                            })?;
                        }
                        files_removed += 1;
                        removed_paths.push(rel_name.to_string());
                        simulated_bytes = simulated_bytes.saturating_sub(old_size);
                    } else {
                        let new_bytes = encode_zst_ndjson_bytes(&kept)?;
                        let new_size = new_bytes.len() as u64;
                        if !dry_run {
                            atomic_write(&path, &new_bytes).map_err(|e| {
                                format!("failed to rewrite {}: {e}", path.display())
                            })?;
                        }
                        simulated_bytes = simulated_bytes
                            .saturating_sub(old_size)
                            .saturating_add(new_size);
                        ndjson_phase1_state.push((rel_name, path, new_size, kept));
                    }
                } else if !any_ts {
                    let meta = fs::symlink_metadata(&path)
                        .map_err(|e| format!("failed to stat {}: {e}", path.display()))?;
                    let mtime = file_mtime_secs(&meta);
                    if now_unix_secs.saturating_sub(mtime) >= config.retention_secs {
                        records_pruned += recs.len();
                        if !dry_run {
                            fs::remove_file(&path).map_err(|e| {
                                format!("failed to remove expired {}: {e}", path.display())
                            })?;
                        }
                        files_removed += 1;
                        removed_paths.push(rel_name.to_string());
                        simulated_bytes = simulated_bytes.saturating_sub(old_size);
                    } else {
                        ndjson_phase1_state.push((rel_name, path, old_size, recs));
                    }
                } else {
                    ndjson_phase1_state.push((rel_name, path, old_size, recs));
                }
            }
        }

        // Stage 2: Enforce hard `max_size_bytes` cap by evicting orphan `.tmp` files first,
        // then oldest files.
        let mut cur_bytes = if dry_run {
            simulated_bytes
        } else {
            self.disk_usage()?.total_bytes
        };
        if cur_bytes > config.max_size_bytes {
            survivors.sort_by(|a, b| {
                b.0.cmp(&a.0)
                    .then_with(|| a.1.cmp(&b.1))
                    .then_with(|| a.2.cmp(&b.2))
            });
            for (_, _, rel, path, size) in survivors {
                if cur_bytes <= config.max_size_bytes {
                    break;
                }
                if !dry_run {
                    fs::remove_file(&path).map_err(|e| {
                        format!(
                            "failed to remove telemetry file {} to enforce max_size_bytes: {e}",
                            path.display()
                        )
                    })?;
                }
                files_removed += 1;
                removed_paths.push(rel);
                cur_bytes = cur_bytes.saturating_sub(size);
            }
        }

        // If STILL above `max_size_bytes`, ring-trim oldest records from `shadow_diffs.zst`,
        // then `events.zst`, then `metrics.zst` (matching `wrela-serve` Stage 3 order).
        if cur_bytes > config.max_size_bytes {
            ndjson_phase1_state.sort_by_key(|(rel, _, _, _)| match *rel {
                "shadow_diffs.zst" => 0u8,
                "events.zst" => 1u8,
                _ => 2u8,
            });
            for (rel_name, path, file_size, recs) in ndjson_phase1_state {
                if cur_bytes <= config.max_size_bytes {
                    break;
                }
                if recs.is_empty() {
                    if !dry_run {
                        let _ = fs::remove_file(&path);
                    }
                    files_removed += 1;
                    removed_paths.push(rel_name.to_string());
                    cur_bytes = cur_bytes.saturating_sub(file_size);
                    continue;
                }
                let other_bytes = cur_bytes.saturating_sub(file_size);
                let budget_for_file = config.max_size_bytes.saturating_sub(other_bytes);

                // Find largest suffix (newest records) whose zstd-encoded size <= budget_for_file.
                let mut best_tail: Option<(usize, Vec<u8>)> = None;
                if budget_for_file > 0 {
                    // Binary search for smallest start index in 1..=recs.len() that fits.
                    let mut lo = 1usize;
                    let mut hi = recs.len();
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        let encoded = encode_zst_ndjson_bytes(&recs[mid..])?;
                        if (encoded.len() as u64) <= budget_for_file {
                            best_tail = Some((mid, encoded));
                            hi = mid;
                        } else {
                            lo = mid + 1;
                        }
                    }
                    if best_tail.is_none() && lo < recs.len() {
                        let encoded = encode_zst_ndjson_bytes(&recs[lo..])?;
                        if (encoded.len() as u64) <= budget_for_file {
                            best_tail = Some((lo, encoded));
                        }
                    }
                }

                match best_tail {
                    Some((start_idx, encoded)) => {
                        records_pruned += start_idx;
                        let new_size = encoded.len() as u64;
                        if !dry_run {
                            atomic_write(&path, &encoded).map_err(|e| {
                                format!("failed to ring-trim {}: {e}", path.display())
                            })?;
                        }
                        cur_bytes = other_bytes.saturating_add(new_size);
                    }
                    None => {
                        records_pruned += recs.len();
                        if !dry_run {
                            fs::remove_file(&path).map_err(|e| {
                                format!("failed to remove {} to satisfy cap: {e}", path.display())
                            })?;
                        }
                        files_removed += 1;
                        removed_paths.push(rel_name.to_string());
                        cur_bytes = other_bytes;
                    }
                }
            }
        }

        let after = if dry_run {
            cur_bytes
        } else {
            self.disk_usage()?.total_bytes
        };
        let reclaimed = before.saturating_sub(after);
        Ok(PruneReport {
            dry_run,
            retention_secs: config.retention_secs,
            max_size_bytes: config.max_size_bytes,
            bytes_before: before,
            bytes_after: after,
            bytes_reclaimed: reclaimed,
            files_removed,
            records_pruned,
            removed_paths,
            within_cap: after <= config.max_size_bytes,
        })
    }

    /// Convenience wrapper calling `prune` with the current wall-clock Unix timestamp.
    pub fn prune_now(
        &self,
        config: TelemetryRetentionConfig,
        dry_run: bool,
    ) -> Result<PruneReport, String> {
        self.prune(config, current_unix_secs(), dry_run)
    }
}

fn read_verified_replay_file(digest: Digest, path: &Path) -> Result<JsonValue, String> {
    let bytes = fs::read(path)
        .map_err(|e| format!("failed to read replay slice {}: {e}", path.display()))?;
    let actual = sha256(&bytes);
    if actual != digest {
        return Err(format!(
            "corrupt replay slice {}: expected SHA-256 {digest}, found {actual}",
            path.display()
        ));
    }
    let decoded = maybe_decompress_zstd(&bytes)
        .map_err(|e| format!("failed to decode replay slice {}: {e}", path.display()))?;
    let text = std::str::from_utf8(&decoded)
        .map_err(|e| format!("replay slice {digest} is not valid UTF-8: {e}"))?;
    parse_json(text).map_err(|e| format!("malformed replay slice {digest}: {e}"))
}

fn reject_symlink_dir(path: &Path, label: &str) -> Result<(), String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("failed to inspect {label} {}: {e}", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!("refusing symlink for {label} {}", path.display()));
    }
    Ok(())
}

fn regular_file_size(path: &Path) -> Result<Option<u64>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink in telemetry directory: {}",
                    path.display()
                ));
            }
            if meta.file_type().is_file() {
                Ok(Some(meta.len()))
            } else {
                Ok(None)
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("failed to inspect {}: {e}", path.display())),
    }
}

fn dir_regular_bytes(dir: &Path) -> Result<(u64, usize), String> {
    if !dir.is_dir() {
        return Ok((0, 0));
    }
    reject_symlink_dir(dir, "telemetry subdirectory")?;
    let mut bytes = 0u64;
    let mut count = 0usize;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        for entry_res in fs::read_dir(&cur)
            .map_err(|e| format!("failed to read telemetry subdir {}: {e}", cur.display()))?
        {
            let entry = entry_res.map_err(|e| format!("failed to read subdir entry: {e}"))?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("failed to inspect {}: {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink in telemetry directory: {}",
                    path.display()
                ));
            }
            if meta.file_type().is_dir() {
                stack.push(path);
            } else if meta.file_type().is_file() {
                bytes = bytes.saturating_add(meta.len());
                count += 1;
            }
        }
    }
    Ok((bytes, count))
}

fn collect_extra_subdir_files(
    dir: &Path,
    rel_prefix: &str,
    out: &mut Vec<(bool, u64, String, PathBuf, u64)>,
) -> Result<(), String> {
    let mut stack = vec![(dir.to_path_buf(), rel_prefix.to_string())];
    while let Some((cur, prefix)) = stack.pop() {
        for entry_res in
            fs::read_dir(&cur).map_err(|e| format!("failed to read {}: {e}", cur.display()))?
        {
            let entry = entry_res.map_err(|e| format!("failed to read dir entry: {e}"))?;
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().into_owned();
            let rel = format!("{prefix}/{name}");
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("failed to inspect {}: {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink in telemetry directory: {}",
                    path.display()
                ));
            }
            if meta.file_type().is_dir() {
                stack.push((path, rel));
            } else if meta.file_type().is_file() {
                let is_tmp = name.ends_with(".tmp");
                let ts = file_mtime_secs(&meta);
                out.push((is_tmp, ts, rel, path, meta.len()));
            }
        }
    }
    Ok(())
}

fn file_mtime_secs(meta: &fs::Metadata) -> u64 {
    meta.modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn extract_json_timestamp(val: &JsonValue) -> Option<u64> {
    for key in [
        "timestamp_unix_secs",
        "timestamp_secs",
        "ts_unix_secs",
        "started_unix_secs",
        "captured_unix_secs",
        "unix_secs",
    ] {
        if let Some(ts) = val.get(key).and_then(JsonValue::as_u64) {
            return Some(ts);
        }
    }
    None
}

fn extract_file_timestamp(path: &Path, meta: &fs::Metadata) -> u64 {
    if let Ok(bytes) = fs::read(path)
        && let Ok(decoded) = maybe_decompress_zstd(&bytes)
        && let Ok(text) = std::str::from_utf8(&decoded)
        && let Ok(val) = parse_json(text)
        && let Some(ts) = extract_json_timestamp(&val)
    {
        return ts;
    }
    file_mtime_secs(meta)
}

// ---------------------------------------------------------------------------
// Secret scrubbing & leakage verifier
// ---------------------------------------------------------------------------

fn strip_array_index_suffix(s: &str) -> &str {
    let mut cur = s.trim();
    while cur.ends_with(']') {
        let Some(open) = cur.rfind('[') else {
            break;
        };
        cur = &cur[..open];
    }
    cur
}

fn is_secret_key_segment(lower_seg: &str) -> bool {
    if lower_seg.is_empty() || lower_seg == "is_secret" {
        return false;
    }
    matches!(
        lower_seg,
        "secret"
            | "secrets"
            | "password"
            | "passwd"
            | "token"
            | "api_key"
            | "apikey"
            | "private_key"
            | "credential"
            | "credentials"
            | "authorization"
            | "bearer"
            | "cookie"
            | "session_key"
            | "access_key"
            | "client_secret"
            | "signing_key"
    ) || lower_seg.starts_with("secret_")
        || lower_seg.ends_with("_secret")
        || lower_seg.ends_with("_password")
        || lower_seg.ends_with("_passwd")
        || lower_seg.ends_with("_token")
        || lower_seg.ends_with("_api_key")
        || lower_seg.ends_with("_apikey")
        || lower_seg.ends_with("_private_key")
        || lower_seg.ends_with("_credential")
        || lower_seg.ends_with("_credentials")
        || lower_seg.ends_with("_signing_key")
        || lower_seg.starts_with("auth_")
        || lower_seg.starts_with("private_")
        || lower_seg.starts_with("bearer_")
}

/// Returns `true` when `key` identifies a `secret`-graded or credential field.
///
/// Strips trailing `[...]` array index suffixes and checks BOTH the full normalized key
/// and every `.`-separated compose segment / leaf (e.g. `"auth.secret_nonce"`,
/// `"vault.password"`, `"api_secret[0]"`, `"password[0]"`).
pub fn is_secret_key(key: &str) -> bool {
    let lower = key.to_ascii_lowercase();
    let full_norm = strip_array_index_suffix(&lower);
    if is_secret_key_segment(full_norm) {
        return true;
    }
    if lower.contains('.') {
        for seg in lower.split('.') {
            if is_secret_key_segment(strip_array_index_suffix(seg)) {
                return true;
            }
        }
    }
    false
}

fn is_secret_grade_metadata_key(lower: &str) -> bool {
    matches!(
        lower,
        "grade"
            | "secrecy"
            | "classification"
            | "is_secret"
            | "confidential"
            | "field"
            | "type"
            | "name"
    )
}

fn object_is_secret_graded(entries: &[(String, JsonValue)]) -> bool {
    entries.iter().any(|(k, v)| {
        let lower = k.to_ascii_lowercase();
        if matches!(lower.as_str(), "grade" | "secrecy" | "classification")
            && let Some(s) = v.as_str()
        {
            return s.eq_ignore_ascii_case("secret");
        }
        if matches!(lower.as_str(), "is_secret" | "confidential") {
            return v.as_bool() == Some(true);
        }
        false
    })
}

/// Recursively redacts any JSON object key whose name marks a `secret`-graded or credential
/// field, as well as every non-metadata key inside Core #3 secret-graded objects
/// (such as `{"grade": "secret", ...}` or `{"is_secret": true, ...}`), so secrets never
/// leak into telemetry or exported feed bundles.
pub fn scrub_secret_fields(val: &JsonValue) -> JsonValue {
    match val {
        JsonValue::Array(items) => {
            JsonValue::Array(items.iter().map(scrub_secret_fields).collect())
        }
        JsonValue::Object(entries) => {
            let tagged_secret = object_is_secret_graded(entries);
            JsonValue::Object(
                entries
                    .iter()
                    .map(|(k, v)| {
                        let lower = k.to_ascii_lowercase();
                        let should_redact = if tagged_secret {
                            !is_secret_grade_metadata_key(&lower)
                        } else {
                            is_secret_key(k)
                        };
                        if should_redact {
                            (k.clone(), JsonValue::from(REDACTED_MARKER))
                        } else {
                            (k.clone(), scrub_secret_fields(v))
                        }
                    })
                    .collect(),
            )
        }
        other => other.clone(),
    }
}

fn string_has_unredacted_secret_marker(s: &str) -> Option<&'static str> {
    if is_redacted_marker(s) {
        return None;
    }
    const PREFIX_MARKERS: &[(&str, &str)] = &[
        ("sk_live_", "live API key marker 'sk_live_'"),
        ("sk_test_", "test API key marker 'sk_test_'"),
        ("ghp_", "GitHub personal access token marker 'ghp_'"),
        ("glpat-", "GitLab token marker 'glpat-'"),
        ("-----BEGIN PRIVATE KEY-----", "PEM private key header"),
        (
            "-----BEGIN RSA PRIVATE KEY-----",
            "PEM RSA private key header",
        ),
        (
            "-----BEGIN EC PRIVATE KEY-----",
            "PEM EC private key header",
        ),
        ("SECRET:", "explicit unredacted 'SECRET:' marker"),
    ];
    for &(needle, desc) in PREFIX_MARKERS {
        if s.contains(needle) {
            return Some(desc);
        }
    }
    if let Some(rest) = s.strip_prefix("Bearer ")
        && !rest.trim().is_empty()
        && !is_redacted_marker(rest.trim())
    {
        return Some("unredacted 'Bearer ' authorization token");
    }
    for (pos, _) in s.match_indices("AKIA") {
        let rest = &s[pos + 4..];
        if rest.len() >= 16
            && rest.as_bytes()[..16]
                .iter()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit())
        {
            return Some("AWS access key marker 'AKIA...'");
        }
    }
    None
}

fn collect_secret_leaks(val: &JsonValue, path: &str, out: &mut Vec<String>) {
    match val {
        JsonValue::Array(items) => {
            for (idx, item) in items.iter().enumerate() {
                collect_secret_leaks(item, &format!("{path}[{idx}]"), out);
            }
        }
        JsonValue::Object(entries) => {
            let tagged_secret = object_is_secret_graded(entries);
            for (k, v) in entries {
                let child_path = format!("{path}.{k}");
                let lower = k.to_ascii_lowercase();
                let must_be_redacted = if tagged_secret {
                    !is_secret_grade_metadata_key(&lower)
                } else {
                    is_secret_key(k)
                };
                if must_be_redacted {
                    let is_safe =
                        matches!(v, JsonValue::Null) || v.as_str().is_some_and(is_redacted_marker);
                    if !is_safe {
                        out.push(format!(
                            "{child_path}: unredacted secret field (expected {REDACTED_MARKER} or {REDACTED_SECRET_MARKER})"
                        ));
                    }
                } else {
                    collect_secret_leaks(v, &child_path, out);
                }
            }
        }
        JsonValue::Str(s) => {
            if let Some(reason) = string_has_unredacted_secret_marker(s) {
                out.push(format!("{path}: contains {reason}"));
            }
        }
        _ => {}
    }
}

/// Scans `val` recursively and returns all JSON paths containing unredacted `secret` fields
/// or raw credential/secret markers.
pub fn find_unredacted_secret_leaks(val: &JsonValue) -> Vec<String> {
    let mut leaks = Vec::new();
    collect_secret_leaks(val, "$", &mut leaks);
    leaks
}

/// Verifies that zero unredacted `secret` fields or raw secret markers exist in `val`.
pub fn verify_no_unredacted_secrets(val: &JsonValue) -> Result<(), String> {
    let leaks = find_unredacted_secret_leaks(val);
    if leaks.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "secret redaction verification failed ({} unredacted marker(s)): {}",
            leaks.len(),
            leaks.join("; ")
        ))
    }
}

/// Scrubs all `secret`-keyed/graded fields and verifies zero raw secret markers remain.
pub fn scrub_and_verify_secrets(val: &JsonValue) -> Result<JsonValue, String> {
    let scrubbed = scrub_secret_fields(val);
    verify_no_unredacted_secrets(&scrubbed)?;
    Ok(scrubbed)
}

const STATE_ARRAY_KEYS: &[&str] = &[
    "pre_state",
    "post_state",
    "primary_state",
    "shadow_state",
    "primary_post_state",
    "shadow_post_state",
    "final_state",
    "expected_final_state",
    "recorded_final_state",
    "durable_words",
];

fn collect_secret_index_leaks(
    val: &JsonValue,
    path: &str,
    secret_word_indices: &BTreeSet<usize>,
    secret_arg_indices: &BTreeSet<usize>,
    out: &mut Vec<String>,
) {
    match val {
        JsonValue::Array(items) => {
            for (idx, item) in items.iter().enumerate() {
                collect_secret_index_leaks(
                    item,
                    &format!("{path}[{idx}]"),
                    secret_word_indices,
                    secret_arg_indices,
                    out,
                );
            }
        }
        JsonValue::Object(entries) => {
            for (k, v) in entries {
                let child_path = format!("{path}.{k}");
                if !secret_word_indices.is_empty()
                    && STATE_ARRAY_KEYS.contains(&k.as_str())
                    && let Some(arr) = v.as_array()
                {
                    for &widx in secret_word_indices {
                        if let Some(slot) = arr.get(widx) {
                            let is_safe = matches!(slot, JsonValue::Null)
                                || slot.as_str().is_some_and(is_redacted_marker);
                            if !is_safe {
                                out.push(format!(
                                    "{child_path}[{widx}]: unredacted value at Core #3 secret word index {widx}"
                                ));
                            }
                        }
                    }
                    continue;
                }
                if !secret_word_indices.is_empty()
                    && k == "state_diff"
                    && let Some(arr) = v.as_array()
                {
                    for (eidx, entry) in arr.iter().enumerate() {
                        if let Some(widx_u64) = entry.get("word_index").and_then(JsonValue::as_u64)
                            && let Ok(widx) = usize::try_from(widx_u64)
                            && secret_word_indices.contains(&widx)
                        {
                            for side in ["primary", "shadow"] {
                                if let Some(sv) = entry.get(side) {
                                    let is_safe = matches!(sv, JsonValue::Null)
                                        || sv.as_str().is_some_and(is_redacted_marker);
                                    if !is_safe {
                                        out.push(format!(
                                            "{child_path}[{eidx}].{side}: unredacted secret word_index {widx}"
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                if !secret_arg_indices.is_empty()
                    && k == "args"
                    && let Some(arr) = v.as_array()
                {
                    for &aidx in secret_arg_indices {
                        if let Some(slot) = arr.get(aidx) {
                            let is_safe = matches!(slot, JsonValue::Null)
                                || slot.as_str().is_some_and(is_redacted_marker);
                            if !is_safe {
                                out.push(format!(
                                    "{child_path}[{aidx}]: unredacted value at Core #3 secret arg index {aidx}"
                                ));
                            }
                        }
                    }
                    continue;
                }
                collect_secret_index_leaks(
                    v,
                    &child_path,
                    secret_word_indices,
                    secret_arg_indices,
                    out,
                );
            }
        }
        _ => {}
    }
}

/// Scans `val` recursively for any unredacted integer/raw values sitting at `.wrela` Core #3
/// `secret_word_indices` inside state arrays / `state_diff` or `secret_arg_indices` inside
/// event `args`.
pub fn find_unredacted_secret_index_leaks(
    val: &JsonValue,
    secret_word_indices: &BTreeSet<usize>,
    secret_arg_indices: &BTreeSet<usize>,
) -> Vec<String> {
    if secret_word_indices.is_empty() && secret_arg_indices.is_empty() {
        return Vec::new();
    }
    let mut leaks = Vec::new();
    collect_secret_index_leaks(
        val,
        "$",
        secret_word_indices,
        secret_arg_indices,
        &mut leaks,
    );
    leaks
}

/// Verifies zero unredacted values appear at `.wrela` `secret_word_indices` or `secret_arg_indices`.
pub fn verify_no_unredacted_secret_indices(
    val: &JsonValue,
    secret_word_indices: &BTreeSet<usize>,
    secret_arg_indices: &BTreeSet<usize>,
) -> Result<(), String> {
    let leaks = find_unredacted_secret_index_leaks(val, secret_word_indices, secret_arg_indices);
    if leaks.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "Core #3 secret_word_indices verification failed ({} unredacted slot(s)): {}",
            leaks.len(),
            leaks.join("; ")
        ))
    }
}

// ---------------------------------------------------------------------------
// Transparent zstd / plain NDJSON helpers
// ---------------------------------------------------------------------------

fn encode_zst_ndjson_bytes(records: &[JsonValue]) -> Result<Vec<u8>, String> {
    let mut raw = String::new();
    for rec in records {
        raw.push_str(&scrub_secret_fields(rec).to_canonical_string());
        raw.push('\n');
    }
    zstd_compress(raw.as_bytes()).map_err(|e| format!("zstd compression failed: {e}"))
}

/// Scrubs `records`, encodes as canonical NDJSON compressed via `/usr/bin/zstd -q -3`,
/// and atomically writes `path`.
pub fn write_zst_ndjson_file(path: &Path, records: &[JsonValue]) -> Result<(), String> {
    let compressed = encode_zst_ndjson_bytes(records)?;
    atomic_write(path, &compressed).map_err(|e| format!("failed to write {}: {e}", path.display()))
}

/// Transparently reads both real zstd-compressed and plain UTF-8 NDJSON from `path`
/// (returns an empty `Vec` if `path` does not exist; refuses symlinks).
pub fn read_ndjson_file(path: &Path) -> Result<Vec<JsonValue>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("refusing symlink at {}", path.display()));
            }
            if !meta.file_type().is_file() {
                return Err(format!("refusing non-regular file at {}", path.display()));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => {
            return Err(format!("failed to inspect {}: {e}", path.display()));
        }
    }
    let raw_bytes =
        fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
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

// ---------------------------------------------------------------------------
// Shared exact integer math & formatting utilities (zero floats)
// ---------------------------------------------------------------------------

/// Returns the current Unix timestamp in seconds (or `0` if clock precedes epoch).
pub fn current_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

/// Exact nearest-rank percentile (`pct` in `1..=100`) over a pre-sorted slice.
pub fn percentile_nearest_rank(sorted: &[u64], pct: u64) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let p = pct.clamp(1, 100);
    let n = sorted.len() as u64;
    let rank = ((p as u128) * (n as u128)).div_ceil(100) as usize;
    let idx = rank.saturating_sub(1).min(sorted.len() - 1);
    sorted[idx]
}

/// Formats basis points (`10_000 == 100.00%`) as an exact two-decimal percentage string.
pub fn format_bps_pct(bps: u64) -> String {
    format!("{}.{:02}%", bps / 100, bps % 100)
}

/// Formats a byte count using exact integer arithmetic (`B`, `KiB`, `MiB`, `GiB`).
pub fn format_bytes_human(bytes: u64) -> String {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * 1024;
    const GIB: u64 = 1024 * 1024 * 1024;
    if bytes >= GIB {
        let hundredths = (bytes as u128) * 100 / (GIB as u128);
        format!("{}.{:02} GiB", hundredths / 100, hundredths % 100)
    } else if bytes >= MIB {
        let hundredths = (bytes as u128) * 100 / (MIB as u128);
        format!("{}.{:02} MiB", hundredths / 100, hundredths % 100)
    } else if bytes >= KIB {
        let hundredths = (bytes as u128) * 100 / (KIB as u128);
        format!("{}.{:02} KiB", hundredths / 100, hundredths % 100)
    } else {
        format!("{bytes} B")
    }
}

/// Parses a decimal or `0x`-prefixed hexadecimal `u64`.
pub fn parse_u64_token(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex u64 '{s}': {e}"))
    } else {
        s.parse::<u64>()
            .map_err(|e| format!("invalid decimal u64 '{s}': {e}"))
    }
}

/// Parses a comma-separated list of `u64` values (empty string yields empty vec).
pub fn parse_u64_csv(raw: &str) -> Result<Vec<u64>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    trimmed.split(',').map(parse_u64_token).collect()
}
