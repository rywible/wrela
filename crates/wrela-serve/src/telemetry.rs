//! Built-in content-addressed telemetry stack (`--telemetry-dir`, default `.wrela-runtime/telemetry/`),
//! `deploy telemetry` bounds enforcement (`TelemetryPolicy`), and remote sink exports.
//!
//! File layout matches `wrela-obs`'s exact schema:
//! - `runs/<run_id>.json` — run manifest with `kernel_id`, primary & shadow `behavior_id`,
//!   `deploy_id`, `bin_digest`, timestamps, `telemetry_config`, and optional `topology`.
//! - `metrics.zst`        — real zstd-compressed NDJSON (`wrela_gate::zstd_codec`) of per-handler
//!   `ok`/`reject`/`capability_denied` counts, wall-clock p50/p99 us, `fsync` overhead us,
//!   `CostVec` vs. `CostBound` headroom, and outbound effect counts.
//! - `shadow_diffs.zst`   — real zstd-compressed NDJSON of scrubbed `ShadowDiffRecord`s.
//! - `replays/<sha256>`   — content-addressed canonical JSON deterministic replay slices with
//!   `sha256(file_bytes) == <sha256>` and all Core #3 `secret` indices scrubbed BEFORE disk write.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{ErrorKind, Write};
use std::net::{SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use wrela_gate::cas::atomic_write;
use wrela_gate::json::{JsonValue, parse_json};
use wrela_gate::kernel_id::KernelId;
use wrela_gate::scratch::reject_path_overlapping_cas;
use wrela_gate::zstd_codec::{maybe_decompress_zstd, zstd_compress};
use wrela_spec::{BehaviorId, BudgetExpr, CostBound, CostVec, DeployId, Digest, sha256};

use crate::scrub::SecretScrubber;
use crate::topology::TopologyBinding;

/// Default telemetry retention period (7 days in seconds), matching `docs/V3_PLUS_ROADMAP.md`.
pub const DEFAULT_TELEMETRY_RETENTION_SECS: u64 = 7 * 24 * 3600;

/// Default telemetry hard disk cap (2 GiB), matching `docs/V3_PLUS_ROADMAP.md`.
pub const DEFAULT_TELEMETRY_MAX_SIZE_BYTES: u64 = 2 * 1024 * 1024 * 1024;

/// Maximum per-handler latency samples retained in memory for exact nearest-rank p50/p99.
const MAX_LATENCY_SAMPLES: usize = 4096;

/// Short timeout applied to optional remote `wrela_collector:<addr>` TCP pushes.
const COLLECTOR_TCP_TIMEOUT: Duration = Duration::from_secs(2);

/// Replay slice capture policy configured in `deploy telemetry { replays = ... }`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ReplayCapturePolicy {
    #[default]
    OnDivergenceOrReject,
    Always,
    Never,
}

impl ReplayCapturePolicy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::OnDivergenceOrReject => "on_divergence_or_reject",
            Self::Always => "always",
            Self::Never => "never",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "on_divergence_or_reject" => Ok(Self::OnDivergenceOrReject),
            "always" => Ok(Self::Always),
            "never" => Ok(Self::Never),
            other => Err(format!(
                "invalid telemetry replay policy '{other}' (expected 'on_divergence_or_reject', 'always', or 'never')"
            )),
        }
    }

    pub const fn should_capture(self, diverged: bool, rejected_or_denied: bool) -> bool {
        match self {
            Self::OnDivergenceOrReject => diverged || rejected_or_denied,
            Self::Always => true,
            Self::Never => false,
        }
    }
}

/// Optional export sink configured in `deploy telemetry { sink = ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum TelemetrySink {
    #[default]
    LocalRing,
    OtlpFile(PathBuf),
    PrometheusFile(PathBuf),
    WrelaCollector(SocketAddr),
}

impl TelemetrySink {
    pub fn parse(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        if trimmed == "local_ring" {
            return Ok(Self::LocalRing);
        }
        if let Some(p) = trimmed.strip_prefix("otlp_file:") {
            if p.is_empty() {
                return Err("otlp_file:<path> sink requires a non-empty file path".to_string());
            }
            return Ok(Self::OtlpFile(PathBuf::from(p)));
        }
        if let Some(p) = trimmed.strip_prefix("prometheus_file:") {
            if p.is_empty() {
                return Err(
                    "prometheus_file:<path> sink requires a non-empty file path".to_string()
                );
            }
            return Ok(Self::PrometheusFile(PathBuf::from(p)));
        }
        if let Some(addr_raw) = trimmed.strip_prefix("wrela_collector:") {
            let addr: SocketAddr = addr_raw.trim().parse().map_err(|e| {
                format!(
                    "invalid wrela_collector:<addr> socket address '{addr_raw}': {e}"
                )
            })?;
            return Ok(Self::WrelaCollector(addr));
        }
        Err(format!(
            "invalid telemetry sink '{trimmed}' (expected 'local_ring', 'otlp_file:<path>', 'prometheus_file:<path>', or 'wrela_collector:<addr>')"
        ))
    }

    pub fn to_config_string(&self) -> String {
        match self {
            Self::LocalRing => "local_ring".to_string(),
            Self::OtlpFile(p) => format!("otlp_file:{}", p.display()),
            Self::PrometheusFile(p) => format!("prometheus_file:{}", p.display()),
            Self::WrelaCollector(addr) => format!("wrela_collector:{addr}"),
        }
    }

    /// Validates any file-backed sink path against symlinks and `.cas/` overlap.
    pub fn validate_paths(&self, cas_root: &Path) -> Result<(), String> {
        match self {
            Self::LocalRing | Self::WrelaCollector(_) => Ok(()),
            Self::OtlpFile(p) => validate_sink_file_path(p, "otlp_file sink", cas_root),
            Self::PrometheusFile(p) => validate_sink_file_path(p, "prometheus_file sink", cas_root),
        }
    }
}

fn validate_sink_file_path(path: &Path, label: &str, cas_root: &Path) -> Result<(), String> {
    if path.as_os_str().is_empty() || path.file_name().is_none() {
        return Err(format!(
            "invalid {label} path '{}' (must be a regular file path)",
            path.display()
        ));
    }
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("refusing symlink for {label} {}", path.display()));
            }
            if !meta.file_type().is_file() {
                return Err(format!(
                    "refusing non-regular file for {label} {}",
                    path.display()
                ));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!("failed to inspect {label} {}: {e}", path.display()));
        }
    }
    let _ = reject_path_overlapping_cas(path, label, cas_root, false)?;
    Ok(())
}

/// Bounded operational telemetry policy matching `deploy telemetry { ... }` (strictly in `DeployId`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TelemetryPolicy {
    pub retention_secs: u64,
    pub max_size_bytes: u64,
    pub replays: ReplayCapturePolicy,
    pub sink: TelemetrySink,
}

impl Default for TelemetryPolicy {
    fn default() -> Self {
        Self {
            retention_secs: DEFAULT_TELEMETRY_RETENTION_SECS,
            max_size_bytes: DEFAULT_TELEMETRY_MAX_SIZE_BYTES,
            replays: ReplayCapturePolicy::OnDivergenceOrReject,
            sink: TelemetrySink::LocalRing,
        }
    }
}

impl TelemetryPolicy {
    pub fn validate(&self, cas_root: &Path) -> Result<(), String> {
        self.sink.validate_paths(cas_root)
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("retention_secs", JsonValue::Uint(self.retention_secs)),
            ("max_size_bytes", JsonValue::Uint(self.max_size_bytes)),
            ("replays", JsonValue::from(self.replays.as_str())),
            ("sink", JsonValue::Str(self.sink.to_config_string())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let entries = val
            .as_object()
            .ok_or_else(|| "telemetry policy must be a JSON object".to_string())?;
        const ALLOWED: &[&str] = &["retention_secs", "max_size_bytes", "replays", "sink"];
        for (k, _) in entries {
            if !ALLOWED.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' in telemetry policy"));
            }
        }
        let retention_secs = match val.get("retention_secs") {
            None => DEFAULT_TELEMETRY_RETENTION_SECS,
            Some(v) => v
                .as_u64()
                .ok_or_else(|| "telemetry policy 'retention_secs' must be a u64".to_string())?,
        };
        let max_size_bytes = match val.get("max_size_bytes") {
            None => DEFAULT_TELEMETRY_MAX_SIZE_BYTES,
            Some(v) => v
                .as_u64()
                .ok_or_else(|| "telemetry policy 'max_size_bytes' must be a u64".to_string())?,
        };
        let replays = match val.get("replays") {
            None => ReplayCapturePolicy::OnDivergenceOrReject,
            Some(v) => ReplayCapturePolicy::parse(
                v.as_str()
                    .ok_or_else(|| "telemetry policy 'replays' must be a string".to_string())?,
            )?,
        };
        let sink = match val.get("sink") {
            None => TelemetrySink::LocalRing,
            Some(v) => TelemetrySink::parse(
                v.as_str()
                    .ok_or_else(|| "telemetry policy 'sink' must be a string".to_string())?,
            )?,
        };
        Ok(Self {
            retention_secs,
            max_size_bytes,
            replays,
            sink,
        })
    }
}

/// Exact integer `CostVec` vs. `CostBound` and spec `BudgetExpr` headroom.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CostHeadroom {
    pub representative_n: u64,
    pub cost_vec: CostVec,
    pub bound_at_n: CostVec,
    pub bound_total_steps: u64,
    pub budget_steps: u64,
    pub alu_headroom: u64,
    pub mem_headroom: u64,
    pub branch_headroom: u64,
    pub mul_div_headroom: u64,
    pub total_headroom: u64,
    pub budget_headroom: u64,
}

impl CostHeadroom {
    pub const fn compute(
        cost_vec: CostVec,
        cost_bound: CostBound,
        representative_n: u64,
        spec_budget: BudgetExpr,
    ) -> Self {
        let bound_at_n = cost_bound.eval(representative_n);
        let bound_total_steps = cost_bound.total_steps(representative_n);
        let budget_steps = spec_budget.eval(representative_n);
        Self {
            representative_n,
            cost_vec,
            bound_at_n,
            bound_total_steps,
            budget_steps,
            alu_headroom: bound_at_n.alu.saturating_sub(cost_vec.alu),
            mem_headroom: bound_at_n.mem.saturating_sub(cost_vec.mem),
            branch_headroom: bound_at_n.branch.saturating_sub(cost_vec.branch),
            mul_div_headroom: bound_at_n.mul_div.saturating_sub(cost_vec.mul_div),
            total_headroom: bound_total_steps.saturating_sub(cost_vec.total()),
            budget_headroom: budget_steps.saturating_sub(bound_total_steps),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("representative_n", JsonValue::Uint(self.representative_n)),
            (
                "cost_vec",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(self.cost_vec.alu)),
                    ("mem", JsonValue::Uint(self.cost_vec.mem)),
                    ("branch", JsonValue::Uint(self.cost_vec.branch)),
                    ("mul_div", JsonValue::Uint(self.cost_vec.mul_div)),
                    ("total", JsonValue::Uint(self.cost_vec.total())),
                ]),
            ),
            (
                "cost_bound",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(self.bound_at_n.alu)),
                    ("mem", JsonValue::Uint(self.bound_at_n.mem)),
                    ("branch", JsonValue::Uint(self.bound_at_n.branch)),
                    ("mul_div", JsonValue::Uint(self.bound_at_n.mul_div)),
                    ("total_steps", JsonValue::Uint(self.bound_total_steps)),
                ]),
            ),
            ("budget_steps", JsonValue::Uint(self.budget_steps)),
            (
                "headroom",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(self.alu_headroom)),
                    ("mem", JsonValue::Uint(self.mem_headroom)),
                    ("branch", JsonValue::Uint(self.branch_headroom)),
                    ("mul_div", JsonValue::Uint(self.mul_div_headroom)),
                    ("total_steps", JsonValue::Uint(self.total_headroom)),
                    ("budget_headroom", JsonValue::Uint(self.budget_headroom)),
                ]),
            ),
        ])
    }
}

/// Per-handler counters and latency distributions tracked live by `ServeRuntime`.
#[derive(Debug, Clone)]
pub struct HandlerMetrics {
    pub cmd_id: u64,
    pub handler_name: String,
    pub ok_count: u64,
    pub reject_count: u64,
    pub capability_denied_count: u64,
    pub outbound_effect_count: u64,
    pub fsync_total_us: u64,
    latencies_us: Vec<u64>,
    fsync_latencies_us: Vec<u64>,
}

impl HandlerMetrics {
    pub fn new(cmd_id: u64, handler_name: String) -> Self {
        Self {
            cmd_id,
            handler_name,
            ok_count: 0,
            reject_count: 0,
            capability_denied_count: 0,
            outbound_effect_count: 0,
            fsync_total_us: 0,
            latencies_us: Vec::new(),
            fsync_latencies_us: Vec::new(),
        }
    }

    pub fn record(
        &mut self,
        status_kind: HandlerOutcomeKind,
        latency_us: u64,
        fsync_us: u64,
        outbound_effects: u64,
    ) {
        match status_kind {
            HandlerOutcomeKind::Ok => self.ok_count += 1,
            HandlerOutcomeKind::Reject => self.reject_count += 1,
            HandlerOutcomeKind::CapabilityDenied => self.capability_denied_count += 1,
        }
        self.outbound_effect_count = self.outbound_effect_count.saturating_add(outbound_effects);
        self.fsync_total_us = self.fsync_total_us.saturating_add(fsync_us);
        push_bounded_sample(&mut self.latencies_us, latency_us);
        if fsync_us > 0 || matches!(status_kind, HandlerOutcomeKind::Ok) {
            push_bounded_sample(&mut self.fsync_latencies_us, fsync_us);
        }
    }

    pub fn total_count(&self) -> u64 {
        self.ok_count
            .saturating_add(self.reject_count)
            .saturating_add(self.capability_denied_count)
    }

    pub fn latency_p50_us(&self) -> u64 {
        nearest_rank_percentile(&self.latencies_us, 50)
    }

    pub fn latency_p99_us(&self) -> u64 {
        nearest_rank_percentile(&self.latencies_us, 99)
    }

    pub fn latency_max_us(&self) -> u64 {
        self.latencies_us.iter().copied().max().unwrap_or(0)
    }

    pub fn fsync_p50_us(&self) -> u64 {
        nearest_rank_percentile(&self.fsync_latencies_us, 50)
    }

    pub fn fsync_p99_us(&self) -> u64 {
        nearest_rank_percentile(&self.fsync_latencies_us, 99)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HandlerOutcomeKind {
    Ok,
    Reject,
    CapabilityDenied,
}

fn push_bounded_sample(buf: &mut Vec<u64>, val: u64) {
    if buf.len() >= MAX_LATENCY_SAMPLES {
        buf.remove(0);
    }
    buf.push(val);
}

/// Exact integer nearest-rank percentile (`pct` in `1..=100`).
pub fn nearest_rank_percentile(samples: &[u64], pct: u64) -> u64 {
    if samples.is_empty() {
        return 0;
    }
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    let clamped_pct = pct.clamp(1, 100) as usize;
    let rank = (sorted.len() * clamped_pct).div_ceil(100);
    let idx = rank.saturating_sub(1).min(sorted.len() - 1);
    sorted[idx]
}

/// Summary report returned by `enforce_telemetry_bounds`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TelemetryPruneReport {
    pub pruned_expired_files: usize,
    pub pruned_size_files: usize,
    pub pruned_bytes: u64,
    pub remaining_bytes: u64,
    pub within_cap: bool,
}

/// Computes the total regular-file byte size of `dir` recursively (skipping `.tmp` files).
pub fn telemetry_dir_size_bytes(dir: &Path) -> Result<u64, String> {
    if !dir.exists() {
        return Ok(0);
    }
    let mut total = 0u64;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let entries = fs::read_dir(&cur)
            .map_err(|e| format!("failed to read telemetry dir {}: {e}", cur.display()))?;
        for entry_res in entries {
            let entry = entry_res
                .map_err(|e| format!("failed to read entry in {}: {e}", cur.display()))?;
            let path = entry.path();
            let meta = match fs::symlink_metadata(&path) {
                Ok(m) => m,
                Err(e) if e.kind() == ErrorKind::NotFound => continue,
                Err(e) => {
                    return Err(format!("failed to stat {}: {e}", path.display()));
                }
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.file_type().is_dir() {
                stack.push(path);
            } else if meta.file_type().is_file() {
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.ends_with(".tmp") {
                    continue;
                }
                total = total.saturating_add(meta.len());
            }
        }
    }
    Ok(total)
}

#[derive(Debug, Clone)]
struct PrunableFile {
    path: PathBuf,
    size: u64,
    modified: SystemTime,
}

fn collect_dir_files(
    dir: &Path,
    protected_file_name: Option<&str>,
) -> Result<Vec<PrunableFile>, String> {
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for entry_res in fs::read_dir(dir)
        .map_err(|e| format!("failed to read telemetry subdir {}: {e}", dir.display()))?
    {
        let entry = entry_res
            .map_err(|e| format!("failed to read entry in {}: {e}", dir.display()))?;
        let path = entry.path();
        let meta = match fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(e) if e.kind() == ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("failed to stat {}: {e}", path.display())),
        };
        if !meta.file_type().is_file() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.ends_with(".tmp") {
            continue;
        }
        if protected_file_name.is_some_and(|p| p == name) {
            continue;
        }
        let modified = meta.modified().unwrap_or(UNIX_EPOCH);
        out.push(PrunableFile {
            path,
            size: meta.len(),
            modified,
        });
    }
    Ok(out)
}

/// Enforces `deploy telemetry` TTL (`retention_secs`) and hard disk ceiling (`max_size_bytes`)
/// under `telemetry_dir` relative to `SystemTime::now()`.
pub fn enforce_telemetry_bounds(
    telemetry_dir: &Path,
    policy: &TelemetryPolicy,
    protected_run_id: Option<&str>,
) -> Result<TelemetryPruneReport, String> {
    enforce_telemetry_bounds_at(telemetry_dir, policy, SystemTime::now(), protected_run_id)
}

/// Deterministic variant of `enforce_telemetry_bounds` evaluated at an explicit `now` timestamp.
pub fn enforce_telemetry_bounds_at(
    telemetry_dir: &Path,
    policy: &TelemetryPolicy,
    now: SystemTime,
    protected_run_id: Option<&str>,
) -> Result<TelemetryPruneReport, String> {
    if !telemetry_dir.exists() {
        return Ok(TelemetryPruneReport {
            pruned_expired_files: 0,
            pruned_size_files: 0,
            pruned_bytes: 0,
            remaining_bytes: 0,
            within_cap: true,
        });
    }

    let protected_run_file = protected_run_id.map(|id| format!("{id}.json"));
    let retention = Duration::from_secs(policy.retention_secs);

    let mut pruned_expired_files = 0usize;
    let mut pruned_size_files = 0usize;
    let mut pruned_bytes = 0u64;

    // Phase 1: Prune expired files past `retention_secs` across `replays/` and `runs/`.
    let mut candidates = collect_dir_files(&telemetry_dir.join("replays"), None)?;
    candidates.extend(collect_dir_files(
        &telemetry_dir.join("runs"),
        protected_run_file.as_deref(),
    )?);
    if protected_run_id.is_none() {
        for zst_name in ["shadow_diffs.zst", "metrics.zst"] {
            let p = telemetry_dir.join(zst_name);
            if let Ok(meta) = fs::symlink_metadata(&p)
                && meta.file_type().is_file()
            {
                candidates.push(PrunableFile {
                    path: p,
                    size: meta.len(),
                    modified: meta.modified().unwrap_or(UNIX_EPOCH),
                });
            }
        }
    }

    let mut surviving = Vec::with_capacity(candidates.len());
    for file in candidates {
        let age = now.duration_since(file.modified).unwrap_or(Duration::ZERO);
        if age >= retention {
            if fs::remove_file(&file.path).is_ok() {
                pruned_expired_files += 1;
                pruned_bytes = pruned_bytes.saturating_add(file.size);
            }
        } else {
            surviving.push(file);
        }
    }

    // Phase 2: Enforce hard disk ceiling `max_size_bytes` by pruning oldest replays and old runs.
    let mut total_bytes = telemetry_dir_size_bytes(telemetry_dir)?;
    if total_bytes > policy.max_size_bytes {
        // Sort oldest first (mtime ASC, then path ASC for deterministic eviction).
        surviving.sort_by(|a, b| a.modified.cmp(&b.modified).then_with(|| a.path.cmp(&b.path)));
        for file in surviving {
            if total_bytes <= policy.max_size_bytes {
                break;
            }
            if !file.path.is_file() {
                continue;
            }
            if fs::remove_file(&file.path).is_ok() {
                pruned_size_files += 1;
                pruned_bytes = pruned_bytes.saturating_add(file.size);
                total_bytes = total_bytes.saturating_sub(file.size);
            }
        }
    }

    // Phase 3: If STILL over hard disk cap after pruning all replays/old runs, trim zstd rings
    // (keeping newest records that fit) so total directory size stays bounded.
    if total_bytes > policy.max_size_bytes {
        for zst_name in ["shadow_diffs.zst", "metrics.zst"] {
            if total_bytes <= policy.max_size_bytes {
                break;
            }
            let zst_path = telemetry_dir.join(zst_name);
            let Ok(meta) = fs::symlink_metadata(&zst_path) else {
                continue;
            };
            if !meta.file_type().is_file() {
                continue;
            }
            let before_len = meta.len();
            let overhead = total_bytes.saturating_sub(before_len);
            let allowed_for_file = policy.max_size_bytes.saturating_sub(overhead);
            let trimmed = trim_zst_ndjson_to_cap(&zst_path, allowed_for_file)?;
            if trimmed < before_len {
                pruned_size_files += 1;
                pruned_bytes = pruned_bytes.saturating_add(before_len - trimmed);
                total_bytes = overhead.saturating_add(trimmed);
            }
        }
    }

    let remaining_bytes = telemetry_dir_size_bytes(telemetry_dir)?;
    Ok(TelemetryPruneReport {
        pruned_expired_files,
        pruned_size_files,
        pruned_bytes,
        remaining_bytes,
        within_cap: remaining_bytes <= policy.max_size_bytes,
    })
}

fn trim_zst_ndjson_to_cap(path: &Path, max_file_bytes: u64) -> Result<u64, String> {
    let records = read_zst_ndjson(path)?;
    if records.is_empty() || max_file_bytes == 0 {
        let _ = fs::remove_file(path);
        return Ok(0);
    }
    // Keep the newest suffix of records whose compressed size fits within `max_file_bytes`.
    let mut keep_start = 1usize;
    while keep_start < records.len() {
        let slice = &records[keep_start..];
        let compressed = encode_zst_ndjson_bytes(slice)?;
        if (compressed.len() as u64) <= max_file_bytes {
            atomic_write(path, &compressed)
                .map_err(|e| format!("failed to write trimmed {}: {e}", path.display()))?;
            return Ok(compressed.len() as u64);
        }
        let remaining = records.len() - keep_start;
        keep_start += (remaining / 2).max(1);
    }
    let _ = fs::remove_file(path);
    Ok(0)
}

/// Reads and parses a zstd-compressed (or raw) NDJSON telemetry file (`metrics.zst` or `shadow_diffs.zst`).
pub fn read_zst_ndjson(path: &Path) -> Result<Vec<JsonValue>, String> {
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

fn encode_zst_ndjson_bytes(records: &[JsonValue]) -> Result<Vec<u8>, String> {
    let mut raw = String::new();
    for rec in records {
        raw.push_str(&rec.to_canonical_string());
        raw.push('\n');
    }
    zstd_compress(raw.as_bytes()).map_err(|e| format!("zstd compression failed: {e}"))
}

/// Reads and SHA-256 verifies a content-addressed replay slice from `<telemetry_dir>/replays/<digest>`.
pub fn read_replay_slice(telemetry_dir: &Path, digest: Digest) -> Result<JsonValue, String> {
    let path = telemetry_dir.join("replays").join(digest.to_hex());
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

/// Metadata snapshot of the primary binary used to populate telemetry artifacts.
#[derive(Debug, Clone)]
pub struct PrimaryTelemetryMeta {
    pub spec_name: String,
    pub kernel_id: KernelId,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub receipt_id: Digest,
    pub bin_digest: Digest,
    pub headroom: CostHeadroom,
}

/// Initialization bundle for `TelemetryWriter::initialize`.
#[derive(Debug, Clone)]
pub struct TelemetryInitConfig<'a> {
    pub dir: PathBuf,
    pub run_id: String,
    pub started_unix_secs: u64,
    pub policy: TelemetryPolicy,
    pub scrubber: SecretScrubber,
    pub primary: PrimaryTelemetryMeta,
    pub shadows_meta: &'a [JsonValue],
    pub topology: Option<&'a TopologyBinding>,
}

/// Structured content-addressed telemetry writer owned by `ServeRuntime`.
pub struct TelemetryWriter {
    dir: PathBuf,
    run_id: String,
    started_unix_secs: u64,
    policy: TelemetryPolicy,
    scrubber: SecretScrubber,
    primary: PrimaryTelemetryMeta,
    prior_metrics: Vec<JsonValue>,
    prior_shadow_diffs: Vec<JsonValue>,
    run_shadow_diffs: Vec<JsonValue>,
    handlers: BTreeMap<u64, HandlerMetrics>,
    replay_digests: Vec<Digest>,
    last_replay_digest: Option<Digest>,
}

impl TelemetryWriter {
    pub fn initialize(cfg: TelemetryInitConfig<'_>) -> Result<Self, String> {
        let runs_dir = cfg.dir.join("runs");
        let replays_dir = cfg.dir.join("replays");
        for d in [&runs_dir, &replays_dir] {
            fs::create_dir_all(d).map_err(|e| {
                format!("failed to initialize --telemetry-dir {}: {e}", d.display())
            })?;
        }

        let prior_metrics = read_zst_ndjson(&cfg.dir.join("metrics.zst")).unwrap_or_default();
        let prior_shadow_diffs =
            read_zst_ndjson(&cfg.dir.join("shadow_diffs.zst")).unwrap_or_default();

        let writer = Self {
            dir: cfg.dir,
            run_id: cfg.run_id,
            started_unix_secs: cfg.started_unix_secs,
            policy: cfg.policy,
            scrubber: cfg.scrubber,
            primary: cfg.primary,
            prior_metrics,
            prior_shadow_diffs,
            run_shadow_diffs: Vec::new(),
            handlers: BTreeMap::new(),
            replay_digests: Vec::new(),
            last_replay_digest: None,
        };
        writer.write_run_manifest(cfg.shadows_meta, cfg.topology)?;
        Ok(writer)
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn run_id(&self) -> &str {
        &self.run_id
    }

    pub fn policy(&self) -> &TelemetryPolicy {
        &self.policy
    }

    pub fn set_policy(&mut self, policy: TelemetryPolicy) {
        self.policy = policy;
    }

    pub fn scrubber(&self) -> &SecretScrubber {
        &self.scrubber
    }

    pub fn set_scrubber(&mut self, scrubber: SecretScrubber) {
        self.scrubber = scrubber;
    }

    pub fn replay_digests(&self) -> &[Digest] {
        &self.replay_digests
    }

    pub fn last_replay_digest(&self) -> Option<Digest> {
        self.last_replay_digest
    }

    pub fn write_run_manifest(
        &self,
        shadows_meta: &[JsonValue],
        topology: Option<&TopologyBinding>,
    ) -> Result<PathBuf, String> {
        let now_secs = unix_now_secs();
        let redacted_indices: Vec<JsonValue> = self
            .scrubber
            .secret_word_indices()
            .into_iter()
            .map(JsonValue::from)
            .collect();
        let manifest = JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("run_id", JsonValue::from(self.run_id.as_str())),
            ("spec", JsonValue::from(self.primary.spec_name.as_str())),
            ("kernel_id", JsonValue::Str(self.primary.kernel_id.to_hex())),
            (
                "primary_behavior_id",
                JsonValue::Str(self.primary.behavior_id.to_hex()),
            ),
            (
                "primary_deploy_id",
                JsonValue::Str(self.primary.deploy_id.to_hex()),
            ),
            (
                "primary_receipt_id",
                JsonValue::Str(self.primary.receipt_id.to_hex()),
            ),
            (
                "primary_bin_digest",
                JsonValue::Str(self.primary.bin_digest.to_hex()),
            ),
            ("shadows", JsonValue::Array(shadows_meta.to_vec())),
            ("telemetry_config", self.policy.to_json()),
            ("redacted_word_indices", JsonValue::Array(redacted_indices)),
            (
                "topology",
                match topology {
                    Some(t) => t.to_json(),
                    None => JsonValue::Null,
                },
            ),
            ("started_unix_secs", JsonValue::Uint(self.started_unix_secs)),
            ("updated_unix_secs", JsonValue::Uint(now_secs)),
        ]);
        let scrubbed = self.scrubber.scrub_json(&manifest);
        let run_path = self.dir.join("runs").join(format!("{}.json", self.run_id));
        atomic_write(&run_path, scrubbed.to_pretty_string().as_bytes()).map_err(|e| {
            format!(
                "failed to write telemetry run manifest {}: {e}",
                run_path.display()
            )
        })?;
        Ok(run_path)
    }

    pub fn record_handler_event(
        &mut self,
        cmd_id: u64,
        handler_name: &str,
        kind: HandlerOutcomeKind,
        latency_us: u64,
        fsync_us: u64,
        outbound_effects: u64,
    ) {
        let entry = self
            .handlers
            .entry(cmd_id)
            .or_insert_with(|| HandlerMetrics::new(cmd_id, handler_name.to_string()));
        entry.record(kind, latency_us, fsync_us, outbound_effects);
    }

    pub fn record_shadow_diffs(&mut self, diffs: &[JsonValue]) {
        for d in diffs {
            self.run_shadow_diffs.push(self.scrubber.scrub_json(d));
        }
    }

    /// Writes a scrubbed, content-addressed deterministic replay slice at
    /// `<telemetry_dir>/replays/<sha256>` (matching `wrela-obs::TelemetryLayout::replay_path`).
    pub fn write_replay_slice(&mut self, slice: &JsonValue) -> Result<Digest, String> {
        let replays_dir = self.dir.join("replays");
        fs::create_dir_all(&replays_dir).map_err(|e| {
            format!(
                "failed to create replays dir {}: {e}",
                replays_dir.display()
            )
        })?;
        let scrubbed = self.scrubber.scrub_json(slice);
        let bytes = scrubbed.to_canonical_string().into_bytes();
        let digest = sha256(&bytes);
        let path = replays_dir.join(digest.to_hex());
        atomic_write(&path, &bytes)
            .map_err(|e| format!("failed to write replay slice {}: {e}", path.display()))?;
        self.last_replay_digest = Some(digest);
        self.replay_digests.push(digest);
        Ok(digest)
    }

    fn build_current_metric_records(&self) -> Vec<JsonValue> {
        let now_secs = unix_now_secs();
        let mut out = Vec::with_capacity(self.handlers.len());
        for m in self.handlers.values() {
            let rec = JsonValue::object(vec![
                ("schema_version", JsonValue::Uint(1)),
                ("run_id", JsonValue::from(self.run_id.as_str())),
                ("timestamp_unix_secs", JsonValue::Uint(now_secs)),
                ("spec", JsonValue::from(self.primary.spec_name.as_str())),
                (
                    "behavior_id",
                    JsonValue::Str(self.primary.behavior_id.to_hex()),
                ),
                ("deploy_id", JsonValue::Str(self.primary.deploy_id.to_hex())),
                ("cmd_id", JsonValue::Uint(m.cmd_id)),
                ("handler", JsonValue::from(m.handler_name.as_str())),
                ("ok_count", JsonValue::Uint(m.ok_count)),
                ("reject_count", JsonValue::Uint(m.reject_count)),
                (
                    "capability_denied_count",
                    JsonValue::Uint(m.capability_denied_count),
                ),
                ("total_count", JsonValue::Uint(m.total_count())),
                ("latency_p50_us", JsonValue::Uint(m.latency_p50_us())),
                ("latency_p99_us", JsonValue::Uint(m.latency_p99_us())),
                ("latency_max_us", JsonValue::Uint(m.latency_max_us())),
                ("fsync_p50_us", JsonValue::Uint(m.fsync_p50_us())),
                ("fsync_p99_us", JsonValue::Uint(m.fsync_p99_us())),
                ("fsync_total_us", JsonValue::Uint(m.fsync_total_us)),
                (
                    "outbound_effect_count",
                    JsonValue::Uint(m.outbound_effect_count),
                ),
                ("cost_headroom", self.primary.headroom.to_json()),
            ]);
            out.push(self.scrubber.scrub_json(&rec));
        }
        out
    }

    /// Compresses and atomically persists `metrics.zst` and `shadow_diffs.zst`, exports to
    /// any configured remote sink (strictly scrubbed), and enforces `TelemetryPolicy` bounds.
    pub fn flush(&mut self) -> Result<TelemetryPruneReport, String> {
        let cur_metrics = self.build_current_metric_records();
        if !self.prior_metrics.is_empty() || !cur_metrics.is_empty() {
            let mut all_metrics = Vec::with_capacity(self.prior_metrics.len() + cur_metrics.len());
            for rec in &self.prior_metrics {
                all_metrics.push(self.scrubber.scrub_json(rec));
            }
            all_metrics.extend(cur_metrics.iter().cloned());
            let compressed = encode_zst_ndjson_bytes(&all_metrics)?;
            let metrics_path = self.dir.join("metrics.zst");
            atomic_write(&metrics_path, &compressed)
                .map_err(|e| format!("failed to write {}: {e}", metrics_path.display()))?;
        }

        if !self.prior_shadow_diffs.is_empty() || !self.run_shadow_diffs.is_empty() {
            let mut all_diffs =
                Vec::with_capacity(self.prior_shadow_diffs.len() + self.run_shadow_diffs.len());
            for rec in &self.prior_shadow_diffs {
                all_diffs.push(self.scrubber.scrub_json(rec));
            }
            for rec in &self.run_shadow_diffs {
                all_diffs.push(self.scrubber.scrub_json(rec));
            }
            let compressed = encode_zst_ndjson_bytes(&all_diffs)?;
            let diffs_path = self.dir.join("shadow_diffs.zst");
            atomic_write(&diffs_path, &compressed)
                .map_err(|e| format!("failed to write {}: {e}", diffs_path.display()))?;
        }

        self.export_to_sink(&cur_metrics)?;
        enforce_telemetry_bounds(&self.dir, &self.policy, Some(&self.run_id))
    }

    fn export_to_sink(&self, cur_metrics: &[JsonValue]) -> Result<(), String> {
        match &self.policy.sink {
            TelemetrySink::LocalRing => Ok(()),
            TelemetrySink::OtlpFile(path) => {
                let scrubbed_diffs: Vec<JsonValue> = self
                    .run_shadow_diffs
                    .iter()
                    .map(|d| self.scrubber.scrub_json(d))
                    .collect();
                let doc = JsonValue::object(vec![
                    ("schema_version", JsonValue::Uint(1)),
                    ("format", JsonValue::from("otlp_json")),
                    ("run_id", JsonValue::from(self.run_id.as_str())),
                    (
                        "resource",
                        JsonValue::object(vec![
                            ("spec", JsonValue::from(self.primary.spec_name.as_str())),
                            ("kernel_id", JsonValue::Str(self.primary.kernel_id.to_hex())),
                            (
                                "behavior_id",
                                JsonValue::Str(self.primary.behavior_id.to_hex()),
                            ),
                            ("deploy_id", JsonValue::Str(self.primary.deploy_id.to_hex())),
                        ]),
                    ),
                    ("metrics", JsonValue::Array(cur_metrics.to_vec())),
                    ("shadow_diffs", JsonValue::Array(scrubbed_diffs)),
                    (
                        "replay_count",
                        JsonValue::from(self.replay_digests.len()),
                    ),
                ]);
                let scrubbed = self.scrubber.scrub_json(&doc);
                atomic_write(path, scrubbed.to_pretty_string().as_bytes()).map_err(|e| {
                    format!("failed to export OTLP telemetry to {}: {e}", path.display())
                })?;
                Ok(())
            }
            TelemetrySink::PrometheusFile(path) => {
                let mut text = String::new();
                let _ = writeln!(
                    text,
                    "# HELP wrela_handler_ok_total Accepted handler calls\n# TYPE wrela_handler_ok_total counter"
                );
                let _ = writeln!(
                    text,
                    "# HELP wrela_handler_reject_total Rejected handler calls\n# TYPE wrela_handler_reject_total counter"
                );
                let _ = writeln!(
                    text,
                    "# HELP wrela_handler_latency_p50_us Handler p50 wall-clock latency in microseconds\n# TYPE wrela_handler_latency_p50_us gauge"
                );
                let _ = writeln!(
                    text,
                    "# HELP wrela_handler_latency_p99_us Handler p99 wall-clock latency in microseconds\n# TYPE wrela_handler_latency_p99_us gauge"
                );
                let _ = writeln!(
                    text,
                    "# HELP wrela_handler_fsync_p99_us Handler p99 fsync latency in microseconds\n# TYPE wrela_handler_fsync_p99_us gauge"
                );
                let _ = writeln!(
                    text,
                    "# HELP wrela_handler_outbound_effects_total Outbound dispatched effects\n# TYPE wrela_handler_outbound_effects_total counter"
                );
                let spec_lbl = prom_escape(&self.primary.spec_name);
                for m in self.handlers.values() {
                    let h_lbl = prom_escape(&m.handler_name);
                    let _ = writeln!(
                        text,
                        "wrela_handler_ok_total{{spec=\"{spec_lbl}\",handler=\"{h_lbl}\"}} {}",
                        m.ok_count
                    );
                    let _ = writeln!(
                        text,
                        "wrela_handler_reject_total{{spec=\"{spec_lbl}\",handler=\"{h_lbl}\"}} {}",
                        m.reject_count
                    );
                    let _ = writeln!(
                        text,
                        "wrela_handler_latency_p50_us{{spec=\"{spec_lbl}\",handler=\"{h_lbl}\"}} {}",
                        m.latency_p50_us()
                    );
                    let _ = writeln!(
                        text,
                        "wrela_handler_latency_p99_us{{spec=\"{spec_lbl}\",handler=\"{h_lbl}\"}} {}",
                        m.latency_p99_us()
                    );
                    let _ = writeln!(
                        text,
                        "wrela_handler_fsync_p99_us{{spec=\"{spec_lbl}\",handler=\"{h_lbl}\"}} {}",
                        m.fsync_p99_us()
                    );
                    let _ = writeln!(
                        text,
                        "wrela_handler_outbound_effects_total{{spec=\"{spec_lbl}\",handler=\"{h_lbl}\"}} {}",
                        m.outbound_effect_count
                    );
                }
                let _ = writeln!(
                    text,
                    "wrela_cost_headroom_steps{{spec=\"{spec_lbl}\"}} {}",
                    self.primary.headroom.total_headroom
                );
                let _ = writeln!(
                    text,
                    "wrela_shadow_diffs_total{{spec=\"{spec_lbl}\"}} {}",
                    self.run_shadow_diffs.len()
                );
                atomic_write(path, text.as_bytes()).map_err(|e| {
                    format!(
                        "failed to export Prometheus telemetry to {}: {e}",
                        path.display()
                    )
                })?;
                Ok(())
            }
            TelemetrySink::WrelaCollector(addr) => {
                let mut stream = TcpStream::connect_timeout(addr, COLLECTOR_TCP_TIMEOUT)
                    .map_err(|e| format!("failed to connect to wrela_collector {addr}: {e}"))?;
                stream
                    .set_write_timeout(Some(COLLECTOR_TCP_TIMEOUT))
                    .map_err(|e| format!("wrela_collector set_write_timeout failed: {e}"))?;
                let frame = self.scrubber.scrub_json(&JsonValue::object(vec![
                    ("kind", JsonValue::from("telemetry_snapshot")),
                    ("run_id", JsonValue::from(self.run_id.as_str())),
                    ("metrics", JsonValue::Array(cur_metrics.to_vec())),
                    (
                        "shadow_diffs",
                        JsonValue::Array(self.run_shadow_diffs.clone()),
                    ),
                ]));
                let line = format!("{}\n", frame.to_canonical_string());
                stream
                    .write_all(line.as_bytes())
                    .map_err(|e| format!("wrela_collector write to {addr} failed: {e}"))?;
                stream
                    .flush()
                    .map_err(|e| format!("wrela_collector flush to {addr} failed: {e}"))?;
                Ok(())
            }
        }
    }
}

fn prom_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

pub(crate) fn unix_now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}
