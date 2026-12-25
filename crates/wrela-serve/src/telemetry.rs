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
use wrela_gate::scratch::{canonicalize_with_existing_ancestor, reject_path_overlapping_cas};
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

/// Maximum latency/fsync samples serialized per handler into `metrics.zst` so `wrela-obs`
/// computes exact cross-run percentiles while keeping ring files bounded.
const MAX_SERIALIZED_SAMPLES: usize = 256;

/// Maximum telemetry records retained in memory per ring buffer (`prior_*`, `run_shadow_diffs`,
/// `replay_digests`) to prevent unbounded RAM growth.
pub const MAX_IN_MEMORY_TELEMETRY_RECORDS: usize = 4096;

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

    /// Validates any file-backed sink path against symlinks and `.cas/` overlap (and enforces
    /// loopback-only addressing for `wrela_collector`).
    pub fn validate_paths(&self, cas_root: &Path) -> Result<(), String> {
        self.validate_paths_with_telemetry_dir(Some(cas_root), None)
    }

    /// Validates any file-backed sink path against symlinks, `.cas/` overlap, AND
    /// `--telemetry-dir` overlap, plus loopback-only addressing for `wrela_collector`.
    pub fn validate_paths_with_telemetry_dir(
        &self,
        cas_root: Option<&Path>,
        telemetry_dir: Option<&Path>,
    ) -> Result<(), String> {
        match self {
            Self::LocalRing => Ok(()),
            Self::WrelaCollector(addr) => {
                if !addr.ip().is_loopback() {
                    return Err(format!(
                        "refusing non-loopback wrela_collector address '{addr}'; only 127.0.0.1:* or [::1]:* is permitted"
                    ));
                }
                Ok(())
            }
            Self::OtlpFile(p) => {
                validate_sink_file_path(p, "otlp_file sink", cas_root, telemetry_dir)
            }
            Self::PrometheusFile(p) => {
                validate_sink_file_path(p, "prometheus_file sink", cas_root, telemetry_dir)
            }
        }
    }
}

fn validate_sink_file_path(
    path: &Path,
    label: &str,
    cas_root: Option<&Path>,
    telemetry_dir: Option<&Path>,
) -> Result<(), String> {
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
    let canon_sink = if let Some(cas) = cas_root {
        reject_path_overlapping_cas(path, label, cas, false)?
    } else {
        canonicalize_with_existing_ancestor(path)?
    };
    if let Some(tdir) = telemetry_dir {
        let canon_tdir = canonicalize_with_existing_ancestor(tdir)?;
        if canon_sink == canon_tdir || canon_sink.starts_with(&canon_tdir) {
            return Err(format!(
                "refusing {label} '{}' overlapping --telemetry-dir '{}'",
                path.display(),
                tdir.display()
            ));
        }
    }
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

    pub fn validate_with_telemetry_dir(
        &self,
        cas_root: Option<&Path>,
        telemetry_dir: Option<&Path>,
    ) -> Result<(), String> {
        self.sink
            .validate_paths_with_telemetry_dir(cas_root, telemetry_dir)
    }

    /// Gates `TelemetrySink::WrelaCollector(addr)` on capability authorization (`allow_tcp_send`)
    /// and strict loopback addressing.
    pub fn validate_collector_capability(&self, allow_tcp_send: bool) -> Result<(), String> {
        if let TelemetrySink::WrelaCollector(addr) = self.sink {
            if !allow_tcp_send {
                return Err(format!(
                    "wrela_collector sink '{addr}' requires capability allow_tcp_send=true"
                ));
            }
            if !addr.ip().is_loopback() {
                return Err(format!(
                    "refusing non-loopback wrela_collector address '{addr}'; only 127.0.0.1:* or [::1]:* is permitted"
                ));
            }
        }
        Ok(())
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

    /// 4-axis `{alu, mem, branch, mul_div, total}` cost bound JSON matching `wrela-obs`.
    pub fn cost_bound_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("alu", JsonValue::Uint(self.bound_at_n.alu)),
            ("mem", JsonValue::Uint(self.bound_at_n.mem)),
            ("branch", JsonValue::Uint(self.bound_at_n.branch)),
            ("mul_div", JsonValue::Uint(self.bound_at_n.mul_div)),
            ("total", JsonValue::Uint(self.bound_total_steps)),
        ])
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
                    ("total", JsonValue::Uint(self.bound_total_steps)),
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

    pub fn latency_samples_bounded(&self) -> &[u64] {
        let start = self.latencies_us.len().saturating_sub(MAX_SERIALIZED_SAMPLES);
        &self.latencies_us[start..]
    }

    pub fn fsync_samples_bounded(&self) -> &[u64] {
        let start = self
            .fsync_latencies_us
            .len()
            .saturating_sub(MAX_SERIALIZED_SAMPLES);
        &self.fsync_latencies_us[start..]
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

/// Validates that `path` is not a symlink, is a directory if it exists, and (when `cas_root`
/// is supplied) does not overlap `.cas/`. Returns `Ok(true)` if the directory exists.
pub(crate) fn validate_no_symlink_dir(
    path: &Path,
    label: &str,
    cas_root: Option<&Path>,
) -> Result<bool, String> {
    if path.as_os_str().is_empty() {
        return Err(format!("invalid empty {label} path"));
    }
    let exists = match fs::symlink_metadata(path) {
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
            true
        }
        Err(e) if e.kind() == ErrorKind::NotFound => false,
        Err(e) => {
            return Err(format!("failed to inspect {label} {}: {e}", path.display()));
        }
    };
    if let Some(cas) = cas_root {
        let _ = reject_path_overlapping_cas(path, label, cas, true)?;
    }
    Ok(exists)
}

/// Validates that `path` is not a symlink, is a regular file if it exists, and (when `cas_root`
/// is supplied) does not overlap `.cas/`. Returns `Ok(true)` if the regular file exists.
pub(crate) fn validate_no_symlink_file(
    path: &Path,
    label: &str,
    cas_root: Option<&Path>,
) -> Result<bool, String> {
    if path.as_os_str().is_empty() || path.file_name().is_none() {
        return Err(format!(
            "invalid {label} path '{}' (must be a regular file path)",
            path.display()
        ));
    }
    let exists = match fs::symlink_metadata(path) {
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
            true
        }
        Err(e) if e.kind() == ErrorKind::NotFound => false,
        Err(e) => {
            return Err(format!("failed to inspect {label} {}: {e}", path.display()));
        }
    };
    if let Some(cas) = cas_root {
        let _ = reject_path_overlapping_cas(path, label, cas, false)?;
    }
    Ok(exists)
}

/// Validates `telemetry_dir` AND every child path (`runs/`, `replays/`, `metrics.zst`,
/// `shadow_diffs.zst`, and every entry beneath `telemetry_dir`) via `fs::symlink_metadata`
/// (strictly refusing symlinks!) and optional `.cas/` overlap rejection.
pub fn validate_telemetry_tree(
    telemetry_dir: &Path,
    cas_root: Option<&Path>,
) -> Result<(), String> {
    let exists = validate_no_symlink_dir(telemetry_dir, "--telemetry-dir", cas_root)?;
    if !exists {
        return Ok(());
    }

    let _ = validate_no_symlink_dir(
        &telemetry_dir.join("runs"),
        "telemetry runs directory",
        cas_root,
    )?;
    let _ = validate_no_symlink_dir(
        &telemetry_dir.join("replays"),
        "telemetry replays directory",
        cas_root,
    )?;
    let _ = validate_no_symlink_file(
        &telemetry_dir.join("metrics.zst"),
        "telemetry metrics.zst",
        cas_root,
    )?;
    let _ = validate_no_symlink_file(
        &telemetry_dir.join("shadow_diffs.zst"),
        "telemetry shadow_diffs.zst",
        cas_root,
    )?;

    let mut stack = vec![telemetry_dir.to_path_buf()];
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
                return Err(format!(
                    "refusing symlink in telemetry directory: {}",
                    path.display()
                ));
            }
            let is_dir = meta.file_type().is_dir();
            if let Some(cas) = cas_root {
                let _ = reject_path_overlapping_cas(&path, "telemetry entry", cas, is_dir)?;
            }
            if is_dir {
                stack.push(path);
            }
        }
    }
    Ok(())
}

/// Computes the total regular-file byte size of `dir` recursively (skipping `.tmp` files)
/// while strictly refusing symlinks anywhere beneath `dir`.
pub fn telemetry_dir_size_bytes(dir: &Path) -> Result<u64, String> {
    if !validate_no_symlink_dir(dir, "--telemetry-dir", None)? {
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
                return Err(format!(
                    "refusing symlink in telemetry directory: {}",
                    path.display()
                ));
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
    cas_root: Option<&Path>,
) -> Result<Vec<PrunableFile>, String> {
    if !validate_no_symlink_dir(dir, "telemetry subdirectory", cas_root)? {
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
        if meta.file_type().is_symlink() {
            return Err(format!(
                "refusing symlink in telemetry directory: {}",
                path.display()
            ));
        }
        if let Some(cas) = cas_root {
            let _ =
                reject_path_overlapping_cas(&path, "telemetry entry", cas, meta.file_type().is_dir())?;
        }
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

fn extract_record_timestamp(val: &JsonValue) -> Option<u64> {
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

fn extract_file_json_timestamp(path: &Path) -> Option<u64> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.file_type().is_file() || meta.len() > 4 * 1024 * 1024 {
        return None;
    }
    let bytes = fs::read(path).ok()?;
    let decoded = maybe_decompress_zstd(&bytes).ok()?;
    let text = std::str::from_utf8(&decoded).ok()?;
    let val = parse_json(text).ok()?;
    extract_record_timestamp(&val)
}

fn filter_expired_records(
    records: &mut Vec<JsonValue>,
    now_secs: u64,
    retention_secs: u64,
) -> usize {
    let before = records.len();
    records.retain(|rec| {
        extract_record_timestamp(rec)
            .is_none_or(|ts| now_secs.saturating_sub(ts) < retention_secs)
    });
    before - records.len()
}

fn cap_oldest<T>(buf: &mut Vec<T>, max_len: usize) {
    if buf.len() > max_len {
        let excess = buf.len() - max_len;
        buf.drain(0..excess);
    }
}

/// Enforces `deploy telemetry` TTL (`retention_secs`) and hard disk ceiling (`max_size_bytes`)
/// under `telemetry_dir` relative to `SystemTime::now()`.
pub fn enforce_telemetry_bounds(
    telemetry_dir: &Path,
    policy: &TelemetryPolicy,
    protected_run_id: Option<&str>,
) -> Result<TelemetryPruneReport, String> {
    enforce_telemetry_bounds_at_with_cas(
        telemetry_dir,
        policy,
        SystemTime::now(),
        protected_run_id,
        None,
    )
}

/// Deterministic variant of `enforce_telemetry_bounds` evaluated at an explicit `now` timestamp.
pub fn enforce_telemetry_bounds_at(
    telemetry_dir: &Path,
    policy: &TelemetryPolicy,
    now: SystemTime,
    protected_run_id: Option<&str>,
) -> Result<TelemetryPruneReport, String> {
    enforce_telemetry_bounds_at_with_cas(telemetry_dir, policy, now, protected_run_id, None)
}

/// Deterministic bounds enforcement additionally asserting that NO path inside `telemetry_dir`
/// overlaps `cas_root` before any traversal, read, write, or deletion.
pub fn enforce_telemetry_bounds_at_with_cas(
    telemetry_dir: &Path,
    policy: &TelemetryPolicy,
    now: SystemTime,
    protected_run_id: Option<&str>,
    cas_root: Option<&Path>,
) -> Result<TelemetryPruneReport, String> {
    validate_telemetry_tree(telemetry_dir, cas_root)?;
    if !validate_no_symlink_dir(telemetry_dir, "--telemetry-dir", cas_root)? {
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
    let now_secs = system_time_to_unix_secs(now);

    let mut pruned_expired_files = 0usize;
    let mut pruned_size_files = 0usize;
    let mut pruned_bytes = 0u64;

    // Phase 1a: Prune expired files (`age >= retention_secs`) across `replays/` and `runs/`.
    let mut candidates = collect_dir_files(&telemetry_dir.join("replays"), None, cas_root)?;
    candidates.extend(collect_dir_files(
        &telemetry_dir.join("runs"),
        protected_run_file.as_deref(),
        cas_root,
    )?);

    // Only `replays/` and non-protected `runs/` enter Phase 2 whole-file eviction.
    // `metrics.zst` and `shadow_diffs.zst` are NEVER whole-file deleted in Phase 2; they are
    // handled strictly by Phase 1 TTL expiration and Phase 3 ring-trimming.
    let mut surviving = Vec::with_capacity(candidates.len());
    for file in candidates {
        let mtime_expired = now.duration_since(file.modified).unwrap_or(Duration::ZERO) >= retention;
        let json_expired = extract_file_json_timestamp(&file.path)
            .is_some_and(|ts| now_secs.saturating_sub(ts) >= policy.retention_secs);
        if mtime_expired || json_expired {
            let _ = validate_no_symlink_file(&file.path, "telemetry file", cas_root)?;
            if fs::remove_file(&file.path).is_ok() {
                pruned_expired_files += 1;
                pruned_bytes = pruned_bytes.saturating_add(file.size);
            }
        } else {
            surviving.push(file);
        }
    }

    // Phase 1b: Expire aged records (`age >= retention_secs`) inside `shadow_diffs.zst` and
    // `metrics.zst` (removing the file if all records expired or, for untimestamped legacy files
    // when no run is protected, if file mtime expired).
    for zst_name in ["shadow_diffs.zst", "metrics.zst"] {
        let zst_path = telemetry_dir.join(zst_name);
        if !validate_no_symlink_file(&zst_path, zst_name, cas_root)? {
            continue;
        }
        let meta = match fs::symlink_metadata(&zst_path) {
            Ok(m) => m,
            Err(e) if e.kind() == ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("failed to stat {}: {e}", zst_path.display())),
        };
        let old_len = meta.len();
        let modified = meta.modified().unwrap_or(UNIX_EPOCH);
        let mut records = read_zst_ndjson(&zst_path)?;
        let any_ts = records.iter().any(|r| extract_record_timestamp(r).is_some());
        if any_ts {
            let pruned = filter_expired_records(&mut records, now_secs, policy.retention_secs);
            if pruned > 0 {
                let _ = validate_no_symlink_file(&zst_path, zst_name, cas_root)?;
                if records.is_empty() {
                    if fs::remove_file(&zst_path).is_ok() {
                        pruned_expired_files += 1;
                        pruned_bytes = pruned_bytes.saturating_add(old_len);
                    }
                } else {
                    let compressed = encode_zst_ndjson_bytes(&records)?;
                    atomic_write(&zst_path, &compressed).map_err(|e| {
                        format!("failed to write TTL-pruned {}: {e}", zst_path.display())
                    })?;
                    pruned_bytes =
                        pruned_bytes.saturating_add(old_len.saturating_sub(compressed.len() as u64));
                }
            }
        } else if protected_run_id.is_none()
            && now.duration_since(modified).unwrap_or(Duration::ZERO) >= retention
        {
            let _ = validate_no_symlink_file(&zst_path, zst_name, cas_root)?;
            if fs::remove_file(&zst_path).is_ok() {
                pruned_expired_files += 1;
                pruned_bytes = pruned_bytes.saturating_add(old_len);
            }
        }
    }

    // Phase 2: Enforce hard disk ceiling `max_size_bytes` by pruning oldest replays and old runs
    // (never whole-file deleting `metrics.zst` or `shadow_diffs.zst`).
    let mut total_bytes = telemetry_dir_size_bytes(telemetry_dir)?;
    if total_bytes > policy.max_size_bytes {
        // Sort oldest first (mtime ASC, then path ASC for deterministic eviction).
        surviving.sort_by(|a, b| a.modified.cmp(&b.modified).then_with(|| a.path.cmp(&b.path)));
        for file in surviving {
            if total_bytes <= policy.max_size_bytes {
                break;
            }
            if !validate_no_symlink_file(&file.path, "telemetry file", cas_root)? {
                continue;
            }
            if fs::remove_file(&file.path).is_ok() {
                pruned_size_files += 1;
                pruned_bytes = pruned_bytes.saturating_add(file.size);
                total_bytes = total_bytes.saturating_sub(file.size);
            }
        }
    }

    // Phase 3: If STILL over hard disk cap after pruning all replays/old runs, ring-trim zstd
    // files (keeping the maximum newest suffix that fits) so total directory size stays bounded.
    if total_bytes > policy.max_size_bytes {
        for zst_name in ["shadow_diffs.zst", "metrics.zst"] {
            if total_bytes <= policy.max_size_bytes {
                break;
            }
            let zst_path = telemetry_dir.join(zst_name);
            if !validate_no_symlink_file(&zst_path, zst_name, cas_root)? {
                continue;
            }
            let meta = match fs::symlink_metadata(&zst_path) {
                Ok(m) => m,
                Err(e) if e.kind() == ErrorKind::NotFound => continue,
                Err(e) => return Err(format!("failed to stat {}: {e}", zst_path.display())),
            };
            let before_len = meta.len();
            let overhead = total_bytes.saturating_sub(before_len);
            let allowed_for_file = policy.max_size_bytes.saturating_sub(overhead);
            let trimmed = trim_zst_ndjson_to_cap(&zst_path, allowed_for_file, cas_root)?;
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

fn trim_zst_ndjson_to_cap(
    path: &Path,
    max_file_bytes: u64,
    cas_root: Option<&Path>,
) -> Result<u64, String> {
    if !validate_no_symlink_file(path, "telemetry zst ring", cas_root)? {
        return Ok(0);
    }
    let records = read_zst_ndjson(path)?;
    if records.is_empty() || max_file_bytes == 0 {
        let _ = validate_no_symlink_file(path, "telemetry zst ring", cas_root)?;
        let _ = fs::remove_file(path);
        return Ok(0);
    }
    // Binary search for the smallest `keep_start` in `1..records.len()` whose compressed suffix
    // fits within `max_file_bytes`, retaining the maximum newest records possible.
    let mut best_compressed: Option<Vec<u8>> = None;
    let mut lo = 1usize;
    let mut hi = records.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let compressed = encode_zst_ndjson_bytes(&records[mid..])?;
        if (compressed.len() as u64) <= max_file_bytes {
            best_compressed = Some(compressed);
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if best_compressed.is_none() && lo < records.len() {
        let compressed = encode_zst_ndjson_bytes(&records[lo..])?;
        if (compressed.len() as u64) <= max_file_bytes {
            best_compressed = Some(compressed);
        }
    }

    let _ = validate_no_symlink_file(path, "telemetry zst ring", cas_root)?;
    if let Some(compressed) = best_compressed {
        atomic_write(path, &compressed)
            .map_err(|e| format!("failed to write trimmed {}: {e}", path.display()))?;
        return Ok(compressed.len() as u64);
    }
    let _ = fs::remove_file(path);
    Ok(0)
}

/// Reads and parses a zstd-compressed (or raw) NDJSON telemetry file (`metrics.zst` or
/// `shadow_diffs.zst`). Returns `Ok(Vec::new())` ONLY when the file does not exist; refuses
/// symlinks and non-regular files via `fs::symlink_metadata` and propagates corruption errors.
pub fn read_zst_ndjson(path: &Path) -> Result<Vec<JsonValue>, String> {
    if !validate_no_symlink_file(path, "telemetry ndjson file", None)? {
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

/// Reads and SHA-256 verifies a content-addressed replay slice from `<telemetry_dir>/replays/<digest>`,
/// strictly refusing symlinks at `telemetry_dir`, `replays/`, and the replay file itself.
pub fn read_replay_slice(telemetry_dir: &Path, digest: Digest) -> Result<JsonValue, String> {
    let _ = validate_no_symlink_dir(telemetry_dir, "--telemetry-dir", None)?;
    let replays_dir = telemetry_dir.join("replays");
    if !validate_no_symlink_dir(&replays_dir, "telemetry replays directory", None)? {
        return Err(format!(
            "replay slice {digest} not found at {}",
            replays_dir.join(digest.to_hex()).display()
        ));
    }
    let path = replays_dir.join(digest.to_hex());
    if !validate_no_symlink_file(&path, "replay slice", None)? {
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
    pub cas_root: Option<&'a Path>,
    pub allow_collector_tcp: bool,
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
    cas_root: Option<PathBuf>,
    allow_collector_tcp: bool,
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
        validate_telemetry_tree(&cfg.dir, cfg.cas_root)?;
        cfg.policy
            .validate_with_telemetry_dir(cfg.cas_root, Some(&cfg.dir))?;
        cfg.policy
            .validate_collector_capability(cfg.allow_collector_tcp)?;

        let runs_dir = cfg.dir.join("runs");
        let replays_dir = cfg.dir.join("replays");
        for d in [&runs_dir, &replays_dir] {
            fs::create_dir_all(d).map_err(|e| {
                format!("failed to initialize --telemetry-dir {}: {e}", d.display())
            })?;
        }
        validate_telemetry_tree(&cfg.dir, cfg.cas_root)?;

        // Propagate corruption errors on existing `.zst` files (only `NotFound` yields empty).
        let mut prior_metrics = read_zst_ndjson(&cfg.dir.join("metrics.zst"))?;
        let mut prior_shadow_diffs = read_zst_ndjson(&cfg.dir.join("shadow_diffs.zst"))?;
        let _ = filter_expired_records(
            &mut prior_metrics,
            cfg.started_unix_secs,
            cfg.policy.retention_secs,
        );
        let _ = filter_expired_records(
            &mut prior_shadow_diffs,
            cfg.started_unix_secs,
            cfg.policy.retention_secs,
        );
        cap_oldest(&mut prior_metrics, MAX_IN_MEMORY_TELEMETRY_RECORDS);
        cap_oldest(&mut prior_shadow_diffs, MAX_IN_MEMORY_TELEMETRY_RECORDS);

        let writer = Self {
            dir: cfg.dir,
            cas_root: cfg.cas_root.map(Path::to_path_buf),
            allow_collector_tcp: cfg.allow_collector_tcp,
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
        let cas = self.cas_root.as_deref();
        let _ = validate_no_symlink_dir(&self.dir, "--telemetry-dir", cas)?;
        let runs_dir = self.dir.join("runs");
        let _ = validate_no_symlink_dir(&runs_dir, "telemetry runs directory", cas)?;
        let run_path = runs_dir.join(format!("{}.json", self.run_id));
        let _ = validate_no_symlink_file(&run_path, "telemetry run manifest", cas)?;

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
            ("cost_bound", self.primary.headroom.cost_bound_json()),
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
            (
                "timestamp_unix_secs",
                JsonValue::Uint(self.started_unix_secs),
            ),
            ("started_unix_secs", JsonValue::Uint(self.started_unix_secs)),
            ("updated_unix_secs", JsonValue::Uint(now_secs)),
        ]);
        let scrubbed = self.scrubber.scrub_json(&manifest);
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
        cap_oldest(&mut self.run_shadow_diffs, MAX_IN_MEMORY_TELEMETRY_RECORDS);
    }

    /// Writes a scrubbed, content-addressed deterministic replay slice at
    /// `<telemetry_dir>/replays/<sha256>` (matching `wrela-obs::TelemetryLayout::replay_path`).
    pub fn write_replay_slice(&mut self, slice: &JsonValue) -> Result<Digest, String> {
        let cas = self.cas_root.as_deref();
        let _ = validate_no_symlink_dir(&self.dir, "--telemetry-dir", cas)?;
        let replays_dir = self.dir.join("replays");
        let _ = validate_no_symlink_dir(&replays_dir, "telemetry replays directory", cas)?;
        fs::create_dir_all(&replays_dir).map_err(|e| {
            format!(
                "failed to create replays dir {}: {e}",
                replays_dir.display()
            )
        })?;
        let _ = validate_no_symlink_dir(&replays_dir, "telemetry replays directory", cas)?;

        let scrubbed = self.scrubber.scrub_json(slice);
        let bytes = scrubbed.to_canonical_string().into_bytes();
        let digest = sha256(&bytes);
        let path = replays_dir.join(digest.to_hex());
        let _ = validate_no_symlink_file(&path, "replay slice", cas)?;
        atomic_write(&path, &bytes)
            .map_err(|e| format!("failed to write replay slice {}: {e}", path.display()))?;
        self.last_replay_digest = Some(digest);
        self.replay_digests.push(digest);
        cap_oldest(&mut self.replay_digests, MAX_IN_MEMORY_TELEMETRY_RECORDS);
        Ok(digest)
    }

    fn build_current_metric_records_at(&self, now_secs: u64) -> Vec<JsonValue> {
        let mut out = Vec::with_capacity(self.handlers.len());
        for m in self.handlers.values() {
            let latency_samples = JsonValue::Array(
                m.latency_samples_bounded()
                    .iter()
                    .copied()
                    .map(JsonValue::Uint)
                    .collect(),
            );
            let fsync_samples = JsonValue::Array(
                m.fsync_samples_bounded()
                    .iter()
                    .copied()
                    .map(JsonValue::Uint)
                    .collect(),
            );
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
                ("latency_samples_us", latency_samples),
                ("fsync_p50_us", JsonValue::Uint(m.fsync_p50_us())),
                ("fsync_p99_us", JsonValue::Uint(m.fsync_p99_us())),
                ("fsync_total_us", JsonValue::Uint(m.fsync_total_us)),
                ("fsync_samples_us", fsync_samples),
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
    /// any configured remote sink (strictly scrubbed and capability-gated), enforces
    /// `TelemetryPolicy` bounds, and syncs in-memory buffers to match post-trim disk state
    /// so pruned records are NEVER resurrected.
    pub fn flush(&mut self) -> Result<TelemetryPruneReport, String> {
        self.flush_at(SystemTime::now())
    }

    /// Deterministic variant of `flush` evaluated at an explicit `now` timestamp.
    pub fn flush_at(&mut self, now: SystemTime) -> Result<TelemetryPruneReport, String> {
        let cas = self.cas_root.as_deref();
        validate_telemetry_tree(&self.dir, cas)?;
        self.policy
            .validate_with_telemetry_dir(cas, Some(&self.dir))?;
        self.policy
            .validate_collector_capability(self.allow_collector_tcp)?;

        let now_secs = system_time_to_unix_secs(now);
        let retention_secs = self.policy.retention_secs;

        // Filter expired records (`age >= retention_secs`) from in-memory buffers BEFORE writing.
        let _ = filter_expired_records(&mut self.prior_metrics, now_secs, retention_secs);
        let _ = filter_expired_records(&mut self.prior_shadow_diffs, now_secs, retention_secs);
        let _ = filter_expired_records(&mut self.run_shadow_diffs, now_secs, retention_secs);
        cap_oldest(&mut self.prior_metrics, MAX_IN_MEMORY_TELEMETRY_RECORDS);
        cap_oldest(&mut self.prior_shadow_diffs, MAX_IN_MEMORY_TELEMETRY_RECORDS);
        cap_oldest(&mut self.run_shadow_diffs, MAX_IN_MEMORY_TELEMETRY_RECORDS);

        let cur_metrics = self.build_current_metric_records_at(now_secs);
        let metrics_path = self.dir.join("metrics.zst");
        let prior_metrics_len = self.prior_metrics.len();
        let cur_metrics_len = cur_metrics.len();
        if !self.prior_metrics.is_empty() || !cur_metrics.is_empty() {
            let mut all_metrics = Vec::with_capacity(prior_metrics_len + cur_metrics_len);
            for rec in &self.prior_metrics {
                all_metrics.push(self.scrubber.scrub_json(rec));
            }
            all_metrics.extend(cur_metrics.iter().cloned());
            let _ = validate_no_symlink_file(&metrics_path, "telemetry metrics.zst", cas)?;
            let compressed = encode_zst_ndjson_bytes(&all_metrics)?;
            atomic_write(&metrics_path, &compressed)
                .map_err(|e| format!("failed to write {}: {e}", metrics_path.display()))?;
        } else if validate_no_symlink_file(&metrics_path, "telemetry metrics.zst", cas)? {
            let _ = fs::remove_file(&metrics_path);
        }

        let diffs_path = self.dir.join("shadow_diffs.zst");
        let prior_diffs_len = self.prior_shadow_diffs.len();
        let run_diffs_len = self.run_shadow_diffs.len();
        if !self.prior_shadow_diffs.is_empty() || !self.run_shadow_diffs.is_empty() {
            let mut all_diffs = Vec::with_capacity(prior_diffs_len + run_diffs_len);
            for rec in &self.prior_shadow_diffs {
                all_diffs.push(self.scrubber.scrub_json(rec));
            }
            for rec in &self.run_shadow_diffs {
                all_diffs.push(self.scrubber.scrub_json(rec));
            }
            let _ = validate_no_symlink_file(&diffs_path, "telemetry shadow_diffs.zst", cas)?;
            let compressed = encode_zst_ndjson_bytes(&all_diffs)?;
            atomic_write(&diffs_path, &compressed)
                .map_err(|e| format!("failed to write {}: {e}", diffs_path.display()))?;
        } else if validate_no_symlink_file(&diffs_path, "telemetry shadow_diffs.zst", cas)? {
            let _ = fs::remove_file(&diffs_path);
        }

        self.export_to_sink(&cur_metrics)?;
        let report = enforce_telemetry_bounds_at_with_cas(
            &self.dir,
            &self.policy,
            now,
            Some(&self.run_id),
            cas,
        )?;

        // Sync in-memory ring buffers to match post-trim on-disk files so pruned records are
        // NEVER resurrected on subsequent flushes.
        let surviving_metrics = read_zst_ndjson(&metrics_path)?;
        let total_metrics_written = prior_metrics_len + cur_metrics_len;
        let dropped_metrics = total_metrics_written.saturating_sub(surviving_metrics.len());
        let kept_prior_metrics = prior_metrics_len
            .saturating_sub(dropped_metrics)
            .min(surviving_metrics.len());
        self.prior_metrics = surviving_metrics[..kept_prior_metrics].to_vec();

        let surviving_diffs = read_zst_ndjson(&diffs_path)?;
        let total_diffs_written = prior_diffs_len + run_diffs_len;
        let dropped_diffs = total_diffs_written.saturating_sub(surviving_diffs.len());
        let kept_prior_diffs = prior_diffs_len
            .saturating_sub(dropped_diffs)
            .min(surviving_diffs.len());
        self.prior_shadow_diffs = surviving_diffs[..kept_prior_diffs].to_vec();
        self.run_shadow_diffs = surviving_diffs[kept_prior_diffs..].to_vec();

        Ok(report)
    }

    fn export_to_sink(&self, cur_metrics: &[JsonValue]) -> Result<(), String> {
        self.policy
            .validate_with_telemetry_dir(self.cas_root.as_deref(), Some(&self.dir))?;
        self.policy
            .validate_collector_capability(self.allow_collector_tcp)?;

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

/// Escapes Prometheus exposition format label values (`\`, `"`, `\n`, `\r`).
pub fn prom_escape(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
}

pub(crate) fn system_time_to_unix_secs(t: SystemTime) -> u64 {
    t.duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

pub(crate) fn unix_now_secs() -> u64 {
    system_time_to_unix_secs(SystemTime::now())
}
