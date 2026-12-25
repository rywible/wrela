//! `wrela obs top` — aggregates `runs/*.json`, `metrics.zst`, `shadow_diffs.zst`, `replays/`,
//! and telemetry disk footprint into per-handler latency percentiles, `fsync` overhead,
//! `CostVec` vs. `CostBound` headroom, outbound effect rates, and crisp JSON/table outputs.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use wrela_gate::json::JsonValue;
use wrela_spec::{CostBound, CostVec};

use crate::storage::{
    TelemetryDiskUsage, TelemetryLayout, TelemetryRetentionConfig, format_bps_pct,
    format_bytes_human, percentile_nearest_rank,
};

/// Exact integer microsecond latency statistics (`p50`, `p95`, `p99`, `min`, `max`, `mean`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LatencyStats {
    pub samples: u64,
    pub min_us: u64,
    pub p50_us: u64,
    pub p95_us: u64,
    pub p99_us: u64,
    pub max_us: u64,
    pub mean_us: u64,
    pub total_us: u64,
}

impl LatencyStats {
    pub fn from_samples(samples: &[u64]) -> Self {
        if samples.is_empty() {
            return Self::default();
        }
        let mut sorted = samples.to_vec();
        sorted.sort_unstable();
        let total_u128: u128 = sorted.iter().map(|&v| u128::from(v)).sum();
        let count = sorted.len() as u64;
        let mean_us = u64::try_from(total_u128 / u128::from(count)).unwrap_or(u64::MAX);
        let total_us = u64::try_from(total_u128).unwrap_or(u64::MAX);
        Self {
            samples: count,
            min_us: sorted[0],
            p50_us: percentile_nearest_rank(&sorted, 50),
            p95_us: percentile_nearest_rank(&sorted, 95),
            p99_us: percentile_nearest_rank(&sorted, 99),
            max_us: *sorted.last().unwrap_or(&0),
            mean_us,
            total_us,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("samples", JsonValue::Uint(self.samples)),
            ("min_us", JsonValue::Uint(self.min_us)),
            ("p50_us", JsonValue::Uint(self.p50_us)),
            ("p95_us", JsonValue::Uint(self.p95_us)),
            ("p99_us", JsonValue::Uint(self.p99_us)),
            ("max_us", JsonValue::Uint(self.max_us)),
            ("mean_us", JsonValue::Uint(self.mean_us)),
            ("total_us", JsonValue::Uint(self.total_us)),
        ])
    }
}

/// `CostVec` vs. `CostBound` headroom metrics in exact basis points (`10_000 == 100.00%`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct CostHeadroomSummary {
    pub has_cost_data: bool,
    pub has_bound: bool,
    pub observed_max: CostVec,
    pub observed_max_total: u64,
    pub bound: CostVec,
    pub bound_total: u64,
    pub total_headroom_bps: u64,
    pub min_axis_headroom_bps: u64,
    pub alu_headroom_bps: Option<u64>,
    pub mem_headroom_bps: Option<u64>,
    pub branch_headroom_bps: Option<u64>,
    pub mul_div_headroom_bps: Option<u64>,
    pub budget_exceeded: bool,
}

impl CostHeadroomSummary {
    pub fn to_json(&self) -> JsonValue {
        let opt_u64 = |v: Option<u64>| match v {
            Some(x) => JsonValue::Uint(x),
            None => JsonValue::Null,
        };
        JsonValue::object(vec![
            ("has_cost_data", JsonValue::Bool(self.has_cost_data)),
            ("has_bound", JsonValue::Bool(self.has_bound)),
            ("observed_max", cost_vec_to_json(self.observed_max)),
            ("observed_max_total", JsonValue::Uint(self.observed_max_total)),
            ("bound", cost_vec_to_json(self.bound)),
            ("bound_total", JsonValue::Uint(self.bound_total)),
            (
                "total_headroom_bps",
                JsonValue::Uint(self.total_headroom_bps),
            ),
            (
                "total_headroom_pct",
                JsonValue::Str(format_bps_pct(self.total_headroom_bps)),
            ),
            (
                "min_axis_headroom_bps",
                JsonValue::Uint(self.min_axis_headroom_bps),
            ),
            (
                "min_axis_headroom_pct",
                JsonValue::Str(format_bps_pct(self.min_axis_headroom_bps)),
            ),
            (
                "per_axis_headroom_bps",
                JsonValue::object(vec![
                    ("alu", opt_u64(self.alu_headroom_bps)),
                    ("mem", opt_u64(self.mem_headroom_bps)),
                    ("branch", opt_u64(self.branch_headroom_bps)),
                    ("mul_div", opt_u64(self.mul_div_headroom_bps)),
                ]),
            ),
            ("budget_exceeded", JsonValue::Bool(self.budget_exceeded)),
        ])
    }
}

/// Aggregated metrics for a single handler (or the global `TOTAL` row).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandlerMetricsSummary {
    pub handler: String,
    pub total_events: u64,
    pub ok_count: u64,
    pub reject_count: u64,
    pub capability_denied_count: u64,
    pub acceptance_rate_bps: u64,
    pub latency: LatencyStats,
    pub fsync: LatencyStats,
    pub total_effects: u64,
    pub effects_per_1000_events: u64,
    pub effects_per_1000_ok: u64,
    pub cost_headroom: CostHeadroomSummary,
}

impl HandlerMetricsSummary {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("handler", JsonValue::Str(self.handler.clone())),
            ("total_events", JsonValue::Uint(self.total_events)),
            ("ok_count", JsonValue::Uint(self.ok_count)),
            ("reject_count", JsonValue::Uint(self.reject_count)),
            (
                "capability_denied_count",
                JsonValue::Uint(self.capability_denied_count),
            ),
            (
                "acceptance_rate_bps",
                JsonValue::Uint(self.acceptance_rate_bps),
            ),
            (
                "acceptance_rate_pct",
                JsonValue::Str(format_bps_pct(self.acceptance_rate_bps)),
            ),
            ("latency_us", self.latency.to_json()),
            ("fsync_us", self.fsync.to_json()),
            (
                "effects",
                JsonValue::object(vec![
                    ("total", JsonValue::Uint(self.total_effects)),
                    (
                        "per_1000_events",
                        JsonValue::Uint(self.effects_per_1000_events),
                    ),
                    ("per_1000_ok", JsonValue::Uint(self.effects_per_1000_ok)),
                ]),
            ),
            ("cost_headroom", self.cost_headroom.to_json()),
        ])
    }
}

/// Complete `wrela obs top` report combining runs, handler rollups, and telemetry disk usage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TopReport {
    pub telemetry_dir: String,
    pub runs: Vec<(String, JsonValue)>,
    pub metric_record_count: usize,
    pub shadow_diff_record_count: usize,
    pub replay_slice_count: usize,
    pub handlers: Vec<HandlerMetricsSummary>,
    pub totals: HandlerMetricsSummary,
    pub disk_usage: TelemetryDiskUsage,
    pub retention: TelemetryRetentionConfig,
}

impl TopReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("command", JsonValue::from("top")),
            ("telemetry_dir", JsonValue::Str(self.telemetry_dir.clone())),
            ("run_count", JsonValue::from(self.runs.len())),
            ("metric_records", JsonValue::from(self.metric_record_count)),
            (
                "shadow_diff_records",
                JsonValue::from(self.shadow_diff_record_count),
            ),
            ("replay_slices", JsonValue::from(self.replay_slice_count)),
            ("totals", self.totals.to_json()),
            (
                "handlers",
                JsonValue::Array(self.handlers.iter().map(HandlerMetricsSummary::to_json).collect()),
            ),
            ("disk", self.disk_usage.to_json(self.retention.max_size_bytes)),
            ("retention", self.retention.to_json()),
            (
                "runs",
                JsonValue::Array(
                    self.runs
                        .iter()
                        .map(|(id, manifest)| {
                            JsonValue::object(vec![
                                ("run_id", JsonValue::Str(id.clone())),
                                ("manifest", manifest.clone()),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
    }

    /// Formats a crisp human-readable table for terminal display.
    pub fn format_table(&self) -> String {
        let mut out = String::new();
        let disk_pct = format_bps_pct(self.disk_usage.usage_bps(self.retention.max_size_bytes));
        let _ = writeln!(
            out,
            "Telemetry ({}): runs={} metrics={} shadow_diffs={} replays={}",
            self.telemetry_dir,
            self.runs.len(),
            self.metric_record_count,
            self.shadow_diff_record_count,
            self.replay_slice_count
        );
        let _ = writeln!(
            out,
            "Disk usage: {} / {} ({disk_pct} used, {} files, retention={}s){}",
            format_bytes_human(self.disk_usage.total_bytes),
            format_bytes_human(self.retention.max_size_bytes),
            self.disk_usage.file_count,
            self.retention.retention_secs,
            if self.disk_usage.total_bytes > self.retention.max_size_bytes {
                " [OVER CAP]"
            } else {
                ""
            }
        );

        if self.handlers.is_empty() {
            let _ = writeln!(out, "(no handler metric records in metrics.zst)");
            return out;
        }

        let headers = [
            "HANDLER",
            "OK",
            "REJECT",
            "ACCEPT%",
            "P50(us)",
            "P95(us)",
            "P99(us)",
            "FSYNC_P99",
            "EFF/1K",
            "COST_HEADROOM",
        ];

        let mut rows: Vec<[String; 10]> = Vec::with_capacity(self.handlers.len() + 1);
        for h in &self.handlers {
            rows.push(format_handler_row(h));
        }
        rows.push(format_handler_row(&self.totals));

        let mut widths = [0usize; 10];
        for (i, hdr) in headers.iter().enumerate() {
            widths[i] = hdr.len();
        }
        for row in &rows {
            for (i, cell) in row.iter().enumerate() {
                widths[i] = widths[i].max(cell.len());
            }
        }

        let write_row = |buf: &mut String, cols: &[&str; 10]| {
            for (i, col) in cols.iter().enumerate() {
                if i > 0 {
                    buf.push_str("  ");
                }
                if i == 0 {
                    let _ = write!(buf, "{col:<w$}", w = widths[i]);
                } else {
                    let _ = write!(buf, "{col:>w$}", w = widths[i]);
                }
            }
            buf.push('\n');
        };

        out.push('\n');
        write_row(&mut out, &headers);
        let total_width: usize = widths.iter().sum::<usize>() + 2 * (widths.len() - 1);
        for _ in 0..total_width {
            out.push('-');
        }
        out.push('\n');

        for (idx, row) in rows.iter().enumerate() {
            if idx + 1 == rows.len() {
                for _ in 0..total_width {
                    out.push('-');
                }
                out.push('\n');
            }
            let refs = [
                row[0].as_str(),
                row[1].as_str(),
                row[2].as_str(),
                row[3].as_str(),
                row[4].as_str(),
                row[5].as_str(),
                row[6].as_str(),
                row[7].as_str(),
                row[8].as_str(),
                row[9].as_str(),
            ];
            write_row(&mut out, &refs);
        }

        out
    }
}

fn format_handler_row(h: &HandlerMetricsSummary) -> [String; 10] {
    let headroom = if h.cost_headroom.has_bound {
        let base = format_bps_pct(h.cost_headroom.total_headroom_bps);
        if h.cost_headroom.budget_exceeded {
            format!("{base}!")
        } else {
            base
        }
    } else {
        "-".to_string()
    };
    let eff_rate = format!(
        "{}.{:03}",
        h.effects_per_1000_events / 1000,
        h.effects_per_1000_events % 1000
    );
    [
        h.handler.clone(),
        h.ok_count.to_string(),
        h.reject_count.to_string(),
        format_bps_pct(h.acceptance_rate_bps),
        h.latency.p50_us.to_string(),
        h.latency.p95_us.to_string(),
        h.latency.p99_us.to_string(),
        format!("{}us", h.fsync.p99_us),
        eff_rate,
        headroom,
    ]
}

/// Computes the complete `wrela obs top` report directly from `layout`.
pub fn compute_top_report(
    layout: &TelemetryLayout,
    retention: TelemetryRetentionConfig,
) -> Result<TopReport, String> {
    let runs = layout.list_run_manifests()?;
    let metrics = layout.read_metrics_ndjson()?;
    let diffs = layout.read_shadow_diffs_ndjson()?;
    let replays = layout.list_replay_digests()?;
    let disk_usage = layout.disk_usage()?;

    build_top_from_records(
        &layout.root().display().to_string(),
        runs,
        &metrics,
        diffs.len(),
        replays.len(),
        disk_usage,
        retention,
    )
}

#[derive(Default)]
struct HandlerAccum {
    ok_count: u64,
    reject_count: u64,
    capability_denied_count: u64,
    latencies: Vec<u64>,
    fsyncs: Vec<u64>,
    total_effects: u64,
    has_cost_data: bool,
    observed_max: CostVec,
    observed_max_total: u64,
    has_bound: bool,
    bound: CostVec,
    bound_total: u64,
}

impl HandlerAccum {
    fn record_cost(&mut self, observed: Option<(CostVec, u64)>, bound: Option<(CostVec, u64)>) {
        if let Some((cv, total)) = observed {
            self.has_cost_data = true;
            self.observed_max.alu = self.observed_max.alu.max(cv.alu);
            self.observed_max.mem = self.observed_max.mem.max(cv.mem);
            self.observed_max.branch = self.observed_max.branch.max(cv.branch);
            self.observed_max.mul_div = self.observed_max.mul_div.max(cv.mul_div);
            self.observed_max_total = self.observed_max_total.max(total.max(cv.total()));
        }
        if let Some((bv, btotal)) = bound {
            let eff_total = btotal.max(bv.total());
            if eff_total > 0 {
                self.has_bound = true;
                self.bound.alu = self.bound.alu.max(bv.alu);
                self.bound.mem = self.bound.mem.max(bv.mem);
                self.bound.branch = self.bound.branch.max(bv.branch);
                self.bound.mul_div = self.bound.mul_div.max(bv.mul_div);
                self.bound_total = self.bound_total.max(eff_total);
            }
        }
    }

    fn finalize(self, handler: String) -> HandlerMetricsSummary {
        let total_events = self
            .ok_count
            .saturating_add(self.reject_count)
            .saturating_add(self.capability_denied_count);
        let acceptance_rate_bps = ratio_bps(self.ok_count, total_events);
        let effects_per_1000_events = ratio_per_1000(self.total_effects, total_events);
        let effects_per_1000_ok = ratio_per_1000(self.total_effects, self.ok_count);
        let cost_headroom = compute_cost_headroom(
            self.has_cost_data,
            self.observed_max,
            self.observed_max_total,
            self.has_bound,
            self.bound,
            self.bound_total,
        );
        HandlerMetricsSummary {
            handler,
            total_events,
            ok_count: self.ok_count,
            reject_count: self.reject_count,
            capability_denied_count: self.capability_denied_count,
            acceptance_rate_bps,
            latency: LatencyStats::from_samples(&self.latencies),
            fsync: LatencyStats::from_samples(&self.fsyncs),
            total_effects: self.total_effects,
            effects_per_1000_events,
            effects_per_1000_ok,
            cost_headroom,
        }
    }
}

/// Builds a `TopReport` from already-loaded manifests and metric records.
pub fn build_top_from_records(
    telemetry_dir: &str,
    runs: Vec<(String, JsonValue)>,
    metrics: &[JsonValue],
    shadow_diff_record_count: usize,
    replay_slice_count: usize,
    disk_usage: TelemetryDiskUsage,
    retention: TelemetryRetentionConfig,
) -> Result<TopReport, String> {
    // Extract optional fallback CostBound from run manifests (keyed by run_id + global default).
    let mut run_bounds: BTreeMap<String, (CostVec, u64)> = BTreeMap::new();
    let mut default_run_bound: Option<(CostVec, u64)> = None;
    for (run_id, manifest) in &runs {
        if let Some(b) = extract_bound_from_json(manifest) {
            run_bounds.insert(run_id.clone(), b);
            default_run_bound = Some(b);
        }
    }

    let mut per_handler: BTreeMap<String, HandlerAccum> = BTreeMap::new();
    let mut global = HandlerAccum::default();

    for rec in metrics {
        let handler = rec
            .get("handler")
            .and_then(JsonValue::as_str)
            .unwrap_or("<unknown>")
            .to_string();

        let (ok_n, rej_n, cap_denied_n) = extract_event_counts(rec);
        let latencies = extract_latency_samples(rec);
        let fsyncs = extract_fsync_samples(rec);
        let effects = extract_effect_count(rec);
        let observed_cost = extract_observed_cost(rec);
        let fallback_bound = rec
            .get("run_id")
            .and_then(JsonValue::as_str)
            .and_then(|rid| run_bounds.get(rid).copied())
            .or(default_run_bound);
        let bound_cost = extract_bound_from_json(rec).or(fallback_bound);

        let entry = per_handler.entry(handler).or_default();
        entry.ok_count = entry.ok_count.saturating_add(ok_n);
        entry.reject_count = entry.reject_count.saturating_add(rej_n);
        entry.capability_denied_count = entry.capability_denied_count.saturating_add(cap_denied_n);
        entry.latencies.extend_from_slice(&latencies);
        entry.fsyncs.extend_from_slice(&fsyncs);
        entry.total_effects = entry.total_effects.saturating_add(effects);
        entry.record_cost(observed_cost, bound_cost);

        global.ok_count = global.ok_count.saturating_add(ok_n);
        global.reject_count = global.reject_count.saturating_add(rej_n);
        global.capability_denied_count = global
            .capability_denied_count
            .saturating_add(cap_denied_n);
        global.latencies.extend_from_slice(&latencies);
        global.fsyncs.extend_from_slice(&fsyncs);
        global.total_effects = global.total_effects.saturating_add(effects);
        global.record_cost(observed_cost, bound_cost);
    }

    let handlers: Vec<HandlerMetricsSummary> = per_handler
        .into_iter()
        .map(|(name, acc)| acc.finalize(name))
        .collect();
    let mut totals = global.finalize("TOTAL".to_string());
    // Ensure global cost headroom reflects the tightest (worst-case minimum) bounded handler
    // rather than comparing one handler's cost against a different handler's larger bound.
    let bounded_handlers: Vec<&CostHeadroomSummary> = handlers
        .iter()
        .map(|h| &h.cost_headroom)
        .filter(|ch| ch.has_bound)
        .collect();
    if !bounded_handlers.is_empty() {
        totals.cost_headroom.has_bound = true;
        totals.cost_headroom.total_headroom_bps = bounded_handlers
            .iter()
            .map(|ch| ch.total_headroom_bps)
            .min()
            .unwrap_or(0);
        totals.cost_headroom.min_axis_headroom_bps = bounded_handlers
            .iter()
            .map(|ch| ch.min_axis_headroom_bps)
            .min()
            .unwrap_or(0);
        totals.cost_headroom.alu_headroom_bps = bounded_handlers
            .iter()
            .filter_map(|ch| ch.alu_headroom_bps)
            .min();
        totals.cost_headroom.mem_headroom_bps = bounded_handlers
            .iter()
            .filter_map(|ch| ch.mem_headroom_bps)
            .min();
        totals.cost_headroom.branch_headroom_bps = bounded_handlers
            .iter()
            .filter_map(|ch| ch.branch_headroom_bps)
            .min();
        totals.cost_headroom.mul_div_headroom_bps = bounded_handlers
            .iter()
            .filter_map(|ch| ch.mul_div_headroom_bps)
            .min();
        totals.cost_headroom.budget_exceeded = bounded_handlers.iter().any(|ch| ch.budget_exceeded);
    }

    Ok(TopReport {
        telemetry_dir: telemetry_dir.to_string(),
        runs,
        metric_record_count: metrics.len(),
        shadow_diff_record_count,
        replay_slice_count,
        handlers,
        totals,
        disk_usage,
        retention,
    })
}

fn extract_event_counts(rec: &JsonValue) -> (u64, u64, u64) {
    let ok_explicit = rec
        .get("ok_count")
        .or_else(|| rec.get("accepted"))
        .or_else(|| rec.get("accepted_count"))
        .and_then(JsonValue::as_u64);
    let rej_explicit = rec
        .get("reject_count")
        .or_else(|| rec.get("rejected"))
        .or_else(|| rec.get("rejected_count"))
        .and_then(JsonValue::as_u64);
    let denied_explicit = rec
        .get("capability_denied_count")
        .or_else(|| rec.get("capability_denials"))
        .and_then(JsonValue::as_u64);

    if ok_explicit.is_some() || rej_explicit.is_some() || denied_explicit.is_some() {
        return (
            ok_explicit.unwrap_or(0),
            rej_explicit.unwrap_or(0),
            denied_explicit.unwrap_or(0),
        );
    }

    if let Some(status_val) = rec.get("status").or_else(|| rec.get("decision")) {
        if let Some(s) = status_val.as_str() {
            return match s.to_ascii_lowercase().as_str() {
                "ok" | "accept" | "accepted" => (1, 0, 0),
                "capability_denied" | "denied" => (0, 0, 1),
                _ => (0, 1, 0),
            };
        }
        if let Some(code) = status_val.as_u64() {
            return if code == 0 { (1, 0, 0) } else { (0, 1, 0) };
        }
    }

    if let Some(b) = rec.get("ok").and_then(JsonValue::as_bool) {
        return if b { (1, 0, 0) } else { (0, 1, 0) };
    }

    // Legacy compact metric record (e.g. `{"handler": "transfer", "p99_us": 42}`): treat as 1 ok sample.
    (1, 0, 0)
}

fn extract_latency_samples(rec: &JsonValue) -> Vec<u64> {
    if let Some(arr) = rec.get("latency_samples_us").and_then(JsonValue::as_array) {
        let vals: Vec<u64> = arr.iter().filter_map(JsonValue::as_u64).collect();
        if !vals.is_empty() {
            return vals;
        }
    }
    for key in ["latency_us", "wall_us", "duration_us", "p99_us", "p50_us"] {
        if let Some(v) = rec.get(key).and_then(JsonValue::as_u64) {
            return vec![v];
        }
    }
    Vec::new()
}

fn extract_fsync_samples(rec: &JsonValue) -> Vec<u64> {
    if let Some(arr) = rec.get("fsync_samples_us").and_then(JsonValue::as_array) {
        let vals: Vec<u64> = arr.iter().filter_map(JsonValue::as_u64).collect();
        if !vals.is_empty() {
            return vals;
        }
    }
    for key in ["fsync_us", "fsync_overhead_us", "durable_fsync_us"] {
        if let Some(v) = rec.get(key).and_then(JsonValue::as_u64) {
            return vec![v];
        }
    }
    Vec::new()
}

fn extract_effect_count(rec: &JsonValue) -> u64 {
    for key in ["effects_count", "effects_dispatched", "effect_count"] {
        if let Some(v) = rec.get(key).and_then(JsonValue::as_u64) {
            return v;
        }
    }
    if let Some(ev) = rec.get("effects") {
        if let Some(v) = ev.as_u64() {
            return v;
        }
        if let Some(arr) = ev.as_array() {
            return arr.len() as u64;
        }
    }
    0
}

pub(crate) fn parse_cost_vec_obj(val: &JsonValue) -> Option<CostVec> {
    let obj = val.as_object()?;
    let has_any = obj
        .iter()
        .any(|(k, _)| matches!(k.as_str(), "alu" | "mem" | "branch" | "mul_div"));
    if !has_any {
        return None;
    }
    Some(CostVec {
        alu: val.get("alu").and_then(JsonValue::as_u64).unwrap_or(0),
        mem: val.get("mem").and_then(JsonValue::as_u64).unwrap_or(0),
        branch: val.get("branch").and_then(JsonValue::as_u64).unwrap_or(0),
        mul_div: val.get("mul_div").and_then(JsonValue::as_u64).unwrap_or(0),
    })
}

fn extract_observed_cost(rec: &JsonValue) -> Option<(CostVec, u64)> {
    for key in ["cost_vec", "cost", "observed_cost"] {
        if let Some(v) = rec.get(key)
            && let Some(cv) = parse_cost_vec_obj(v)
        {
            let total = v
                .get("total")
                .and_then(JsonValue::as_u64)
                .unwrap_or_else(|| cv.total());
            return Some((cv, total));
        }
    }
    let has_flat = rec.get("cost_alu").is_some()
        || rec.get("cost_mem").is_some()
        || rec.get("cost_branch").is_some()
        || rec.get("cost_mul_div").is_some();
    if has_flat {
        let cv = CostVec {
            alu: rec.get("cost_alu").and_then(JsonValue::as_u64).unwrap_or(0),
            mem: rec.get("cost_mem").and_then(JsonValue::as_u64).unwrap_or(0),
            branch: rec
                .get("cost_branch")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            mul_div: rec
                .get("cost_mul_div")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
        };
        let total = rec
            .get("cost_total")
            .and_then(JsonValue::as_u64)
            .unwrap_or_else(|| cv.total());
        return Some((cv, total));
    }
    if let Some(total) = rec.get("cost_total").and_then(JsonValue::as_u64) {
        return Some((CostVec::default(), total));
    }
    None
}

fn extract_bound_from_json(rec: &JsonValue) -> Option<(CostVec, u64)> {
    let eval_n = rec
        .get("input_n")
        .or_else(|| rec.get("representative_n"))
        .or_else(|| rec.get("n"))
        .and_then(JsonValue::as_u64)
        .unwrap_or(1);

    if let Some(csv) = rec.get("cost_bound_csv").and_then(JsonValue::as_str)
        && let Ok(cb) = CostBound::parse(csv)
    {
        let cv = cb.eval(eval_n);
        return Some((cv, cv.total()));
    }
    if let Some(v) = rec.get("cost_bound") {
        if let Some(csv) = v.as_str()
            && let Ok(cb) = CostBound::parse(csv)
        {
            let cv = cb.eval(eval_n);
            return Some((cv, cv.total()));
        }
        if let Some(cv) = parse_cost_vec_obj(v) {
            let total = v
                .get("total")
                .and_then(JsonValue::as_u64)
                .unwrap_or_else(|| cv.total());
            return Some((cv, total));
        }
        if let Some(total) = v.as_u64() {
            return Some((CostVec::default(), total));
        }
    }
    let has_flat = rec.get("bound_alu").is_some()
        || rec.get("bound_mem").is_some()
        || rec.get("bound_branch").is_some()
        || rec.get("bound_mul_div").is_some();
    if has_flat {
        let cv = CostVec {
            alu: rec
                .get("bound_alu")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            mem: rec
                .get("bound_mem")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            branch: rec
                .get("bound_branch")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            mul_div: rec
                .get("bound_mul_div")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
        };
        let total = rec
            .get("cost_bound_total")
            .or_else(|| rec.get("budget_steps"))
            .and_then(JsonValue::as_u64)
            .unwrap_or_else(|| cv.total());
        return Some((cv, total));
    }
    if let Some(total) = rec
        .get("cost_bound_total")
        .or_else(|| rec.get("budget_steps"))
        .and_then(JsonValue::as_u64)
    {
        return Some((CostVec::default(), total));
    }
    None
}

fn axis_headroom_bps(observed: u64, bound: u64) -> Option<u64> {
    if bound == 0 {
        return None;
    }
    if observed >= bound {
        Some(0)
    } else {
        let rem = u128::from(bound - observed);
        let scaled = rem.saturating_mul(10_000) / u128::from(bound);
        Some(u64::try_from(scaled).unwrap_or(10_000))
    }
}

fn compute_cost_headroom(
    has_cost_data: bool,
    observed_max: CostVec,
    observed_max_total: u64,
    has_bound: bool,
    bound: CostVec,
    bound_total: u64,
) -> CostHeadroomSummary {
    if !has_bound || bound_total == 0 {
        return CostHeadroomSummary {
            has_cost_data,
            has_bound: false,
            observed_max,
            observed_max_total,
            bound,
            bound_total,
            total_headroom_bps: 0,
            min_axis_headroom_bps: 0,
            alu_headroom_bps: None,
            mem_headroom_bps: None,
            branch_headroom_bps: None,
            mul_div_headroom_bps: None,
            budget_exceeded: false,
        };
    }

    let total_headroom_bps = axis_headroom_bps(observed_max_total, bound_total).unwrap_or(0);
    let alu_h = axis_headroom_bps(observed_max.alu, bound.alu);
    let mem_h = axis_headroom_bps(observed_max.mem, bound.mem);
    let branch_h = axis_headroom_bps(observed_max.branch, bound.branch);
    let mul_div_h = axis_headroom_bps(observed_max.mul_div, bound.mul_div);

    let min_axis = [alu_h, mem_h, branch_h, mul_div_h]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(total_headroom_bps);

    let budget_exceeded = observed_max_total > bound_total
        || (bound.alu > 0 && observed_max.alu > bound.alu)
        || (bound.mem > 0 && observed_max.mem > bound.mem)
        || (bound.branch > 0 && observed_max.branch > bound.branch)
        || (bound.mul_div > 0 && observed_max.mul_div > bound.mul_div);

    CostHeadroomSummary {
        has_cost_data,
        has_bound: true,
        observed_max,
        observed_max_total,
        bound,
        bound_total,
        total_headroom_bps,
        min_axis_headroom_bps: min_axis,
        alu_headroom_bps: alu_h,
        mem_headroom_bps: mem_h,
        branch_headroom_bps: branch_h,
        mul_div_headroom_bps: mul_div_h,
        budget_exceeded,
    }
}

pub(crate) fn cost_vec_to_json(c: CostVec) -> JsonValue {
    JsonValue::object(vec![
        ("alu", JsonValue::Uint(c.alu)),
        ("mem", JsonValue::Uint(c.mem)),
        ("branch", JsonValue::Uint(c.branch)),
        ("mul_div", JsonValue::Uint(c.mul_div)),
        ("total", JsonValue::Uint(c.total())),
    ])
}

fn ratio_bps(num: u64, den: u64) -> u64 {
    if den == 0 {
        0
    } else {
        let scaled = u128::from(num).saturating_mul(10_000) / u128::from(den);
        u64::try_from(scaled).unwrap_or(10_000)
    }
}

fn ratio_per_1000(num: u64, den: u64) -> u64 {
    if den == 0 {
        0
    } else {
        let scaled = u128::from(num).saturating_mul(1_000) / u128::from(den);
        u64::try_from(scaled).unwrap_or(u64::MAX)
    }
}
