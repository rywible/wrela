//! `wrela obs top` — aggregates `runs/*.json`, `metrics.zst`, `shadow_diffs.zst`, `replays/`,
//! and telemetry disk footprint into per-handler latency percentiles, `fsync` overhead,
//! `CostVec` vs. `CostBound` headroom, outbound effect rates, and crisp JSON/table outputs.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use wrela_admit::json::JsonValue;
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
            (
                "observed_max_total",
                JsonValue::Uint(self.observed_max_total),
            ),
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
                JsonValue::Array(
                    self.handlers
                        .iter()
                        .map(HandlerMetricsSummary::to_json)
                        .collect(),
                ),
            ),
            (
                "disk",
                self.disk_usage.to_json(self.retention.max_size_bytes),
            ),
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ExtractedBound {
    vec: CostVec,
    total: u64,
    has_per_axis: bool,
}

impl ExtractedBound {
    fn merge_tightest(self, other: Self) -> Self {
        let total = self.total.min(other.total);
        match (self.has_per_axis, other.has_per_axis) {
            (true, true) => Self {
                vec: CostVec {
                    alu: self.vec.alu.min(other.vec.alu),
                    mem: self.vec.mem.min(other.vec.mem),
                    branch: self.vec.branch.min(other.vec.branch),
                    mul_div: self.vec.mul_div.min(other.vec.mul_div),
                },
                total,
                has_per_axis: true,
            },
            (true, false) => Self {
                vec: self.vec,
                total,
                has_per_axis: true,
            },
            (false, true) => Self {
                vec: other.vec,
                total,
                has_per_axis: true,
            },
            (false, false) => Self {
                vec: CostVec::default(),
                total,
                has_per_axis: false,
            },
        }
    }
}

#[derive(Debug, Clone)]
struct LatencySummaryRecord {
    weight: u64,
    min_us: Option<u64>,
    p50_us: Option<u64>,
    p95_us: Option<u64>,
    p99_us: Option<u64>,
    max_us: Option<u64>,
    total_us: Option<u64>,
    histogram: Vec<(u64, u64)>,
}

#[derive(Default)]
struct LatencyAccum {
    raw_samples: Vec<u64>,
    summary_samples: u64,
    summary_p50s: Vec<(u64, u64)>,
    summary_p95s: Vec<(u64, u64)>,
    summary_p99s: Vec<(u64, u64)>,
    hist_buckets: BTreeMap<u64, u64>,
    hist_samples: u64,
    summary_max: u64,
    summary_min: Option<u64>,
    summary_total_us: u128,
    has_summary_total: bool,
}

fn weighted_percentile(weighted: &[(u64, u64)], pct: u64) -> u64 {
    if weighted.is_empty() {
        return 0;
    }
    let mut pairs = weighted.to_vec();
    pairs.sort_unstable_by_key(|&(v, _)| v);
    let total_weight: u128 = pairs.iter().map(|&(_, w)| u128::from(w.max(1))).sum();
    let clamped = pct.clamp(1, 100) as u128;
    let target = (total_weight * clamped).div_ceil(100);
    let mut seen: u128 = 0;
    for (v, w) in pairs {
        seen += u128::from(w.max(1));
        if seen >= target {
            return v;
        }
    }
    weighted.iter().map(|&(v, _)| v).max().unwrap_or(0)
}

impl LatencyAccum {
    fn extend_raw(&mut self, samples: &[u64]) {
        self.raw_samples.extend_from_slice(samples);
    }

    fn record_summary(&mut self, rec: LatencySummaryRecord) {
        let count = rec.weight.max(1);
        self.summary_samples = self.summary_samples.saturating_add(count);
        if !rec.histogram.is_empty() {
            for (upper, c) in rec.histogram {
                if c > 0 {
                    *self.hist_buckets.entry(upper).or_insert(0) += c;
                    self.hist_samples = self.hist_samples.saturating_add(c);
                }
            }
        }
        if let Some(p50) = rec.p50_us {
            self.summary_p50s.push((p50, count));
        }
        if let Some(p95) = rec.p95_us {
            self.summary_p95s.push((p95, count));
        }
        if let Some(p99) = rec.p99_us {
            self.summary_p99s.push((p99, count));
        }
        let rec_max = rec
            .max_us
            .or(rec.p99_us)
            .or(rec.p95_us)
            .or(rec.p50_us)
            .unwrap_or(0);
        self.summary_max = self.summary_max.max(rec_max);
        let rec_min = rec
            .min_us
            .or(rec.p50_us)
            .or(rec.p95_us)
            .or(rec.p99_us)
            .or(rec.max_us);
        if let Some(m) = rec_min {
            self.summary_min = Some(match self.summary_min {
                Some(cur) => cur.min(m),
                None => m,
            });
        }
        if let Some(tot) = rec.total_us {
            self.summary_total_us = self.summary_total_us.saturating_add(u128::from(tot));
            self.has_summary_total = true;
        }
    }

    fn finalize(mut self) -> LatencyStats {
        if self.summary_samples == 0 {
            return LatencyStats::from_samples(&self.raw_samples);
        }

        // If we have histogram buckets covering the full stream, fold raw samples directly into
        // exact weighted buckets so cross-run merging preserves full-stream accuracy!
        if self.hist_samples > 0 && self.hist_samples == self.summary_samples {
            let mut combined_buckets = self.hist_buckets;
            let mut total_samples = self.summary_samples;
            let mut exact_min = self.summary_min.unwrap_or(u64::MAX);
            let mut exact_max = self.summary_max;
            let mut total_us = self.summary_total_us;
            let mut all_have_total = self.has_summary_total;
            for &s in &self.raw_samples {
                *combined_buckets.entry(s).or_insert(0) += 1;
                total_samples = total_samples.saturating_add(1);
                exact_min = exact_min.min(s);
                exact_max = exact_max.max(s);
                total_us = total_us.saturating_add(u128::from(s));
            }
            if combined_buckets.is_empty() {
                return LatencyStats::default();
            }
            let weighted_vec: Vec<(u64, u64)> = combined_buckets.into_iter().collect();
            let p50 = weighted_percentile(&weighted_vec, 50)
                .min(exact_max)
                .max(exact_min);
            let p95 = weighted_percentile(&weighted_vec, 95)
                .min(exact_max)
                .max(p50);
            let p99 = weighted_percentile(&weighted_vec, 99)
                .min(exact_max)
                .max(p95);
            if !all_have_total {
                total_us = u128::from(p50).saturating_mul(u128::from(total_samples));
                all_have_total = true;
            }
            let _ = all_have_total;
            let mean_us =
                u64::try_from(total_us / u128::from(total_samples.max(1))).unwrap_or(u64::MAX);
            return LatencyStats {
                samples: total_samples,
                min_us: if exact_min == u64::MAX { 0 } else { exact_min },
                p50_us: p50,
                p95_us: p95,
                p99_us: p99,
                max_us: exact_max.max(p99),
                mean_us,
                total_us: u64::try_from(total_us).unwrap_or(u64::MAX),
            };
        }

        let sum_p99 = self.summary_p99s.iter().map(|&(v, _)| v).max();
        let sum_p95 = self.summary_p95s.iter().map(|&(v, _)| v).max();
        let sum_p50 = if !self.summary_p50s.is_empty() {
            weighted_percentile(&self.summary_p50s, 50)
        } else {
            sum_p95.or(sum_p99).unwrap_or(self.summary_max)
        };
        let eff_p99 = sum_p99.unwrap_or(self.summary_max.max(sum_p50));
        let eff_p95 = sum_p95.unwrap_or(eff_p99);
        let eff_max = self.summary_max.max(eff_p99).max(eff_p95).max(sum_p50);
        let eff_min = self.summary_min.unwrap_or(sum_p50).min(eff_max);
        let eff_total = if self.has_summary_total {
            self.summary_total_us
        } else {
            u128::from(sum_p50).saturating_mul(u128::from(self.summary_samples))
        };

        if self.raw_samples.is_empty() {
            let mean_us = u64::try_from(eff_total / u128::from(self.summary_samples.max(1)))
                .unwrap_or(u64::MAX);
            return LatencyStats {
                samples: self.summary_samples,
                min_us: eff_min,
                p50_us: sum_p50,
                p95_us: eff_p95,
                p99_us: eff_p99,
                max_us: eff_max,
                mean_us,
                total_us: u64::try_from(eff_total).unwrap_or(u64::MAX),
            };
        }

        let raw = LatencyStats::from_samples(&self.raw_samples);
        let samples = raw.samples.saturating_add(self.summary_samples);
        self.summary_p50s.push((raw.p50_us, raw.samples));
        let merged_p50 = weighted_percentile(&self.summary_p50s, 50);
        let merged_total = u128::from(raw.total_us).saturating_add(eff_total);
        LatencyStats {
            samples,
            min_us: raw.min_us.min(eff_min),
            p50_us: merged_p50,
            p95_us: raw.p95_us.max(eff_p95),
            p99_us: raw.p99_us.max(eff_p99),
            max_us: raw.max_us.max(eff_max),
            mean_us: u64::try_from(merged_total / u128::from(samples.max(1))).unwrap_or(u64::MAX),
            total_us: u64::try_from(merged_total).unwrap_or(u64::MAX),
        }
    }
}

#[derive(Default)]
struct RunCostAccum {
    has_cost_data: bool,
    observed_max: CostVec,
    observed_max_total: u64,
    has_bound: bool,
    has_per_axis_bound: bool,
    bound: CostVec,
    bound_total: u64,
}

impl RunCostAccum {
    fn record_cost(&mut self, observed: Option<(CostVec, u64)>, bound: Option<ExtractedBound>) {
        if let Some((cv, total)) = observed {
            self.has_cost_data = true;
            self.observed_max.alu = self.observed_max.alu.max(cv.alu);
            self.observed_max.mem = self.observed_max.mem.max(cv.mem);
            self.observed_max.branch = self.observed_max.branch.max(cv.branch);
            self.observed_max.mul_div = self.observed_max.mul_div.max(cv.mul_div);
            self.observed_max_total = self.observed_max_total.max(total.max(cv.total()));
        }
        if let Some(b) = bound {
            let eff_total = b.total.max(b.vec.total());
            if b.has_per_axis || eff_total > 0 {
                if !self.has_bound {
                    self.has_bound = true;
                    self.bound_total = eff_total;
                } else {
                    self.bound_total = self.bound_total.min(eff_total);
                }
                if b.has_per_axis {
                    if !self.has_per_axis_bound {
                        self.has_per_axis_bound = true;
                        self.bound = b.vec;
                    } else {
                        self.bound.alu = self.bound.alu.min(b.vec.alu);
                        self.bound.mem = self.bound.mem.min(b.vec.mem);
                        self.bound.branch = self.bound.branch.min(b.vec.branch);
                        self.bound.mul_div = self.bound.mul_div.min(b.vec.mul_div);
                    }
                }
            }
        }
    }

    fn summarize(&self) -> CostHeadroomSummary {
        compute_cost_headroom(
            self.has_cost_data,
            self.observed_max,
            self.observed_max_total,
            self.has_bound,
            self.has_per_axis_bound,
            self.bound,
            self.bound_total,
        )
    }
}

/// Selects the tightest (worst-case headroom / `budget_exceeded`) self-consistent
/// `CostHeadroomSummary` across multiple runs or handlers so `observed_max`, `bound`,
/// `*_headroom_bps`, and `budget_exceeded` NEVER contradict each other in JSON!
fn select_tightest_cost_headroom(summaries: &[CostHeadroomSummary]) -> CostHeadroomSummary {
    let bounded: Vec<&CostHeadroomSummary> = summaries.iter().filter(|s| s.has_bound).collect();
    if let Some(best) = bounded.into_iter().min_by(|a, b| {
        // Order: `budget_exceeded = true` FIRST, then lowest `min_axis_headroom_bps`,
        // then lowest `total_headroom_bps`, then highest `observed_max_total`.
        b.budget_exceeded
            .cmp(&a.budget_exceeded)
            .then_with(|| a.min_axis_headroom_bps.cmp(&b.min_axis_headroom_bps))
            .then_with(|| a.total_headroom_bps.cmp(&b.total_headroom_bps))
            .then_with(|| b.observed_max_total.cmp(&a.observed_max_total))
    }) {
        return *best;
    }
    summaries
        .iter()
        .filter(|s| s.has_cost_data)
        .max_by_key(|s| s.observed_max_total)
        .copied()
        .unwrap_or_default()
}

#[derive(Default)]
struct HandlerAccum {
    ok_count: u64,
    reject_count: u64,
    capability_denied_count: u64,
    latencies: LatencyAccum,
    fsyncs: LatencyAccum,
    total_effects: u64,
    /// Per-run cost accumulator keyed by `run_id` (`Option<String>`) so EACH run is strictly
    /// compared against its OWN `cost_bound` (eliminating cross-run false `budget_exceeded`!).
    per_run_costs: BTreeMap<Option<String>, RunCostAccum>,
}

impl HandlerAccum {
    fn record_cost(
        &mut self,
        run_id: Option<String>,
        observed: Option<(CostVec, u64)>,
        bound: Option<ExtractedBound>,
    ) {
        if observed.is_none() && bound.is_none() {
            return;
        }
        self.per_run_costs
            .entry(run_id)
            .or_default()
            .record_cost(observed, bound);
    }

    fn finalize(self, handler: String) -> HandlerMetricsSummary {
        let total_events = self
            .ok_count
            .saturating_add(self.reject_count)
            .saturating_add(self.capability_denied_count);
        let acceptance_rate_bps = ratio_bps(self.ok_count, total_events);
        let effects_per_1000_events = ratio_per_1000(self.total_effects, total_events);
        let effects_per_1000_ok = ratio_per_1000(self.total_effects, self.ok_count);
        let run_summaries: Vec<CostHeadroomSummary> = self
            .per_run_costs
            .values()
            .map(RunCostAccum::summarize)
            .collect();
        let cost_headroom = select_tightest_cost_headroom(&run_summaries);
        HandlerMetricsSummary {
            handler,
            total_events,
            ok_count: self.ok_count,
            reject_count: self.reject_count,
            capability_denied_count: self.capability_denied_count,
            acceptance_rate_bps,
            latency: self.latencies.finalize(),
            fsync: self.fsyncs.finalize(),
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
    // Extract per-run CostBound from run manifests keyed strictly by `run_id`.
    // Only fall back to a default manifest bound when there is a single run manifest or a
    // metric record lacks `run_id`!
    let mut run_bounds: BTreeMap<String, ExtractedBound> = BTreeMap::new();
    let mut single_run_fallback: Option<ExtractedBound> = None;
    for (run_id, manifest) in &runs {
        if let Some(b) = extract_bound_from_json(manifest) {
            run_bounds.insert(run_id.clone(), b);
            if let Some(rid_field) = manifest.get("run_id").and_then(JsonValue::as_str) {
                run_bounds.insert(rid_field.to_string(), b);
            }
            single_run_fallback = Some(match single_run_fallback {
                Some(cur) => cur.merge_tightest(b),
                None => b,
            });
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
        let rec_run_id = rec
            .get("run_id")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);

        let (ok_n, rej_n, cap_denied_n) = extract_event_counts(rec);
        let event_count = ok_n.saturating_add(rej_n).saturating_add(cap_denied_n);
        let (lat_raw, lat_summary) = extract_latency_data(rec, event_count);
        let (fsync_raw, fsync_summary) = extract_fsync_data(rec, ok_n);
        let effects = extract_effect_count(rec);
        let observed_cost = extract_observed_cost(rec);
        let fallback_bound = match rec_run_id.as_deref() {
            Some(rid) => run_bounds.get(rid).copied().or(if runs.len() == 1 {
                single_run_fallback
            } else {
                None
            }),
            None => single_run_fallback,
        };
        let bound_cost = extract_bound_from_json(rec).or(fallback_bound);

        let entry = per_handler.entry(handler).or_default();
        entry.ok_count = entry.ok_count.saturating_add(ok_n);
        entry.reject_count = entry.reject_count.saturating_add(rej_n);
        entry.capability_denied_count = entry.capability_denied_count.saturating_add(cap_denied_n);
        entry.latencies.extend_raw(&lat_raw);
        if let Some(sum) = lat_summary.clone() {
            entry.latencies.record_summary(sum);
        }
        entry.fsyncs.extend_raw(&fsync_raw);
        if let Some(sum) = fsync_summary.clone() {
            entry.fsyncs.record_summary(sum);
        }
        entry.total_effects = entry.total_effects.saturating_add(effects);
        entry.record_cost(rec_run_id.clone(), observed_cost, bound_cost);

        global.ok_count = global.ok_count.saturating_add(ok_n);
        global.reject_count = global.reject_count.saturating_add(rej_n);
        global.capability_denied_count =
            global.capability_denied_count.saturating_add(cap_denied_n);
        global.latencies.extend_raw(&lat_raw);
        if let Some(sum) = lat_summary {
            global.latencies.record_summary(sum);
        }
        global.fsyncs.extend_raw(&fsync_raw);
        if let Some(sum) = fsync_summary {
            global.fsyncs.record_summary(sum);
        }
        global.total_effects = global.total_effects.saturating_add(effects);
        global.record_cost(rec_run_id, observed_cost, bound_cost);
    }

    let handlers: Vec<HandlerMetricsSummary> = per_handler
        .into_iter()
        .map(|(name, acc)| acc.finalize(name))
        .collect();
    let mut totals = global.finalize("TOTAL".to_string());
    // Select the single tightest handler's COMPLETE self-consistent `CostHeadroomSummary` so
    // `TOTAL.cost_headroom`'s `observed_max`, `bound`, `*_headroom_bps`, and `budget_exceeded`
    // are 100% mutually consistent in JSON!
    let handler_cost_summaries: Vec<CostHeadroomSummary> =
        handlers.iter().map(|h| h.cost_headroom).collect();
    if !handler_cost_summaries.is_empty() {
        totals.cost_headroom = select_tightest_cost_headroom(&handler_cost_summaries);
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

fn parse_sparse_histogram(val: Option<&JsonValue>) -> Vec<(u64, u64)> {
    let Some(arr) = val.and_then(JsonValue::as_array) else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(arr.len());
    for entry in arr {
        if let Some(pair) = entry.as_array()
            && pair.len() == 2
            && let (Some(upper), Some(cnt)) = (pair[0].as_u64(), pair[1].as_u64())
            && cnt > 0
        {
            out.push((upper, cnt));
        }
    }
    out
}

fn extract_latency_data(
    rec: &JsonValue,
    event_count: u64,
) -> (Vec<u64>, Option<LatencySummaryRecord>) {
    let recorded_count = rec
        .get("latency_count")
        .or_else(|| rec.get("total_count"))
        .and_then(JsonValue::as_u64)
        .unwrap_or(event_count);
    let p50_us = rec
        .get("latency_p50_us")
        .or_else(|| rec.get("p50_us"))
        .and_then(JsonValue::as_u64);
    let p95_us = rec
        .get("latency_p95_us")
        .or_else(|| rec.get("p95_us"))
        .and_then(JsonValue::as_u64);
    let p99_us = rec
        .get("latency_p99_us")
        .or_else(|| rec.get("p99_us"))
        .and_then(JsonValue::as_u64);
    let max_us = rec
        .get("latency_max_us")
        .or_else(|| rec.get("max_us"))
        .and_then(JsonValue::as_u64);
    let min_us = rec
        .get("latency_min_us")
        .or_else(|| rec.get("min_us"))
        .and_then(JsonValue::as_u64);
    let total_us = rec.get("latency_total_us").and_then(JsonValue::as_u64);
    let histogram = parse_sparse_histogram(rec.get("latency_histogram"));

    if let Some(arr) = rec.get("latency_samples_us").and_then(JsonValue::as_array) {
        let vals: Vec<u64> = arr.iter().filter_map(JsonValue::as_u64).collect();
        if !vals.is_empty() {
            let sample_max = vals.iter().copied().max().unwrap_or(0);
            let is_truncated = (vals.len() as u64) < recorded_count
                || max_us.is_some_and(|m| m > sample_max)
                || p99_us.is_some_and(|p| p > sample_max);
            if !is_truncated {
                return (vals, None);
            }
            // Truncated trailing sample window: NEVER discard full-stream recorded
            // count/min/p99/max/histogram!
            let sample_min = vals.iter().copied().min();
            return (
                Vec::new(),
                Some(LatencySummaryRecord {
                    weight: recorded_count.max(vals.len() as u64).max(1),
                    min_us: match (min_us, sample_min) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (a, b) => a.or(b),
                    },
                    p50_us,
                    p95_us,
                    p99_us,
                    max_us: Some(max_us.unwrap_or(0).max(sample_max)),
                    total_us,
                    histogram,
                }),
            );
        }
    }
    for key in ["latency_us", "wall_us", "duration_us"] {
        if let Some(v) = rec.get(key).and_then(JsonValue::as_u64) {
            return (vec![v], None);
        }
    }
    if !histogram.is_empty()
        || p50_us.is_some()
        || p95_us.is_some()
        || p99_us.is_some()
        || max_us.is_some()
    {
        return (
            Vec::new(),
            Some(LatencySummaryRecord {
                weight: recorded_count.max(1),
                min_us,
                p50_us,
                p95_us,
                p99_us,
                max_us,
                total_us,
                histogram,
            }),
        );
    }
    (Vec::new(), None)
}

fn extract_fsync_data(rec: &JsonValue, ok_count: u64) -> (Vec<u64>, Option<LatencySummaryRecord>) {
    let recorded_count = rec
        .get("fsync_count")
        .and_then(JsonValue::as_u64)
        .unwrap_or(ok_count);
    let p50_us = rec.get("fsync_p50_us").and_then(JsonValue::as_u64);
    let p95_us = rec.get("fsync_p95_us").and_then(JsonValue::as_u64);
    let p99_us = rec.get("fsync_p99_us").and_then(JsonValue::as_u64);
    let max_us = rec.get("fsync_max_us").and_then(JsonValue::as_u64);
    let min_us = rec.get("fsync_min_us").and_then(JsonValue::as_u64);
    let total_us = rec.get("fsync_total_us").and_then(JsonValue::as_u64);
    let histogram = parse_sparse_histogram(rec.get("fsync_histogram"));

    if let Some(arr) = rec.get("fsync_samples_us").and_then(JsonValue::as_array) {
        let vals: Vec<u64> = arr.iter().filter_map(JsonValue::as_u64).collect();
        if !vals.is_empty() {
            let sample_max = vals.iter().copied().max().unwrap_or(0);
            let is_truncated = (vals.len() as u64) < recorded_count
                || max_us.is_some_and(|m| m > sample_max)
                || p99_us.is_some_and(|p| p > sample_max);
            if !is_truncated {
                return (vals, None);
            }
            let sample_min = vals.iter().copied().min();
            return (
                Vec::new(),
                Some(LatencySummaryRecord {
                    weight: recorded_count.max(vals.len() as u64).max(1),
                    min_us: match (min_us, sample_min) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (a, b) => a.or(b),
                    },
                    p50_us,
                    p95_us,
                    p99_us,
                    max_us: Some(max_us.unwrap_or(0).max(sample_max)),
                    total_us,
                    histogram,
                }),
            );
        }
    }
    for key in ["fsync_us", "fsync_overhead_us", "durable_fsync_us"] {
        if let Some(v) = rec.get(key).and_then(JsonValue::as_u64) {
            return (vec![v], None);
        }
    }
    if !histogram.is_empty()
        || p50_us.is_some()
        || p95_us.is_some()
        || p99_us.is_some()
        || max_us.is_some()
    {
        return (
            Vec::new(),
            Some(LatencySummaryRecord {
                weight: recorded_count.max(1),
                min_us,
                p50_us,
                p95_us,
                p99_us,
                max_us,
                total_us,
                histogram,
            }),
        );
    }
    (Vec::new(), None)
}

fn extract_effect_count(rec: &JsonValue) -> u64 {
    for key in [
        "outbound_effect_count",
        "effects_count",
        "effects_dispatched",
        "effect_count",
    ] {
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
    for headroom_key in ["cost_headroom", "primary_cost_headroom"] {
        if let Some(h) = rec.get(headroom_key)
            && let Some(v) = h.get("cost_vec")
            && let Some(cv) = parse_cost_vec_obj(v)
        {
            let total = v
                .get("total")
                .or_else(|| v.get("total_steps"))
                .and_then(JsonValue::as_u64)
                .unwrap_or_else(|| cv.total());
            return Some((cv, total));
        }
    }
    for key in ["cost_vec", "cost", "observed_cost"] {
        if let Some(v) = rec.get(key)
            && let Some(cv) = parse_cost_vec_obj(v)
        {
            let total = v
                .get("total")
                .or_else(|| v.get("total_steps"))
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

fn parse_bound_value(v: &JsonValue, eval_n: u64) -> Option<ExtractedBound> {
    if let Some(csv) = v.as_str()
        && let Ok(cb) = CostBound::parse(csv)
    {
        let cv = cb.eval(eval_n);
        return Some(ExtractedBound {
            vec: cv,
            total: cv.total(),
            has_per_axis: true,
        });
    }
    if let Some(cv) = parse_cost_vec_obj(v) {
        let total = v
            .get("total")
            .or_else(|| v.get("total_steps"))
            .and_then(JsonValue::as_u64)
            .unwrap_or_else(|| cv.total());
        return Some(ExtractedBound {
            vec: cv,
            total,
            has_per_axis: true,
        });
    }
    if let Some(total) = v.as_u64() {
        return Some(ExtractedBound {
            vec: CostVec::default(),
            total,
            has_per_axis: false,
        });
    }
    None
}

fn extract_bound_from_json(rec: &JsonValue) -> Option<ExtractedBound> {
    let eval_n = rec
        .get("input_n")
        .or_else(|| rec.get("representative_n"))
        .or_else(|| rec.get("n"))
        .and_then(JsonValue::as_u64)
        .unwrap_or(1);

    for headroom_key in ["cost_headroom", "primary_cost_headroom"] {
        if let Some(h) = rec.get(headroom_key) {
            let h_eval_n = h
                .get("representative_n")
                .or_else(|| h.get("input_n"))
                .and_then(JsonValue::as_u64)
                .unwrap_or(eval_n);
            if let Some(csv) = h.get("cost_bound_csv").and_then(JsonValue::as_str)
                && let Ok(cb) = CostBound::parse(csv)
            {
                let cv = cb.eval(h_eval_n);
                return Some(ExtractedBound {
                    vec: cv,
                    total: cv.total(),
                    has_per_axis: true,
                });
            }
            if let Some(v) = h.get("cost_bound")
                && let Some(b) = parse_bound_value(v, h_eval_n)
            {
                return Some(b);
            }
            if let Some(total) = h
                .get("cost_bound_total")
                .or_else(|| h.get("budget_steps"))
                .and_then(JsonValue::as_u64)
            {
                return Some(ExtractedBound {
                    vec: CostVec::default(),
                    total,
                    has_per_axis: false,
                });
            }
        }
    }

    if let Some(primary_obj) = rec.get("primary")
        && primary_obj.as_object().is_some()
        && let Some(b) = extract_bound_from_json(primary_obj)
    {
        return Some(b);
    }

    for csv_key in ["primary_cost_bound_csv", "cost_bound_csv"] {
        if let Some(csv) = rec.get(csv_key).and_then(JsonValue::as_str)
            && let Ok(cb) = CostBound::parse(csv)
        {
            let cv = cb.eval(eval_n);
            return Some(ExtractedBound {
                vec: cv,
                total: cv.total(),
                has_per_axis: true,
            });
        }
    }
    for bound_key in ["primary_cost_bound", "cost_bound"] {
        if let Some(v) = rec.get(bound_key)
            && let Some(b) = parse_bound_value(v, eval_n)
        {
            return Some(b);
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
        return Some(ExtractedBound {
            vec: cv,
            total,
            has_per_axis: true,
        });
    }
    if let Some(total) = rec
        .get("cost_bound_total")
        .or_else(|| rec.get("budget_steps"))
        .and_then(JsonValue::as_u64)
    {
        return Some(ExtractedBound {
            vec: CostVec::default(),
            total,
            has_per_axis: false,
        });
    }
    None
}

fn axis_headroom_bps(observed: u64, bound: u64, has_per_axis: bool) -> Option<u64> {
    if !has_per_axis {
        return None;
    }
    if bound == 0 {
        return if observed > 0 { Some(0) } else { None };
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
    has_per_axis_bound: bool,
    bound: CostVec,
    bound_total: u64,
) -> CostHeadroomSummary {
    if !has_bound || (!has_per_axis_bound && bound_total == 0) {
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

    let total_headroom_bps = if bound_total == 0 {
        if observed_max_total > 0 { 0 } else { 10_000 }
    } else {
        axis_headroom_bps(observed_max_total, bound_total, true).unwrap_or(0)
    };
    let alu_h = axis_headroom_bps(observed_max.alu, bound.alu, has_per_axis_bound);
    let mem_h = axis_headroom_bps(observed_max.mem, bound.mem, has_per_axis_bound);
    let branch_h = axis_headroom_bps(observed_max.branch, bound.branch, has_per_axis_bound);
    let mul_div_h = axis_headroom_bps(observed_max.mul_div, bound.mul_div, has_per_axis_bound);

    let min_axis = [alu_h, mem_h, branch_h, mul_div_h]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(total_headroom_bps);

    let budget_exceeded = observed_max_total > bound_total
        || (has_per_axis_bound
            && (observed_max.alu > bound.alu
                || observed_max.mem > bound.mem
                || observed_max.branch > bound.branch
                || observed_max.mul_div > bound.mul_div));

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
