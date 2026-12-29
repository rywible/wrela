//! `wrela obs diffs` & `wrela diff-shadow` (`cmd_diff_shadow`) — Primary vs. Shadow semantic,
//! latency, `CostVec`, and `[CRITIC]` scorecard engine.
//!
//! Supports:
//! 1. Aggregating `shadow_diffs.zst` records from `--telemetry-dir`,
//! 2. Comparing two captured telemetry runs or NDJSON event logs (`--primary-run` / `--shadow-run`),
//! 3. Live zero-side-effect shadow comparison of two verified binaries from `.cas/` over identical
//!    captured events (`--primary-spec` / `--shadow-spec` / `--events`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use wrela_admit::cas::CasStore;
use wrela_admit::elf::{EffectRecord, ElfMode, VerifiedRunOutput, run_verified_binary_for_profile};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id, to_spec_cost_vec};
use wrela_policy::policy::{DominanceVerdict, compare_runtime_cost};
use wrela_sidecars::{
    DEFAULT_TELEMETRY_DIR, REDACTED_SECRET_MARKER, SecretScrubber, default_init_state,
    parse_secret_fields_csv, validate_state_domain_with_scrubber,
};
use wrela_spec::{CheckedSpec, CostVec, LoweredSpec, check_bytes};

use crate::storage::{
    TelemetryLayout, is_redacted_marker, parse_u64_csv, percentile_nearest_rank, read_ndjson_file,
    scrub_secret_fields,
};
use crate::top::{cost_vec_to_json, parse_cost_vec_obj};

const MAX_SAMPLE_DIVERGENCES: usize = 16;

/// Canonical normalized outbound effect record for order-sensitive sequence comparison.
///
/// Redacted secret arguments are stored as `None` (serializing to `"[REDACTED_SECRET]"`) so
/// secret arguments never leak and never form a 1-bit equality oracle.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CapturedEffect {
    pub tag: u64,
    pub port: Option<String>,
    pub args: Vec<Option<u64>>,
}

impl CapturedEffect {
    pub fn from_effect_record(rec: EffectRecord) -> Self {
        Self {
            tag: rec.tag,
            port: None,
            args: vec![Some(rec.arg0), Some(rec.arg1), Some(rec.arg2)],
        }
    }

    pub fn from_effect_record_scrubbed(
        rec: EffectRecord,
        checked: &CheckedSpec,
        scrubber: &SecretScrubber,
    ) -> Self {
        let raw_args = [rec.arg0, rec.arg1, rec.arg2];
        let (port, arity) = match checked.effect_decls().iter().find(|d| d.tag == rec.tag) {
            Some(d) => (Some(d.name.clone()), d.arity.min(3)),
            None => (None, 3),
        };
        let port_str = port.as_deref().unwrap_or("");
        let args = raw_args[..arity]
            .iter()
            .enumerate()
            .map(|(idx, &v)| {
                if !port_str.is_empty() && scrubber.is_secret_effect_arg(port_str, idx) {
                    None
                } else {
                    Some(v)
                }
            })
            .collect();
        Self {
            tag: rec.tag,
            port,
            args,
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let tag = val
            .get("tag")
            .and_then(JsonValue::as_u64)
            .ok_or_else(|| "effect record missing u64 field 'tag'".to_string())?;
        let port = val
            .get("port")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);
        let parse_arg = |v: &JsonValue| -> Result<Option<u64>, String> {
            if let Some(n) = v.as_u64() {
                Ok(Some(n))
            } else if v.as_str().is_some_and(is_redacted_marker) {
                Ok(None)
            } else {
                Err("effect 'args' entries must be u64 or redaction marker".to_string())
            }
        };
        let args = if let Some(arr) = val.get("args").and_then(JsonValue::as_array) {
            arr.iter()
                .map(parse_arg)
                .collect::<Result<Vec<Option<u64>>, String>>()?
        } else {
            let mut out = Vec::with_capacity(3);
            for k in ["arg0", "arg1", "arg2"] {
                match val.get(k) {
                    Some(v) => out.push(parse_arg(v)?),
                    None => out.push(Some(0)),
                }
            }
            out
        };
        Ok(Self { tag, port, args })
    }

    pub fn to_json(&self) -> JsonValue {
        let mut fields = vec![("tag", JsonValue::Uint(self.tag))];
        if let Some(ref p) = self.port {
            fields.push(("port", JsonValue::Str(p.clone())));
        }
        fields.push((
            "args",
            JsonValue::Array(
                self.args
                    .iter()
                    .map(|a| match a {
                        Some(v) => JsonValue::Uint(*v),
                        None => JsonValue::from(REDACTED_SECRET_MARKER),
                    })
                    .collect(),
            ),
        ));
        JsonValue::object(fields)
    }
}

/// One captured event execution outcome from a single telemetry run or live binary step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedRunEvent {
    pub seq: u64,
    pub handler: Option<String>,
    pub status: String,
    pub reply: JsonValue,
    pub effects: Vec<CapturedEffect>,
    pub state: JsonValue,
    pub latency_us: Option<u64>,
    pub cost: Option<CostVec>,
    pub critic_score: Option<i64>,
    pub replay_digest: Option<String>,
}

fn is_aggregate_metrics_rollup(val: &JsonValue) -> bool {
    let has_rollup_key = val.get("ok_count").is_some()
        || val.get("reject_count").is_some()
        || val.get("capability_denied_count").is_some()
        || val.get("latency_p50_us").is_some()
        || val.get("latency_p99_us").is_some()
        || val.get("latency_samples_us").is_some()
        || val.get("latency_histogram").is_some();
    let has_per_event_status = val.get("decision").is_some() || val.get("status").is_some();
    has_rollup_key && !has_per_event_status
}

impl CapturedRunEvent {
    pub fn from_json(val: &JsonValue, fallback_seq: u64) -> Result<Self, String> {
        if is_aggregate_metrics_rollup(val) {
            return Err(
                "cannot compare aggregate handler rollup record from metrics.zst as a per-event outcome (missing per-event 'decision'/'status')"
                    .to_string(),
            );
        }
        let seq = val
            .get("event_seq")
            .or_else(|| rec_seq_field(val))
            .and_then(JsonValue::as_u64)
            .unwrap_or(fallback_seq);
        let handler = val
            .get("handler")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);
        let status = normalize_status_opt(val.get("decision"))
            .or_else(|| normalize_status_opt(val.get("status")))
            .ok_or_else(|| {
                format!(
                    "captured event record #{fallback_seq} missing required per-event 'decision' or 'status' field"
                )
            })?;
        let reply = val.get("reply").cloned().unwrap_or(JsonValue::Null);
        let effects = match val.get("effects").or_else(|| val.get("dispatched_effects")) {
            Some(JsonValue::Array(arr)) => arr
                .iter()
                .map(CapturedEffect::from_json)
                .collect::<Result<Vec<_>, _>>()?,
            _ => Vec::new(),
        };
        let state = val
            .get("post_state")
            .or_else(|| val.get("state"))
            .map(scrub_secret_fields)
            .unwrap_or(JsonValue::Null);
        let latency_us = val
            .get("latency_us")
            .or_else(|| val.get("wall_us"))
            .and_then(JsonValue::as_u64);
        let cost = val
            .get("cost_headroom")
            .and_then(|h| h.get("cost_vec"))
            .or_else(|| val.get("cost_vec"))
            .or_else(|| val.get("cost"))
            .and_then(parse_cost_vec_obj);
        let critic_score =
            extract_critic_score(val.get("critic_score").or_else(|| val.get("critic")));
        let replay_digest = val
            .get("replay_digest")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);
        Ok(Self {
            seq,
            handler,
            status,
            reply: scrub_secret_fields(&reply),
            effects,
            state,
            latency_us,
            cost,
            critic_score,
            replay_digest,
        })
    }
}

/// Primary vs. Shadow wall-clock latency percentiles and signed deltas (`shadow - primary`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LatencyDeltaSummary {
    pub samples: u64,
    pub primary_p50_us: u64,
    pub shadow_p50_us: u64,
    pub delta_p50_us: i64,
    pub primary_p95_us: u64,
    pub shadow_p95_us: u64,
    pub delta_p95_us: i64,
    pub primary_p99_us: u64,
    pub shadow_p99_us: u64,
    pub delta_p99_us: i64,
}

impl LatencyDeltaSummary {
    pub fn from_pairs(primary: &[u64], shadow: &[u64]) -> Self {
        let count = primary.len().min(shadow.len());
        if count == 0 {
            return Self::default();
        }
        let samples = count as u64;
        let mut ps = primary[..count].to_vec();
        let mut ss = shadow[..count].to_vec();
        ps.sort_unstable();
        ss.sort_unstable();
        let p50 = percentile_nearest_rank(&ps, 50);
        let s50 = percentile_nearest_rank(&ss, 50);
        let p95 = percentile_nearest_rank(&ps, 95);
        let s95 = percentile_nearest_rank(&ss, 95);
        let p99 = percentile_nearest_rank(&ps, 99);
        let s99 = percentile_nearest_rank(&ss, 99);
        Self {
            samples,
            primary_p50_us: p50,
            shadow_p50_us: s50,
            delta_p50_us: signed_diff(s50, p50),
            primary_p95_us: p95,
            shadow_p95_us: s95,
            delta_p95_us: signed_diff(s95, p95),
            primary_p99_us: p99,
            shadow_p99_us: s99,
            delta_p99_us: signed_diff(s99, p99),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("samples", JsonValue::Uint(self.samples)),
            ("primary_p50_us", JsonValue::Uint(self.primary_p50_us)),
            ("shadow_p50_us", JsonValue::Uint(self.shadow_p50_us)),
            ("delta_p50_us", JsonValue::Int(self.delta_p50_us)),
            ("primary_p95_us", JsonValue::Uint(self.primary_p95_us)),
            ("shadow_p95_us", JsonValue::Uint(self.shadow_p95_us)),
            ("delta_p95_us", JsonValue::Int(self.delta_p95_us)),
            ("primary_p99_us", JsonValue::Uint(self.primary_p99_us)),
            ("shadow_p99_us", JsonValue::Uint(self.shadow_p99_us)),
            ("delta_p99_us", JsonValue::Int(self.delta_p99_us)),
        ])
    }
}

/// Primary vs. Shadow 4-axis `CostVec` delta and monotone dominance verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CostVecDeltaSummary {
    pub samples: u64,
    pub primary_avg: CostVec,
    pub shadow_avg: CostVec,
    pub primary_max: CostVec,
    pub shadow_max: CostVec,
    pub delta_avg_alu: i64,
    pub delta_avg_mem: i64,
    pub delta_avg_branch: i64,
    pub delta_avg_mul_div: i64,
    pub delta_avg_total: i64,
    pub dominance: String,
}

impl Default for CostVecDeltaSummary {
    fn default() -> Self {
        Self {
            samples: 0,
            primary_avg: CostVec::default(),
            shadow_avg: CostVec::default(),
            primary_max: CostVec::default(),
            shadow_max: CostVec::default(),
            delta_avg_alu: 0,
            delta_avg_mem: 0,
            delta_avg_branch: 0,
            delta_avg_mul_div: 0,
            delta_avg_total: 0,
            dominance: "no_cost_data".to_string(),
        }
    }
}

impl CostVecDeltaSummary {
    pub fn from_pairs(pairs: &[(CostVec, CostVec)]) -> Self {
        if pairs.is_empty() {
            return Self::default();
        }
        let n = pairs.len() as u128;
        let (mut pa, mut pm, mut pb, mut pmd) = (0u128, 0u128, 0u128, 0u128);
        let (mut sa, mut sm, mut sb, mut smd) = (0u128, 0u128, 0u128, 0u128);
        let mut pmax = CostVec::default();
        let mut smax = CostVec::default();

        for &(p, s) in pairs {
            pa += u128::from(p.alu);
            pm += u128::from(p.mem);
            pb += u128::from(p.branch);
            pmd += u128::from(p.mul_div);

            sa += u128::from(s.alu);
            sm += u128::from(s.mem);
            sb += u128::from(s.branch);
            smd += u128::from(s.mul_div);

            pmax.alu = pmax.alu.max(p.alu);
            pmax.mem = pmax.mem.max(p.mem);
            pmax.branch = pmax.branch.max(p.branch);
            pmax.mul_div = pmax.mul_div.max(p.mul_div);

            smax.alu = smax.alu.max(s.alu);
            smax.mem = smax.mem.max(s.mem);
            smax.branch = smax.branch.max(s.branch);
            smax.mul_div = smax.mul_div.max(s.mul_div);
        }

        let pavg = CostVec {
            alu: (pa / n) as u64,
            mem: (pm / n) as u64,
            branch: (pb / n) as u64,
            mul_div: (pmd / n) as u64,
        };
        let savg = CostVec {
            alu: (sa / n) as u64,
            mem: (sm / n) as u64,
            branch: (sb / n) as u64,
            mul_div: (smd / n) as u64,
        };

        let dominance = match compare_runtime_cost(savg, pavg) {
            DominanceVerdict::Dominates => "shadow_dominates",
            DominanceVerdict::Dominated => "primary_dominates",
            DominanceVerdict::Equal => "equal",
            DominanceVerdict::Incomparable => "incomparable",
        }
        .to_string();

        Self {
            samples: pairs.len() as u64,
            primary_avg: pavg,
            shadow_avg: savg,
            primary_max: pmax,
            shadow_max: smax,
            delta_avg_alu: signed_diff(savg.alu, pavg.alu),
            delta_avg_mem: signed_diff(savg.mem, pavg.mem),
            delta_avg_branch: signed_diff(savg.branch, pavg.branch),
            delta_avg_mul_div: signed_diff(savg.mul_div, pavg.mul_div),
            delta_avg_total: signed_diff(savg.total(), pavg.total()),
            dominance,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("samples", JsonValue::Uint(self.samples)),
            ("primary_avg", cost_vec_to_json(self.primary_avg)),
            ("shadow_avg", cost_vec_to_json(self.shadow_avg)),
            ("primary_max", cost_vec_to_json(self.primary_max)),
            ("shadow_max", cost_vec_to_json(self.shadow_max)),
            (
                "delta_avg",
                JsonValue::object(vec![
                    ("alu", JsonValue::Int(self.delta_avg_alu)),
                    ("mem", JsonValue::Int(self.delta_avg_mem)),
                    ("branch", JsonValue::Int(self.delta_avg_branch)),
                    ("mul_div", JsonValue::Int(self.delta_avg_mul_div)),
                    ("total", JsonValue::Int(self.delta_avg_total)),
                ]),
            ),
            ("dominance", JsonValue::Str(self.dominance.clone())),
        ])
    }
}

/// Primary vs. Shadow `[CRITIC]` score comparison (exact integer scores, higher is better).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CriticScoreSummary {
    pub samples: u64,
    pub primary_mean: i64,
    pub shadow_mean: i64,
    pub delta_mean: i64,
    pub primary_min: i64,
    pub primary_max: i64,
    pub shadow_min: i64,
    pub shadow_max: i64,
    pub shadow_wins: u64,
    pub primary_wins: u64,
    pub ties: u64,
    pub verdict: String,
}

impl Default for CriticScoreSummary {
    fn default() -> Self {
        Self {
            samples: 0,
            primary_mean: 0,
            shadow_mean: 0,
            delta_mean: 0,
            primary_min: 0,
            primary_max: 0,
            shadow_min: 0,
            shadow_max: 0,
            shadow_wins: 0,
            primary_wins: 0,
            ties: 0,
            verdict: "no_critic_data".to_string(),
        }
    }
}

impl CriticScoreSummary {
    pub fn from_pairs(pairs: &[(i64, i64)]) -> Self {
        if pairs.is_empty() {
            return Self::default();
        }
        let n = pairs.len() as i128;
        let mut p_sum: i128 = 0;
        let mut s_sum: i128 = 0;
        let mut p_min = i64::MAX;
        let mut p_max = i64::MIN;
        let mut s_min = i64::MAX;
        let mut s_max = i64::MIN;
        let mut shadow_wins = 0u64;
        let mut primary_wins = 0u64;
        let mut ties = 0u64;

        for &(p, s) in pairs {
            p_sum += i128::from(p);
            s_sum += i128::from(s);
            p_min = p_min.min(p);
            p_max = p_max.max(p);
            s_min = s_min.min(s);
            s_max = s_max.max(s);
            match s.cmp(&p) {
                std::cmp::Ordering::Greater => shadow_wins += 1,
                std::cmp::Ordering::Less => primary_wins += 1,
                std::cmp::Ordering::Equal => ties += 1,
            }
        }

        let primary_mean = (p_sum / n) as i64;
        let shadow_mean = (s_sum / n) as i64;
        let delta_mean = shadow_mean.saturating_sub(primary_mean);
        let verdict = match s_sum.cmp(&p_sum) {
            std::cmp::Ordering::Greater => "shadow_better",
            std::cmp::Ordering::Less => "primary_better",
            std::cmp::Ordering::Equal => "tied",
        }
        .to_string();

        Self {
            samples: pairs.len() as u64,
            primary_mean,
            shadow_mean,
            delta_mean,
            primary_min: p_min,
            primary_max: p_max,
            shadow_min: s_min,
            shadow_max: s_max,
            shadow_wins,
            primary_wins,
            ties,
            verdict,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("samples", JsonValue::Uint(self.samples)),
            ("primary_mean", JsonValue::Int(self.primary_mean)),
            ("shadow_mean", JsonValue::Int(self.shadow_mean)),
            ("delta_mean", JsonValue::Int(self.delta_mean)),
            ("primary_min", JsonValue::Int(self.primary_min)),
            ("primary_max", JsonValue::Int(self.primary_max)),
            ("shadow_min", JsonValue::Int(self.shadow_min)),
            ("shadow_max", JsonValue::Int(self.shadow_max)),
            ("shadow_wins", JsonValue::Uint(self.shadow_wins)),
            ("primary_wins", JsonValue::Uint(self.primary_wins)),
            ("ties", JsonValue::Uint(self.ties)),
            ("verdict", JsonValue::Str(self.verdict.clone())),
        ])
    }
}

/// Structured scorecard for a single `(primary_id, shadow_id)` comparison pair.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowPairScorecard {
    pub primary_id: String,
    pub shadow_id: String,
    pub total_events_compared: u64,
    pub matching_events: u64,
    pub divergent_events: u64,
    pub decision_divergences: u64,
    pub primary_ok_shadow_reject: u64,
    pub primary_reject_shadow_ok: u64,
    pub reply_divergences: u64,
    pub effect_sequence_divergences: u64,
    pub effect_order_only_divergences: u64,
    pub state_divergences: u64,
    pub latency: LatencyDeltaSummary,
    pub cost: CostVecDeltaSummary,
    pub critic: CriticScoreSummary,
    pub replay_digests: Vec<String>,
    pub sample_divergences: Vec<JsonValue>,
}

impl ShadowPairScorecard {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("primary_id", JsonValue::Str(self.primary_id.clone())),
            ("shadow_id", JsonValue::Str(self.shadow_id.clone())),
            (
                "total_events_compared",
                JsonValue::Uint(self.total_events_compared),
            ),
            ("matching_events", JsonValue::Uint(self.matching_events)),
            ("divergent_events", JsonValue::Uint(self.divergent_events)),
            (
                "decision_divergences",
                JsonValue::Uint(self.decision_divergences),
            ),
            (
                "primary_ok_shadow_reject",
                JsonValue::Uint(self.primary_ok_shadow_reject),
            ),
            (
                "primary_reject_shadow_ok",
                JsonValue::Uint(self.primary_reject_shadow_ok),
            ),
            ("reply_divergences", JsonValue::Uint(self.reply_divergences)),
            (
                "effect_sequence_divergences",
                JsonValue::Uint(self.effect_sequence_divergences),
            ),
            (
                "effect_order_only_divergences",
                JsonValue::Uint(self.effect_order_only_divergences),
            ),
            ("state_divergences", JsonValue::Uint(self.state_divergences)),
            ("latency_delta", self.latency.to_json()),
            ("cost_vec_delta", self.cost.to_json()),
            ("critic", self.critic.to_json()),
            (
                "replay_digests",
                JsonValue::Array(
                    self.replay_digests
                        .iter()
                        .map(|d| JsonValue::Str(d.clone()))
                        .collect(),
                ),
            ),
            (
                "sample_divergences",
                JsonValue::Array(self.sample_divergences.clone()),
            ),
        ])
    }
}

/// Full Primary vs. Shadow scorecard across one or more shadow candidates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowScorecard {
    pub source: String,
    pub total_events_compared: u64,
    pub total_divergent_events: u64,
    pub decision_divergences: u64,
    pub reply_divergences: u64,
    pub effect_sequence_divergences: u64,
    pub effect_order_only_divergences: u64,
    pub state_divergences: u64,
    pub shadows: Vec<ShadowPairScorecard>,
}

impl ShadowScorecard {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("source", JsonValue::Str(self.source.clone())),
            (
                "total_events_compared",
                JsonValue::Uint(self.total_events_compared),
            ),
            (
                "total_divergent_events",
                JsonValue::Uint(self.total_divergent_events),
            ),
            (
                "decision_divergences",
                JsonValue::Uint(self.decision_divergences),
            ),
            ("reply_divergences", JsonValue::Uint(self.reply_divergences)),
            (
                "effect_sequence_divergences",
                JsonValue::Uint(self.effect_sequence_divergences),
            ),
            (
                "effect_order_only_divergences",
                JsonValue::Uint(self.effect_order_only_divergences),
            ),
            ("state_divergences", JsonValue::Uint(self.state_divergences)),
            ("shadow_count", JsonValue::from(self.shadows.len())),
            (
                "shadows",
                JsonValue::Array(
                    self.shadows
                        .iter()
                        .map(ShadowPairScorecard::to_json)
                        .collect(),
                ),
            ),
        ])
    }

    pub fn format_table(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "Shadow Scorecard (source={}): compared={} divergent={} decision={} reply={} effects={} (order_only={}) state={}",
            self.source,
            self.total_events_compared,
            self.total_divergent_events,
            self.decision_divergences,
            self.reply_divergences,
            self.effect_sequence_divergences,
            self.effect_order_only_divergences,
            self.state_divergences
        );
        if self.shadows.is_empty() {
            let _ = writeln!(out, "(no shadow comparison records)");
            return out;
        }
        for sc in &self.shadows {
            let _ = writeln!(
                out,
                "  [{} vs {}] events={} match={} diverge={} | dec={} (ok->rej:{} rej->ok:{}) reply={} eff={} (order:{}) state={}",
                sc.primary_id,
                sc.shadow_id,
                sc.total_events_compared,
                sc.matching_events,
                sc.divergent_events,
                sc.decision_divergences,
                sc.primary_ok_shadow_reject,
                sc.primary_reject_shadow_ok,
                sc.reply_divergences,
                sc.effect_sequence_divergences,
                sc.effect_order_only_divergences,
                sc.state_divergences,
            );
            if sc.latency.samples > 0 {
                let _ = writeln!(
                    out,
                    "    latency(us): p50 {} -> {} ({:+}us), p99 {} -> {} ({:+}us)",
                    sc.latency.primary_p50_us,
                    sc.latency.shadow_p50_us,
                    sc.latency.delta_p50_us,
                    sc.latency.primary_p99_us,
                    sc.latency.shadow_p99_us,
                    sc.latency.delta_p99_us,
                );
            }
            if sc.cost.samples > 0 {
                let _ = writeln!(
                    out,
                    "    cost_vec:    avg total {} -> {} ({:+}) [alu:{:+} mem:{:+} br:{:+} md:{:+}] dominance={}",
                    sc.cost.primary_avg.total(),
                    sc.cost.shadow_avg.total(),
                    sc.cost.delta_avg_total,
                    sc.cost.delta_avg_alu,
                    sc.cost.delta_avg_mem,
                    sc.cost.delta_avg_branch,
                    sc.cost.delta_avg_mul_div,
                    sc.cost.dominance,
                );
            }
            if sc.critic.samples > 0 {
                let _ = writeln!(
                    out,
                    "    [CRITIC]:    mean {} -> {} ({:+}) wins(shadow={}, primary={}, tie={}) verdict={}",
                    sc.critic.primary_mean,
                    sc.critic.shadow_mean,
                    sc.critic.delta_mean,
                    sc.critic.shadow_wins,
                    sc.critic.primary_wins,
                    sc.critic.ties,
                    sc.critic.verdict,
                );
            }
        }
        out
    }
}

#[derive(Default)]
struct PairAccum {
    primary_id: String,
    total_events_compared: u64,
    matching_events: u64,
    divergent_events: u64,
    decision_divergences: u64,
    primary_ok_shadow_reject: u64,
    primary_reject_shadow_ok: u64,
    reply_divergences: u64,
    effect_sequence_divergences: u64,
    effect_order_only_divergences: u64,
    state_divergences: u64,
    primary_latencies: Vec<u64>,
    shadow_latencies: Vec<u64>,
    cost_pairs: Vec<(CostVec, CostVec)>,
    critic_pairs: Vec<(i64, i64)>,
    replay_digests: BTreeSet<String>,
    sample_divergences: Vec<JsonValue>,
}

impl PairAccum {
    fn finalize(self, shadow_id: String) -> ShadowPairScorecard {
        ShadowPairScorecard {
            primary_id: if self.primary_id.is_empty() {
                "primary".to_string()
            } else {
                self.primary_id
            },
            shadow_id,
            total_events_compared: self.total_events_compared,
            matching_events: self.matching_events,
            divergent_events: self.divergent_events,
            decision_divergences: self.decision_divergences,
            primary_ok_shadow_reject: self.primary_ok_shadow_reject,
            primary_reject_shadow_ok: self.primary_reject_shadow_ok,
            reply_divergences: self.reply_divergences,
            effect_sequence_divergences: self.effect_sequence_divergences,
            effect_order_only_divergences: self.effect_order_only_divergences,
            state_divergences: self.state_divergences,
            latency: LatencyDeltaSummary::from_pairs(
                &self.primary_latencies,
                &self.shadow_latencies,
            ),
            cost: CostVecDeltaSummary::from_pairs(&self.cost_pairs),
            critic: CriticScoreSummary::from_pairs(&self.critic_pairs),
            replay_digests: self.replay_digests.into_iter().collect(),
            sample_divergences: self.sample_divergences,
        }
    }
}

/// Builds a `ShadowScorecard` from `shadow_diffs.zst` JSON records.
pub fn build_shadow_scorecard(
    records: &[JsonValue],
    shadow_filter: Option<&str>,
) -> Result<ShadowScorecard, String> {
    let mut pairs: BTreeMap<String, PairAccum> = BTreeMap::new();

    for (idx, raw) in records.iter().enumerate() {
        let rec = scrub_secret_fields(raw);
        let shadow_id = rec
            .get("shadow_id")
            .or_else(|| rec.get("shadow"))
            .and_then(JsonValue::as_str)
            .unwrap_or("shadow_0")
            .to_string();
        if let Some(filter) = shadow_filter
            && shadow_id != filter
        {
            continue;
        }
        let primary_id = rec
            .get("primary_id")
            .or_else(|| rec.get("primary"))
            .and_then(JsonValue::as_str)
            .unwrap_or("primary")
            .to_string();

        let acc = pairs.entry(shadow_id).or_default();
        if acc.primary_id.is_empty() {
            acc.primary_id = primary_id;
        }
        acc.total_events_compared += 1;

        // 1. Decision comparison (prefer `primary_decision`/`shadow_decision` over numeric status
        //    so `capability_denied` with status 0 is never misclassified as `ok`).
        let p_status = normalize_status_opt(rec.get("primary_decision"))
            .or_else(|| normalize_status_opt(rec.get("primary_status")));
        let s_status = normalize_status_opt(rec.get("shadow_decision"))
            .or_else(|| normalize_status_opt(rec.get("shadow_status")));
        let explicit_decision_div = rec
            .get("decision_diff")
            .or_else(|| rec.get("decision_diverged"))
            .and_then(JsonValue::as_bool);
        let decision_div = match (&p_status, &s_status) {
            (Some(ps), Some(ss)) => ps != ss || explicit_decision_div == Some(true),
            _ => explicit_decision_div.unwrap_or(false),
        };
        if decision_div {
            acc.decision_divergences += 1;
            if p_status.as_deref() == Some("ok") && s_status.as_deref() != Some("ok") {
                acc.primary_ok_shadow_reject += 1;
            } else if p_status.as_deref() != Some("ok") && s_status.as_deref() == Some("ok") {
                acc.primary_reject_shadow_ok += 1;
            }
        }

        // 2. Reply comparison.
        let explicit_reply_div = rec
            .get("reply_diff")
            .or_else(|| rec.get("reply_diverged"))
            .and_then(JsonValue::as_bool);
        let reply_div = match (rec.get("primary_reply"), rec.get("shadow_reply")) {
            (Some(pr), Some(sr)) => {
                pr.to_canonical_string() != sr.to_canonical_string()
                    || explicit_reply_div == Some(true)
            }
            _ => explicit_reply_div.unwrap_or(false),
        };
        if reply_div {
            acc.reply_divergences += 1;
        }

        // 3. Order-sensitive `EffectRecord` sequence comparison (nested `effect_sequence_diff`
        //    and flat legacy fields).
        let eff_obj = rec.get("effect_sequence_diff");
        let pe_opt = eff_obj
            .and_then(|o| o.get("primary_effects"))
            .or_else(|| rec.get("primary_effects"))
            .and_then(JsonValue::as_array);
        let se_opt = eff_obj
            .and_then(|o| o.get("shadow_effects"))
            .or_else(|| rec.get("shadow_effects"))
            .and_then(JsonValue::as_array);
        let explicit_eff_div = eff_obj
            .and_then(|o| o.get("diverged"))
            .or_else(|| rec.get("effects_diverged"))
            .and_then(JsonValue::as_bool);
        let explicit_order_only = eff_obj
            .and_then(|o| o.get("order_only_diff"))
            .or_else(|| rec.get("effect_order_only"))
            .and_then(JsonValue::as_bool);
        let (eff_div, eff_order_only) = match (pe_opt, se_opt) {
            (Some(pe), Some(se)) => {
                let p_effs = pe
                    .iter()
                    .map(CapturedEffect::from_json)
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(|e| format!("shadow diff record #{idx} primary_effects: {e}"))?;
                let s_effs = se
                    .iter()
                    .map(CapturedEffect::from_json)
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(|e| format!("shadow diff record #{idx} shadow_effects: {e}"))?;
                let (cmp_div, cmp_order_only) = compare_effect_sequences(&p_effs, &s_effs);
                let div = cmp_div || explicit_eff_div == Some(true);
                let order_only = if cmp_div {
                    cmp_order_only || explicit_order_only == Some(true)
                } else {
                    div && explicit_order_only == Some(true)
                };
                (div, order_only)
            }
            _ => {
                let div = explicit_eff_div.unwrap_or(false);
                (div, div && explicit_order_only == Some(true))
            }
        };
        if eff_div {
            acc.effect_sequence_divergences += 1;
            if eff_order_only {
                acc.effect_order_only_divergences += 1;
            }
        }

        // 4. Scrubbed state comparison (supports both flat states and `wrela-serve`
        //    `state_diff_diverged` / `state_diff` arrays).
        let state_div = match (
            rec.get("primary_state")
                .or_else(|| rec.get("primary_post_state")),
            rec.get("shadow_state")
                .or_else(|| rec.get("shadow_post_state")),
        ) {
            (Some(ps), Some(ss)) => ps.to_canonical_string() != ss.to_canonical_string(),
            _ => {
                let explicit_state_div = rec
                    .get("state_diff_diverged")
                    .or_else(|| rec.get("state_diverged"))
                    .and_then(JsonValue::as_bool);
                let diff_arr_div = rec
                    .get("state_diff")
                    .and_then(JsonValue::as_array)
                    .is_some_and(|arr| {
                        arr.iter().any(|entry| {
                            let is_redacted =
                                entry.get("redacted").and_then(JsonValue::as_bool) == Some(true);
                            if is_redacted {
                                return false;
                            }
                            entry
                                .get("diverged")
                                .and_then(JsonValue::as_bool)
                                .unwrap_or(true)
                        })
                    });
                explicit_state_div == Some(true) || diff_arr_div
            }
        };
        if state_div {
            acc.state_divergences += 1;
        }

        // 5. Wall-clock latency microseconds (nested `latency_us: {primary, shadow, delta}` and flat).
        let lat_obj = rec.get("latency_us");
        let p_lat = lat_obj
            .and_then(|o| o.get("primary"))
            .and_then(JsonValue::as_u64)
            .or_else(|| rec.get("primary_latency_us").and_then(JsonValue::as_u64));
        let s_lat = lat_obj
            .and_then(|o| o.get("shadow"))
            .and_then(JsonValue::as_u64)
            .or_else(|| rec.get("shadow_latency_us").and_then(JsonValue::as_u64))
            .or_else(|| {
                let pl = p_lat?;
                let delta = lat_obj?.get("delta")?.as_i64()?;
                let computed = i128::from(pl) + i128::from(delta);
                Some(computed.clamp(0, i128::from(u64::MAX)) as u64)
            });
        if let (Some(pl), Some(sl)) = (p_lat, s_lat) {
            acc.primary_latencies.push(pl);
            acc.shadow_latencies.push(sl);
        }

        // 6. 4-axis `CostVec` (nested `*_cost_headroom.cost_vec` and flat `*_cost` / `*_cost_vec`).
        let p_cost = rec
            .get("primary_cost_headroom")
            .and_then(|h| h.get("cost_vec"))
            .or_else(|| rec.get("primary_cost"))
            .or_else(|| rec.get("primary_cost_vec"))
            .and_then(parse_cost_vec_obj);
        let s_cost = rec
            .get("shadow_cost_headroom")
            .and_then(|h| h.get("cost_vec"))
            .or_else(|| rec.get("shadow_cost"))
            .or_else(|| rec.get("shadow_cost_vec"))
            .and_then(parse_cost_vec_obj);
        if let (Some(pc), Some(sc)) = (p_cost, s_cost) {
            acc.cost_pairs.push((pc, sc));
        }

        // 7. `[CRITIC]` score comparison (nested `critic: {primary_score, shadow_score, delta}` and flat).
        let critic_obj = rec.get("critic");
        let p_crit = critic_obj
            .and_then(|c| extract_critic_score(c.get("primary_score")))
            .or_else(|| {
                extract_critic_score(
                    rec.get("primary_critic_score")
                        .or_else(|| rec.get("primary_critic")),
                )
            });
        let s_crit = critic_obj
            .and_then(|c| extract_critic_score(c.get("shadow_score")))
            .or_else(|| {
                extract_critic_score(
                    rec.get("shadow_critic_score")
                        .or_else(|| rec.get("shadow_critic")),
                )
            })
            .or_else(|| {
                let pc = p_crit?;
                let delta = critic_obj?.get("delta")?.as_i64()?;
                Some(pc.saturating_add(delta))
            });
        if let (Some(pc), Some(sc)) = (p_crit, s_crit) {
            acc.critic_pairs.push((pc, sc));
        }

        if let Some(dig) = rec.get("replay_digest").and_then(JsonValue::as_str) {
            acc.replay_digests.insert(dig.to_string());
        }

        let explicit_diverged = rec.get("diverged").and_then(JsonValue::as_bool) == Some(true);
        let has_error = rec
            .get("error")
            .is_some_and(|v| !matches!(v, JsonValue::Null));
        let any_div =
            decision_div || reply_div || eff_div || state_div || explicit_diverged || has_error;
        if any_div {
            acc.divergent_events += 1;
            if acc.sample_divergences.len() < MAX_SAMPLE_DIVERGENCES {
                acc.sample_divergences.push(JsonValue::object(vec![
                    (
                        "event_seq",
                        JsonValue::Uint(
                            rec.get("event_seq")
                                .and_then(JsonValue::as_u64)
                                .unwrap_or(idx as u64),
                        ),
                    ),
                    ("decision_diverged", JsonValue::Bool(decision_div)),
                    ("reply_diverged", JsonValue::Bool(reply_div)),
                    ("effects_diverged", JsonValue::Bool(eff_div)),
                    ("effect_order_only", JsonValue::Bool(eff_order_only)),
                    ("state_diverged", JsonValue::Bool(state_div)),
                    ("record", rec),
                ]));
            }
        } else {
            acc.matching_events += 1;
        }
    }

    Ok(assemble_scorecard("shadow_diffs.zst", pairs))
}

/// Compares two captured event streams (primary vs. shadow) aligned by sequence position.
pub fn compare_captured_streams(
    primary_id: &str,
    shadow_id: &str,
    primary: &[CapturedRunEvent],
    shadow: &[CapturedRunEvent],
) -> ShadowScorecard {
    let mut acc = PairAccum {
        primary_id: primary_id.to_string(),
        ..PairAccum::default()
    };

    let n = primary.len().min(shadow.len());
    for idx in 0..n {
        let p = &primary[idx];
        let s = &shadow[idx];
        acc.total_events_compared += 1;

        let decision_div = p.status != s.status;
        if decision_div {
            acc.decision_divergences += 1;
            if p.status == "ok" && s.status != "ok" {
                acc.primary_ok_shadow_reject += 1;
            } else if p.status != "ok" && s.status == "ok" {
                acc.primary_reject_shadow_ok += 1;
            }
        }

        let reply_div = p.reply.to_canonical_string() != s.reply.to_canonical_string();
        if reply_div {
            acc.reply_divergences += 1;
        }

        let (eff_div, eff_order_only) = compare_effect_sequences(&p.effects, &s.effects);
        if eff_div {
            acc.effect_sequence_divergences += 1;
            if eff_order_only {
                acc.effect_order_only_divergences += 1;
            }
        }

        let state_div = p.state.to_canonical_string() != s.state.to_canonical_string();
        if state_div {
            acc.state_divergences += 1;
        }

        if let (Some(pl), Some(sl)) = (p.latency_us, s.latency_us) {
            acc.primary_latencies.push(pl);
            acc.shadow_latencies.push(sl);
        }
        if let (Some(pc), Some(sc)) = (p.cost, s.cost) {
            acc.cost_pairs.push((pc, sc));
        }
        if let (Some(pc), Some(sc)) = (p.critic_score, s.critic_score) {
            acc.critic_pairs.push((pc, sc));
        }
        if let Some(ref d) = p.replay_digest {
            acc.replay_digests.insert(d.clone());
        }
        if let Some(ref d) = s.replay_digest {
            acc.replay_digests.insert(d.clone());
        }

        if decision_div || reply_div || eff_div || state_div {
            acc.divergent_events += 1;
            if acc.sample_divergences.len() < MAX_SAMPLE_DIVERGENCES {
                acc.sample_divergences.push(JsonValue::object(vec![
                    ("event_seq", JsonValue::Uint(p.seq)),
                    ("decision_diverged", JsonValue::Bool(decision_div)),
                    ("primary_status", JsonValue::Str(p.status.clone())),
                    ("shadow_status", JsonValue::Str(s.status.clone())),
                    ("reply_diverged", JsonValue::Bool(reply_div)),
                    ("primary_reply", p.reply.clone()),
                    ("shadow_reply", s.reply.clone()),
                    ("effects_diverged", JsonValue::Bool(eff_div)),
                    ("effect_order_only", JsonValue::Bool(eff_order_only)),
                    (
                        "primary_effects",
                        JsonValue::Array(p.effects.iter().map(CapturedEffect::to_json).collect()),
                    ),
                    (
                        "shadow_effects",
                        JsonValue::Array(s.effects.iter().map(CapturedEffect::to_json).collect()),
                    ),
                    ("state_diverged", JsonValue::Bool(state_div)),
                    ("primary_state", p.state.clone()),
                    ("shadow_state", s.state.clone()),
                ]));
            }
        } else {
            acc.matching_events += 1;
        }
    }

    // Account for any unmatched trailing events when stream lengths differ (never silently drop!).
    let max_len = primary.len().max(shadow.len());
    for idx in n..max_len {
        acc.total_events_compared += 1;
        acc.divergent_events += 1;
        acc.decision_divergences += 1;

        let (seq, missing_side, p_status, s_status, has_effects, digest_opt) =
            if let Some(p) = primary.get(idx) {
                (
                    p.seq,
                    "shadow",
                    p.status.as_str(),
                    "missing",
                    !p.effects.is_empty(),
                    p.replay_digest.as_ref(),
                )
            } else {
                let s = &shadow[idx];
                (
                    s.seq,
                    "primary",
                    "missing",
                    s.status.as_str(),
                    !s.effects.is_empty(),
                    s.replay_digest.as_ref(),
                )
            };

        if has_effects {
            acc.effect_sequence_divergences += 1;
        }
        if let Some(d) = digest_opt {
            acc.replay_digests.insert(d.clone());
        }

        if acc.sample_divergences.len() < MAX_SAMPLE_DIVERGENCES {
            acc.sample_divergences.push(JsonValue::object(vec![
                ("event_seq", JsonValue::Uint(seq)),
                ("stream_length_mismatch", JsonValue::Bool(true)),
                ("missing_side", JsonValue::from(missing_side)),
                ("primary_len", JsonValue::from(primary.len())),
                ("shadow_len", JsonValue::from(shadow.len())),
                ("decision_diverged", JsonValue::Bool(true)),
                ("primary_status", JsonValue::from(p_status)),
                ("shadow_status", JsonValue::from(s_status)),
            ]));
        }
    }

    let mut map = BTreeMap::new();
    map.insert(shadow_id.to_string(), acc);
    assemble_scorecard("captured_streams", map)
}

/// Compares two telemetry directories using real per-event outcomes (`events.zst`,
/// captured `replays/` slices, or per-event NDJSON records), failing loudly if a run
/// directory has no per-event records (never vacuously parsing aggregate `metrics.zst`
/// rollups as `status="ok"` with 0 divergences!).
pub fn compare_telemetry_runs(
    primary_layout: &TelemetryLayout,
    shadow_layout: &TelemetryLayout,
) -> Result<ShadowScorecard, String> {
    let primary_events = load_per_event_records_from_run(primary_layout, "primary")?;
    let shadow_events = load_per_event_records_from_run(shadow_layout, "shadow")?;
    let mut sc = compare_captured_streams(
        &primary_layout.root().display().to_string(),
        &shadow_layout.root().display().to_string(),
        &primary_events,
        &shadow_events,
    );
    sc.source = "telemetry_runs".to_string();
    Ok(sc)
}

fn load_per_event_records_from_run(
    layout: &TelemetryLayout,
    role: &str,
) -> Result<Vec<CapturedRunEvent>, String> {
    // 1. Canonical per-event NDJSON log written by `wrela-serve`: `events.zst`.
    let raw_events = layout.read_events_ndjson()?;
    if !raw_events.is_empty() {
        return parse_captured_events(&raw_events).map_err(|e| {
            format!(
                "{role} telemetry run '{}' events.zst parse failed: {e}",
                layout.root().display()
            )
        });
    }

    // 2. Fallback: captured replay slices under `replays/` carrying per-event outcomes.
    let replay_digests = layout.list_replay_digests()?;
    if !replay_digests.is_empty() {
        let mut replay_events = Vec::new();
        for dig in &replay_digests {
            let slice = layout.get_replay_slice(*dig)?;
            if let Some(ev) = replay_slice_to_captured_event(&slice, &dig.to_hex())? {
                replay_events.push(ev);
            }
        }
        if !replay_events.is_empty() {
            replay_events.sort_by(|a, b| {
                a.seq
                    .cmp(&b.seq)
                    .then_with(|| a.replay_digest.cmp(&b.replay_digest))
            });
            return Ok(replay_events);
        }
    }

    // 3. Legacy fallback ONLY when `metrics.zst` contains explicit per-event records
    //    (every record carries explicit `decision`/`status` and is NOT an aggregate rollup).
    let raw_metrics = layout.read_metrics_ndjson()?;
    if !raw_metrics.is_empty() {
        if raw_metrics.iter().any(is_aggregate_metrics_rollup) {
            return Err(format!(
                "{role} telemetry run '{}' contains only aggregate handler rollup records in metrics.zst and no per-event records (events.zst / replays/); refusing to fabricate 0 divergences",
                layout.root().display()
            ));
        }
        return parse_captured_events(&raw_metrics).map_err(|e| {
            format!(
                "{role} telemetry run '{}' has no valid per-event records in events.zst/replays/metrics.zst: {e}",
                layout.root().display()
            )
        });
    }

    Err(format!(
        "{role} telemetry run '{}' has no per-event records (events.zst, replays/, or per-event NDJSON); refusing to fabricate 0 divergences",
        layout.root().display()
    ))
}

fn replay_slice_to_captured_event(
    slice: &JsonValue,
    digest_hex: &str,
) -> Result<Option<CapturedRunEvent>, String> {
    let outcome = match slice.get("primary_outcome") {
        Some(po) if po.as_object().is_some() => po,
        _ => match slice
            .get("events")
            .and_then(JsonValue::as_array)
            .and_then(|arr| arr.first())
            .and_then(|ev| ev.get("recorded").or_else(|| ev.get("expected")))
        {
            Some(rec) if rec.as_object().is_some() => rec,
            _ => return Ok(None),
        },
    };
    let status = match normalize_status_opt(outcome.get("decision"))
        .or_else(|| normalize_status_opt(outcome.get("status")))
    {
        Some(s) => s,
        None => return Ok(None),
    };
    let seq = outcome
        .get("durable_seq")
        .or_else(|| slice.get("event_seq"))
        .and_then(JsonValue::as_u64)
        .unwrap_or(0);
    let handler = slice
        .get("events")
        .and_then(JsonValue::as_array)
        .and_then(|arr| arr.first())
        .and_then(|ev| ev.get("handler"))
        .and_then(JsonValue::as_str)
        .map(ToOwned::to_owned);
    let reply = outcome
        .get("reply")
        .map(scrub_secret_fields)
        .unwrap_or(JsonValue::Null);
    let effects = match outcome.get("effects") {
        Some(JsonValue::Array(arr)) => arr
            .iter()
            .map(CapturedEffect::from_json)
            .collect::<Result<Vec<_>, _>>()?,
        _ => Vec::new(),
    };
    let state = outcome
        .get("post_state")
        .map(scrub_secret_fields)
        .unwrap_or(JsonValue::Null);
    Ok(Some(CapturedRunEvent {
        seq,
        handler,
        status,
        reply,
        effects,
        state,
        latency_us: None,
        cost: None,
        critic_score: None,
        replay_digest: Some(digest_hex.to_string()),
    }))
}

/// Compares two captured NDJSON/zstd event-outcome files directly.
pub fn compare_captured_files(
    primary_file: &Path,
    shadow_file: &Path,
) -> Result<ShadowScorecard, String> {
    let primary_raw = read_ndjson_file(primary_file)?;
    let shadow_raw = read_ndjson_file(shadow_file)?;
    let primary_events = parse_captured_events(&primary_raw)?;
    let shadow_events = parse_captured_events(&shadow_raw)?;
    let mut sc = compare_captured_streams(
        &primary_file.display().to_string(),
        &shadow_file.display().to_string(),
        &primary_events,
        &shadow_events,
    );
    sc.source = "captured_files".to_string();
    Ok(sc)
}

/// Executes TWO verified binaries strictly from `.cas/` over the exact same sequence of
/// captured events with disjoint state buffers and ZERO external side effects, producing a
/// live Primary vs. Shadow scorecard with ALL Core #3 secrets from BOTH primary and shadow
/// scrubbed BEFORE any state, reply, effect, or diff is emitted!
#[allow(clippy::too_many_arguments)]
pub fn compare_live_specs_on_events(
    primary_spec: &CheckedSpec,
    shadow_spec: &CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    events: &[JsonValue],
    init_state: Option<&[u64]>,
    allow_budget_mismatch: bool,
) -> Result<ShadowScorecard, String> {
    compare_live_specs_on_events_with_secret_fields(
        primary_spec,
        shadow_spec,
        cas,
        kernel_id,
        events,
        init_state,
        allow_budget_mismatch,
        &[],
    )
}

/// Variant of `compare_live_specs_on_events` accepting additional explicit secret word indices
/// (e.g. from `--secret-fields`).
#[allow(clippy::too_many_arguments)]
pub fn compare_live_specs_on_events_with_secret_fields(
    primary_spec: &CheckedSpec,
    shadow_spec: &CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    events: &[JsonValue],
    init_state: Option<&[u64]>,
    allow_budget_mismatch: bool,
    extra_secret_words: &[usize],
) -> Result<ShadowScorecard, String> {
    compare_live_specs_on_events_impl(
        primary_spec,
        shadow_spec,
        cas,
        kernel_id,
        events,
        init_state,
        allow_budget_mismatch,
        extra_secret_words,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn compare_live_specs_on_events_impl(
    primary_spec: &CheckedSpec,
    shadow_spec: &CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    events: &[JsonValue],
    init_state: Option<&[u64]>,
    allow_budget_mismatch: bool,
    extra_secret_words: &[usize],
    repo_root: Option<&Path>,
) -> Result<ShadowScorecard, String> {
    if matches!(primary_spec.lowered, LoweredSpec::Pure(_))
        || matches!(shadow_spec.lowered, LoweredSpec::Pure(_))
    {
        return Err(
            "live shadow comparison requires stateful `machine` or `compose` specifications"
                .to_string(),
        );
    }

    let p_ver = cas
        .resolve_verified_app_binary(
            to_admit_behavior_id(primary_spec.behavior_id),
            None,
            kernel_id,
            repo_root,
        )
        .map_err(|e| {
            format!(
                "failed to load verified primary binary '{}': {e}",
                primary_spec.name()
            )
        })?;
    let s_ver = cas
        .resolve_verified_app_binary(
            to_admit_behavior_id(shadow_spec.behavior_id),
            None,
            kernel_id,
            repo_root,
        )
        .map_err(|e| {
            format!(
                "failed to load verified shadow binary '{}': {e}",
                shadow_spec.name()
            )
        })?;

    if !allow_budget_mismatch {
        if p_ver.receipt.body.deploy_id != Some(to_admit_deploy_id(primary_spec.deploy_id)) {
            return Err(format!(
                "primary receipt {} deploy_id mismatch; re-admit or pass --allow-budget-mismatch",
                p_ver.receipt.receipt_id
            ));
        }
        if s_ver.receipt.body.deploy_id != Some(to_admit_deploy_id(shadow_spec.deploy_id)) {
            return Err(format!(
                "shadow receipt {} deploy_id mismatch; re-admit or pass --allow-budget-mismatch",
                s_ver.receipt.receipt_id
            ));
        }
    }

    // Build union Core #3 secret scrubber from BOTH `primary_spec` and `shadow_spec`
    // (`secret_word_indices()`, AST/lowered taint, built-in secret field names, CAS `spec_digest`
    // source, and optional explicit `--secret-fields`) BEFORE domain checks or emitting any output!
    let p_cas_src = p_ver
        .receipt
        .body
        .spec_digest
        .and_then(|d| cas.get_verified_object(d).ok())
        .and_then(|b| String::from_utf8(b).ok());
    let s_cas_src = s_ver
        .receipt
        .body
        .spec_digest
        .and_then(|d| cas.get_verified_object(d).ok())
        .and_then(|b| String::from_utf8(b).ok());

    let mut p_scrubber = SecretScrubber::from_indices(extra_secret_words.iter().copied());
    p_scrubber.add_word_indices(primary_spec.secret_word_indices().iter().copied());
    p_scrubber.add_from_checked_spec(primary_spec, p_cas_src.as_deref());

    let mut s_scrubber = SecretScrubber::from_indices(extra_secret_words.iter().copied());
    s_scrubber.add_word_indices(shadow_spec.secret_word_indices().iter().copied());
    s_scrubber.add_from_checked_spec(shadow_spec, s_cas_src.as_deref());

    let union_scrubber = p_scrubber.merge(&s_scrubber);

    let p_words_len = primary_spec.lowered.state_word_count();
    let s_words_len = shadow_spec.lowered.state_word_count();
    let mut p_state = match init_state {
        Some(v) => {
            if v.len() != p_words_len {
                return Err(format!(
                    "--init-state length ({}) != primary '{}' state_word_count ({p_words_len})",
                    v.len(),
                    primary_spec.name()
                ));
            }
            v.to_vec()
        }
        None => default_init_state(primary_spec.state_fields()),
    };
    let mut s_state = match init_state {
        Some(v) => {
            if v.len() != s_words_len {
                return Err(format!(
                    "--init-state length ({}) != shadow '{}' state_word_count ({s_words_len})",
                    v.len(),
                    shadow_spec.name()
                ));
            }
            v.to_vec()
        }
        None => default_init_state(shadow_spec.state_fields()),
    };
    validate_state_domain_with_scrubber(&primary_spec.lowered, &p_state, &union_scrubber).map_err(
        |e| {
            format!(
                "primary '{}' initial state domain validation failed: {e}",
                primary_spec.name()
            )
        },
    )?;
    validate_state_domain_with_scrubber(&shadow_spec.lowered, &s_state, &union_scrubber).map_err(
        |e| {
            format!(
                "shadow '{}' initial state domain validation failed: {e}",
                shadow_spec.name()
            )
        },
    )?;

    let p_max_eff = primary_spec.max_effects() as usize;
    let s_max_eff = shadow_spec.max_effects() as usize;
    let p_cost = p_ver.receipt.body.representative_cost;
    let s_cost = s_ver.receipt.body.representative_cost;

    let mut primary_stream = Vec::with_capacity(events.len());
    let mut shadow_stream = Vec::with_capacity(events.len());

    for (idx, ev) in events.iter().enumerate() {
        let (p_cmd, args) = parse_event_for_spec(ev, primary_spec)?;
        let (s_cmd, _) = parse_event_for_spec(ev, shadow_spec)?;
        let handler_name = ev
            .get("handler")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned)
            .or_else(|| {
                primary_spec
                    .handlers()
                    .iter()
                    .find(|h| h.cmd_id == p_cmd)
                    .map(|h| h.name.clone())
            });
        let handler_str = handler_name.as_deref().unwrap_or("");

        let (p_profile, p_words) = p_ver
            .rv64_parts()
            .map_err(|e| format!("primary binary is not RV64 on event #{idx}: {e}"))?;
        let p_t0 = Instant::now();
        let VerifiedRunOutput::Machine(p_out) = run_verified_binary_for_profile(
            p_profile,
            p_words,
            &p_state,
            ElfMode::Machine {
                cmd: p_cmd,
                args,
                out_words: p_words_len,
                max_effects: p_max_eff,
            },
            p_ver.target.allows_zkr(),
        )
        .map_err(|e| format!("primary binary failed on event #{idx}: {e}"))?
        else {
            unreachable!("Machine mode always yields Machine output");
        };
        let p_us = p_t0.elapsed().as_micros() as u64;
        if p_out.status == 0 {
            p_state = p_out.post_state.clone();
        }

        let (s_profile, s_words) = s_ver
            .rv64_parts()
            .map_err(|e| format!("shadow binary is not RV64 on event #{idx}: {e}"))?;
        let s_t0 = Instant::now();
        let VerifiedRunOutput::Machine(s_out) = run_verified_binary_for_profile(
            s_profile,
            s_words,
            &s_state,
            ElfMode::Machine {
                cmd: s_cmd,
                args,
                out_words: s_words_len,
                max_effects: s_max_eff,
            },
            s_ver.target.allows_zkr(),
        )
        .map_err(|e| format!("shadow binary failed on event #{idx}: {e}"))?
        else {
            unreachable!("Machine mode always yields Machine output");
        };
        let s_us = s_t0.elapsed().as_micros() as u64;
        if s_out.status == 0 {
            s_state = s_out.post_state.clone();
        }

        let p_scrubbed_state = scrub_secret_fields(&union_scrubber.scrub_state_slice(&p_state));
        let s_scrubbed_state = scrub_secret_fields(&union_scrubber.scrub_state_slice(&s_state));
        let p_scrubbed_reply =
            scrub_secret_fields(&union_scrubber.scrub_reply(p_cmd, handler_str, p_out.reply));
        let s_scrubbed_reply =
            scrub_secret_fields(&union_scrubber.scrub_reply(s_cmd, handler_str, s_out.reply));

        primary_stream.push(CapturedRunEvent {
            seq: idx as u64,
            handler: handler_name.clone(),
            status: if p_out.status == 0 {
                "ok".to_string()
            } else {
                "reject".to_string()
            },
            reply: p_scrubbed_reply,
            effects: p_out
                .effects
                .into_iter()
                .map(|r| {
                    CapturedEffect::from_effect_record_scrubbed(r, primary_spec, &union_scrubber)
                })
                .collect(),
            state: p_scrubbed_state,
            latency_us: Some(p_us),
            cost: Some(to_spec_cost_vec(p_cost)),
            critic_score: None,
            replay_digest: None,
        });
        shadow_stream.push(CapturedRunEvent {
            seq: idx as u64,
            handler: handler_name,
            status: if s_out.status == 0 {
                "ok".to_string()
            } else {
                "reject".to_string()
            },
            reply: s_scrubbed_reply,
            effects: s_out
                .effects
                .into_iter()
                .map(|r| {
                    CapturedEffect::from_effect_record_scrubbed(r, shadow_spec, &union_scrubber)
                })
                .collect(),
            state: s_scrubbed_state,
            latency_us: Some(s_us),
            cost: Some(to_spec_cost_vec(s_cost)),
            critic_score: None,
            replay_digest: None,
        });
    }

    let mut sc = compare_captured_streams(
        primary_spec.name(),
        shadow_spec.name(),
        &primary_stream,
        &shadow_stream,
    );
    sc.source = "live_verified_binaries".to_string();
    Ok(sc)
}

/// CLI entrypoint for `wrela diff-shadow` (also reachable via `wrela obs diff-shadow`).
pub fn cmd_diff_shadow(args: &[String], repo_root: &Path, cas: &CasStore) -> Result<(), String> {
    let f = crate::ObsFlags::parse(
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

    let extra_secret_words = match f.flag_str("--secret-fields") {
        Some(csv) => parse_secret_fields_csv(csv)?,
        None => Vec::new(),
    };

    let scorecard = if let (Some(p_spec_s), Some(s_spec_s)) =
        (f.flag_str("--primary-spec"), f.flag_str("--shadow-spec"))
    {
        let events_path = f.flag_str("--events").ok_or_else(|| {
            "`wrela diff-shadow --primary-spec ... --shadow-spec ...` requires `--events <events.ndjson>`"
                .to_string()
        })?;
        let defaults_bytes = fs::read(repo_root.join("wrela").join("defaults.wrela"))
            .map_err(|e| format!("failed to read wrela/defaults.wrela: {e}"))?;
        let p_bytes = fs::read(p_spec_s)
            .map_err(|e| format!("failed to read primary spec {p_spec_s}: {e}"))?;
        let s_bytes = fs::read(s_spec_s)
            .map_err(|e| format!("failed to read shadow spec {s_spec_s}: {e}"))?;
        let p_checked = check_bytes(&p_bytes, &defaults_bytes)
            .map_err(|e| format!("primary spec check failed: {e}"))?;
        let s_checked = check_bytes(&s_bytes, &defaults_bytes)
            .map_err(|e| format!("shadow spec check failed: {e}"))?;
        let kid = core_kernel_identity_digest(repo_root).map_err(|e| e.to_string())?;
        let events = read_ndjson_file(Path::new(events_path))?;
        let init_state = f.flag_str("--init-state").map(parse_u64_csv).transpose()?;
        compare_live_specs_on_events_impl(
            &p_checked,
            &s_checked,
            cas,
            kid,
            &events,
            init_state.as_deref(),
            f.flag_bool("--allow-budget-mismatch"),
            &extra_secret_words,
            Some(repo_root),
        )?
    } else if let (Some(p_run), Some(s_run)) =
        (f.flag_str("--primary-run"), f.flag_str("--shadow-run"))
    {
        let p_path = PathBuf::from(p_run);
        let s_path = PathBuf::from(s_run);
        if p_path.is_dir() && s_path.is_dir() {
            let p_layout = TelemetryLayout::validated(p_path, cas.root())?;
            let s_layout = TelemetryLayout::validated(s_path, cas.root())?;
            compare_telemetry_runs(&p_layout, &s_layout)?
        } else if p_path.is_file() && s_path.is_file() {
            compare_captured_files(&p_path, &s_path)?
        } else {
            return Err(format!(
                "--primary-run ({}) and --shadow-run ({}) must both be telemetry directories or both be NDJSON files",
                p_path.display(),
                s_path.display()
            ));
        }
    } else {
        let dir = f
            .flag_str("--telemetry-dir")
            .map(PathBuf::from)
            .unwrap_or_else(|| repo_root.join(DEFAULT_TELEMETRY_DIR));
        let layout = TelemetryLayout::validated(dir, cas.root())?;
        let records = layout.read_shadow_diffs_ndjson()?;
        build_shadow_scorecard(&records, f.flag_str("--shadow"))?
    };

    if f.flag_bool("--json") {
        let out = scrub_secret_fields(&JsonValue::object(vec![
            ("command", JsonValue::from("diff-shadow")),
            ("scorecard", scorecard.to_json()),
        ]));
        println!("{}", out.to_pretty_string());
    } else {
        print!("{}", scorecard.format_table());
    }
    Ok(())
}

fn assemble_scorecard(source: &str, pairs: BTreeMap<String, PairAccum>) -> ShadowScorecard {
    let mut shadows = Vec::with_capacity(pairs.len());
    let mut total_events = 0u64;
    let mut total_div = 0u64;
    let mut dec_div = 0u64;
    let mut rep_div = 0u64;
    let mut eff_div = 0u64;
    let mut eff_ord = 0u64;
    let mut st_div = 0u64;

    for (shadow_id, acc) in pairs {
        let sc = acc.finalize(shadow_id);
        total_events = total_events.saturating_add(sc.total_events_compared);
        total_div = total_div.saturating_add(sc.divergent_events);
        dec_div = dec_div.saturating_add(sc.decision_divergences);
        rep_div = rep_div.saturating_add(sc.reply_divergences);
        eff_div = eff_div.saturating_add(sc.effect_sequence_divergences);
        eff_ord = eff_ord.saturating_add(sc.effect_order_only_divergences);
        st_div = st_div.saturating_add(sc.state_divergences);
        shadows.push(sc);
    }

    ShadowScorecard {
        source: source.to_string(),
        total_events_compared: total_events,
        total_divergent_events: total_div,
        decision_divergences: dec_div,
        reply_divergences: rep_div,
        effect_sequence_divergences: eff_div,
        effect_order_only_divergences: eff_ord,
        state_divergences: st_div,
        shadows,
    }
}

fn parse_captured_events(raw: &[JsonValue]) -> Result<Vec<CapturedRunEvent>, String> {
    raw.iter()
        .enumerate()
        .map(|(idx, v)| CapturedRunEvent::from_json(v, idx as u64))
        .collect()
}

fn compare_effect_sequences(primary: &[CapturedEffect], shadow: &[CapturedEffect]) -> (bool, bool) {
    if primary == shadow {
        return (false, false);
    }
    if primary.len() == shadow.len() {
        let mut p_sorted = primary.to_vec();
        let mut s_sorted = shadow.to_vec();
        p_sorted.sort();
        s_sorted.sort();
        if p_sorted == s_sorted {
            return (true, true);
        }
    }
    (true, false)
}

fn rec_seq_field(val: &JsonValue) -> Option<&JsonValue> {
    val.get("seq").or_else(|| val.get("durable_seq"))
}

fn normalize_status_opt(val: Option<&JsonValue>) -> Option<String> {
    let v = val?;
    if let Some(s) = v.as_str() {
        return Some(match s.to_ascii_lowercase().as_str() {
            "ok" | "accept" | "accepted" => "ok".to_string(),
            "reject" | "rejected" => "reject".to_string(),
            "capability_denied" | "denied" => "capability_denied".to_string(),
            other => other.to_string(),
        });
    }
    if let Some(code) = v.as_u64() {
        return Some(if code == 0 {
            "ok".to_string()
        } else {
            "reject".to_string()
        });
    }
    None
}

fn extract_critic_score(val: Option<&JsonValue>) -> Option<i64> {
    let v = val?;
    if let Some(n) = v.as_i64() {
        return Some(n);
    }
    v.get("score").and_then(JsonValue::as_i64)
}

fn signed_diff(shadow: u64, primary: u64) -> i64 {
    let d = i128::from(shadow) - i128::from(primary);
    d.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
}

fn parse_event_for_spec(val: &JsonValue, spec: &CheckedSpec) -> Result<(u64, [u64; 3]), String> {
    let cmd = if let Some(c) = val.get("cmd").and_then(JsonValue::as_u64) {
        c
    } else if let Some(name) = val.get("handler").and_then(JsonValue::as_str) {
        spec.handlers()
            .iter()
            .find(|h| h.name == name)
            .map(|h| h.cmd_id)
            .ok_or_else(|| format!("unknown handler '{name}' for spec '{}'", spec.name()))?
    } else {
        return Err("event must specify 'cmd' (u64) or 'handler' (string)".to_string());
    };

    let mut args = [0u64; 3];
    if let Some(arr) = val.get("args").and_then(JsonValue::as_array) {
        if arr.len() > 3 {
            return Err(format!(
                "event 'args' accepts at most 3 u64s, got {}",
                arr.len()
            ));
        }
        for (i, item) in arr.iter().enumerate() {
            args[i] = item
                .as_u64()
                .ok_or_else(|| format!("event args[{i}] must be u64"))?;
        }
    } else {
        for (i, key) in ["a0", "a1", "a2"].iter().enumerate() {
            if let Some(v) = val.get(key).and_then(JsonValue::as_u64) {
                args[i] = v;
            }
        }
    }
    Ok((cmd, args))
}
