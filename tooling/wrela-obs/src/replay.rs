//! `wrela obs replay <sha256>` — 100% deterministic content-addressed time-travel debugging.
//!
//! Loads `replays/<sha256>` or `replays/<sha256>.json` (full hash or unique hex prefix),
//! strictly verifies its SHA-256 digest before decoding, replays `(pre_state, events, entropy_seed)`
//! deterministically against the verified RV64IM binary in `.cas/` via
//! `wrela_admit::elf::run_verified_binary`, and optionally compares side-by-side against a new
//! draft `--spec <alt.wrela>` to prove a fix resolves a production incident.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use wrela_admit::cas::CasStore;
use wrela_admit::elf::{
    EffectRecord, ElfMode, VerifiedRunOutput, is_zkr_seed_word, run_verified_binary_for_profile,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_dst::{DstConfig, DstReport, run_dst};
use wrela_policy::bridge::{
    to_admit_behavior_id, to_admit_deploy_id, to_admit_digest, to_spec_digest,
};
use wrela_policy::procgen::SplitMix64;
use wrela_sidecars::{default_init_state, validate_state_domain};
use wrela_spec::{BehaviorId, CheckedSpec, Digest, Hasher, LoweredSpec, TopItem, check_bytes};

use crate::storage::{TelemetryLayout, is_redacted_marker};

/// Domain separator for deterministic `wrela obs replay` execution digests.
pub const REPLAY_TRACE_DOMAIN: &str = "wrela.obs.replay.v1";

/// Hard upper bound on `ReplaySlice::steps` for DST replay fallback to prevent DoS loops
/// on crafted replay slices.
pub const MAX_REPLAY_DST_STEPS: usize = 100_000;

/// Optional recorded production outcome attached to a replay event for regression checking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedStepOutcome {
    pub status: u64,
    pub status_is_exact: bool,
    pub reply: u64,
    pub post_state: Option<Vec<Option<u64>>>,
    pub effects: Option<Vec<EffectRecord>>,
}

impl RecordedStepOutcome {
    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let (status, status_is_exact) = match val
            .get("status")
            .filter(|v| !matches!(v, JsonValue::Null))
            .or_else(|| val.get("decision"))
        {
            Some(v) => {
                if let Some(code) = v.as_u64() {
                    (code, true)
                } else if let Some(s) = v.as_str() {
                    match s.to_ascii_lowercase().as_str() {
                        "ok" | "accept" | "accepted" => (0, false),
                        _ => (1, false),
                    }
                } else {
                    return Err("recorded outcome 'status' must be u64 or string".to_string());
                }
            }
            None => (0, false),
        };
        let reply = val.get("reply").and_then(JsonValue::as_u64).unwrap_or(0);
        let post_state = val
            .get("post_state")
            .and_then(JsonValue::as_array)
            .map(parse_opt_u64_array)
            .transpose()?;
        let effects = val
            .get("effects")
            .and_then(JsonValue::as_array)
            .map(|arr| {
                arr.iter()
                    .map(parse_effect_record)
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()?;
        Ok(Self {
            status,
            status_is_exact,
            reply,
            post_state,
            effects,
        })
    }
}

/// One deterministic event inside a content-addressed replay slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayEvent {
    pub cmd: Option<u64>,
    pub handler: Option<String>,
    pub args: [Option<u64>; 3],
    pub redacted_arg_indices: Vec<usize>,
    pub recorded: Option<RecordedStepOutcome>,
}

impl ReplayEvent {
    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let cmd = val.get("cmd").and_then(JsonValue::as_u64);
        let handler = val
            .get("handler")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);
        if cmd.is_none() && handler.is_none() {
            return Err(
                "replay event must specify either 'cmd' (u64) or 'handler' (string)".to_string(),
            );
        }
        let mut args: [Option<u64>; 3] = [Some(0), Some(0), Some(0)];
        let mut redacted_args = BTreeSet::new();
        if let Some(arr) = val.get("args").and_then(JsonValue::as_array) {
            if arr.len() > 3 {
                return Err(format!(
                    "replay event 'args' accepts at most 3 values, got {}",
                    arr.len()
                ));
            }
            for (i, item) in arr.iter().enumerate() {
                let parsed = parse_opt_u64_value(item, &format!("replay event args[{i}]"))?;
                if parsed.is_none() {
                    redacted_args.insert(i);
                }
                args[i] = parsed;
            }
        } else {
            for (i, key) in ["a0", "a1", "a2"].iter().enumerate() {
                if let Some(v) = val.get(key)
                    && !matches!(v, JsonValue::Null)
                {
                    let parsed = parse_opt_u64_value(v, &format!("replay event '{key}'"))?;
                    if parsed.is_none() {
                        redacted_args.insert(i);
                    }
                    args[i] = parsed;
                }
            }
        }
        if let Some(idx_val) = val.get("redacted_arg_indices")
            && !matches!(idx_val, JsonValue::Null)
        {
            for idx in parse_usize_array(idx_val, "redacted_arg_indices")? {
                redacted_args.insert(idx);
                if idx < 3 {
                    args[idx] = None;
                }
            }
        }
        let recorded = val
            .get("expected")
            .or_else(|| val.get("recorded"))
            .or_else(|| val.get("production_outcome"))
            .filter(|v| !matches!(v, JsonValue::Null))
            .map(RecordedStepOutcome::from_json)
            .transpose()?;
        Ok(Self {
            cmd,
            handler,
            args,
            redacted_arg_indices: redacted_args.into_iter().collect(),
            recorded,
        })
    }

    fn apply_redacted_arg_indices(&mut self, indices: &[usize]) {
        if indices.is_empty() {
            return;
        }
        let mut set: BTreeSet<usize> = self.redacted_arg_indices.iter().copied().collect();
        for &idx in indices {
            set.insert(idx);
            if idx < 3 {
                self.args[idx] = None;
            }
        }
        self.redacted_arg_indices = set.into_iter().collect();
    }

    fn resolve_cmd(&self, checked: Option<&CheckedSpec>) -> Result<u64, String> {
        match (self.cmd, self.handler.as_deref(), checked) {
            (Some(c), Some(name), Some(spec)) => {
                if let Some(h) = spec.handlers().iter().find(|h| h.name == name)
                    && h.cmd_id != c
                {
                    return Err(format!(
                        "replay event specifies conflicting cmd={c} and handler='{name}' (cmd_id={})",
                        h.cmd_id
                    ));
                }
                Ok(c)
            }
            (Some(c), _, _) => Ok(c),
            (None, Some(name), Some(spec)) => spec
                .handlers()
                .iter()
                .find(|h| h.name == name)
                .map(|h| h.cmd_id)
                .ok_or_else(|| {
                    format!(
                        "unknown handler '{name}' in replay slice for spec '{}'",
                        spec.name()
                    )
                }),
            (None, Some(name), None) => Err(format!(
                "replay event references handler '{name}' without numeric 'cmd'; pass --spec or store spec_digest in CAS"
            )),
            (None, None, _) => Err("replay event missing both 'cmd' and 'handler'".to_string()),
        }
    }
}

/// Parsed content-addressed replay slice `(pre_state, events, entropy_seed)`.
///
/// Uses the canonical `"events": [...]` replay slice schema (plus optional top-level
/// `"primary_outcome"` when `events.len() == 1` and optional per-event `"recorded"` outcome),
/// and accepts redacted secret slots (`"[REDACTED_SECRET]"` / `"[REDACTED]"`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplaySlice {
    pub spec_name: Option<String>,
    pub behavior_id: Option<BehaviorId>,
    pub receipt_id: Option<Digest>,
    pub kernel_id: Option<CoreKernelId>,
    pub pre_state: Option<Vec<Option<u64>>>,
    pub redacted_word_indices: Vec<usize>,
    pub redacted_arg_indices: Vec<usize>,
    pub max_effects: Option<usize>,
    pub entropy_seed: u64,
    pub steps: Option<usize>,
    pub events: Vec<ReplayEvent>,
    pub expected_final_state: Option<Vec<Option<u64>>>,
    pub expected_replay_digest: Option<Digest>,
}

impl ReplaySlice {
    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let spec_name = val
            .get("spec_name")
            .or_else(|| val.get("spec"))
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);
        let behavior_id = match val.get("behavior_id").and_then(JsonValue::as_str) {
            Some(hex) => Some(
                BehaviorId::from_hex(hex)
                    .map_err(|e| format!("invalid replay slice behavior_id: {e}"))?,
            ),
            None => None,
        };
        let receipt_id = match val.get("receipt_id").and_then(JsonValue::as_str) {
            Some(hex) => Some(
                Digest::from_hex(hex)
                    .map_err(|e| format!("invalid replay slice receipt_id: {e}"))?,
            ),
            None => None,
        };
        let kernel_id = match val
            .get("core_kernel_id")
            .or_else(|| val.get("kernel_id"))
            .and_then(JsonValue::as_str)
        {
            Some(hex) => Some(
                CoreKernelId::from_hex(hex)
                    .map_err(|e| format!("invalid replay slice kernel_id: {e}"))?,
            ),
            None => None,
        };

        let mut pre_state = val
            .get("pre_state")
            .and_then(JsonValue::as_array)
            .map(parse_opt_u64_array)
            .transpose()?;

        let mut redacted_words = BTreeSet::new();
        if let Some(ref st) = pre_state {
            for (idx, w) in st.iter().enumerate() {
                if w.is_none() {
                    redacted_words.insert(idx);
                }
            }
        }
        if let Some(rw_val) = val.get("redacted_word_indices")
            && !matches!(rw_val, JsonValue::Null)
        {
            for idx in parse_usize_array(rw_val, "redacted_word_indices")? {
                redacted_words.insert(idx);
                if let Some(ref mut st) = pre_state
                    && idx < st.len()
                {
                    st[idx] = None;
                }
            }
        }

        let redacted_arg_indices = match val.get("redacted_arg_indices") {
            Some(v) if !matches!(v, JsonValue::Null) => {
                parse_usize_array(v, "redacted_arg_indices")?
            }
            _ => Vec::new(),
        };

        let max_effects = val
            .get("max_effects")
            .and_then(JsonValue::as_u64)
            .map(|n| n as usize);
        let entropy_seed = val
            .get("entropy_seed")
            .and_then(JsonValue::as_u64)
            .or_else(|| val.get("seed").and_then(JsonValue::as_u64))
            .unwrap_or(0);
        let steps = match val.get("steps") {
            None | Some(JsonValue::Null) => None,
            Some(v) => {
                let s = v
                    .as_u64()
                    .ok_or_else(|| "replay slice 'steps' must be a u64".to_string())?;
                if s > MAX_REPLAY_DST_STEPS as u64 {
                    return Err(format!(
                        "replay slice 'steps' ({s}) exceeds maximum allowed ({MAX_REPLAY_DST_STEPS})"
                    ));
                }
                Some(s.max(1) as usize)
            }
        };

        let primary_outcome = val
            .get("primary_outcome")
            .filter(|v| !matches!(v, JsonValue::Null))
            .map(RecordedStepOutcome::from_json)
            .transpose()?;

        let mut events = match val.get("events").and_then(JsonValue::as_array) {
            Some(arr) => arr
                .iter()
                .map(ReplayEvent::from_json)
                .collect::<Result<Vec<_>, _>>()?,
            None => Vec::new(),
        };
        if events.len() == 1 {
            if events[0].recorded.is_none() {
                events[0].recorded = primary_outcome;
            }
            if !redacted_arg_indices.is_empty() {
                events[0].apply_redacted_arg_indices(&redacted_arg_indices);
            }
        }

        let expected_final_state = val
            .get("expected_final_state")
            .or_else(|| val.get("recorded_final_state"))
            .and_then(JsonValue::as_array)
            .map(parse_opt_u64_array)
            .transpose()?;
        let expected_replay_digest = match val
            .get("expected_replay_digest")
            .or_else(|| val.get("recorded_replay_digest"))
            .and_then(JsonValue::as_str)
        {
            Some(hex) => Some(
                Digest::from_hex(hex)
                    .map_err(|e| format!("invalid expected_replay_digest: {e}"))?,
            ),
            None => None,
        };

        Ok(Self {
            spec_name,
            behavior_id,
            receipt_id,
            kernel_id,
            pre_state,
            redacted_word_indices: redacted_words.into_iter().collect(),
            redacted_arg_indices,
            max_effects,
            entropy_seed,
            steps,
            events,
            expected_final_state,
            expected_replay_digest,
        })
    }
}

/// Result of executing one event inside a deterministic binary replay.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayStepResult {
    pub index: usize,
    pub cmd: u64,
    pub args: [u64; 3],
    pub status: u64,
    pub reply: u64,
    pub pre_state: Vec<u64>,
    pub post_state: Vec<u64>,
    pub effects: Vec<EffectRecord>,
    pub matches_recorded: Option<bool>,
}

impl ReplayStepResult {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("index", JsonValue::from(self.index)),
            ("cmd", JsonValue::Uint(self.cmd)),
            (
                "args",
                JsonValue::Array(self.args.iter().copied().map(JsonValue::Uint).collect()),
            ),
            ("status", JsonValue::Uint(self.status)),
            (
                "decision",
                JsonValue::from(if self.status == 0 { "ok" } else { "reject" }),
            ),
            ("reply", JsonValue::Uint(self.reply)),
            (
                "pre_state",
                JsonValue::Array(
                    self.pre_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "post_state",
                JsonValue::Array(
                    self.post_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "effects",
                JsonValue::Array(self.effects.iter().copied().map(effect_to_json).collect()),
            ),
            (
                "matches_recorded",
                match self.matches_recorded {
                    Some(b) => JsonValue::Bool(b),
                    None => JsonValue::Null,
                },
            ),
        ])
    }
}

/// Complete deterministic replay trace for a single verified RV64IM binary from `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayRunResult {
    pub label: String,
    pub spec_name: Option<String>,
    pub behavior_id: BehaviorId,
    pub receipt_id: Digest,
    pub bin_digest: Digest,
    pub entropy_seed: u64,
    pub pre_state: Vec<u64>,
    pub final_state: Vec<u64>,
    pub steps: Vec<ReplayStepResult>,
    pub accepted_count: u64,
    pub rejected_count: u64,
    pub effects_count: u64,
    pub replay_digest: Digest,
    pub matches_recorded_production: Option<bool>,
}

impl ReplayRunResult {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("label", JsonValue::Str(self.label.clone())),
            (
                "spec_name",
                match &self.spec_name {
                    Some(s) => JsonValue::Str(s.clone()),
                    None => JsonValue::Null,
                },
            ),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            ("entropy_seed", JsonValue::Uint(self.entropy_seed)),
            (
                "pre_state",
                JsonValue::Array(
                    self.pre_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "final_state",
                JsonValue::Array(
                    self.final_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            ("steps_executed", JsonValue::from(self.steps.len())),
            ("accepted_count", JsonValue::Uint(self.accepted_count)),
            ("rejected_count", JsonValue::Uint(self.rejected_count)),
            ("effects_count", JsonValue::Uint(self.effects_count)),
            ("replay_digest", JsonValue::Str(self.replay_digest.to_hex())),
            (
                "matches_recorded_production",
                match self.matches_recorded_production {
                    Some(b) => JsonValue::Bool(b),
                    None => JsonValue::Null,
                },
            ),
            (
                "steps",
                JsonValue::Array(self.steps.iter().map(ReplayStepResult::to_json).collect()),
            ),
        ])
    }
}

/// Exact per-step side-by-side diff between the original production binary and a candidate fix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayStepDiff {
    pub index: usize,
    pub cmd: u64,
    pub args: [u64; 3],
    pub decision_changed: bool,
    pub reply_changed: bool,
    pub effects_changed: bool,
    pub post_state_changed: bool,
    pub original_status: u64,
    pub candidate_status: u64,
    pub original_reply: u64,
    pub candidate_reply: u64,
    pub original_effects: Vec<EffectRecord>,
    pub candidate_effects: Vec<EffectRecord>,
    pub original_post_state: Vec<u64>,
    pub candidate_post_state: Vec<u64>,
}

impl ReplayStepDiff {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("index", JsonValue::from(self.index)),
            ("cmd", JsonValue::Uint(self.cmd)),
            (
                "args",
                JsonValue::Array(self.args.iter().copied().map(JsonValue::Uint).collect()),
            ),
            ("decision_changed", JsonValue::Bool(self.decision_changed)),
            ("reply_changed", JsonValue::Bool(self.reply_changed)),
            ("effects_changed", JsonValue::Bool(self.effects_changed)),
            (
                "post_state_changed",
                JsonValue::Bool(self.post_state_changed),
            ),
            ("original_status", JsonValue::Uint(self.original_status)),
            ("candidate_status", JsonValue::Uint(self.candidate_status)),
            ("original_reply", JsonValue::Uint(self.original_reply)),
            ("candidate_reply", JsonValue::Uint(self.candidate_reply)),
            (
                "original_effects",
                JsonValue::Array(
                    self.original_effects
                        .iter()
                        .copied()
                        .map(effect_to_json)
                        .collect(),
                ),
            ),
            (
                "candidate_effects",
                JsonValue::Array(
                    self.candidate_effects
                        .iter()
                        .copied()
                        .map(effect_to_json)
                        .collect(),
                ),
            ),
            (
                "original_post_state",
                JsonValue::Array(
                    self.original_post_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "candidate_post_state",
                JsonValue::Array(
                    self.candidate_post_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
        ])
    }
}

/// Side-by-side comparison proving whether a new `--spec <alt.wrela>` changes or resolves
/// a captured production replay slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayComparison {
    pub original_behavior_id: BehaviorId,
    pub candidate_behavior_id: BehaviorId,
    pub original_replay_digest: Digest,
    pub candidate_replay_digest: Digest,
    pub identical: bool,
    pub steps_compared: usize,
    pub decision_diffs: usize,
    pub reply_diffs: usize,
    pub effect_diffs: usize,
    pub state_diffs: usize,
    pub final_state_diverged: bool,
    pub step_diffs: Vec<ReplayStepDiff>,
}

impl ReplayComparison {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "original_behavior_id",
                JsonValue::Str(self.original_behavior_id.to_hex()),
            ),
            (
                "candidate_behavior_id",
                JsonValue::Str(self.candidate_behavior_id.to_hex()),
            ),
            (
                "original_replay_digest",
                JsonValue::Str(self.original_replay_digest.to_hex()),
            ),
            (
                "candidate_replay_digest",
                JsonValue::Str(self.candidate_replay_digest.to_hex()),
            ),
            ("identical", JsonValue::Bool(self.identical)),
            ("steps_compared", JsonValue::from(self.steps_compared)),
            ("decision_diffs", JsonValue::from(self.decision_diffs)),
            ("reply_diffs", JsonValue::from(self.reply_diffs)),
            ("effect_diffs", JsonValue::from(self.effect_diffs)),
            ("state_diffs", JsonValue::from(self.state_diffs)),
            (
                "final_state_diverged",
                JsonValue::Bool(self.final_state_diverged),
            ),
            (
                "step_diffs",
                JsonValue::Array(
                    self.step_diffs
                        .iter()
                        .map(ReplayStepDiff::to_json)
                        .collect(),
                ),
            ),
        ])
    }
}

/// Options controlling `replay_slice`.
#[derive(Debug, Clone, Default)]
pub struct ReplayOptions {
    /// New draft spec (`--spec <alt.wrela>`) to replay (and compare against original when slice carries `behavior_id`).
    pub spec_path: Option<PathBuf>,
    /// Explicit primary spec path (`--primary-spec <orig.wrela>`) when slice omits `behavior_id`.
    pub primary_spec_path: Option<PathBuf>,
    /// Optional explicit receipt digest override in `.cas/`.
    pub receipt_override: Option<Digest>,
    /// Optional `CoreKernelId` override for programmatic tests using a synthetic `CoreKernelId`.
    pub kernel_id_override: Option<CoreKernelId>,
    /// Allow `deploy_id` mismatch when replaying a historical receipt.
    pub allow_budget_mismatch: bool,
    /// Only verify SHA-256 integrity without executing a binary.
    pub verify_only: bool,
    /// Optional substitute words (`state_word_index -> u64`) for secret-redacted `pre_state` slots.
    pub secret_overrides: BTreeMap<usize, u64>,
    /// Optional substitute words (`(event_index, arg_index) -> u64`) for secret-redacted event `args` slots.
    pub arg_secret_overrides: BTreeMap<(usize, usize), u64>,
}

/// Complete report produced by `wrela obs replay <sha256>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayReport {
    pub slice_digest: Digest,
    pub slice_path: PathBuf,
    pub verified_sha256: bool,
    pub raw_slice: JsonValue,
    pub original_run: Option<ReplayRunResult>,
    pub candidate_run: Option<ReplayRunResult>,
    pub comparison: Option<ReplayComparison>,
    pub dst_report: Option<DstReport>,
}

impl ReplayReport {
    pub fn to_json(&self) -> JsonValue {
        let execution_digest = self
            .original_run
            .as_ref()
            .or(self.candidate_run.as_ref())
            .map(|r| JsonValue::Str(r.replay_digest.to_hex()))
            .unwrap_or(JsonValue::Null);
        JsonValue::object(vec![
            ("command", JsonValue::from("replay")),
            ("replay_digest", JsonValue::Str(self.slice_digest.to_hex())),
            ("execution_replay_digest", execution_digest),
            (
                "slice_path",
                JsonValue::Str(self.slice_path.display().to_string()),
            ),
            ("verified_sha256", JsonValue::Bool(self.verified_sha256)),
            ("slice", self.raw_slice.clone()),
            (
                "original_replay",
                match &self.original_run {
                    Some(r) => r.to_json(),
                    None => JsonValue::Null,
                },
            ),
            (
                "candidate_replay",
                match &self.candidate_run {
                    Some(r) => r.to_json(),
                    None => JsonValue::Null,
                },
            ),
            (
                "comparison",
                match &self.comparison {
                    Some(c) => c.to_json(),
                    None => JsonValue::Null,
                },
            ),
            (
                "dst_replay",
                match &self.dst_report {
                    Some(rep) => {
                        let verified = self.verified_sha256
                            && self
                                .original_run
                                .as_ref()
                                .and_then(|r| r.matches_recorded_production)
                                != Some(false);
                        set_json_verified(rep.to_json(), verified)
                    }
                    None => JsonValue::Null,
                },
            ),
        ])
    }

    pub fn format_human(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "Verified replay slice {} (SHA-256 intact, file={})",
            self.slice_digest,
            self.slice_path.display()
        );
        if let Some(ref orig) = self.original_run {
            let _ = writeln!(
                out,
                "  original ({}): steps={} ok={} reject={} effects={} final_state={:?} digest={}",
                orig.behavior_id,
                orig.steps.len(),
                orig.accepted_count,
                orig.rejected_count,
                orig.effects_count,
                orig.final_state,
                orig.replay_digest
            );
        }
        if let Some(ref cand) = self.candidate_run {
            let _ = writeln!(
                out,
                "  candidate ({}): steps={} ok={} reject={} effects={} final_state={:?} digest={}",
                cand.behavior_id,
                cand.steps.len(),
                cand.accepted_count,
                cand.rejected_count,
                cand.effects_count,
                cand.final_state,
                cand.replay_digest
            );
        }
        if let Some(ref cmp) = self.comparison {
            let _ = writeln!(
                out,
                "  diff (original vs candidate): identical={} steps={} decision_diffs={} reply_diffs={} effect_diffs={} state_diffs={} final_state_diverged={}",
                cmp.identical,
                cmp.steps_compared,
                cmp.decision_diffs,
                cmp.reply_diffs,
                cmp.effect_diffs,
                cmp.state_diffs,
                cmp.final_state_diverged
            );
            for sd in &cmp.step_diffs {
                let _ = writeln!(
                    out,
                    "    step #{}: cmd={} args={:?} status {}->{} reply {}->{} effects {}->{} state {:?}->{:?}",
                    sd.index,
                    sd.cmd,
                    sd.args,
                    sd.original_status,
                    sd.candidate_status,
                    sd.original_reply,
                    sd.candidate_reply,
                    sd.original_effects.len(),
                    sd.candidate_effects.len(),
                    sd.original_post_state,
                    sd.candidate_post_state
                );
            }
        }
        if let Some(ref dst) = self.dst_report {
            let _ = writeln!(
                out,
                "  dst replay on '{}': steps={} trace={}",
                dst.spec_name, dst.steps, dst.trace_digest
            );
        }
        out
    }
}

/// Loads, SHA-256 verifies, and deterministically replays a content-addressed replay slice
/// (by full SHA-256 hash or unique hex prefix) against verified binaries in `.cas/`.
pub fn replay_slice(
    layout: &TelemetryLayout,
    hash_or_prefix: &str,
    repo_root: &Path,
    cas: &CasStore,
    opts: &ReplayOptions,
) -> Result<ReplayReport, String> {
    let (slice_digest, slice_path, raw_slice) =
        layout.get_replay_slice_by_prefix(hash_or_prefix)?;
    let slice = ReplaySlice::from_json(&raw_slice)?;

    if opts.verify_only {
        return Ok(ReplayReport {
            slice_digest,
            slice_path,
            verified_sha256: true,
            raw_slice,
            original_run: None,
            candidate_run: None,
            comparison: None,
            dst_report: None,
        });
    }

    let primary_checked = match opts.primary_spec_path.as_deref() {
        Some(p) => Some(load_checked_spec(p, repo_root)?),
        None => None,
    };
    let alt_checked = match opts.spec_path.as_deref() {
        Some(p) => Some(load_checked_spec(p, repo_root)?),
        None => None,
    };

    let original_bid = primary_checked
        .as_ref()
        .map(|c| c.behavior_id)
        .or(slice.behavior_id);

    let needs_cas = original_bid.is_some() || alt_checked.is_some();
    if !needs_cas {
        return Ok(ReplayReport {
            slice_digest,
            slice_path,
            verified_sha256: true,
            raw_slice,
            original_run: None,
            candidate_run: None,
            comparison: None,
            dst_report: None,
        });
    }

    let trusted_kid = match opts.kernel_id_override {
        Some(k) => k,
        None => core_kernel_identity_digest(repo_root).map_err(|e| e.to_string())?,
    };
    if let Some(slice_kid) = slice.kernel_id
        && slice_kid != trusted_kid
    {
        return Err(format!(
            "replay slice kernel_id ({slice_kid}) does not match current trusted kernel_id ({trusted_kid})"
        ));
    }

    // Event-based deterministic binary replay via `wrela_admit::elf::run_verified_binary`.
    if !slice.events.is_empty() {
        let mut original_run = None;
        let mut candidate_run = None;

        if let Some(bid) = original_bid {
            let receipt_id = opts.receipt_override.or(slice.receipt_id);
            let run = execute_verified_replay_with_overrides(
                slice_digest,
                &slice,
                bid,
                receipt_id,
                primary_checked.as_ref(),
                repo_root,
                cas,
                trusted_kid,
                "original",
                opts.allow_budget_mismatch,
                &opts.secret_overrides,
                &opts.arg_secret_overrides,
            )?;
            original_run = Some(run);
        }

        if let Some(ref alt) = alt_checked {
            let label = if original_run.is_some() {
                "candidate"
            } else {
                "spec"
            };
            let run = execute_verified_replay_with_overrides(
                slice_digest,
                &slice,
                alt.behavior_id,
                None,
                Some(alt),
                repo_root,
                cas,
                trusted_kid,
                label,
                opts.allow_budget_mismatch,
                &opts.secret_overrides,
                &opts.arg_secret_overrides,
            )?;
            if original_run.is_some() {
                candidate_run = Some(run);
            } else {
                original_run = Some(run);
            }
        }

        let comparison = match (&original_run, &candidate_run) {
            (Some(orig), Some(cand)) => Some(compare_replay_runs(orig, cand)),
            _ => None,
        };

        // Populate `dst_replay` cleanly from the verified deterministic event replay so
        // `dst_replay.verified` is always accurately `true`/`false` (never `null`)!
        let dst_report = original_run
            .as_ref()
            .or(candidate_run.as_ref())
            .map(|run| DstReport {
                spec_name: run
                    .spec_name
                    .clone()
                    .unwrap_or_else(|| "verified_replay".to_string()),
                behavior_id: run.behavior_id,
                receipt_id: run.receipt_id,
                kernel_id: trusted_kid,
                seed: run.entropy_seed,
                steps: run.steps.len(),
                executed: run.steps.len() as u64,
                accepted: run.accepted_count,
                rejected: run.rejected_count,
                dropped: 0,
                duplicated: 0,
                reordered: 0,
                timer_skews: 0,
                pre_fsync_crashes: 0,
                post_fsync_crashes: 0,
                effects_dispatched: run.effects_count,
                invariants_checked: run.steps.len() as u64,
                trace_digest: run.replay_digest,
                final_state: run.final_state.clone(),
            });

        return Ok(ReplayReport {
            slice_digest,
            slice_path,
            verified_sha256: true,
            raw_slice,
            original_run,
            candidate_run,
            comparison,
            dst_report,
        });
    }

    // DST fallback when slice stores `(seed, steps, pre_state)` without an explicit `events` array.
    let dst_report = if let Some(spec) = alt_checked.as_ref().or(primary_checked.as_ref()) {
        let steps = slice.steps.unwrap_or(10);
        if steps > MAX_REPLAY_DST_STEPS {
            return Err(format!(
                "replay slice 'steps' ({steps}) exceeds maximum allowed ({MAX_REPLAY_DST_STEPS})"
            ));
        }
        let init_state = if slice.pre_state.is_some() || !slice.redacted_word_indices.is_empty() {
            Some(resolve_replay_pre_state(
                &slice,
                Some(spec),
                &opts.secret_overrides,
            )?)
        } else {
            None
        };
        let deterministic_seed =
            if raw_slice.get("entropy_seed").is_some() || raw_slice.get("seed").is_some() {
                slice.entropy_seed
            } else {
                derive_fallback_entropy_seed(slice_digest, spec.behavior_id)
            };
        let cfg = DstConfig {
            seed: deterministic_seed,
            steps,
            init_state,
            allow_budget_mismatch: opts.allow_budget_mismatch,
            ..DstConfig::default()
        };
        Some(run_dst(spec, cas, trusted_kid, &cfg)?)
    } else {
        None
    };

    Ok(ReplayReport {
        slice_digest,
        slice_path,
        verified_sha256: true,
        raw_slice,
        original_run: None,
        candidate_run: None,
        comparison: None,
        dst_report,
    })
}

/// Executes every event in `slice` deterministically against the cryptographically verified
/// RV64IM binary for `behavior_id` in `.cas/` using `wrela_admit::elf::run_verified_binary`.
#[allow(clippy::too_many_arguments)]
pub fn execute_verified_replay(
    slice_digest: Digest,
    slice: &ReplaySlice,
    behavior_id: BehaviorId,
    receipt_id: Option<Digest>,
    checked_override: Option<&CheckedSpec>,
    repo_root: &Path,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    label: &str,
    allow_budget_mismatch: bool,
) -> Result<ReplayRunResult, String> {
    let empty_state_overrides = BTreeMap::new();
    let empty_arg_overrides = BTreeMap::new();
    execute_verified_replay_with_overrides(
        slice_digest,
        slice,
        behavior_id,
        receipt_id,
        checked_override,
        repo_root,
        cas,
        kernel_id,
        label,
        allow_budget_mismatch,
        &empty_state_overrides,
        &empty_arg_overrides,
    )
}

/// Executes every event in `slice` deterministically against the cryptographically verified
/// RV64IM binary for `behavior_id` in `.cas/`, applying optional caller-supplied substitute
/// words for any secret-redacted `pre_state` or event `args` slots (failing closed if any
/// redacted slot lacks an override).
#[allow(clippy::too_many_arguments)]
pub fn execute_verified_replay_with_overrides(
    slice_digest: Digest,
    slice: &ReplaySlice,
    behavior_id: BehaviorId,
    receipt_id: Option<Digest>,
    checked_override: Option<&CheckedSpec>,
    repo_root: &Path,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    label: &str,
    allow_budget_mismatch: bool,
    secret_overrides: &BTreeMap<usize, u64>,
    arg_secret_overrides: &BTreeMap<(usize, usize), u64>,
) -> Result<ReplayRunResult, String> {
    let verified = cas
        .resolve_verified_app_binary(
            to_admit_behavior_id(behavior_id),
            receipt_id.map(to_admit_digest),
            kernel_id,
            Some(repo_root),
        )
        .map_err(|e| format!("failed to load verified binary {behavior_id} for replay: {e}"))?;

    if let Some(spec) = checked_override {
        if matches!(spec.lowered, LoweredSpec::Pure(_)) {
            return Err(format!(
                "event-sequence replay requires a stateful `machine` or `compose` spec; '{}' is pure",
                spec.name()
            ));
        }
        if !allow_budget_mismatch
            && verified.receipt.body.deploy_id != Some(to_admit_deploy_id(spec.deploy_id))
        {
            return Err(format!(
                "verified receipt {} deploy_id mismatch for '{}'; re-admit or pass --allow-budget-mismatch",
                verified.receipt.receipt_id,
                spec.name()
            ));
        }
    }

    let (rv64_profile, rv64_words) = verified
        .rv64_parts()
        .map_err(|e| format!("cannot replay non-RV64 binary {behavior_id}: {e}"))?;

    // Refuse non-deterministic live hardware Zkr `seed` instructions during deterministic replay.
    if rv64_words.iter().any(|&w| is_zkr_seed_word(w)) {
        return Err(format!(
            "cannot replay binary {behavior_id} deterministically: binary executes unseeded hardware Zkr `seed` instruction (non-deterministic under qemu-riscv64)"
        ));
    }

    // Attempt to recover checked spec from CAS `spec_digest` when caller did not pass `--spec`,
    // enabling automatic handler-name resolution, domain validation, and exact `max_effects`.
    let recovered_spec = if checked_override.is_none() {
        try_load_spec_from_cas(cas, verified.receipt.body.spec_digest, repo_root)
    } else {
        None
    };
    let effective_spec = checked_override.or(recovered_spec.as_ref());

    let pre_state = resolve_replay_pre_state(slice, effective_spec, secret_overrides)?;

    // Resolve all event args up front so redacted arg slots fail closed before any execution,
    // deterministically deriving any omitted `Entropy`-typed handler arguments from
    // `SplitMix64::new(slice.entropy_seed)`!
    let mut step_rng = SplitMix64::new(slice.entropy_seed ^ 0x517c_c1b7_2722_0a95);
    let mut resolved_event_args: Vec<[u64; 3]> = Vec::with_capacity(slice.events.len());
    for (idx, ev) in slice.events.iter().enumerate() {
        let mut args = resolve_replay_event_args(idx, ev, arg_secret_overrides)?;
        let step_entropy = step_rng.next_u64();
        if let Some(spec) = effective_spec
            && let Ok(cmd) = ev.resolve_cmd(Some(spec))
        {
            for ent_arg_idx in entropy_param_indices(spec, cmd) {
                if ent_arg_idx < 3 && args[ent_arg_idx] == 0 && slice.entropy_seed != 0 {
                    args[ent_arg_idx] = step_entropy;
                }
            }
        }
        resolved_event_args.push(args);
    }

    let out_words = pre_state.len();
    let max_effects = effective_spec
        .map(|s| s.max_effects() as usize)
        .or(slice.max_effects)
        .unwrap_or(4);

    let mut state = pre_state.clone();
    let mut steps_out = Vec::with_capacity(slice.events.len());
    let mut accepted_count = 0u64;
    let mut rejected_count = 0u64;
    let mut effects_count = 0u64;
    let mut any_recorded = false;
    let mut all_recorded_matched = true;

    let mut hasher = Hasher::new();
    hasher.update_domain(REPLAY_TRACE_DOMAIN);
    hasher.update_len_prefixed(slice_digest.as_bytes());
    hasher.update_len_prefixed(behavior_id.as_bytes());
    hasher.update_len_prefixed(verified.receipt.body.artifact_sha256.as_bytes());
    hasher.update(&slice.entropy_seed.to_le_bytes());
    hasher.update(&(pre_state.len() as u64).to_le_bytes());
    for &w in &pre_state {
        hasher.update(&w.to_le_bytes());
    }

    for (idx, ev) in slice.events.iter().enumerate() {
        let cmd = ev.resolve_cmd(effective_spec)?;
        let args = resolved_event_args[idx];
        let step_pre = state.clone();

        let VerifiedRunOutput::Machine(out) = run_verified_binary_for_profile(
            rv64_profile,
            rv64_words,
            &step_pre,
            ElfMode::Machine {
                cmd,
                args,
                out_words,
                max_effects,
            },
            verified.target.allows_zkr(),
        )
        .map_err(|e| format!("replay step #{idx} ({label}) QEMU/ABI failure: {e}"))?
        else {
            unreachable!("Machine mode always yields Machine output");
        };

        if out.status != 0 {
            if out.post_state != step_pre {
                return Err(format!(
                    "CONSTITUTIONAL VIOLATION at replay step #{idx} ({label}): rejected transition mutated state"
                ));
            }
            if !out.effects.is_empty() {
                return Err(format!(
                    "CONSTITUTIONAL VIOLATION at replay step #{idx} ({label}): rejected transition emitted {} effect(s)",
                    out.effects.len()
                ));
            }
            rejected_count += 1;
        } else {
            accepted_count += 1;
            effects_count = effects_count.saturating_add(out.effects.len() as u64);
            state = out.post_state.clone();
        }

        let matches_recorded = ev.recorded.as_ref().map(|rec| {
            any_recorded = true;
            let status_ok = if rec.status_is_exact {
                rec.status == out.status
            } else {
                (rec.status == 0) == (out.status == 0)
            };
            let reply_ok = rec.reply == out.reply;
            let state_ok = rec
                .post_state
                .as_ref()
                .is_none_or(|exp| opt_state_matches(exp, &out.post_state));
            let eff_ok = rec.effects.as_ref().is_none_or(|exp| exp == &out.effects);
            let ok = status_ok && reply_ok && state_ok && eff_ok;
            if !ok {
                all_recorded_matched = false;
            }
            ok
        });

        hasher.update(&(idx as u64).to_le_bytes());
        hasher.update(&cmd.to_le_bytes());
        for a in args {
            hasher.update(&a.to_le_bytes());
        }
        hasher.update(&out.status.to_le_bytes());
        hasher.update(&out.reply.to_le_bytes());
        hasher.update(&(out.effects.len() as u64).to_le_bytes());
        for eff in &out.effects {
            hasher.update(&eff.tag.to_le_bytes());
            hasher.update(&eff.arg0.to_le_bytes());
            hasher.update(&eff.arg1.to_le_bytes());
            hasher.update(&eff.arg2.to_le_bytes());
        }
        for &w in &out.post_state {
            hasher.update(&w.to_le_bytes());
        }

        steps_out.push(ReplayStepResult {
            index: idx,
            cmd,
            args,
            status: out.status,
            reply: out.reply,
            pre_state: step_pre,
            post_state: out.post_state,
            effects: out.effects,
            matches_recorded,
        });
    }

    for &w in &state {
        hasher.update(&w.to_le_bytes());
    }
    let replay_digest = hasher.finalize();

    if let Some(ref exp_final) = slice.expected_final_state {
        any_recorded = true;
        if !opt_state_matches(exp_final, &state) {
            all_recorded_matched = false;
        }
    }
    if let Some(exp_dig) = slice.expected_replay_digest {
        any_recorded = true;
        if exp_dig != replay_digest {
            all_recorded_matched = false;
        }
    }

    Ok(ReplayRunResult {
        label: label.to_string(),
        spec_name: effective_spec
            .map(|s| s.name().to_string())
            .or_else(|| slice.spec_name.clone()),
        behavior_id,
        receipt_id: to_spec_digest(verified.receipt.receipt_id),
        bin_digest: to_spec_digest(verified.receipt.body.artifact_sha256),
        entropy_seed: slice.entropy_seed,
        pre_state,
        final_state: state,
        steps: steps_out,
        accepted_count,
        rejected_count,
        effects_count,
        replay_digest,
        matches_recorded_production: if any_recorded {
            Some(all_recorded_matched)
        } else {
            None
        },
    })
}

/// Computes an exact step-by-step diff between the original production replay and a candidate
/// draft spec replay.
pub fn compare_replay_runs(
    original: &ReplayRunResult,
    candidate: &ReplayRunResult,
) -> ReplayComparison {
    let n = original.steps.len().min(candidate.steps.len());
    let mut step_diffs = Vec::new();
    let mut decision_diffs = 0usize;
    let mut reply_diffs = 0usize;
    let mut effect_diffs = 0usize;
    let mut state_diffs = 0usize;

    for idx in 0..n {
        let o = &original.steps[idx];
        let c = &candidate.steps[idx];
        let decision_changed = o.status != c.status;
        let reply_changed = o.reply != c.reply;
        let effects_changed = o.effects != c.effects;
        let post_state_changed = o.post_state != c.post_state;
        if decision_changed {
            decision_diffs += 1;
        }
        if reply_changed {
            reply_diffs += 1;
        }
        if effects_changed {
            effect_diffs += 1;
        }
        if post_state_changed {
            state_diffs += 1;
        }
        if decision_changed || reply_changed || effects_changed || post_state_changed {
            step_diffs.push(ReplayStepDiff {
                index: idx,
                cmd: o.cmd,
                args: o.args,
                decision_changed,
                reply_changed,
                effects_changed,
                post_state_changed,
                original_status: o.status,
                candidate_status: c.status,
                original_reply: o.reply,
                candidate_reply: c.reply,
                original_effects: o.effects.clone(),
                candidate_effects: c.effects.clone(),
                original_post_state: o.post_state.clone(),
                candidate_post_state: c.post_state.clone(),
            });
        }
    }

    let final_state_diverged = original.final_state != candidate.final_state;
    let identical = original.steps.len() == candidate.steps.len()
        && step_diffs.is_empty()
        && !final_state_diverged;

    ReplayComparison {
        original_behavior_id: original.behavior_id,
        candidate_behavior_id: candidate.behavior_id,
        original_replay_digest: original.replay_digest,
        candidate_replay_digest: candidate.replay_digest,
        identical,
        steps_compared: n,
        decision_diffs,
        reply_diffs,
        effect_diffs,
        state_diffs,
        final_state_diverged,
        step_diffs,
    }
}

fn load_checked_spec(spec_path: &Path, repo_root: &Path) -> Result<CheckedSpec, String> {
    let defaults_bytes = fs::read(repo_root.join("wrela").join("defaults.wrela"))
        .map_err(|e| format!("failed to read wrela/defaults.wrela: {e}"))?;
    let spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    check_bytes(&spec_bytes, &defaults_bytes)
        .map_err(|e| format!("spec check failed for {}: {e}", spec_path.display()))
}

fn try_load_spec_from_cas(
    cas: &CasStore,
    spec_digest: Option<wrela_admit::sha256::Digest>,
    repo_root: &Path,
) -> Option<CheckedSpec> {
    let sd = spec_digest?;
    let defaults_bytes = fs::read(repo_root.join("wrela").join("defaults.wrela")).ok()?;
    let spec_bytes = cas.get_verified_object(sd).ok()?;
    check_bytes(&spec_bytes, &defaults_bytes).ok()
}

fn resolve_replay_pre_state(
    slice: &ReplaySlice,
    effective_spec: Option<&CheckedSpec>,
    secret_overrides: &BTreeMap<usize, u64>,
) -> Result<Vec<u64>, String> {
    let resolved = match (&slice.pre_state, effective_spec) {
        (Some(raw), spec_opt) => {
            if let Some(spec) = spec_opt {
                let expected = spec.lowered.state_word_count();
                if raw.len() != expected {
                    return Err(format!(
                        "replay slice pre_state length ({}) does not match spec '{}' state_word_count ({expected})",
                        raw.len(),
                        spec.name()
                    ));
                }
            }
            let mut missing = Vec::new();
            let mut out = Vec::with_capacity(raw.len());
            for (idx, slot) in raw.iter().enumerate() {
                let is_redacted = slot.is_none() || slice.redacted_word_indices.contains(&idx);
                if is_redacted {
                    if let Some(&sub) = secret_overrides.get(&idx) {
                        out.push(sub);
                    } else {
                        missing.push(idx);
                    }
                } else {
                    out.push(slot.unwrap_or(0));
                }
            }
            for &idx in &slice.redacted_word_indices {
                if idx >= raw.len() && !missing.contains(&idx) {
                    missing.push(idx);
                }
            }
            if !missing.is_empty() {
                missing.sort_unstable();
                missing.dedup();
                return Err(format!(
                    "cannot execute replay: slice contains secret-redacted pre_state word index(es) {missing:?}; supply substitute words via --secret-override <idx=u64> (or ReplayOptions::secret_overrides), or pass --verify-only to verify SHA-256 integrity without executing"
                ));
            }
            out
        }
        (None, Some(spec)) => {
            let mut st = default_init_state(spec.state_fields());
            if !slice.redacted_word_indices.is_empty() {
                let mut missing = Vec::new();
                for &idx in &slice.redacted_word_indices {
                    if let Some(&sub) = secret_overrides.get(&idx)
                        && idx < st.len()
                    {
                        st[idx] = sub;
                    } else {
                        missing.push(idx);
                    }
                }
                if !missing.is_empty() {
                    missing.sort_unstable();
                    missing.dedup();
                    return Err(format!(
                        "cannot execute replay: slice declares secret-redacted pre_state word index(es) {missing:?}; supply substitute words via --secret-override <idx=u64> (or ReplayOptions::secret_overrides), or pass --verify-only to verify SHA-256 integrity without executing"
                    ));
                }
            }
            st
        }
        (None, None) => {
            return Err(
                "replay slice with events requires 'pre_state' (or a spec to derive initial state)"
                    .to_string(),
            );
        }
    };

    if let Some(spec) = effective_spec {
        validate_state_domain(&spec.lowered, &resolved).map_err(|e| {
            format!(
                "replay slice pre_state failed domain validation for '{}': {e}",
                spec.name()
            )
        })?;
    }
    Ok(resolved)
}

fn resolve_replay_event_args(
    event_idx: usize,
    ev: &ReplayEvent,
    arg_secret_overrides: &BTreeMap<(usize, usize), u64>,
) -> Result<[u64; 3], String> {
    let mut out = [0u64; 3];
    let mut missing = Vec::new();
    for (arg_idx, slot) in ev.args.iter().enumerate() {
        let is_redacted = slot.is_none() || ev.redacted_arg_indices.contains(&arg_idx);
        if is_redacted {
            if let Some(&sub) = arg_secret_overrides.get(&(event_idx, arg_idx)) {
                out[arg_idx] = sub;
            } else {
                missing.push(arg_idx);
            }
        } else {
            out[arg_idx] = slot.unwrap_or(0);
        }
    }
    for &arg_idx in &ev.redacted_arg_indices {
        if arg_idx >= 3 && !missing.contains(&arg_idx) {
            missing.push(arg_idx);
        }
    }
    if !missing.is_empty() {
        missing.sort_unstable();
        missing.dedup();
        return Err(format!(
            "cannot execute replay: event #{event_idx} contains secret-redacted arg index(es) {missing:?}; supply substitute values via --secret-override arg:{event_idx}:<arg_idx>=<u64> (or ReplayOptions::arg_secret_overrides), or pass --verify-only to verify SHA-256 integrity without executing"
        ));
    }
    Ok(out)
}

fn opt_state_matches(expected: &[Option<u64>], actual: &[u64]) -> bool {
    expected.len() == actual.len()
        && expected
            .iter()
            .zip(actual)
            .all(|(exp, act)| exp.is_none_or(|v| v == *act))
}

fn parse_opt_u64_value(val: &JsonValue, ctx: &str) -> Result<Option<u64>, String> {
    if let Some(n) = val.as_u64() {
        return Ok(Some(n));
    }
    if let Some(s) = val.as_str()
        && is_redacted_marker(s)
    {
        return Ok(None);
    }
    Err(format!(
        "{ctx} must be u64 or a redaction marker ([REDACTED] / [REDACTED_SECRET])"
    ))
}

fn parse_opt_u64_array(arr: &[JsonValue]) -> Result<Vec<Option<u64>>, String> {
    arr.iter()
        .enumerate()
        .map(|(i, v)| parse_opt_u64_value(v, &format!("state array entry [{i}]")))
        .collect()
}

fn parse_usize_array(val: &JsonValue, field: &str) -> Result<Vec<usize>, String> {
    let arr = val
        .as_array()
        .ok_or_else(|| format!("replay slice '{field}' must be an array of indices"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let n = item
            .as_u64()
            .ok_or_else(|| format!("replay slice '{field}[{i}]' must be a non-negative integer"))?;
        let idx = usize::try_from(n)
            .map_err(|_| format!("replay slice '{field}[{i}]' ({n}) exceeds usize::MAX"))?;
        out.push(idx);
    }
    Ok(out)
}

fn parse_effect_record(val: &JsonValue) -> Result<EffectRecord, String> {
    // Prefer `wrela-serve`'s exact `CapturedEffect.raw` object when present.
    let src = val
        .get("raw")
        .filter(|r| r.as_object().is_some())
        .unwrap_or(val);
    let tag = src
        .get("tag")
        .and_then(JsonValue::as_u64)
        .ok_or_else(|| "effect record missing u64 'tag'".to_string())?;
    let (arg0, arg1, arg2) = if let Some(arr) = src.get("args").and_then(JsonValue::as_array) {
        (
            arr.first().and_then(JsonValue::as_u64).unwrap_or(0),
            arr.get(1).and_then(JsonValue::as_u64).unwrap_or(0),
            arr.get(2).and_then(JsonValue::as_u64).unwrap_or(0),
        )
    } else {
        (
            src.get("arg0").and_then(JsonValue::as_u64).unwrap_or(0),
            src.get("arg1").and_then(JsonValue::as_u64).unwrap_or(0),
            src.get("arg2").and_then(JsonValue::as_u64).unwrap_or(0),
        )
    };
    Ok(EffectRecord {
        tag,
        arg0,
        arg1,
        arg2,
    })
}

fn effect_to_json(eff: EffectRecord) -> JsonValue {
    JsonValue::object(vec![
        ("tag", JsonValue::Uint(eff.tag)),
        ("arg0", JsonValue::Uint(eff.arg0)),
        ("arg1", JsonValue::Uint(eff.arg1)),
        ("arg2", JsonValue::Uint(eff.arg2)),
    ])
}

fn set_json_verified(val: JsonValue, verified: bool) -> JsonValue {
    match val {
        JsonValue::Object(mut entries) => {
            if let Some((_, v)) = entries.iter_mut().find(|(k, _)| k == "verified") {
                *v = JsonValue::Bool(verified);
            } else {
                entries.push(("verified".to_string(), JsonValue::Bool(verified)));
            }
            JsonValue::Object(entries)
        }
        other => other,
    }
}

fn derive_fallback_entropy_seed(slice_digest: Digest, behavior_id: BehaviorId) -> u64 {
    let mut h = Hasher::new();
    h.update_domain("wrela.obs.replay.seed.v1");
    h.update_len_prefixed(slice_digest.as_bytes());
    h.update_len_prefixed(behavior_id.as_bytes());
    let dig = h.finalize();
    let b = dig.as_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

fn entropy_param_indices(spec: &CheckedSpec, cmd_id: u64) -> Vec<usize> {
    let Some(hm) = spec.handlers().iter().find(|h| h.cmd_id == cmd_id) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in &spec.ast.items {
        if let TopItem::Machine(m) = item {
            for h in &m.handlers {
                if h.name.node == hm.name
                    || hm
                        .name
                        .rsplit_once('.')
                        .is_some_and(|(_, leaf)| leaf == h.name.node)
                {
                    for (idx, p) in h.params.iter().enumerate() {
                        if matches!(p.ty.node, wrela_spec::TypeExpr::Entropy) {
                            out.push(idx);
                        }
                    }
                }
            }
        }
    }
    out
}
