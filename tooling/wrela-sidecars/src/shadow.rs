//! Native zero-side-effect production shadow specs (`--shadow`, `ShadowRuntime`).
//!
//! Runs 1 primary verified binary alongside N verified shadow binaries (competing `.wrela`
//! specs or competing verified CAS receipts via `--shadow <spec>` or `--shadow <spec>@<receipt_id>`)
//! on the EXACT SAME live event stream:
//! - Primary and every shadow own strictly disjoint state vectors (`Vec<u64>` per instance,
//!   never sharing mutable state, WAL files, effect logs, or external adapters).
//! - Every shadow runs in zero-capability **`CAPTURE_ONLY`** mode: executes its real verified
//!   RV64 binary via `run_verified_binary` producing `(status, reply, post_state, Vec<EffectRecord>)`,
//!   while **ZERO** shadow effects ever write to external sinks, TCP sockets, adapters, or WAL.
//! - Computes rich semantic `ShadowDiffRecord`s across decision, reply, ordered `EffectRecord`
//!   sequences, structured post-state divergence (with Core #3 `secret` fields scrubbed BEFORE
//!   serialization), latency microseconds, `CostVec`/`CostBound` headroom, and optional `[CRITIC]`
//!   scores.

use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, Sender, SyncSender, TrySendError};
use std::thread::{self, JoinHandle};
use std::time::Instant;

use wrela_admit::cas::CasStore;
use wrela_admit::elf::{
    EffectRecord, ElfMode, Rv64ElfProfile, VerifiedRunOutput, run_ext_machine_qemu,
    run_verified_binary_for_profile,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_spec::{
    BehaviorId, CheckedSpec, CostBound, CostVec, DeployId, Digest, LoweredSpec, StateFieldMeta,
};

use wrela_serve_core::{OpaqueSecretBlob, PublicOutSlice, REDACTED_SECRET_MARKER, ServeRunRegions};

use crate::domain::{
    PersistedShadowState, SecretScrubber, admit_to_spec_cost_bound, admit_to_spec_cost_vec,
    admit_to_spec_digest, default_init_state, extract_durable_words,
    reconstruct_state_from_durable, validate_state_domain_with_scrubber,
};
use crate::telemetry::{CostHeadroom, HandlerOutcomeKind, unix_now_secs};

/// Mode tag stamped onto every shadow manifest and diff record.
pub const SHADOW_CAPTURE_ONLY_MODE: &str = "CAPTURE_ONLY";

/// Bounded async shadow queue capacity preventing shadow execution from ever stalling primary.
pub const SHADOW_QUEUE_CAPACITY: usize = 256;

/// Parsed `--shadow <spec_path>` or `--shadow <spec_path>@<receipt_id>` CLI argument.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowArg {
    pub spec_path: PathBuf,
    pub receipt_id: Option<Digest>,
}

impl ShadowArg {
    /// Parses `<spec_path>` or `<spec_path>@<64-hex-receipt_id>`.
    pub fn parse(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err("--shadow argument must not be empty".to_string());
        }
        let last_sep = trimmed.rfind(['/', '\\']);
        let at_pos = trimmed.rfind('@');
        if let Some(at) = at_pos
            && last_sep.is_none_or(|sep| at > sep)
        {
            let spec_part = &trimmed[..at];
            let receipt_part = &trimmed[at + 1..];
            if spec_part.is_empty() {
                return Err(format!("--shadow '{raw}' is missing spec path before '@'"));
            }
            let digest = Digest::from_hex(receipt_part).map_err(|e| {
                format!("invalid receipt_id '{receipt_part}' in --shadow '{raw}': {e}")
            })?;
            return Ok(Self {
                spec_path: PathBuf::from(spec_part),
                receipt_id: Some(digest),
            });
        }
        Ok(Self {
            spec_path: PathBuf::from(trimmed),
            receipt_id: None,
        })
    }
}

/// Configuration describing one verified shadow binary to attach to `ServeRuntime` / `ShadowRuntime`.
#[derive(Debug, Clone)]
pub struct ShadowTarget {
    pub id: Option<String>,
    pub checked: CheckedSpec,
    pub receipt_id: Option<Digest>,
    pub init_state: Option<Vec<u64>>,
    pub source_text: Option<String>,
    pub secret_scrubber: SecretScrubber,
    pub allow_budget_mismatch: bool,
}

impl ShadowTarget {
    pub fn new(checked: CheckedSpec) -> Self {
        Self {
            id: None,
            checked,
            receipt_id: None,
            init_state: None,
            source_text: None,
            secret_scrubber: SecretScrubber::new(),
            allow_budget_mismatch: false,
        }
    }

    pub fn with_id(mut self, id: impl Into<String>) -> Self {
        self.id = Some(id.into());
        self
    }

    pub fn with_receipt_id(mut self, receipt_id: Digest) -> Self {
        self.receipt_id = Some(receipt_id);
        self
    }

    pub fn with_init_state(mut self, init_state: Vec<u64>) -> Self {
        self.init_state = Some(init_state);
        self
    }

    pub fn with_source(mut self, source: impl Into<String>) -> Self {
        self.source_text = Some(source.into());
        self
    }

    pub fn with_secret_scrubber(mut self, scrubber: SecretScrubber) -> Self {
        self.secret_scrubber = scrubber;
        self
    }

    pub fn with_allow_budget_mismatch(mut self, allow: bool) -> Self {
        self.allow_budget_mismatch = allow;
        self
    }
}

/// Read-only context passed to an optional `[CRITIC]` evaluator comparing Primary vs. Shadow.
#[derive(Debug, Clone)]
pub struct CriticContext<'a> {
    pub role: &'a str,
    pub handler_name: &'a str,
    pub cmd: u64,
    pub decision: &'a str,
    pub status: u64,
    pub reply: u64,
    pub effect_count: usize,
    pub latency_us: u64,
    pub cost_vec: CostVec,
    pub cost_bound_steps: u64,
}

/// Optional `[CRITIC]` scorer producing integer quality scores for Primary vs. Shadow events.
pub trait ShadowCritic: Send {
    fn score(&self, ctx: &CriticContext<'_>) -> i64;
}

/// Closure wrapper implementing `ShadowCritic`.
pub struct FnCritic<F>(pub F);

impl<F> ShadowCritic for FnCritic<F>
where
    F: Fn(&CriticContext<'_>) -> i64 + Send,
{
    fn score(&self, ctx: &CriticContext<'_>) -> i64 {
        (self.0)(ctx)
    }
}

/// Structured `[CRITIC]` score comparison between Primary and a Shadow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CriticComparison {
    pub primary_score: i64,
    pub shadow_score: i64,
    pub delta: i64,
}

impl CriticComparison {
    pub const fn new(primary_score: i64, shadow_score: i64) -> Self {
        Self {
            primary_score,
            shadow_score,
            delta: shadow_score.saturating_sub(primary_score),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("primary_score", JsonValue::Int(self.primary_score)),
            ("shadow_score", JsonValue::Int(self.shadow_score)),
            ("delta", JsonValue::Int(self.delta)),
        ])
    }
}

/// One captured outbound effect record (raw RV64 `EffectRecord` + resolved port name/args).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedEffect {
    pub index: usize,
    pub tag: u64,
    pub port: String,
    pub args: Vec<u64>,
    pub raw: EffectRecord,
}

impl CapturedEffect {
    pub fn to_json(&self) -> JsonValue {
        self.to_json_scrubbed(&SecretScrubber::new())
    }

    pub fn to_json_scrubbed(&self, scrubber: &SecretScrubber) -> JsonValue {
        let scrubbed_raw_arg = |idx: usize, val: u64| {
            if scrubber.is_secret_effect_arg(&self.port, idx) {
                JsonValue::from(REDACTED_SECRET_MARKER)
            } else {
                JsonValue::Uint(val)
            }
        };
        JsonValue::object(vec![
            ("index", JsonValue::from(self.index)),
            ("tag", JsonValue::Uint(self.tag)),
            ("port", JsonValue::from(self.port.as_str())),
            ("args", scrubber.scrub_effect_args(&self.port, &self.args)),
            (
                "raw",
                JsonValue::object(vec![
                    ("tag", JsonValue::Uint(self.raw.tag)),
                    ("arg0", scrubbed_raw_arg(0, self.raw.arg0)),
                    ("arg1", scrubbed_raw_arg(1, self.raw.arg1)),
                    ("arg2", scrubbed_raw_arg(2, self.raw.arg2)),
                ]),
            ),
        ])
    }
}

/// Ordered `EffectRecord` list comparison between Primary and Shadow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectSequenceDiff {
    pub diverged: bool,
    pub primary_effects: Vec<CapturedEffect>,
    pub shadow_effects: Vec<CapturedEffect>,
    pub first_mismatch_index: Option<usize>,
    pub reason: Option<String>,
}

impl EffectSequenceDiff {
    pub fn compare(primary: Vec<CapturedEffect>, shadow: Vec<CapturedEffect>) -> Self {
        Self::compare_scrubbed(primary, shadow, &SecretScrubber::new())
    }

    pub fn compare_scrubbed(
        primary: Vec<CapturedEffect>,
        shadow: Vec<CapturedEffect>,
        scrubber: &SecretScrubber,
    ) -> Self {
        let min_len = primary.len().min(shadow.len());
        for idx in 0..min_len {
            let p = &primary[idx];
            let s = &shadow[idx];
            let port_or_tag_diff =
                p.port != s.port || p.tag != s.tag || p.args.len() != s.args.len();
            let public_arg_diff = p
                .args
                .iter()
                .zip(s.args.iter())
                .enumerate()
                .any(|(aidx, (pa, sa))| !scrubber.is_secret_effect_arg(&p.port, aidx) && pa != sa);
            if port_or_tag_diff || public_arg_diff {
                let p_args_str = scrubber.scrub_effect_args_strings(&p.port, &p.args);
                let s_args_str = scrubber.scrub_effect_args_strings(&s.port, &s.args);
                return Self {
                    diverged: true,
                    reason: Some(format!(
                        "effect #{idx} mismatch: primary={}([{}]) vs shadow={}([{}])",
                        p.port,
                        p_args_str.join(", "),
                        s.port,
                        s_args_str.join(", ")
                    )),
                    primary_effects: primary,
                    shadow_effects: shadow,
                    first_mismatch_index: Some(idx),
                };
            }
        }
        if primary.len() != shadow.len() {
            return Self {
                diverged: true,
                reason: Some(format!(
                    "effect count mismatch: primary={} vs shadow={}",
                    primary.len(),
                    shadow.len()
                )),
                primary_effects: primary,
                shadow_effects: shadow,
                first_mismatch_index: Some(min_len),
            };
        }
        Self {
            diverged: false,
            primary_effects: primary,
            shadow_effects: shadow,
            first_mismatch_index: None,
            reason: None,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        self.to_json_scrubbed(&SecretScrubber::new())
    }

    pub fn to_json_scrubbed(&self, scrubber: &SecretScrubber) -> JsonValue {
        JsonValue::object(vec![
            ("diverged", JsonValue::Bool(self.diverged)),
            (
                "first_mismatch_index",
                match self.first_mismatch_index {
                    Some(i) => JsonValue::from(i),
                    None => JsonValue::Null,
                },
            ),
            (
                "reason",
                match &self.reason {
                    Some(r) => JsonValue::from(r.as_str()),
                    None => JsonValue::Null,
                },
            ),
            (
                "primary_effects",
                JsonValue::Array(
                    self.primary_effects
                        .iter()
                        .map(|e| e.to_json_scrubbed(scrubber))
                        .collect(),
                ),
            ),
            (
                "shadow_effects",
                JsonValue::Array(
                    self.shadow_effects
                        .iter()
                        .map(|e| e.to_json_scrubbed(scrubber))
                        .collect(),
                ),
            ),
        ])
    }
}

/// One word entry in structured post-state comparison.
///
/// Whenever `redacted == true`, BOTH `primary_value` and `shadow_value` are strictly `None`,
/// serialize to `"[REDACTED_SECRET]"`, and `"diverged"` serializes to `null` (emitted
/// unconditionally for every secret word index regardless of equality so zero bits of secret
/// equality are ever leaked!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateWordDiff {
    pub word_index: usize,
    pub field_name: Option<String>,
    pub redacted: bool,
    pub primary_value: Option<u64>,
    pub shadow_value: Option<u64>,
}

impl StateWordDiff {
    pub fn to_json(&self) -> JsonValue {
        let (diverged_val, p_val, s_val) = if self.redacted {
            (
                JsonValue::Null,
                JsonValue::from(REDACTED_SECRET_MARKER),
                JsonValue::from(REDACTED_SECRET_MARKER),
            )
        } else {
            (
                JsonValue::Bool(true),
                match self.primary_value {
                    Some(v) => JsonValue::Uint(v),
                    None => JsonValue::Null,
                },
                match self.shadow_value {
                    Some(v) => JsonValue::Uint(v),
                    None => JsonValue::Null,
                },
            )
        };
        JsonValue::object(vec![
            ("word_index", JsonValue::from(self.word_index)),
            (
                "field",
                match &self.field_name {
                    Some(f) => JsonValue::from(f.as_str()),
                    None => JsonValue::Null,
                },
            ),
            ("redacted", JsonValue::Bool(self.redacted)),
            ("diverged", diverged_val),
            ("primary", p_val),
            ("shadow", s_val),
        ])
    }
}

/// Semantic comparison emitted for every `(event, shadow)` pair.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowDiffRecord {
    pub schema_version: u64,
    pub run_id: String,
    pub event_seq: u64,
    pub timestamp_unix_secs: u64,
    pub handler: String,
    pub cmd: u64,
    pub primary_behavior_id: BehaviorId,
    pub primary_deploy_id: DeployId,
    pub primary_receipt_id: Digest,
    pub shadow_id: String,
    pub shadow_behavior_id: BehaviorId,
    pub shadow_deploy_id: DeployId,
    pub shadow_receipt_id: Digest,
    pub shadow_mode: String,
    pub diverged: bool,
    pub decision_diff: bool,
    pub primary_decision: String,
    pub shadow_decision: String,
    pub primary_status: u64,
    pub shadow_status: Option<u64>,
    pub reply_diff: bool,
    pub primary_reply: u64,
    pub shadow_reply: u64,
    pub effect_sequence_diff: EffectSequenceDiff,
    pub state_diff_diverged: bool,
    pub state_diff: Vec<StateWordDiff>,
    pub primary_latency_us: u64,
    pub shadow_latency_us: u64,
    pub latency_delta_us: i64,
    pub primary_headroom: CostHeadroom,
    pub shadow_headroom: CostHeadroom,
    pub critic_comparison: Option<CriticComparison>,
    pub replay_digest: Option<String>,
    pub error: Option<String>,
}

impl ShadowDiffRecord {
    pub fn to_json(&self, scrubber: &SecretScrubber) -> JsonValue {
        let reply_is_secret = scrubber.is_secret_reply(self.cmd, &self.handler);
        let p_reply_val = if reply_is_secret {
            JsonValue::from(REDACTED_SECRET_MARKER)
        } else {
            JsonValue::Uint(self.primary_reply)
        };
        let s_reply_val = if reply_is_secret {
            JsonValue::from(REDACTED_SECRET_MARKER)
        } else {
            JsonValue::Uint(self.shadow_reply)
        };
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("run_id", JsonValue::from(self.run_id.as_str())),
            ("event_seq", JsonValue::Uint(self.event_seq)),
            (
                "timestamp_unix_secs",
                JsonValue::Uint(self.timestamp_unix_secs),
            ),
            ("handler", JsonValue::from(self.handler.as_str())),
            ("cmd", JsonValue::Uint(self.cmd)),
            (
                "primary_behavior_id",
                JsonValue::Str(self.primary_behavior_id.to_hex()),
            ),
            (
                "primary_deploy_id",
                JsonValue::Str(self.primary_deploy_id.to_hex()),
            ),
            (
                "primary_receipt_id",
                JsonValue::Str(self.primary_receipt_id.to_hex()),
            ),
            ("shadow_id", JsonValue::from(self.shadow_id.as_str())),
            (
                "shadow_behavior_id",
                JsonValue::Str(self.shadow_behavior_id.to_hex()),
            ),
            (
                "shadow_deploy_id",
                JsonValue::Str(self.shadow_deploy_id.to_hex()),
            ),
            (
                "shadow_receipt_id",
                JsonValue::Str(self.shadow_receipt_id.to_hex()),
            ),
            ("shadow_mode", JsonValue::from(self.shadow_mode.as_str())),
            ("diverged", JsonValue::Bool(self.diverged)),
            ("decision_diff", JsonValue::Bool(self.decision_diff)),
            (
                "primary_decision",
                JsonValue::from(self.primary_decision.as_str()),
            ),
            (
                "shadow_decision",
                JsonValue::from(self.shadow_decision.as_str()),
            ),
            ("primary_status", JsonValue::Uint(self.primary_status)),
            (
                "shadow_status",
                match self.shadow_status {
                    Some(st) => JsonValue::Uint(st),
                    None => JsonValue::Null,
                },
            ),
            (
                "reply_diff",
                JsonValue::Bool(if reply_is_secret {
                    false
                } else {
                    self.reply_diff
                }),
            ),
            ("primary_reply", p_reply_val),
            ("shadow_reply", s_reply_val),
            (
                "effect_sequence_diff",
                self.effect_sequence_diff.to_json_scrubbed(scrubber),
            ),
            (
                "state_diff_diverged",
                JsonValue::Bool(self.state_diff_diverged),
            ),
            (
                "state_diff",
                JsonValue::Array(self.state_diff.iter().map(StateWordDiff::to_json).collect()),
            ),
            (
                "latency_us",
                JsonValue::object(vec![
                    ("primary", JsonValue::Uint(self.primary_latency_us)),
                    ("shadow", JsonValue::Uint(self.shadow_latency_us)),
                    ("delta", JsonValue::Int(self.latency_delta_us)),
                ]),
            ),
            ("primary_cost_headroom", self.primary_headroom.to_json()),
            ("shadow_cost_headroom", self.shadow_headroom.to_json()),
            (
                "critic",
                match &self.critic_comparison {
                    Some(c) => c.to_json(),
                    None => JsonValue::Null,
                },
            ),
            (
                "replay_digest",
                match &self.replay_digest {
                    Some(d) => JsonValue::Str(d.clone()),
                    None => JsonValue::Null,
                },
            ),
            (
                "error",
                match &self.error {
                    Some(e) => JsonValue::from(e.as_str()),
                    None => JsonValue::Null,
                },
            ),
        ])
    }
}

/// Summary statistics for one `CAPTURE_ONLY` shadow instance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowInstanceSummary {
    pub shadow_id: String,
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub receipt_id: Digest,
    pub bin_digest: Digest,
    pub capture_only: bool,
    pub total_events: u64,
    pub divergent_events: u64,
    pub decision_diffs: u64,
    pub reply_diffs: u64,
    pub effect_diffs: u64,
    pub state_diffs: u64,
    pub captured_effects_total: u64,
    /// Guaranteed zero by construction: shadows NEVER dispatch external effects or WAL writes.
    pub external_effects_dispatched: u64,
}

impl ShadowInstanceSummary {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("shadow_id", JsonValue::from(self.shadow_id.as_str())),
            ("spec", JsonValue::from(self.spec_name.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("deploy_id", JsonValue::Str(self.deploy_id.to_hex())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            ("mode", JsonValue::from(SHADOW_CAPTURE_ONLY_MODE)),
            ("capture_only", JsonValue::Bool(self.capture_only)),
            ("total_events", JsonValue::Uint(self.total_events)),
            ("divergent_events", JsonValue::Uint(self.divergent_events)),
            ("decision_diffs", JsonValue::Uint(self.decision_diffs)),
            ("reply_diffs", JsonValue::Uint(self.reply_diffs)),
            ("effect_diffs", JsonValue::Uint(self.effect_diffs)),
            ("state_diffs", JsonValue::Uint(self.state_diffs)),
            (
                "captured_effects_total",
                JsonValue::Uint(self.captured_effects_total),
            ),
            (
                "external_effects_dispatched",
                JsonValue::Uint(self.external_effects_dispatched),
            ),
        ])
    }
}

/// Single verified shadow instance executing strictly in zero-capability `CAPTURE_ONLY` mode
/// with its own completely disjoint `state: Vec<u64>`.
#[derive(Clone)]
pub struct ShadowInstance {
    id: String,
    checked: CheckedSpec,
    words: Vec<u32>,
    elf_profile: Rv64ElfProfile,
    allows_zkr: bool,
    receipt_id: Digest,
    bin_digest: Digest,
    cost_bound: CostBound,
    headroom: CostHeadroom,
    /// Strictly disjoint shadow state buffer — NEVER shared with primary or any other shadow!
    state: Vec<u64>,
    scrubber: SecretScrubber,
    total_events: u64,
    divergent_events: u64,
    decision_diffs: u64,
    reply_diffs: u64,
    effect_diffs: u64,
    state_diffs: u64,
    captured_effects_total: u64,
}

impl ShadowInstance {
    pub fn load(
        default_idx: usize,
        target: ShadowTarget,
        cas: &CasStore,
        kernel_id: CoreKernelId,
    ) -> Result<Self, String> {
        Self::load_with_repo_root(default_idx, target, cas, kernel_id, None)
    }

    pub fn load_with_repo_root(
        default_idx: usize,
        target: ShadowTarget,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        repo_root: Option<&std::path::Path>,
    ) -> Result<Self, String> {
        if matches!(target.checked.lowered, LoweredSpec::Pure(_)) {
            return Err(format!(
                "shadow spec '{}' must be a stateful `machine` or `compose`, not a pure `spec`",
                target.checked.name()
            ));
        }
        let verified = cas
            .resolve_verified_app_binary(
                wrela_admit::sha256::BehaviorId::new(wrela_admit::sha256::Digest::from_bytes(
                    *target.checked.behavior_id.digest().as_bytes(),
                )),
                target
                    .receipt_id
                    .map(|d| wrela_admit::sha256::Digest::from_bytes(*d.as_bytes())),
                kernel_id,
                repo_root,
            )
            .map_err(|e| {
                format!(
                    "failed to load verified shadow binary for '{}': {e}",
                    target.checked.name()
                )
            })?;

        let expected_deploy_id = wrela_admit::sha256::DeployId::new(
            wrela_admit::sha256::Digest::from_bytes(*target.checked.deploy_id.digest().as_bytes()),
        );
        if !target.allow_budget_mismatch
            && verified.receipt.body.deploy_id != Some(expected_deploy_id)
        {
            return Err(format!(
                "shadow receipt {} deploy_id ({:?}) does not match shadow spec '{}' deploy_id ({}); re-admit or allow budget mismatch",
                verified.receipt.receipt_id,
                verified.receipt.body.deploy_id.map(|d| d.to_hex()),
                target.checked.name(),
                target.checked.deploy_id
            ));
        }

        let mut scrubber = target.secret_scrubber;
        scrubber.add_from_checked_spec(&target.checked, None);

        let fields = target.checked.state_fields();
        let state_word_count = target.checked.lowered.state_word_count();
        let state = match target.init_state {
            Some(v) => {
                if v.len() != state_word_count {
                    return Err(format!(
                        "shadow '{}' init_state length ({}) does not match state_word_count ({state_word_count})",
                        target.checked.name(),
                        v.len()
                    ));
                }
                v
            }
            None => default_init_state(fields),
        };
        validate_state_domain_with_scrubber(&target.checked.lowered, &state, &scrubber)?;

        let headroom = CostHeadroom::compute(
            admit_to_spec_cost_vec(verified.receipt.body.representative_cost),
            admit_to_spec_cost_bound(verified.receipt.body.cost_bound),
            target.checked.representative_n(),
            target.checked.budget_expr(),
        );

        let id = target
            .id
            .unwrap_or_else(|| format!("shadow_{default_idx}_{}", target.checked.name()));

        let allows_zkr = verified.target.allows_zkr();
        let receipt_id = admit_to_spec_digest(verified.receipt.receipt_id);
        let bin_digest = admit_to_spec_digest(verified.receipt.body.artifact_sha256);
        let cost_bound = admit_to_spec_cost_bound(verified.receipt.body.cost_bound);
        let (elf_profile, words) = verified
            .into_rv64_parts()
            .map_err(|e| format!("shadow target '{id}' is not RV64: {e}"))?;

        Ok(Self {
            id,
            checked: target.checked,
            words,
            elf_profile,
            allows_zkr,
            receipt_id,
            bin_digest,
            cost_bound,
            headroom,
            state,
            scrubber,
            total_events: 0,
            divergent_events: 0,
            decision_diffs: 0,
            reply_diffs: 0,
            effect_diffs: 0,
            state_diffs: 0,
            captured_effects_total: 0,
        })
    }

    pub fn id(&self) -> &str {
        &self.id
    }

    pub fn behavior_id(&self) -> BehaviorId {
        self.checked.behavior_id
    }

    pub fn state(&self) -> &[u64] {
        &self.state
    }

    pub fn state_fields(&self) -> &[StateFieldMeta] {
        self.checked.state_fields()
    }

    pub fn durable_words(&self) -> Vec<u64> {
        let masked: Vec<u64> = self
            .state
            .iter()
            .enumerate()
            .map(|(i, &w)| {
                if self.scrubber.is_secret_word(i) {
                    0
                } else {
                    w
                }
            })
            .collect();
        extract_durable_words(&masked, self.checked.state_fields())
    }

    pub fn restore_durable_state(&mut self, durable_words: &[u64]) -> Result<(), String> {
        let restored = reconstruct_state_from_durable(durable_words, self.checked.state_fields())?;
        validate_state_domain_with_scrubber(&self.checked.lowered, &restored, &self.scrubber)?;
        self.state = restored;
        Ok(())
    }

    pub fn try_sync_state_from_primary(&mut self, primary_state: &[u64]) {
        if primary_state.len() == self.checked.lowered.state_word_count()
            && validate_state_domain_with_scrubber(
                &self.checked.lowered,
                primary_state,
                &self.scrubber,
            )
            .is_ok()
        {
            self.state = primary_state.to_vec();
        }
    }

    pub(crate) fn apply_mirror_update(&mut self, mirror: ShadowInstanceMirror) {
        self.state = mirror.state;
        self.total_events = mirror.total_events;
        self.divergent_events = mirror.divergent_events;
        self.decision_diffs = mirror.decision_diffs;
        self.reply_diffs = mirror.reply_diffs;
        self.effect_diffs = mirror.effect_diffs;
        self.state_diffs = mirror.state_diffs;
        self.captured_effects_total = mirror.captured_effects_total;
    }

    pub(crate) fn to_mirror(&self) -> ShadowInstanceMirror {
        ShadowInstanceMirror {
            id: self.id.clone(),
            state: self.state.clone(),
            total_events: self.total_events,
            divergent_events: self.divergent_events,
            decision_diffs: self.decision_diffs,
            reply_diffs: self.reply_diffs,
            effect_diffs: self.effect_diffs,
            state_diffs: self.state_diffs,
            captured_effects_total: self.captured_effects_total,
        }
    }

    pub fn scrubber(&self) -> &SecretScrubber {
        &self.scrubber
    }

    pub fn manifest_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("shadow_id", JsonValue::from(self.id.as_str())),
            ("spec", JsonValue::from(self.checked.name())),
            (
                "behavior_id",
                JsonValue::Str(self.checked.behavior_id.to_hex()),
            ),
            ("deploy_id", JsonValue::Str(self.checked.deploy_id.to_hex())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            ("mode", JsonValue::from(SHADOW_CAPTURE_ONLY_MODE)),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
            ("cost_headroom", self.headroom.to_json()),
        ])
    }

    pub fn summary(&self) -> ShadowInstanceSummary {
        ShadowInstanceSummary {
            shadow_id: self.id.clone(),
            spec_name: self.checked.name().to_string(),
            behavior_id: self.checked.behavior_id,
            deploy_id: self.checked.deploy_id,
            receipt_id: self.receipt_id,
            bin_digest: self.bin_digest,
            capture_only: true,
            total_events: self.total_events,
            divergent_events: self.divergent_events,
            decision_diffs: self.decision_diffs,
            reply_diffs: self.reply_diffs,
            effect_diffs: self.effect_diffs,
            state_diffs: self.state_diffs,
            captured_effects_total: self.captured_effects_total,
            external_effects_dispatched: 0,
        }
    }

    fn resolve_cmd_for_shadow(&self, handler_name: Option<&str>, primary_cmd: u64) -> u64 {
        if let Some(name) = handler_name
            && let Some(h) = self.checked.handlers().iter().find(|h| h.name == name)
        {
            return h.cmd_id;
        }
        primary_cmd
    }

    fn field_name_at_word(&self, word_idx: usize) -> Option<String> {
        for f in self.checked.state_fields() {
            if word_idx >= f.offset && word_idx < f.offset + f.word_count {
                return Some(if f.word_count == 1 {
                    f.name.clone()
                } else {
                    format!("{}[{}]", f.name, word_idx - f.offset)
                });
            }
        }
        None
    }
}

/// Snapshot of the Primary's execution for one event passed read-only into `ShadowRuntime`.
pub struct PrimaryExecutionSnapshot<'a> {
    pub run_id: &'a str,
    pub event_seq: u64,
    pub handler_name: &'a str,
    pub handler_by_name: Option<&'a str>,
    pub cmd: u64,
    pub args: [u64; 3],
    pub primary_checked: &'a CheckedSpec,
    pub primary_receipt_id: Digest,
    pub primary_decision: &'a str,
    pub primary_status: u64,
    pub primary_reply: u64,
    pub primary_post_state: &'a [u64],
    pub primary_effects: Vec<CapturedEffect>,
    pub primary_latency_us: u64,
    pub primary_headroom: CostHeadroom,
    pub primary_scrubber: &'a SecretScrubber,
}

/// Result of running all attached `CAPTURE_ONLY` shadows on one live event.
#[derive(Debug, Clone)]
pub struct ShadowStepOutput {
    pub diffs: Vec<ShadowDiffRecord>,
    pub scrubbed_outcomes: Vec<JsonValue>,
    pub any_diverged: bool,
}

/// Coordinator owning N strictly disjoint `CAPTURE_ONLY` verified shadow instances.
#[derive(Default)]
pub struct ShadowRuntime {
    instances: Vec<ShadowInstance>,
    critic: Option<Box<dyn ShadowCritic>>,
}

impl ShadowRuntime {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.instances.is_empty()
    }

    pub fn len(&self) -> usize {
        self.instances.len()
    }

    pub fn instances(&self) -> &[ShadowInstance] {
        &self.instances
    }

    pub(crate) fn apply_mirrors(&mut self, mirrors: Vec<ShadowInstanceMirror>) {
        for m in mirrors {
            if let Some(inst) = self.instances.iter_mut().find(|i| i.id == m.id) {
                inst.apply_mirror_update(m);
            }
        }
    }

    pub(crate) fn persisted_states(&self, seq: u64) -> Vec<(String, PersistedShadowState)> {
        self.instances
            .iter()
            .map(|inst| {
                (
                    inst.id.clone(),
                    PersistedShadowState {
                        behavior_id: inst.behavior_id(),
                        seq,
                        durable_words: inst.durable_words(),
                    },
                )
            })
            .collect()
    }

    pub fn set_critic(&mut self, critic: Box<dyn ShadowCritic>) {
        self.critic = Some(critic);
    }

    pub fn attach(
        &mut self,
        target: ShadowTarget,
        cas: &CasStore,
        kernel_id: CoreKernelId,
    ) -> Result<(), String> {
        let idx = self.instances.len();
        let inst = ShadowInstance::load(idx, target, cas, kernel_id)?;
        self.push_loaded_instance(inst)
    }

    pub fn attach_loaded(&mut self, inst: ShadowInstance) -> Result<(), String> {
        self.push_loaded_instance(inst)
    }

    pub(crate) fn push_loaded_instance(&mut self, inst: ShadowInstance) -> Result<(), String> {
        if self.instances.iter().any(|existing| existing.id == inst.id) {
            return Err(format!("duplicate shadow_id '{}'", inst.id));
        }
        self.instances.push(inst);
        Ok(())
    }

    pub fn manifests_json(&self) -> Vec<JsonValue> {
        self.instances
            .iter()
            .map(ShadowInstance::manifest_json)
            .collect()
    }

    pub fn summaries(&self) -> Vec<ShadowInstanceSummary> {
        self.instances.iter().map(ShadowInstance::summary).collect()
    }

    /// Executes EVERY attached shadow instance in zero-capability `CAPTURE_ONLY` mode on
    /// the exact same event, comparing against `primary` and returning structured diffs
    /// (with all Core #3 `secret` fields already scrubbed).
    pub fn run_step(&mut self, primary: &PrimaryExecutionSnapshot<'_>) -> ShadowStepOutput {
        let mut diffs = Vec::with_capacity(self.instances.len());
        let mut scrubbed_outcomes = Vec::with_capacity(self.instances.len());
        let mut any_diverged = false;
        let now_secs = unix_now_secs();

        for shadow in &mut self.instances {
            let union_scrubber = primary.primary_scrubber.merge(&shadow.scrubber);
            let shadow_cmd = shadow.resolve_cmd_for_shadow(primary.handler_by_name, primary.cmd);
            let pre_state = shadow.state.clone();
            let out_words = shadow.checked.lowered.state_word_count();
            let max_effects = shadow.checked.max_effects() as usize;

            let abi_sec = shadow.checked.secret_word_indices();
            let started = Instant::now();
            let exec_res: Result<(u64, u64, Vec<u64>, Vec<EffectRecord>), String> =
                if !abi_sec.is_empty() {
                    let pub_words = out_words.saturating_sub(abi_sec.len());
                    run_ext_machine_qemu(
                        &shadow.words,
                        &pre_state,
                        shadow_cmd,
                        primary.args,
                        pub_words,
                        abi_sec.len(),
                        max_effects,
                        None,
                        false,
                    )
                    .map_err(|e| e.to_string())
                    .and_then(|o| {
                        let regs = ServeRunRegions::new(
                            PublicOutSlice::new(o.public_out),
                            OpaqueSecretBlob::from_raw_bytes(o.secret_state_bytes),
                        );
                        let full = regs.assemble_in_base(out_words, abi_sec)?;
                        Ok((o.status, o.reply, full, o.effects))
                    })
                } else {
                    run_verified_binary_for_profile(
                        shadow.elf_profile,
                        &shadow.words,
                        &pre_state,
                        ElfMode::Machine {
                            cmd: shadow_cmd,
                            args: primary.args,
                            out_words,
                            max_effects,
                        },
                        shadow.allows_zkr,
                    )
                    .map_err(|e| e.to_string())
                    .and_then(|v| match v {
                        VerifiedRunOutput::Machine(o) => {
                            Ok((o.status, o.reply, o.post_state, o.effects))
                        }
                        VerifiedRunOutput::Pure(_) => {
                            Err("shadow binary returned Pure output in Machine mode".to_string())
                        }
                    })
                };
            let shadow_latency_us = started.elapsed().as_micros() as u64;
            shadow.total_events += 1;

            let (
                shadow_decision,
                shadow_status,
                shadow_reply,
                shadow_post_state,
                shadow_effects,
                err_opt,
            ) = match exec_res {
                Ok((status, reply, post_state, effects)) => {
                    if status != 0 {
                        let violation = if post_state != pre_state {
                            Some(format!(
                                "CONSTITUTIONAL VIOLATION: rejected shadow '{}' transition (status={status}) mutated state",
                                shadow.id
                            ))
                        } else if !effects.is_empty() {
                            Some(format!(
                                "CONSTITUTIONAL VIOLATION: rejected shadow '{}' transition (status={status}) emitted {} effect(s)",
                                shadow.id,
                                effects.len()
                            ))
                        } else {
                            None
                        };
                        (
                            "reject".to_string(),
                            Some(status),
                            0u64,
                            pre_state,
                            Vec::new(),
                            violation,
                        )
                    } else {
                        let undeclared_tag = effects.iter().find_map(|rec| {
                            if shadow
                                .checked
                                .effect_decls()
                                .iter()
                                .any(|d| d.tag == rec.tag)
                            {
                                None
                            } else {
                                Some(rec.tag)
                            }
                        });
                        let resolved = resolve_captured_effects(&shadow.checked, &effects);
                        shadow.captured_effects_total = shadow
                            .captured_effects_total
                            .saturating_add(resolved.len() as u64);
                        let violation = undeclared_tag.map(|tag| {
                                format!(
                                    "CONSTITUTIONAL VIOLATION: shadow '{}' emitted undeclared effect tag {tag}",
                                    shadow.id
                                )
                            });
                        if violation.is_none() && primary.primary_decision != "capability_denied" {
                            shadow.state = post_state.clone();
                        }
                        (
                            "ok".to_string(),
                            Some(status),
                            reply,
                            post_state,
                            resolved,
                            violation,
                        )
                    }
                }
                Err(e) => (
                    "error".to_string(),
                    None,
                    0u64,
                    pre_state,
                    Vec::new(),
                    Some(format!("shadow execution error: {e}")),
                ),
            };

            let decision_diff = primary.primary_decision != shadow_decision
                || shadow_status != Some(primary.primary_status);
            let reply_is_secret = union_scrubber.is_secret_reply(primary.cmd, primary.handler_name);
            let reply_diff = if reply_is_secret {
                false
            } else {
                primary.primary_reply != shadow_reply
            };
            let effect_sequence_diff = EffectSequenceDiff::compare_scrubbed(
                primary.primary_effects.clone(),
                shadow_effects.clone(),
                &union_scrubber,
            );
            let state_diff = compute_scrubbed_state_diff(
                primary.primary_checked,
                primary.primary_post_state,
                shadow,
                &shadow_post_state,
                &union_scrubber,
            );
            // NEVER reveal `state_diff_diverged` or `diverged` from secret word indices!
            let state_diff_diverged = state_diff.iter().any(|d| !d.redacted);
            let diverged = decision_diff
                || reply_diff
                || effect_sequence_diff.diverged
                || state_diff_diverged
                || err_opt.is_some();

            if diverged {
                any_diverged = true;
                shadow.divergent_events += 1;
            }
            if decision_diff {
                shadow.decision_diffs += 1;
            }
            if reply_diff {
                shadow.reply_diffs += 1;
            }
            if effect_sequence_diff.diverged {
                shadow.effect_diffs += 1;
            }
            if state_diff_diverged {
                shadow.state_diffs += 1;
            }

            let critic_comparison = self.critic.as_ref().map(|critic| {
                let p_ctx = CriticContext {
                    role: "primary",
                    handler_name: primary.handler_name,
                    cmd: primary.cmd,
                    decision: primary.primary_decision,
                    status: primary.primary_status,
                    reply: primary.primary_reply,
                    effect_count: primary.primary_effects.len(),
                    latency_us: primary.primary_latency_us,
                    cost_vec: primary.primary_headroom.cost_vec,
                    cost_bound_steps: primary.primary_headroom.bound_total_steps,
                };
                let s_ctx = CriticContext {
                    role: &shadow.id,
                    handler_name: primary.handler_name,
                    cmd: shadow_cmd,
                    decision: &shadow_decision,
                    status: shadow_status.unwrap_or(u64::MAX),
                    reply: shadow_reply,
                    effect_count: shadow_effects.len(),
                    latency_us: shadow_latency_us,
                    cost_vec: shadow.headroom.cost_vec,
                    cost_bound_steps: shadow.headroom.bound_total_steps,
                };
                CriticComparison::new(critic.score(&p_ctx), critic.score(&s_ctx))
            });

            let latency_delta_us = (shadow_latency_us as i128 - primary.primary_latency_us as i128)
                .clamp(i64::MIN as i128, i64::MAX as i128)
                as i64;

            let scrubbed_outcome = JsonValue::object(vec![
                ("shadow_id", JsonValue::from(shadow.id.as_str())),
                (
                    "behavior_id",
                    JsonValue::Str(shadow.checked.behavior_id.to_hex()),
                ),
                (
                    "deploy_id",
                    JsonValue::Str(shadow.checked.deploy_id.to_hex()),
                ),
                ("receipt_id", JsonValue::Str(shadow.receipt_id.to_hex())),
                ("mode", JsonValue::from(SHADOW_CAPTURE_ONLY_MODE)),
                ("decision", JsonValue::from(shadow_decision.as_str())),
                (
                    "status",
                    match shadow_status {
                        Some(st) => JsonValue::Uint(st),
                        None => JsonValue::Null,
                    },
                ),
                (
                    "reply",
                    union_scrubber.scrub_reply(shadow_cmd, primary.handler_name, shadow_reply),
                ),
                (
                    "captured_effects",
                    JsonValue::Array(
                        shadow_effects
                            .iter()
                            .map(|e| e.to_json_scrubbed(&union_scrubber))
                            .collect(),
                    ),
                ),
                ("external_effects_dispatched", JsonValue::Uint(0)),
                (
                    "post_state",
                    union_scrubber.scrub_state_slice(&shadow_post_state),
                ),
                ("diverged", JsonValue::Bool(diverged)),
            ]);
            scrubbed_outcomes.push(scrubbed_outcome);

            diffs.push(ShadowDiffRecord {
                schema_version: 1,
                run_id: primary.run_id.to_string(),
                event_seq: primary.event_seq,
                timestamp_unix_secs: now_secs,
                handler: primary.handler_name.to_string(),
                cmd: primary.cmd,
                primary_behavior_id: primary.primary_checked.behavior_id,
                primary_deploy_id: primary.primary_checked.deploy_id,
                primary_receipt_id: primary.primary_receipt_id,
                shadow_id: shadow.id.clone(),
                shadow_behavior_id: shadow.checked.behavior_id,
                shadow_deploy_id: shadow.checked.deploy_id,
                shadow_receipt_id: shadow.receipt_id,
                shadow_mode: SHADOW_CAPTURE_ONLY_MODE.to_string(),
                diverged,
                decision_diff,
                primary_decision: primary.primary_decision.to_string(),
                shadow_decision,
                primary_status: primary.primary_status,
                shadow_status,
                reply_diff,
                primary_reply: primary.primary_reply,
                shadow_reply,
                effect_sequence_diff,
                state_diff_diverged,
                state_diff,
                primary_latency_us: primary.primary_latency_us,
                shadow_latency_us,
                latency_delta_us,
                primary_headroom: primary.primary_headroom,
                shadow_headroom: shadow.headroom,
                critic_comparison,
                replay_digest: None,
                error: err_opt,
            });
        }

        ShadowStepOutput {
            diffs,
            scrubbed_outcomes,
            any_diverged,
        }
    }
}

/// Owned snapshot of one primary event dispatched asynchronously to the bounded shadow worker.
pub(crate) struct OwnedShadowStepJob {
    pub run_id: String,
    pub event_seq: u64,
    pub handler_name: String,
    pub handler_by_name: Option<String>,
    pub handler_arity: usize,
    pub cmd: u64,
    pub args: [u64; 3],
    pub explicit_entropy_seed: Option<u64>,
    pub primary_checked: Arc<CheckedSpec>,
    pub primary_receipt_id: Digest,
    pub primary_decision: String,
    pub primary_status: u64,
    pub primary_reply: u64,
    pub primary_durable_seq: u64,
    pub primary_pre_state: Vec<u64>,
    pub primary_post_state: Vec<u64>,
    pub primary_effects: Vec<CapturedEffect>,
    pub primary_latency_us: u64,
    pub primary_headroom: CostHeadroom,
    pub primary_scrubber: SecretScrubber,
    pub outcome_kind: HandlerOutcomeKind,
}

#[derive(Debug, Clone)]
pub(crate) struct ShadowInstanceMirror {
    pub id: String,
    pub state: Vec<u64>,
    pub total_events: u64,
    pub divergent_events: u64,
    pub decision_diffs: u64,
    pub reply_diffs: u64,
    pub effect_diffs: u64,
    pub state_diffs: u64,
    pub captured_effects_total: u64,
}

pub(crate) struct CompletedShadowJob {
    pub job: OwnedShadowStepJob,
    pub output: ShadowStepOutput,
    pub mirrors: Vec<ShadowInstanceMirror>,
}

enum ShadowWorkerCommand {
    Step(Box<OwnedShadowStepJob>),
    Attach(Box<ShadowInstance>),
    SetCritic(Box<dyn ShadowCritic>),
    Flush(Sender<Vec<ShadowInstanceMirror>>),
    Shutdown,
}

/// Bounded background worker executing `CAPTURE_ONLY` shadows off the primary critical path.
pub(crate) struct AsyncShadowWorker {
    cmd_tx: SyncSender<ShadowWorkerCommand>,
    done_rx: Receiver<CompletedShadowJob>,
    dropped_events: Arc<AtomicU64>,
    join_handle: Option<JoinHandle<()>>,
}

impl AsyncShadowWorker {
    pub(crate) fn spawn(initial_instances: Vec<ShadowInstance>, queue_capacity: usize) -> Self {
        let cap = queue_capacity.max(1);
        let (cmd_tx, cmd_rx) = mpsc::sync_channel::<ShadowWorkerCommand>(cap);
        let (done_tx, done_rx) = mpsc::channel::<CompletedShadowJob>();
        let dropped_events = Arc::new(AtomicU64::new(0));

        let handle = thread::spawn(move || {
            let mut runtime = ShadowRuntime {
                instances: initial_instances,
                critic: None,
            };
            while let Ok(cmd) = cmd_rx.recv() {
                match cmd {
                    ShadowWorkerCommand::Step(job) => {
                        let snap = PrimaryExecutionSnapshot {
                            run_id: &job.run_id,
                            event_seq: job.event_seq,
                            handler_name: &job.handler_name,
                            handler_by_name: job.handler_by_name.as_deref(),
                            cmd: job.cmd,
                            args: job.args,
                            primary_checked: &job.primary_checked,
                            primary_receipt_id: job.primary_receipt_id,
                            primary_decision: &job.primary_decision,
                            primary_status: job.primary_status,
                            primary_reply: job.primary_reply,
                            primary_post_state: &job.primary_post_state,
                            primary_effects: job.primary_effects.clone(),
                            primary_latency_us: job.primary_latency_us,
                            primary_headroom: job.primary_headroom,
                            primary_scrubber: &job.primary_scrubber,
                        };
                        let output = runtime.run_step(&snap);
                        let mirrors: Vec<ShadowInstanceMirror> = runtime
                            .instances
                            .iter()
                            .map(ShadowInstance::to_mirror)
                            .collect();
                        let _ = done_tx.send(CompletedShadowJob {
                            job: *job,
                            output,
                            mirrors,
                        });
                    }
                    ShadowWorkerCommand::Attach(inst) => {
                        let _ = runtime.push_loaded_instance(*inst);
                    }
                    ShadowWorkerCommand::SetCritic(critic) => {
                        runtime.set_critic(critic);
                    }
                    ShadowWorkerCommand::Flush(ack_tx) => {
                        let mirrors: Vec<ShadowInstanceMirror> = runtime
                            .instances
                            .iter()
                            .map(ShadowInstance::to_mirror)
                            .collect();
                        let _ = ack_tx.send(mirrors);
                    }
                    ShadowWorkerCommand::Shutdown => break,
                }
            }
        });

        Self {
            cmd_tx,
            done_rx,
            dropped_events,
            join_handle: Some(handle),
        }
    }

    /// Enqueues a shadow job WITHOUT blocking the primary request path; increments
    /// `dropped_events` if the bounded queue is full.
    pub(crate) fn try_enqueue(&self, job: OwnedShadowStepJob) -> bool {
        match self
            .cmd_tx
            .try_send(ShadowWorkerCommand::Step(Box::new(job)))
        {
            Ok(()) => true,
            Err(TrySendError::Full(_)) | Err(TrySendError::Disconnected(_)) => {
                self.dropped_events.fetch_add(1, Ordering::Relaxed);
                false
            }
        }
    }

    pub(crate) fn dropped_events(&self) -> u64 {
        self.dropped_events.load(Ordering::Relaxed)
    }

    pub(crate) fn attach_instance(&self, inst: ShadowInstance) {
        let _ = self
            .cmd_tx
            .send(ShadowWorkerCommand::Attach(Box::new(inst)));
    }

    pub(crate) fn set_critic(&self, critic: Box<dyn ShadowCritic>) {
        let _ = self.cmd_tx.send(ShadowWorkerCommand::SetCritic(critic));
    }

    pub(crate) fn drain_ready(&self) -> Vec<CompletedShadowJob> {
        let mut out = Vec::new();
        while let Ok(item) = self.done_rx.try_recv() {
            out.push(item);
        }
        out
    }

    /// Waits deterministically for all previously enqueued shadow jobs to finish and returns
    /// every completed batch plus the latest shadow instance mirrors.
    pub(crate) fn flush(&self) -> (Vec<CompletedShadowJob>, Vec<ShadowInstanceMirror>) {
        let (ack_tx, ack_rx) = mpsc::channel();
        let _ = self.cmd_tx.send(ShadowWorkerCommand::Flush(ack_tx));
        let mirrors = ack_rx.recv().unwrap_or_default();
        let completed = self.drain_ready();
        (completed, mirrors)
    }
}

impl Drop for AsyncShadowWorker {
    fn drop(&mut self) {
        let _ = self.cmd_tx.send(ShadowWorkerCommand::Shutdown);
        if let Some(handle) = self.join_handle.take() {
            let _ = handle.join();
        }
    }
}

pub(crate) fn resolve_captured_effects(
    checked: &CheckedSpec,
    effects: &[EffectRecord],
) -> Vec<CapturedEffect> {
    let decls = checked.effect_decls();
    effects
        .iter()
        .enumerate()
        .map(|(index, &raw)| {
            let raw_args = [raw.arg0, raw.arg1, raw.arg2];
            if let Some(port) = decls.iter().find(|d| d.tag == raw.tag) {
                let arity = port.arity.min(3);
                CapturedEffect {
                    index,
                    tag: raw.tag,
                    port: port.name.clone(),
                    args: raw_args[..arity].to_vec(),
                    raw,
                }
            } else {
                CapturedEffect {
                    index,
                    tag: raw.tag,
                    port: format!("unknown_tag_{}", raw.tag),
                    args: raw_args.to_vec(),
                    raw,
                }
            }
        })
        .collect()
}

fn primary_field_name_at_word(checked: &CheckedSpec, word_idx: usize) -> Option<String> {
    for f in checked.state_fields() {
        if word_idx >= f.offset && word_idx < f.offset + f.word_count {
            return Some(if f.word_count == 1 {
                f.name.clone()
            } else {
                format!("{}[{}]", f.name, word_idx - f.offset)
            });
        }
    }
    None
}

fn compute_scrubbed_state_diff(
    primary_checked: &CheckedSpec,
    primary_post: &[u64],
    shadow: &ShadowInstance,
    shadow_post: &[u64],
    scrubber: &SecretScrubber,
) -> Vec<StateWordDiff> {
    let max_len = primary_post.len().max(shadow_post.len());
    let mut diffs = Vec::new();
    for idx in 0..max_len {
        let primary_field_name = primary_field_name_at_word(primary_checked, idx);
        let shadow_field_name = shadow.field_name_at_word(idx);
        let redacted = scrubber.is_secret_word(idx);
        let field_name = primary_field_name.or(shadow_field_name);
        if redacted {
            // NEVER branch on `p == s` for secret words (eliminates 1-bit secret equality oracle)!
            diffs.push(StateWordDiff {
                word_index: idx,
                field_name,
                redacted: true,
                primary_value: None,
                shadow_value: None,
            });
            continue;
        }
        let p = primary_post.get(idx).copied();
        let s = shadow_post.get(idx).copied();
        if p == s {
            continue;
        }
        diffs.push(StateWordDiff {
            word_index: idx,
            field_name,
            redacted: false,
            primary_value: p,
            shadow_value: s,
        });
    }
    diffs
}
