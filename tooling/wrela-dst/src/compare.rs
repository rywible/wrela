//! v3 Side-by-Side Compiled Spec & Binary Comparison (`wrela compare-specs`).
//!
//! Runs two compiled verified `.wrela` spec drafts (resolved from `.cas/heads/app/` or passed as
//! explicit verified RV64IM binary pairs) over the **exact same** seeded `SplitMix64` DST
//! input/event trace, comparing per-step `status`, `reply`, `post_state`, `effects`, and 4-axis
//! `CostVec` (`alu`, `mem`, `branch`, `mul_div`) with monotone `DominanceVerdict` classification.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

use wrela_admit::cas::CasStore;
use wrela_admit::elf::{
    EffectRecord, ElfMode, VerifiedRunOutput, encode_program_bytes, read_program_file,
    run_verified_binary,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id, to_spec_cost_vec};
use wrela_policy::policy::{DominanceVerdict, compare_runtime_cost};
use wrela_sidecars::validate_state_domain;
use wrela_spec::{
    ArithOp, BehaviorId, CheckedSpec, CmpOp, CostVec, Digest, HandlerMeta, Hasher, LoweredPureSpec,
    LoweredSpec, MAX_PURE_ABI_ARGS, StateFieldMeta, WExpr, WPred, sha256,
};

use crate::cli::{
    DstFlags, load_and_check_spec, parse_u64_csv, resolve_cas_store, resolve_repo_root,
};
use crate::rv64_cost::{
    add_cost, measure_rv64im_dynamic_cost, static_rv64_cost, try_static_rv64_cost,
};
use crate::{
    SplitMix64, derive_dst_init_state, extract_spec_literal_hints, generate_sim_message_public,
};

const COMPARE_TRACE_DOMAIN: &str = "wrela.dst.compare_specs.v1";
const MAX_DYNAMIC_COST_STEPS: usize = 200_000;
const MAX_PURE_PRED_EVAL_DEPTH: usize = 128;
const MAX_PURE_PRED_EVAL_STEPS: usize = 1_000_000;
const MAX_PURE_PRECOND_ATTEMPTS: usize = 256;

/// Configuration for side-by-side compiled specification comparison.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompareSpecsConfig {
    pub seed: u64,
    pub steps: usize,
    pub init_state: Option<Vec<u64>>,
    pub allow_budget_mismatch: bool,
    pub max_recorded_diffs: usize,
    pub sync_state_on_diverge: bool,
}

impl Default for CompareSpecsConfig {
    fn default() -> Self {
        Self {
            seed: 1,
            steps: 50,
            init_state: None,
            allow_budget_mismatch: false,
            max_recorded_diffs: 64,
            sync_state_on_diverge: false,
        }
    }
}

/// Execution mode when comparing two explicit RV64IM binaries directly without `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompareBinaryMode {
    Machine {
        state_words: usize,
        max_effects: usize,
        cmd_count: u64,
        arg_upper_bound: u64,
    },
    Pure {
        array_len_min: u64,
        array_len_max: u64,
        extra_scalars: usize,
        out_words: usize,
        out_is_array: bool,
    },
}

/// Input fed identically to both specifications on one comparison step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompareInput {
    Machine {
        cmd: u64,
        args: [u64; 3],
        pre_state_left: Vec<u64>,
        pre_state_right: Vec<u64>,
    },
    Pure {
        input_words: Vec<u64>,
        meta_args: [u64; 5],
    },
}

impl CompareInput {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Machine {
                cmd,
                args,
                pre_state_left,
                pre_state_right,
            } => JsonValue::object(vec![
                ("kind", JsonValue::from("machine")),
                ("cmd", JsonValue::Uint(*cmd)),
                (
                    "args",
                    JsonValue::Array(args.iter().copied().map(JsonValue::Uint).collect()),
                ),
                (
                    "pre_state_left",
                    JsonValue::Array(
                        pre_state_left
                            .iter()
                            .copied()
                            .map(JsonValue::Uint)
                            .collect(),
                    ),
                ),
                (
                    "pre_state_right",
                    JsonValue::Array(
                        pre_state_right
                            .iter()
                            .copied()
                            .map(JsonValue::Uint)
                            .collect(),
                    ),
                ),
            ]),
            Self::Pure {
                input_words,
                meta_args,
            } => JsonValue::object(vec![
                ("kind", JsonValue::from("pure")),
                (
                    "input_words",
                    JsonValue::Array(input_words.iter().copied().map(JsonValue::Uint).collect()),
                ),
                (
                    "meta_args",
                    JsonValue::Array(meta_args.iter().copied().map(JsonValue::Uint).collect()),
                ),
            ]),
        }
    }
}

/// Observed output and 4-axis cost of one side on a single step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideStepOutcome {
    pub status: u64,
    pub reply: u64,
    pub post_state: Vec<u64>,
    pub effects: Vec<EffectRecord>,
    pub cost: CostVec,
}

impl SideStepOutcome {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("status", JsonValue::Uint(self.status)),
            ("reply", JsonValue::Uint(self.reply)),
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
                JsonValue::Array(self.effects.iter().map(effect_to_json).collect()),
            ),
            ("cost", cost_vec_to_json(self.cost)),
        ])
    }
}

/// Concrete behavioral divergence surfaced at a specific step of the seeded trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepDivergence {
    pub step: usize,
    pub input: CompareInput,
    pub left: SideStepOutcome,
    pub right: SideStepOutcome,
    pub diff_fields: Vec<String>,
}

impl StepDivergence {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("step", JsonValue::from(self.step)),
            ("input", self.input.to_json()),
            ("left", self.left.to_json()),
            ("right", self.right.to_json()),
            (
                "diff_fields",
                JsonValue::Array(
                    self.diff_fields
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
        ])
    }
}

/// Side-by-side 4-axis `CostVec` and binary footprint comparison.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CostComparison {
    pub left_total_cost: CostVec,
    pub right_total_cost: CostVec,
    pub left_static_cost: CostVec,
    pub right_static_cost: CostVec,
    pub left_code_bytes: usize,
    pub right_code_bytes: usize,
    pub left_receipt_cost: Option<CostVec>,
    pub right_receipt_cost: Option<CostVec>,
    pub dynamic_comparable: bool,
    pub dynamic_verdict: DominanceVerdict,
    pub static_verdict: DominanceVerdict,
    pub cost_source: String,
}

impl CostComparison {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("left_total_cost", cost_vec_to_json(self.left_total_cost)),
            ("right_total_cost", cost_vec_to_json(self.right_total_cost)),
            ("left_static_cost", cost_vec_to_json(self.left_static_cost)),
            (
                "right_static_cost",
                cost_vec_to_json(self.right_static_cost),
            ),
            ("left_code_bytes", JsonValue::from(self.left_code_bytes)),
            ("right_code_bytes", JsonValue::from(self.right_code_bytes)),
            (
                "left_receipt_cost",
                match self.left_receipt_cost {
                    Some(c) => cost_vec_to_json(c),
                    None => JsonValue::Null,
                },
            ),
            (
                "right_receipt_cost",
                match self.right_receipt_cost {
                    Some(c) => cost_vec_to_json(c),
                    None => JsonValue::Null,
                },
            ),
            (
                "dynamic_comparable",
                JsonValue::Bool(self.dynamic_comparable),
            ),
            (
                "dynamic_verdict",
                JsonValue::from(dominance_label(self.dynamic_verdict)),
            ),
            (
                "static_verdict",
                JsonValue::from(dominance_label(self.static_verdict)),
            ),
            ("cost_source", JsonValue::Str(self.cost_source.clone())),
        ])
    }
}

/// Complete deterministic report returned by `run_compare_specs` and `run_compare_binaries`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompareSpecsReport {
    pub left_label: String,
    pub right_label: String,
    pub left_behavior_id: Option<BehaviorId>,
    pub right_behavior_id: Option<BehaviorId>,
    pub left_bin_sha256: Digest,
    pub right_bin_sha256: Digest,
    pub kind: String,
    pub comparison_mode: String,
    pub seed: u64,
    pub steps: usize,
    pub equivalent_steps: usize,
    pub diverging_steps: usize,
    pub status_diffs: usize,
    pub reply_diffs: usize,
    pub post_state_diffs: usize,
    pub effect_diffs: usize,
    pub left_only_handlers: Vec<String>,
    pub right_only_handlers: Vec<String>,
    pub handler_signature_diffs: Vec<String>,
    pub divergences: Vec<StepDivergence>,
    pub cost: CostComparison,
    pub trace_digest: Digest,
}

impl CompareSpecsReport {
    pub fn is_behaviorally_equivalent(&self) -> bool {
        self.diverging_steps == 0
            && self.left_only_handlers.is_empty()
            && self.right_only_handlers.is_empty()
            && self.handler_signature_diffs.is_empty()
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("command", JsonValue::from("compare-specs")),
            ("left_label", JsonValue::Str(self.left_label.clone())),
            ("right_label", JsonValue::Str(self.right_label.clone())),
            (
                "left_behavior_id",
                match self.left_behavior_id {
                    Some(b) => JsonValue::Str(b.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "right_behavior_id",
                match self.right_behavior_id {
                    Some(b) => JsonValue::Str(b.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "left_bin_sha256",
                JsonValue::Str(self.left_bin_sha256.to_hex()),
            ),
            (
                "right_bin_sha256",
                JsonValue::Str(self.right_bin_sha256.to_hex()),
            ),
            ("kind", JsonValue::Str(self.kind.clone())),
            (
                "comparison_mode",
                JsonValue::Str(self.comparison_mode.clone()),
            ),
            ("seed", JsonValue::Uint(self.seed)),
            ("steps", JsonValue::from(self.steps)),
            (
                "equivalent",
                JsonValue::Bool(self.is_behaviorally_equivalent()),
            ),
            ("equivalent_steps", JsonValue::from(self.equivalent_steps)),
            ("diverging_steps", JsonValue::from(self.diverging_steps)),
            ("status_diffs", JsonValue::from(self.status_diffs)),
            ("reply_diffs", JsonValue::from(self.reply_diffs)),
            ("post_state_diffs", JsonValue::from(self.post_state_diffs)),
            ("effect_diffs", JsonValue::from(self.effect_diffs)),
            (
                "left_only_handlers",
                JsonValue::Array(
                    self.left_only_handlers
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "right_only_handlers",
                JsonValue::Array(
                    self.right_only_handlers
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "handler_signature_diffs",
                JsonValue::Array(
                    self.handler_signature_diffs
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "divergences",
                JsonValue::Array(
                    self.divergences
                        .iter()
                        .map(StepDivergence::to_json)
                        .collect(),
                ),
            ),
            ("cost", self.cost.to_json()),
            ("trace_digest", JsonValue::Str(self.trace_digest.to_hex())),
        ])
    }

    /// Formats a clean human-readable side-by-side comparison summary.
    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        let verdict_str = if self.is_behaviorally_equivalent() {
            "EQUIVALENT"
        } else {
            "DIVERGED"
        };
        let _ = writeln!(
            out,
            "COMPARE-SPECS [{}] '{}' vs '{}' (kind={}, mode={}, seed={}, steps={}, equivalent={}, diverging={})",
            verdict_str,
            self.left_label,
            self.right_label,
            self.kind,
            self.comparison_mode,
            self.seed,
            self.steps,
            self.equivalent_steps,
            self.diverging_steps
        );
        let _ = writeln!(
            out,
            "  Diff breakdown: status={}, reply={}, post_state={}, effects={}",
            self.status_diffs, self.reply_diffs, self.post_state_diffs, self.effect_diffs
        );
        if !self.left_only_handlers.is_empty()
            || !self.right_only_handlers.is_empty()
            || !self.handler_signature_diffs.is_empty()
        {
            let _ = writeln!(
                out,
                "  Handler diffs: left_only={:?}, right_only={:?}, signature_diffs={:?}",
                self.left_only_handlers, self.right_only_handlers, self.handler_signature_diffs
            );
        }
        let _ = writeln!(
            out,
            "  CostVec ({}): left=(alu={}, mem={}, branch={}, mul_div={}, total={}) vs right=(alu={}, mem={}, branch={}, mul_div={}, total={}) -> left vs right: {}",
            self.cost.cost_source,
            self.cost.left_total_cost.alu,
            self.cost.left_total_cost.mem,
            self.cost.left_total_cost.branch,
            self.cost.left_total_cost.mul_div,
            self.cost.left_total_cost.total(),
            self.cost.right_total_cost.alu,
            self.cost.right_total_cost.mem,
            self.cost.right_total_cost.branch,
            self.cost.right_total_cost.mul_div,
            self.cost.right_total_cost.total(),
            dominance_label(self.cost.dynamic_verdict)
        );
        let _ = writeln!(
            out,
            "  Code footprint: left={} bytes, right={} bytes | trace={}",
            self.cost.left_code_bytes, self.cost.right_code_bytes, self.trace_digest
        );
        if let Some(first) = self.divergences.first() {
            let _ = writeln!(
                out,
                "  First divergence at step {} [fields={}]:",
                first.step,
                first.diff_fields.join(",")
            );
            match &first.input {
                CompareInput::Machine { cmd, args, .. } => {
                    let _ = writeln!(out, "    input: cmd={cmd}, args={args:?}");
                }
                CompareInput::Pure {
                    input_words,
                    meta_args,
                } => {
                    let _ = writeln!(
                        out,
                        "    input: words={input_words:?}, meta_args={meta_args:?}"
                    );
                }
            }
            let _ = writeln!(
                out,
                "    left : status={}, reply={}, post_state={:?}, effects={}, cost_total={}",
                first.left.status,
                first.left.reply,
                first.left.post_state,
                first.left.effects.len(),
                first.left.cost.total()
            );
            let _ = writeln!(
                out,
                "    right: status={}, reply={}, post_state={:?}, effects={}, cost_total={}",
                first.right.status,
                first.right.reply,
                first.right.post_state,
                first.right.effects.len(),
                first.right.cost.total()
            );
        }
        out
    }
}

/// Runs two CAS-admitted verified `.wrela` specifications side-by-side over the exact same
/// seeded `SplitMix64` DST input/event trace.
pub fn run_compare_specs(
    left: &CheckedSpec,
    right: &CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    config: &CompareSpecsConfig,
) -> Result<CompareSpecsReport, String> {
    run_compare_specs_with_repo_root(left, right, cas, kernel_id, config, None)
}

fn run_compare_specs_with_repo_root(
    left: &CheckedSpec,
    right: &CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    config: &CompareSpecsConfig,
    repo_root: Option<&Path>,
) -> Result<CompareSpecsReport, String> {
    if config.steps == 0 {
        return Err("compare-specs --steps must be >= 1".to_string());
    }

    let left_ver = cas
        .resolve_verified_app_binary(
            to_admit_behavior_id(left.behavior_id),
            None,
            kernel_id,
            repo_root,
        )
        .map_err(|e| {
            format!(
                "failed to load verified binary for left '{}': {e}",
                left.name()
            )
        })?;
    let right_ver = cas
        .resolve_verified_app_binary(
            to_admit_behavior_id(right.behavior_id),
            None,
            kernel_id,
            repo_root,
        )
        .map_err(|e| {
            format!(
                "failed to load verified binary for right '{}': {e}",
                right.name()
            )
        })?;

    if !config.allow_budget_mismatch {
        if left_ver.receipt.body.deploy_id != Some(to_admit_deploy_id(left.deploy_id)) {
            return Err(format!(
                "left verified receipt {} deploy_id mismatch (pass --allow-budget-mismatch to override)",
                left_ver.receipt.receipt_id
            ));
        }
        if right_ver.receipt.body.deploy_id != Some(to_admit_deploy_id(right.deploy_id)) {
            return Err(format!(
                "right verified receipt {} deploy_id mismatch (pass --allow-budget-mismatch to override)",
                right_ver.receipt.receipt_id
            ));
        }
    }

    let left_words = left_ver
        .rv64_words()
        .map_err(|e| format!("left binary is not RV64: {e}"))?;
    let right_words = right_ver
        .rv64_words()
        .map_err(|e| format!("right binary is not RV64: {e}"))?;
    let left_meta = TargetMeta {
        label: left.name().to_string(),
        behavior_id: Some(left.behavior_id),
        words: left_words,
        receipt_cost: Some(to_spec_cost_vec(left_ver.receipt.body.representative_cost)),
    };
    let right_meta = TargetMeta {
        label: right.name().to_string(),
        behavior_id: Some(right.behavior_id),
        words: right_words,
        receipt_cost: Some(to_spec_cost_vec(right_ver.receipt.body.representative_cost)),
    };

    match (&left.lowered, &right.lowered) {
        (LoweredSpec::Pure(lp), LoweredSpec::Pure(rp)) => {
            compare_pure_specs(lp, rp, &left_meta, &right_meta, config)
        }
        (LoweredSpec::Pure(_), _) | (_, LoweredSpec::Pure(_)) => Err(format!(
            "cannot compare a pure spec against a stateful machine/compose spec ('{}' vs '{}')",
            left.name(),
            right.name()
        )),
        (_, _) => {
            let left_words = left.lowered.state_word_count();
            let right_words = right.lowered.state_word_count();
            let same_state_width = left_words == right_words;
            let (left_init_state, right_init_state) = if same_state_width {
                let shared = match config.init_state.as_ref() {
                    Some(v) => {
                        if v.len() != left_words {
                            return Err(format!(
                                "--init-state length ({}) != state_word_count ({left_words})",
                                v.len()
                            ));
                        }
                        validate_state_domain(&left.lowered, v).map_err(|e| {
                            format!(
                                "--init-state violates left spec '{}' domain: {e}",
                                left.name()
                            )
                        })?;
                        validate_state_domain(&right.lowered, v).map_err(|e| {
                            format!(
                                "--init-state violates right spec '{}' domain: {e}",
                                right.name()
                            )
                        })?;
                        v.clone()
                    }
                    None => {
                        let cand_left = derive_dst_init_state(&left.lowered, left.state_fields());
                        if validate_state_domain(&left.lowered, &cand_left).is_ok()
                            && validate_state_domain(&right.lowered, &cand_left).is_ok()
                        {
                            cand_left
                        } else {
                            let cand_right =
                                derive_dst_init_state(&right.lowered, right.state_fields());
                            if validate_state_domain(&left.lowered, &cand_right).is_ok()
                                && validate_state_domain(&right.lowered, &cand_right).is_ok()
                            {
                                cand_right
                            } else {
                                return Err(format!(
                                    "derived init_state does not satisfy both '{}' and '{}' state domains; supply an explicit --init-state",
                                    left.name(),
                                    right.name()
                                ));
                            }
                        }
                    }
                };
                (shared.clone(), shared)
            } else {
                if let Some(v) = config.init_state.as_ref() {
                    return Err(format!(
                        "--init-state (len={}) cannot initialize both specs with differing state_word_count (left '{}'={left_words}, right '{}'={right_words}); omit --init-state to auto-derive each side's in-domain initial state for public-IO comparison",
                        v.len(),
                        left.name(),
                        right.name()
                    ));
                }
                let cand_left = derive_dst_init_state(&left.lowered, left.state_fields());
                validate_state_domain(&left.lowered, &cand_left).map_err(|e| {
                    format!(
                        "derived init_state violates left spec '{}' domain: {e}",
                        left.name()
                    )
                })?;
                let cand_right = derive_dst_init_state(&right.lowered, right.state_fields());
                validate_state_domain(&right.lowered, &cand_right).map_err(|e| {
                    format!(
                        "derived init_state violates right spec '{}' domain: {e}",
                        right.name()
                    )
                })?;
                (cand_left, cand_right)
            };

            let handler_cmp = compare_handler_tables(left.handlers(), right.handlers());
            let mut merged_fields =
                Vec::with_capacity(left.state_fields().len() + right.state_fields().len());
            merged_fields.extend_from_slice(left.state_fields());
            merged_fields.extend_from_slice(right.state_fields());
            let mut literal_hints = extract_spec_literal_hints(&left.lowered);
            for h in extract_spec_literal_hints(&right.lowered) {
                if !literal_hints.contains(&h) {
                    literal_hints.push(h);
                }
            }

            let max_effects = left.max_effects().max(right.max_effects()) as usize;
            let kind = if left.lowered.is_compose() || right.lowered.is_compose() {
                "compose"
            } else {
                "machine"
            };
            compare_machine_pair(
                &left_meta,
                &right_meta,
                kind,
                left_init_state,
                right_init_state,
                same_state_width,
                max_effects,
                MachineGenSource::SpecMeta {
                    handlers: handler_cmp.merged_handlers,
                    fields: merged_fields,
                    literal_hints,
                },
                handler_cmp.left_only,
                handler_cmp.right_only,
                handler_cmp.signature_diffs,
                config,
            )
        }
    }
}

/// Runs two explicit verified RV64IM binaries side-by-side over the exact same seeded
/// `SplitMix64` DST input/event trace (without requiring `.cas/`).
pub fn run_compare_binaries(
    left_label: &str,
    left_words: &[u32],
    right_label: &str,
    right_words: &[u32],
    mode: &CompareBinaryMode,
    config: &CompareSpecsConfig,
) -> Result<CompareSpecsReport, String> {
    if config.steps == 0 {
        return Err("compare-specs --steps must be >= 1".to_string());
    }
    let left_meta = TargetMeta {
        label: left_label.to_string(),
        behavior_id: None,
        words: left_words,
        receipt_cost: None,
    };
    let right_meta = TargetMeta {
        label: right_label.to_string(),
        behavior_id: None,
        words: right_words,
        receipt_cost: None,
    };

    match mode {
        CompareBinaryMode::Machine {
            state_words,
            max_effects,
            cmd_count,
            arg_upper_bound,
        } => {
            if *state_words == 0 {
                return Err("CompareBinaryMode::Machine requires state_words >= 1".to_string());
            }
            let init_state = match config.init_state.as_ref() {
                Some(v) => {
                    if v.len() != *state_words {
                        return Err(format!(
                            "--init-state length ({}) != state_words ({state_words})",
                            v.len()
                        ));
                    }
                    v.clone()
                }
                None => vec![0u64; *state_words],
            };
            compare_machine_pair(
                &left_meta,
                &right_meta,
                "machine",
                init_state.clone(),
                init_state,
                true,
                *max_effects,
                MachineGenSource::Raw {
                    cmd_count: (*cmd_count).max(1),
                    arg_upper_bound: (*arg_upper_bound).max(1),
                },
                Vec::new(),
                Vec::new(),
                Vec::new(),
                config,
            )
        }
        CompareBinaryMode::Pure {
            array_len_min,
            array_len_max,
            extra_scalars,
            out_words,
            out_is_array,
        } => {
            if *array_len_min > *array_len_max {
                return Err(format!(
                    "array_len_min ({array_len_min}) > array_len_max ({array_len_max})"
                ));
            }
            compare_pure_raw(
                &left_meta,
                &right_meta,
                &[(*array_len_min, *array_len_max)],
                *extra_scalars,
                *out_words,
                *out_is_array,
                &[],
                &[],
                config,
            )
        }
    }
}

/// CLI entrypoint for `wrela compare-specs`.
///
/// Supports either:
/// - CAS-backed specs: `--spec-a <a.wrela> --spec-b <b.wrela>` (or two positional `.wrela` files)
/// - Explicit verified binaries: `--bin-a <a.bin> --bin-b <b.bin> [--mode machine|pure ...]`
pub fn cmd_compare_specs(args: &[String]) -> Result<(), String> {
    let f = DstFlags::parse(
        args,
        &[
            "--spec-a",
            "--spec-b",
            "--bin-a",
            "--bin-b",
            "--mode",
            "--state-words",
            "--max-effects",
            "--cmds",
            "--arg-max",
            "--array-min",
            "--array-max",
            "--extra-scalars",
            "--out-words",
            "--seed",
            "--steps",
            "--init-state",
            "--max-diffs",
            "--cas",
            "--root",
        ],
        &[
            "--out-is-array",
            "--allow-budget-mismatch",
            "--sync-state",
            "--json",
        ],
    )?;

    let mut cfg = CompareSpecsConfig::default();
    cfg.seed = f.parse_u64_opt("--seed", cfg.seed)?;
    cfg.steps = f.parse_usize_opt("--steps", cfg.steps)?;
    cfg.max_recorded_diffs = f.parse_usize_opt("--max-diffs", cfg.max_recorded_diffs)?;
    cfg.allow_budget_mismatch = f.flag_bool("--allow-budget-mismatch");
    cfg.sync_state_on_diverge = f.flag_bool("--sync-state");
    if let Some(raw) = f.flag_str("--init-state") {
        cfg.init_state = Some(parse_u64_csv(raw)?);
    }

    let report = if let (Some(bin_a), Some(bin_b)) = (f.flag_str("--bin-a"), f.flag_str("--bin-b"))
    {
        let (_, words_a) = read_program_file(Path::new(bin_a))
            .map_err(|e| format!("failed to read --bin-a {bin_a}: {e}"))?;
        let (_, words_b) = read_program_file(Path::new(bin_b))
            .map_err(|e| format!("failed to read --bin-b {bin_b}: {e}"))?;
        let mode_str = f.flag_str("--mode").unwrap_or("machine");
        let mode = match mode_str {
            "machine" => {
                let default_sw = cfg.init_state.as_ref().map_or(2, Vec::len);
                CompareBinaryMode::Machine {
                    state_words: f.parse_usize_opt("--state-words", default_sw)?,
                    max_effects: f.parse_usize_opt("--max-effects", 4)?,
                    cmd_count: f.parse_u64_opt("--cmds", 2)?,
                    arg_upper_bound: f.parse_u64_opt("--arg-max", 16)?,
                }
            }
            "pure" => CompareBinaryMode::Pure {
                array_len_min: f.parse_u64_opt("--array-min", 1)?,
                array_len_max: f.parse_u64_opt("--array-max", 12)?,
                extra_scalars: f.parse_usize_opt("--extra-scalars", 0)?,
                out_words: f.parse_usize_opt("--out-words", 1)?,
                out_is_array: f.flag_bool("--out-is-array"),
            },
            other => {
                return Err(format!(
                    "invalid --mode '{other}' (expected 'machine' or 'pure')"
                ));
            }
        };
        run_compare_binaries(bin_a, &words_a, bin_b, &words_b, &mode, &cfg)?
    } else {
        let spec_a_path = f
            .flag_str("--spec-a")
            .or_else(|| f.positionals.first().map(String::as_str))
            .ok_or_else(|| {
                "usage: wrela compare-specs --spec-a <a.wrela> --spec-b <b.wrela> [--seed <S>] [--steps <N>] [--json] | --bin-a <a.bin> --bin-b <b.bin> [--mode machine|pure]".to_string()
            })?;
        let spec_b_path = f
            .flag_str("--spec-b")
            .or_else(|| f.positionals.get(1).map(String::as_str))
            .ok_or_else(|| "missing second spec (--spec-b <b.wrela>)".to_string())?;
        let root = resolve_repo_root(f.flag_str("--root"));
        let cas = resolve_cas_store(f.flag_str("--cas"), &root);
        let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
        let (_, checked_a) = load_and_check_spec(Path::new(spec_a_path), &root)?;
        let (_, checked_b) = load_and_check_spec(Path::new(spec_b_path), &root)?;
        run_compare_specs_with_repo_root(
            &checked_a,
            &checked_b,
            &cas,
            kernel_id,
            &cfg,
            Some(&root),
        )?
    };

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        print!("{}", report.format_summary());
    }
    Ok(())
}

struct TargetMeta<'a> {
    label: String,
    behavior_id: Option<BehaviorId>,
    words: &'a [u32],
    receipt_cost: Option<CostVec>,
}

enum MachineGenSource {
    SpecMeta {
        handlers: Vec<HandlerMeta>,
        fields: Vec<StateFieldMeta>,
        literal_hints: Vec<u64>,
    },
    Raw {
        cmd_count: u64,
        arg_upper_bound: u64,
    },
}

struct HandlerComparison {
    left_only: Vec<String>,
    right_only: Vec<String>,
    signature_diffs: Vec<String>,
    merged_handlers: Vec<HandlerMeta>,
}

fn compare_handler_tables(left: &[HandlerMeta], right: &[HandlerMeta]) -> HandlerComparison {
    let left_by_name: BTreeMap<&str, &HandlerMeta> =
        left.iter().map(|h| (h.name.as_str(), h)).collect();
    let right_by_name: BTreeMap<&str, &HandlerMeta> =
        right.iter().map(|h| (h.name.as_str(), h)).collect();

    let mut left_only = Vec::new();
    let mut right_only = Vec::new();
    let mut signature_diffs = Vec::new();

    for (name, lh) in &left_by_name {
        match right_by_name.get(name) {
            None => left_only.push((*name).to_string()),
            Some(rh) => {
                if lh.cmd_id != rh.cmd_id || lh.arg_count != rh.arg_count {
                    signature_diffs.push(format!(
                        "handler '{name}': left(cmd={}, args={}) != right(cmd={}, args={})",
                        lh.cmd_id, lh.arg_count, rh.cmd_id, rh.arg_count
                    ));
                }
            }
        }
    }
    for name in right_by_name.keys() {
        if !left_by_name.contains_key(name) {
            right_only.push((*name).to_string());
        }
    }

    // Also report cmd_id collisions where both sides bind the same cmd_id to different names.
    let left_by_cmd: BTreeMap<u64, &HandlerMeta> = left.iter().map(|h| (h.cmd_id, h)).collect();
    let right_by_cmd: BTreeMap<u64, &HandlerMeta> = right.iter().map(|h| (h.cmd_id, h)).collect();
    for (&cmd_id, lh) in &left_by_cmd {
        if let Some(rh) = right_by_cmd.get(&cmd_id)
            && lh.name != rh.name
        {
            signature_diffs.push(format!(
                "cmd_id {cmd_id}: left handler '{}' != right handler '{}'",
                lh.name, rh.name
            ));
        }
    }

    // Merge handlers across BOTH sides so simulation exercises every cmd_id declared by either spec.
    let mut merged_by_cmd: BTreeMap<u64, HandlerMeta> = BTreeMap::new();
    for h in left {
        merged_by_cmd.entry(h.cmd_id).or_insert_with(|| h.clone());
    }
    for h in right {
        merged_by_cmd.entry(h.cmd_id).or_insert_with(|| h.clone());
    }
    let merged_handlers: Vec<HandlerMeta> = merged_by_cmd.into_values().collect();

    HandlerComparison {
        left_only,
        right_only,
        signature_diffs,
        merged_handlers,
    }
}

fn eval_pure_arith(op: ArithOp, a: u64, b: u64) -> u64 {
    match op {
        ArithOp::Add => a.wrapping_add(b),
        ArithOp::Sub => a.wrapping_sub(b),
        ArithOp::Mul => a.wrapping_mul(b),
        ArithOp::Div => a.checked_div(b).unwrap_or(0),
        ArithOp::Mod => a.checked_rem(b).unwrap_or(a),
        ArithOp::BitAnd => a & b,
        ArithOp::BitOr => a | b,
        ArithOp::BitXor => a ^ b,
        ArithOp::Shl => a.wrapping_shl((b % 64) as u32),
        ArithOp::Shr => a.wrapping_shr((b % 64) as u32),
        ArithOp::Min => a.min(b),
        ArithOp::Max => a.max(b),
    }
}

const fn eval_pure_cmp(op: CmpOp, a: u64, b: u64) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Gt => a > b,
        CmpOp::Ge => a >= b,
    }
}

struct PureEvalCtx<'a> {
    arrays: &'a [Vec<u64>],
    scalars: &'a [u64],
    bvars: Vec<u64>,
    steps_remaining: usize,
}

impl<'a> PureEvalCtx<'a> {
    fn new(arrays: &'a [Vec<u64>], scalars: &'a [u64]) -> Self {
        Self {
            arrays,
            scalars,
            bvars: Vec::new(),
            steps_remaining: MAX_PURE_PRED_EVAL_STEPS,
        }
    }

    fn tick(&mut self) -> Result<(), String> {
        if self.steps_remaining == 0 {
            return Err(format!(
                "pure require evaluation exceeded step limit ({MAX_PURE_PRED_EVAL_STEPS})"
            ));
        }
        self.steps_remaining -= 1;
        Ok(())
    }

    fn eval_expr(&mut self, expr: &WExpr, depth: usize) -> Result<u64, String> {
        if depth > MAX_PURE_PRED_EVAL_DEPTH {
            return Err(format!(
                "pure require expression exceeded recursion depth limit ({MAX_PURE_PRED_EVAL_DEPTH})"
            ));
        }
        self.tick()?;
        match expr {
            WExpr::Lit(v) => Ok(*v),
            WExpr::Scalar(i) => Ok(self.scalars.get(*i).copied().unwrap_or(0)),
            WExpr::ArrLen(i) => Ok(self.arrays.get(*i).map_or(0, |a| a.len() as u64)),
            WExpr::ArrElem { arr_idx, idx } => {
                let raw_i = self.eval_expr(idx, depth + 1)?;
                let Some(arr) = self.arrays.get(*arr_idx) else {
                    return Ok(0);
                };
                let Ok(u) = usize::try_from(raw_i) else {
                    return Ok(0);
                };
                Ok(arr.get(u).copied().unwrap_or(0))
            }
            WExpr::OutWord(_) | WExpr::State { .. } | WExpr::OldState { .. } => Ok(0),
            WExpr::BVar(bvar_depth) => {
                let len = self.bvars.len();
                if *bvar_depth < len {
                    Ok(self.bvars[len - 1 - *bvar_depth])
                } else {
                    Ok(0)
                }
            }
            WExpr::BinOp { op, lhs, rhs } => {
                let a = self.eval_expr(lhs, depth + 1)?;
                let b = self.eval_expr(rhs, depth + 1)?;
                Ok(eval_pure_arith(*op, a, b))
            }
            WExpr::Bit { word, bit_idx } => {
                let w = self.eval_expr(word, depth + 1)?;
                let b = self.eval_expr(bit_idx, depth + 1)?;
                Ok(if b < 64 && ((w >> b) & 1) != 0 { 1 } else { 0 })
            }
            WExpr::SetBit { word, bit_idx } => {
                let w = self.eval_expr(word, depth + 1)?;
                let b = self.eval_expr(bit_idx, depth + 1)?;
                Ok(if b < 64 { w | (1u64 << b) } else { w })
            }
            WExpr::ClearBit { word, bit_idx } => {
                let w = self.eval_expr(word, depth + 1)?;
                let b = self.eval_expr(bit_idx, depth + 1)?;
                Ok(if b < 64 { w & !(1u64 << b) } else { w })
            }
            WExpr::Popcount(word) => {
                let w = self.eval_expr(word, depth + 1)?;
                Ok(u64::from(w.count_ones()))
            }
            WExpr::Ite {
                cond,
                then_expr,
                else_expr,
            } => {
                if self.eval_pred(cond, depth + 1)? {
                    self.eval_expr(then_expr, depth + 1)
                } else {
                    self.eval_expr(else_expr, depth + 1)
                }
            }
            WExpr::LetIn { val, body } => {
                let v = self.eval_expr(val, depth + 1)?;
                self.bvars.push(v);
                let res = self.eval_expr(body, depth + 1);
                self.bvars.pop();
                res
            }
            WExpr::SumRange { lo, hi, body } => {
                let l = self.eval_expr(lo, depth + 1)?;
                let h = self.eval_expr(hi, depth + 1)?;
                let mut acc = 0u64;
                if l < h {
                    let count = h - l;
                    if count > self.steps_remaining as u64 {
                        return Err("pure require sumRange exceeded step budget".to_string());
                    }
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let v = self.eval_expr(body, depth + 1);
                        self.bvars.pop();
                        acc = acc.wrapping_add(v?);
                    }
                }
                Ok(acc)
            }
            WExpr::CountRange { lo, hi, body } => {
                let l = self.eval_expr(lo, depth + 1)?;
                let h = self.eval_expr(hi, depth + 1)?;
                let mut acc = 0u64;
                if l < h {
                    let count = h - l;
                    if count > self.steps_remaining as u64 {
                        return Err("pure require countRange exceeded step budget".to_string());
                    }
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let ok = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if ok? {
                            acc = acc.wrapping_add(1);
                        }
                    }
                }
                Ok(acc)
            }
        }
    }

    fn eval_pred(&mut self, pred: &WPred, depth: usize) -> Result<bool, String> {
        if depth > MAX_PURE_PRED_EVAL_DEPTH {
            return Err(format!(
                "pure require predicate exceeded recursion depth limit ({MAX_PURE_PRED_EVAL_DEPTH})"
            ));
        }
        self.tick()?;
        match pred {
            WPred::Tt => Ok(true),
            WPred::Ff => Ok(false),
            WPred::Cmp { op, lhs, rhs } => {
                let a = self.eval_expr(lhs, depth + 1)?;
                let b = self.eval_expr(rhs, depth + 1)?;
                Ok(eval_pure_cmp(*op, a, b))
            }
            WPred::Not(p) => Ok(!self.eval_pred(p, depth + 1)?),
            WPred::And(p, q) => Ok(self.eval_pred(p, depth + 1)? && self.eval_pred(q, depth + 1)?),
            WPred::Or(p, q) => Ok(self.eval_pred(p, depth + 1)? || self.eval_pred(q, depth + 1)?),
            WPred::Imp(p, q) => Ok(!self.eval_pred(p, depth + 1)? || self.eval_pred(q, depth + 1)?),
            WPred::Iff(p, q) => Ok(self.eval_pred(p, depth + 1)? == self.eval_pred(q, depth + 1)?),
            WPred::ForallR { lo, hi, body } => {
                let l = self.eval_expr(lo, depth + 1)?;
                let h = self.eval_expr(hi, depth + 1)?;
                if l < h {
                    let count = h - l;
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let ok = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if !ok? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            WPred::ExistsR { lo, hi, body } => {
                let l = self.eval_expr(lo, depth + 1)?;
                let h = self.eval_expr(hi, depth + 1)?;
                if l < h {
                    let count = h - l;
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let ok = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if ok? {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
            WPred::LetIn { val, body } => {
                let v = self.eval_expr(val, depth + 1)?;
                self.bvars.push(v);
                let res = self.eval_pred(body, depth + 1);
                self.bvars.pop();
                res
            }
        }
    }
}

fn eval_pure_requires(
    reqs: &[WPred],
    arrays: &[Vec<u64>],
    scalars: &[u64],
) -> Result<bool, String> {
    for pred in reqs {
        let mut ctx = PureEvalCtx::new(arrays, scalars);
        if !ctx.eval_pred(pred, 0)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[derive(Default)]
struct PureRequireHints {
    sort_asc: BTreeSet<usize>,
    strict_asc: BTreeSet<usize>,
    sort_desc: BTreeSet<usize>,
    equal_lens: bool,
    literals: Vec<u64>,
}

impl PureRequireHints {
    fn collect_pred(&mut self, pred: &WPred, in_forall: bool) {
        match pred {
            WPred::Tt | WPred::Ff => {}
            WPred::Cmp { op, lhs, rhs } => {
                self.collect_expr(lhs);
                self.collect_expr(rhs);
                if matches!(op, CmpOp::Eq)
                    && matches!(lhs.as_ref(), WExpr::ArrLen(_))
                    && matches!(rhs.as_ref(), WExpr::ArrLen(_))
                {
                    self.equal_lens = true;
                }
                if in_forall
                    && let (WExpr::ArrElem { arr_idx: a, .. }, WExpr::ArrElem { arr_idx: b, .. }) =
                        (lhs.as_ref(), rhs.as_ref())
                    && a == b
                {
                    match op {
                        CmpOp::Le => {
                            self.sort_asc.insert(*a);
                        }
                        CmpOp::Lt => {
                            self.sort_asc.insert(*a);
                            self.strict_asc.insert(*a);
                        }
                        CmpOp::Ge | CmpOp::Gt => {
                            self.sort_desc.insert(*a);
                        }
                        _ => {}
                    }
                }
            }
            WPred::Not(p) => self.collect_pred(p, in_forall),
            WPred::And(p, q) | WPred::Or(p, q) | WPred::Imp(p, q) | WPred::Iff(p, q) => {
                self.collect_pred(p, in_forall);
                self.collect_pred(q, in_forall);
            }
            WPred::ForallR { lo, hi, body } => {
                self.collect_expr(lo);
                self.collect_expr(hi);
                self.collect_pred(body, true);
            }
            WPred::ExistsR { lo, hi, body } => {
                self.collect_expr(lo);
                self.collect_expr(hi);
                self.collect_pred(body, in_forall);
            }
            WPred::LetIn { val, body } => {
                self.collect_expr(val);
                self.collect_pred(body, in_forall);
            }
        }
    }

    fn collect_expr(&mut self, expr: &WExpr) {
        match expr {
            WExpr::Lit(v) => {
                if !self.literals.contains(v) && self.literals.len() < 16 {
                    self.literals.push(*v);
                }
            }
            WExpr::ArrElem { idx, .. } | WExpr::State { idx, .. } | WExpr::OldState { idx, .. } => {
                self.collect_expr(idx)
            }
            WExpr::BinOp { lhs, rhs, .. } => {
                self.collect_expr(lhs);
                self.collect_expr(rhs);
            }
            WExpr::Bit { word, bit_idx }
            | WExpr::SetBit { word, bit_idx }
            | WExpr::ClearBit { word, bit_idx } => {
                self.collect_expr(word);
                self.collect_expr(bit_idx);
            }
            WExpr::Popcount(w) => self.collect_expr(w),
            WExpr::Ite {
                cond,
                then_expr,
                else_expr,
            } => {
                self.collect_pred(cond, false);
                self.collect_expr(then_expr);
                self.collect_expr(else_expr);
            }
            WExpr::LetIn { val, body } => {
                self.collect_expr(val);
                self.collect_expr(body);
            }
            WExpr::SumRange { lo, hi, body } => {
                self.collect_expr(lo);
                self.collect_expr(hi);
                self.collect_expr(body);
            }
            WExpr::CountRange { lo, hi, body } => {
                self.collect_expr(lo);
                self.collect_expr(hi);
                self.collect_pred(body, false);
            }
            WExpr::Scalar(_) | WExpr::ArrLen(_) | WExpr::OutWord(_) | WExpr::BVar(_) => {}
        }
    }
}

fn generate_pure_step_inputs(
    array_bounds: &[(u64, u64)],
    scalar_count: usize,
    left_reqs: &[WPred],
    right_reqs: &[WPred],
    hints: &PureRequireHints,
    step: usize,
    rng: &mut SplitMix64,
) -> Result<(Vec<u64>, [u64; 5]), String> {
    let has_reqs = !left_reqs.is_empty() || !right_reqs.is_empty();

    let max_attempts = if has_reqs {
        MAX_PURE_PRECOND_ATTEMPTS
    } else {
        1
    };

    for attempt in 0..max_attempts {
        let mut arrays: Vec<Vec<u64>> = Vec::with_capacity(array_bounds.len());
        let mut shared_len: Option<u64> = None;
        if (hints.equal_lens || attempt % 5 == 3) && !array_bounds.is_empty() {
            let lo = array_bounds.iter().map(|&(l, _)| l).max().unwrap_or(0);
            let hi = array_bounds
                .iter()
                .map(|&(_, h)| h)
                .min()
                .unwrap_or(lo)
                .min(lo.saturating_add(16))
                .max(lo);
            if lo <= hi {
                shared_len = Some(if step == 0 && attempt == 0 && hi >= 4 && lo <= 4 {
                    4
                } else {
                    rng.gen_range(lo, hi)
                });
            }
        }

        for (arr_idx, &(lo, hi)) in array_bounds.iter().enumerate() {
            let clamped_hi = hi.min(lo.saturating_add(16)).max(lo);
            let len = shared_len.unwrap_or_else(|| {
                if step == 0 && attempt == 0 && clamped_hi >= 4 && lo <= 4 {
                    4
                } else {
                    rng.gen_range(lo, clamped_hi)
                }
            });

            let mut arr = Vec::with_capacity(len as usize);
            let pattern = (step + attempt) % 4;
            for elem_pos in 0..len {
                let v = if !has_reqs {
                    // Deliberately mix tie-dense small domains (0..4) with wider values and
                    // boundaries so differing tie-breaking policies surface immediately!
                    match pattern {
                        0 => rng.gen_range(0, 3),
                        1 => 7,
                        2 => match rng.next_u64() % 5 {
                            0 => 0,
                            1 => 1,
                            2 => rng.gen_range(0, 5),
                            3 => 100,
                            _ => u64::MAX,
                        },
                        _ => rng.gen_range(0, 8),
                    }
                } else {
                    match attempt % 6 {
                        0 => rng.gen_range(0, 32),
                        1 => rng.gen_range(1, 64),
                        2 => elem_pos
                            .saturating_mul(2)
                            .saturating_add(rng.gen_range(0, 3)),
                        3 => rng.gen_range(0, 8),
                        4 => {
                            if !hints.literals.is_empty() && rng.chance_percent(40) {
                                let base = hints.literals
                                    [(rng.next_u64() as usize) % hints.literals.len()];
                                base.saturating_sub(rng.gen_range(0, 2))
                            } else {
                                rng.gen_range(0, 16)
                            }
                        }
                        _ => rng.gen_range(0, 100),
                    }
                };
                arr.push(v);
            }

            if has_reqs {
                // Apply detected ordering hints immediately on early attempts, and explore
                // canonical orderings on fallback attempts.
                let want_strict_asc =
                    hints.strict_asc.contains(&arr_idx) || (attempt >= 8 && attempt % 4 == 1);
                let want_sort_asc =
                    hints.sort_asc.contains(&arr_idx) || (attempt >= 8 && attempt % 4 == 0);
                let want_sort_desc =
                    hints.sort_desc.contains(&arr_idx) || (attempt >= 8 && attempt % 4 == 2);

                if want_strict_asc {
                    arr.sort_unstable();
                    for k in 1..arr.len() {
                        if arr[k] <= arr[k - 1] {
                            arr[k] = arr[k - 1].saturating_add(1);
                        }
                    }
                } else if want_sort_asc {
                    arr.sort_unstable();
                } else if want_sort_desc {
                    arr.sort_unstable();
                    arr.reverse();
                }
            }

            arrays.push(arr);
        }

        let mut scalars = Vec::with_capacity(scalar_count);
        for _ in 0..scalar_count {
            let s = if has_reqs && !arrays.is_empty() && !arrays[0].is_empty() {
                match (step + attempt) % 5 {
                    0 | 1 => {
                        let pick = (rng.next_u64() as usize) % arrays[0].len();
                        arrays[0][pick]
                    }
                    2 => {
                        let pick = (rng.next_u64() as usize) % arrays[0].len();
                        arrays[0][pick].saturating_add(1)
                    }
                    3 => {
                        if !hints.literals.is_empty() && rng.chance_percent(50) {
                            hints.literals[(rng.next_u64() as usize) % hints.literals.len()]
                        } else {
                            0
                        }
                    }
                    _ => rng.gen_range(0, 64),
                }
            } else {
                match rng.next_u64() % 4 {
                    0 => 0,
                    1 => rng.gen_range(0, 5),
                    2 => arrays.first().and_then(|a| a.first().copied()).unwrap_or(1),
                    _ => rng.gen_range(0, 16),
                }
            };
            scalars.push(s);
        }

        if !has_reqs
            || (eval_pure_requires(left_reqs, &arrays, &scalars)?
                && eval_pure_requires(right_reqs, &arrays, &scalars)?)
        {
            let mut flat_inputs = Vec::new();
            let mut meta_args = [0u64; 5];
            let mut meta_idx = 0usize;
            for arr in &arrays {
                meta_args[meta_idx] = arr.len() as u64;
                meta_idx += 1;
                flat_inputs.extend_from_slice(arr);
            }
            for &s in &scalars {
                meta_args[meta_idx] = s;
                meta_idx += 1;
            }
            return Ok((flat_inputs, meta_args));
        }
    }

    Err(format!(
        "compare-specs step {step}: failed to generate an in-domain input satisfying both left and right pure `require` preconditions after {MAX_PURE_PRECOND_ATTEMPTS} attempts"
    ))
}

fn select_static_bound_pair(
    left_receipt: Option<CostVec>,
    right_receipt: Option<CostVec>,
    left_static: CostVec,
    right_static: CostVec,
) -> (CostVec, CostVec) {
    // NEVER mix one side's receipt `CostBound` against the other side's raw static word count!
    match (left_receipt, right_receipt) {
        (Some(lc), Some(rc)) => (lc, rc),
        _ => (left_static, right_static),
    }
}

fn compare_pure_specs(
    lp: &LoweredPureSpec,
    rp: &LoweredPureSpec,
    left: &TargetMeta<'_>,
    right: &TargetMeta<'_>,
    config: &CompareSpecsConfig,
) -> Result<CompareSpecsReport, String> {
    if lp.array_bounds.len() != rp.array_bounds.len() {
        return Err(format!(
            "pure input array count mismatch: left '{}' has {}, right '{}' has {}",
            left.label,
            lp.array_bounds.len(),
            right.label,
            rp.array_bounds.len()
        ));
    }
    if lp.scalar_count != rp.scalar_count {
        return Err(format!(
            "pure scalar arg count mismatch: left '{}' has {}, right '{}' has {}",
            left.label, lp.scalar_count, right.label, rp.scalar_count
        ));
    }
    if lp.out_is_array != rp.out_is_array {
        return Err(format!(
            "pure output kind mismatch: left '{}' out_is_array={}, right '{}' out_is_array={}",
            left.label, lp.out_is_array, right.label, rp.out_is_array
        ));
    }

    let mut shared_bounds = Vec::with_capacity(lp.array_bounds.len());
    for (&(lmin, lmax), &(rmin, rmax)) in lp.array_bounds.iter().zip(rp.array_bounds.iter()) {
        let lo = lmin.max(rmin);
        let hi = lmax.min(rmax);
        if lo > hi {
            return Err(format!(
                "disjoint pure array length bounds between '{}' ({lmin}..={lmax}) and '{}' ({rmin}..={rmax})",
                left.label, right.label
            ));
        }
        shared_bounds.push((lo, hi.min(lo.saturating_add(16)).max(lo)));
    }

    let out_words = lp.out_words.max(rp.out_words);
    compare_pure_raw(
        left,
        right,
        &shared_bounds,
        lp.scalar_count,
        out_words,
        lp.out_is_array,
        &lp.requires,
        &rp.requires,
        config,
    )
}

#[allow(clippy::too_many_arguments)]
fn compare_pure_raw(
    left: &TargetMeta<'_>,
    right: &TargetMeta<'_>,
    array_bounds: &[(u64, u64)],
    scalar_count: usize,
    out_words: usize,
    out_is_array: bool,
    left_requires: &[WPred],
    right_requires: &[WPred],
    config: &CompareSpecsConfig,
) -> Result<CompareSpecsReport, String> {
    if array_bounds.len() + scalar_count > MAX_PURE_ABI_ARGS {
        return Err(format!(
            "pure ABI metadata args ({}) exceeds MAX_PURE_ABI_ARGS ({MAX_PURE_ABI_ARGS})",
            array_bounds.len() + scalar_count
        ));
    }

    let left_bytes = encode_program_bytes(left.words);
    let right_bytes = encode_program_bytes(right.words);
    let left_sha = sha256(&left_bytes);
    let right_sha = sha256(&right_bytes);
    let left_static_opt = try_static_rv64_cost(left.words);
    let right_static_opt = try_static_rv64_cost(right.words);
    let left_static = left_static_opt.unwrap_or_else(|| static_rv64_cost(left.words));
    let right_static = right_static_opt.unwrap_or_else(|| static_rv64_cost(right.words));
    let (left_static_bound, right_static_bound) = select_static_bound_pair(
        left.receipt_cost,
        right.receipt_cost,
        left_static,
        right_static,
    );

    let mut req_hints = PureRequireHints::default();
    for p in left_requires.iter().chain(right_requires.iter()) {
        req_hints.collect_pred(p, false);
    }

    let mut rng = SplitMix64::new(config.seed ^ 0xc0a9_a5e5_900d_0001);

    let mut equivalent_steps = 0usize;
    let mut diverging_steps = 0usize;
    let mut reply_diffs = 0usize;
    let mut post_state_diffs = 0usize;
    let mut divergences = Vec::new();
    let mut left_dynamic_total = CostVec::default();
    let mut right_dynamic_total = CostVec::default();
    let mut dynamic_comparable = true;
    let mut step_records: Vec<(usize, SideStepOutcome, SideStepOutcome)> =
        Vec::with_capacity(config.steps);

    for step in 0..config.steps {
        let (flat_inputs, meta_args) = generate_pure_step_inputs(
            array_bounds,
            scalar_count,
            left_requires,
            right_requires,
            &req_hints,
            step,
            &mut rng,
        )?;

        let elf_mode = ElfMode::Pure {
            meta_args,
            out_words,
            out_is_array,
        };

        let VerifiedRunOutput::Pure(lo) =
            run_verified_binary(left.words, &flat_inputs, elf_mode)
                .map_err(|e| format!("compare-specs step {step} left QEMU failure: {e}"))?
        else {
            unreachable!();
        };
        let VerifiedRunOutput::Pure(ro) = run_verified_binary(right.words, &flat_inputs, elf_mode)
            .map_err(|e| format!("compare-specs step {step} right QEMU failure: {e}"))?
        else {
            unreachable!();
        };

        let left_dyn =
            measure_rv64im_dynamic_cost(left.words, &flat_inputs, elf_mode, MAX_DYNAMIC_COST_STEPS);
        let right_dyn = measure_rv64im_dynamic_cost(
            right.words,
            &flat_inputs,
            elf_mode,
            MAX_DYNAMIC_COST_STEPS,
        );

        let (left_step_cost, right_step_cost) = match (left_dyn, right_dyn) {
            (Some(lc), Some(rc)) if dynamic_comparable => {
                left_dynamic_total = add_cost(left_dynamic_total, lc);
                right_dynamic_total = add_cost(right_dynamic_total, rc);
                (lc, rc)
            }
            _ => {
                dynamic_comparable = false;
                (left_static_bound, right_static_bound)
            }
        };

        // On array-output pure specs (`out_is_array == true`), `x10` is an unspecified scratch
        // register and ONLY `out_words` at `OUT_BASE` defines the return value!
        let (left_reply, right_reply) = if out_is_array {
            (0, 0)
        } else {
            (lo.scalar, ro.scalar)
        };

        let left_out = SideStepOutcome {
            status: 0,
            reply: left_reply,
            post_state: lo.out_words,
            effects: Vec::new(),
            cost: left_step_cost,
        };
        let right_out = SideStepOutcome {
            status: 0,
            reply: right_reply,
            post_state: ro.out_words,
            effects: Vec::new(),
            cost: right_step_cost,
        };

        let mut diff_fields = Vec::new();
        if !out_is_array && left_out.reply != right_out.reply {
            diff_fields.push("reply".to_string());
            reply_diffs += 1;
        }
        if left_out.post_state != right_out.post_state {
            diff_fields.push("post_state".to_string());
            post_state_diffs += 1;
        }

        if diff_fields.is_empty() {
            equivalent_steps += 1;
        } else {
            diverging_steps += 1;
            if divergences.len() < config.max_recorded_diffs {
                divergences.push(StepDivergence {
                    step,
                    input: CompareInput::Pure {
                        input_words: flat_inputs,
                        meta_args,
                    },
                    left: left_out.clone(),
                    right: right_out.clone(),
                    diff_fields,
                });
            }
        }

        step_records.push((step, left_out, right_out));
    }

    // NEVER mix dynamic step counts from earlier steps with static `CostBound` units on fallback!
    if !dynamic_comparable {
        for div in &mut divergences {
            div.left.cost = left_static_bound;
            div.right.cost = right_static_bound;
        }
        for (_, l, r) in &mut step_records {
            l.cost = left_static_bound;
            r.cost = right_static_bound;
        }
    }

    let (left_total_cost, right_total_cost, dynamic_verdict, cost_source) = if dynamic_comparable {
        (
            left_dynamic_total,
            right_dynamic_total,
            compare_runtime_cost(left_dynamic_total, right_dynamic_total),
            "dynamic".to_string(),
        )
    } else {
        (
            left_static_bound,
            right_static_bound,
            DominanceVerdict::Incomparable,
            "static_bound".to_string(),
        )
    };
    let static_verdict = match (left_static_opt, right_static_opt) {
        (Some(ls), Some(rs)) => compare_runtime_cost(ls, rs),
        _ => DominanceVerdict::Incomparable,
    };

    let mut trace = init_compare_trace(left_sha, right_sha, "pure", config.seed, config.steps);
    for (step, lo, ro) in &step_records {
        hash_compare_step(&mut trace, *step, lo, ro);
    }
    let trace_digest = finalize_compare_trace(trace, left_total_cost, right_total_cost);
    let cost = CostComparison {
        left_total_cost,
        right_total_cost,
        left_static_cost: left_static,
        right_static_cost: right_static,
        left_code_bytes: left_bytes.len(),
        right_code_bytes: right_bytes.len(),
        left_receipt_cost: left.receipt_cost,
        right_receipt_cost: right.receipt_cost,
        dynamic_comparable,
        dynamic_verdict,
        static_verdict,
        cost_source,
    };

    Ok(CompareSpecsReport {
        left_label: left.label.clone(),
        right_label: right.label.clone(),
        left_behavior_id: left.behavior_id,
        right_behavior_id: right.behavior_id,
        left_bin_sha256: left_sha,
        right_bin_sha256: right_sha,
        kind: "pure".to_string(),
        comparison_mode: if out_is_array {
            "pure_array_out".to_string()
        } else {
            "pure_scalar_out".to_string()
        },
        seed: config.seed,
        steps: config.steps,
        equivalent_steps,
        diverging_steps,
        status_diffs: 0,
        reply_diffs,
        post_state_diffs,
        effect_diffs: 0,
        left_only_handlers: Vec::new(),
        right_only_handlers: Vec::new(),
        handler_signature_diffs: Vec::new(),
        divergences,
        cost,
        trace_digest,
    })
}

#[allow(clippy::too_many_arguments)]
fn compare_machine_pair(
    left: &TargetMeta<'_>,
    right: &TargetMeta<'_>,
    kind: &str,
    mut left_state: Vec<u64>,
    mut right_state: Vec<u64>,
    compare_post_state: bool,
    max_effects: usize,
    gen_source: MachineGenSource,
    left_only_handlers: Vec<String>,
    right_only_handlers: Vec<String>,
    handler_signature_diffs: Vec<String>,
    config: &CompareSpecsConfig,
) -> Result<CompareSpecsReport, String> {
    let left_bytes = encode_program_bytes(left.words);
    let right_bytes = encode_program_bytes(right.words);
    let left_sha = sha256(&left_bytes);
    let right_sha = sha256(&right_bytes);
    let left_static_opt = try_static_rv64_cost(left.words);
    let right_static_opt = try_static_rv64_cost(right.words);
    let left_static = left_static_opt.unwrap_or_else(|| static_rv64_cost(left.words));
    let right_static = right_static_opt.unwrap_or_else(|| static_rv64_cost(right.words));
    let (left_static_bound, right_static_bound) = select_static_bound_pair(
        left.receipt_cost,
        right.receipt_cost,
        left_static,
        right_static,
    );

    let mut rng = SplitMix64::new(config.seed ^ 0xc0a9_a5e5_900d_0002);

    let left_out_words = left_state.len();
    let right_out_words = right_state.len();
    let mut sim_clock: u64 = 10;
    let mut timer_skews: u64 = 0;

    let mut equivalent_steps = 0usize;
    let mut diverging_steps = 0usize;
    let mut status_diffs = 0usize;
    let mut reply_diffs = 0usize;
    let mut post_state_diffs = 0usize;
    let mut effect_diffs = 0usize;
    let mut divergences = Vec::new();
    let mut left_dynamic_total = CostVec::default();
    let mut right_dynamic_total = CostVec::default();
    let mut dynamic_comparable = true;
    let mut step_records: Vec<(usize, SideStepOutcome, SideStepOutcome)> =
        Vec::with_capacity(config.steps);

    for step in 0..config.steps {
        let (cmd, args) = match &gen_source {
            MachineGenSource::SpecMeta {
                handlers,
                fields,
                literal_hints,
            } => generate_sim_message_public(
                &mut rng,
                handlers,
                fields,
                literal_hints,
                &mut sim_clock,
                &mut timer_skews,
            ),
            MachineGenSource::Raw {
                cmd_count,
                arg_upper_bound,
            } => {
                let cmd = if rng.chance_percent(10) {
                    cmd_count.saturating_add(1)
                } else {
                    rng.next_u64() % *cmd_count
                };
                let args = [
                    rng.next_u64() % *arg_upper_bound,
                    rng.next_u64() % *arg_upper_bound,
                    1 + (rng.next_u64() % *arg_upper_bound),
                ];
                (cmd, args)
            }
        };

        let left_elf_mode = ElfMode::Machine {
            cmd,
            args,
            out_words: left_out_words,
            max_effects,
        };
        let right_elf_mode = ElfMode::Machine {
            cmd,
            args,
            out_words: right_out_words,
            max_effects,
        };

        let pre_left = left_state.clone();
        let pre_right = right_state.clone();

        let VerifiedRunOutput::Machine(lo) =
            run_verified_binary(left.words, &pre_left, left_elf_mode)
                .map_err(|e| format!("compare-specs step {step} left QEMU failure: {e}"))?
        else {
            unreachable!();
        };
        let VerifiedRunOutput::Machine(ro) =
            run_verified_binary(right.words, &pre_right, right_elf_mode)
                .map_err(|e| format!("compare-specs step {step} right QEMU failure: {e}"))?
        else {
            unreachable!();
        };

        let left_dyn = measure_rv64im_dynamic_cost(
            left.words,
            &pre_left,
            left_elf_mode,
            MAX_DYNAMIC_COST_STEPS,
        );
        let right_dyn = measure_rv64im_dynamic_cost(
            right.words,
            &pre_right,
            right_elf_mode,
            MAX_DYNAMIC_COST_STEPS,
        );

        let (left_step_cost, right_step_cost) = match (left_dyn, right_dyn) {
            (Some(lc), Some(rc)) if dynamic_comparable => {
                left_dynamic_total = add_cost(left_dynamic_total, lc);
                right_dynamic_total = add_cost(right_dynamic_total, rc);
                (lc, rc)
            }
            _ => {
                dynamic_comparable = false;
                (left_static_bound, right_static_bound)
            }
        };

        if lo.status == 0 {
            left_state = lo.post_state.clone();
        }
        if ro.status == 0 {
            right_state = ro.post_state.clone();
        }

        let left_out = SideStepOutcome {
            status: lo.status,
            reply: lo.reply,
            post_state: lo.post_state,
            effects: lo.effects,
            cost: left_step_cost,
        };
        let right_out = SideStepOutcome {
            status: ro.status,
            reply: ro.reply,
            post_state: ro.post_state,
            effects: ro.effects,
            cost: right_step_cost,
        };

        let mut diff_fields = Vec::new();
        if left_out.status != right_out.status {
            diff_fields.push("status".to_string());
            status_diffs += 1;
        }
        if left_out.reply != right_out.reply {
            diff_fields.push("reply".to_string());
            reply_diffs += 1;
        }
        if compare_post_state && left_out.post_state != right_out.post_state {
            diff_fields.push("post_state".to_string());
            post_state_diffs += 1;
        }
        if left_out.effects != right_out.effects {
            diff_fields.push("effects".to_string());
            effect_diffs += 1;
        }

        if diff_fields.is_empty() {
            equivalent_steps += 1;
        } else {
            diverging_steps += 1;
            if divergences.len() < config.max_recorded_diffs {
                divergences.push(StepDivergence {
                    step,
                    input: CompareInput::Machine {
                        cmd,
                        args,
                        pre_state_left: pre_left,
                        pre_state_right: pre_right,
                    },
                    left: left_out.clone(),
                    right: right_out.clone(),
                    diff_fields,
                });
            }
            if config.sync_state_on_diverge && compare_post_state {
                right_state = left_state.clone();
            }
        }

        step_records.push((step, left_out, right_out));
    }

    // NEVER mix dynamic step counts from earlier steps with static `CostBound` units on fallback!
    if !dynamic_comparable {
        for div in &mut divergences {
            div.left.cost = left_static_bound;
            div.right.cost = right_static_bound;
        }
        for (_, l, r) in &mut step_records {
            l.cost = left_static_bound;
            r.cost = right_static_bound;
        }
    }

    let (left_total_cost, right_total_cost, dynamic_verdict, cost_source) = if dynamic_comparable {
        (
            left_dynamic_total,
            right_dynamic_total,
            compare_runtime_cost(left_dynamic_total, right_dynamic_total),
            "dynamic".to_string(),
        )
    } else {
        (
            left_static_bound,
            right_static_bound,
            DominanceVerdict::Incomparable,
            "static_bound".to_string(),
        )
    };
    let static_verdict = match (left_static_opt, right_static_opt) {
        (Some(ls), Some(rs)) => compare_runtime_cost(ls, rs),
        _ => DominanceVerdict::Incomparable,
    };

    let mut trace = init_compare_trace(left_sha, right_sha, kind, config.seed, config.steps);
    for (step, lo, ro) in &step_records {
        hash_compare_step(&mut trace, *step, lo, ro);
    }
    let trace_digest = finalize_compare_trace(trace, left_total_cost, right_total_cost);
    let cost = CostComparison {
        left_total_cost,
        right_total_cost,
        left_static_cost: left_static,
        right_static_cost: right_static,
        left_code_bytes: left_bytes.len(),
        right_code_bytes: right_bytes.len(),
        left_receipt_cost: left.receipt_cost,
        right_receipt_cost: right.receipt_cost,
        dynamic_comparable,
        dynamic_verdict,
        static_verdict,
        cost_source,
    };

    Ok(CompareSpecsReport {
        left_label: left.label.clone(),
        right_label: right.label.clone(),
        left_behavior_id: left.behavior_id,
        right_behavior_id: right.behavior_id,
        left_bin_sha256: left_sha,
        right_bin_sha256: right_sha,
        kind: kind.to_string(),
        comparison_mode: if compare_post_state {
            "full_state_and_io".to_string()
        } else {
            "public_io_only".to_string()
        },
        seed: config.seed,
        steps: config.steps,
        equivalent_steps,
        diverging_steps,
        status_diffs,
        reply_diffs,
        post_state_diffs,
        effect_diffs,
        left_only_handlers,
        right_only_handlers,
        handler_signature_diffs,
        divergences,
        cost,
        trace_digest,
    })
}

fn init_compare_trace(
    left_sha: Digest,
    right_sha: Digest,
    kind: &str,
    seed: u64,
    steps: usize,
) -> Hasher {
    let mut h = Hasher::new();
    h.update_domain(COMPARE_TRACE_DOMAIN);
    h.update_len_prefixed(left_sha.as_bytes());
    h.update_len_prefixed(right_sha.as_bytes());
    h.update_len_prefixed(kind.as_bytes());
    h.update(&seed.to_le_bytes());
    h.update(&(steps as u64).to_le_bytes());
    h
}

fn hash_side_outcome(h: &mut Hasher, out: &SideStepOutcome) {
    h.update(&out.status.to_le_bytes());
    h.update(&out.reply.to_le_bytes());
    h.update(&(out.post_state.len() as u64).to_le_bytes());
    for &w in &out.post_state {
        h.update(&w.to_le_bytes());
    }
    h.update(&(out.effects.len() as u64).to_le_bytes());
    for eff in &out.effects {
        h.update(&eff.tag.to_le_bytes());
        h.update(&eff.arg0.to_le_bytes());
        h.update(&eff.arg1.to_le_bytes());
        h.update(&eff.arg2.to_le_bytes());
    }
    h.update(&out.cost.alu.to_le_bytes());
    h.update(&out.cost.mem.to_le_bytes());
    h.update(&out.cost.branch.to_le_bytes());
    h.update(&out.cost.mul_div.to_le_bytes());
}

fn hash_compare_step(h: &mut Hasher, step: usize, left: &SideStepOutcome, right: &SideStepOutcome) {
    h.update(&(step as u64).to_le_bytes());
    hash_side_outcome(h, left);
    hash_side_outcome(h, right);
}

fn finalize_compare_trace(mut h: Hasher, left_cost: CostVec, right_cost: CostVec) -> Digest {
    for c in [left_cost, right_cost] {
        h.update(&c.alu.to_le_bytes());
        h.update(&c.mem.to_le_bytes());
        h.update(&c.branch.to_le_bytes());
        h.update(&c.mul_div.to_le_bytes());
    }
    h.finalize()
}

fn effect_to_json(eff: &EffectRecord) -> JsonValue {
    JsonValue::object(vec![
        ("tag", JsonValue::Uint(eff.tag)),
        ("arg0", JsonValue::Uint(eff.arg0)),
        ("arg1", JsonValue::Uint(eff.arg1)),
        ("arg2", JsonValue::Uint(eff.arg2)),
    ])
}

fn cost_vec_to_json(c: CostVec) -> JsonValue {
    JsonValue::object(vec![
        ("alu", JsonValue::Uint(c.alu)),
        ("mem", JsonValue::Uint(c.mem)),
        ("branch", JsonValue::Uint(c.branch)),
        ("mul_div", JsonValue::Uint(c.mul_div)),
        ("total", JsonValue::Uint(c.total())),
    ])
}

fn dominance_label(v: DominanceVerdict) -> &'static str {
    match v {
        DominanceVerdict::Dominates => "dominates",
        DominanceVerdict::Dominated => "dominated",
        DominanceVerdict::Equal => "equal",
        DominanceVerdict::Incomparable => "incomparable",
    }
}
