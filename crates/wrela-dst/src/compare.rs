//! v3 Side-by-Side Compiled Spec & Binary Comparison (`wrela compare-specs`).
//!
//! Runs two compiled verified `.wrela` spec drafts (resolved from `.cas/heads/app/` or passed as
//! explicit verified RV64IM binary pairs) over the **exact same** seeded `SplitMix64` DST
//! input/event trace, comparing per-step `status`, `reply`, `post_state`, `effects`, and 4-axis
//! `CostVec` (`alu`, `mem`, `branch`, `mul_div`) with monotone `DominanceVerdict` classification.

use std::fmt::Write as _;
use std::path::Path;

use wrela_gate::cas::CasStore;
use wrela_gate::elf::{
    EffectRecord, ElfMode, VerifiedRunOutput, encode_program_bytes, read_program_file,
    run_verified_binary,
};
use wrela_gate::json::JsonValue;
use wrela_gate::kernel_id::{KernelId, kernel_identity_digest};
use wrela_gate::policy::{DominanceVerdict, compare_runtime_cost};
use wrela_serve::validate_state_domain;
use wrela_spec::{
    BehaviorId, CheckedSpec, CostVec, Digest, HandlerMeta, Hasher, LoweredPureSpec, LoweredSpec,
    MAX_PURE_ABI_ARGS, StateFieldMeta, sha256,
};

use crate::cli::{
    DstFlags, load_and_check_spec, parse_u64_csv, resolve_cas_store, resolve_repo_root,
};
use crate::rv64_cost::{
    add_cost, measure_rv64im_dynamic_cost, static_rv64_cost, try_static_rv64_cost,
};
use crate::{SplitMix64, derive_dst_init_state, generate_sim_message_public};

const COMPARE_TRACE_DOMAIN: &str = "wrela.dst.compare_specs.v1";
const MAX_DYNAMIC_COST_STEPS: usize = 200_000;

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
                    JsonValue::Array(pre_state_left.iter().copied().map(JsonValue::Uint).collect()),
                ),
                (
                    "pre_state_right",
                    JsonValue::Array(
                        pre_state_right.iter().copied().map(JsonValue::Uint).collect(),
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
                JsonValue::Array(self.post_state.iter().copied().map(JsonValue::Uint).collect()),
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
            ("right_static_cost", cost_vec_to_json(self.right_static_cost)),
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
    pub seed: u64,
    pub steps: usize,
    pub equivalent_steps: usize,
    pub diverging_steps: usize,
    pub status_diffs: usize,
    pub reply_diffs: usize,
    pub post_state_diffs: usize,
    pub effect_diffs: usize,
    pub divergences: Vec<StepDivergence>,
    pub cost: CostComparison,
    pub trace_digest: Digest,
}

impl CompareSpecsReport {
    pub fn is_behaviorally_equivalent(&self) -> bool {
        self.diverging_steps == 0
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
                "divergences",
                JsonValue::Array(self.divergences.iter().map(StepDivergence::to_json).collect()),
            ),
            ("cost", self.cost.to_json()),
            ("trace_digest", JsonValue::Str(self.trace_digest.to_hex())),
        ])
    }

    /// Formats a clean human-readable side-by-side comparison summary.
    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        let verdict_str = if self.diverging_steps == 0 {
            "EQUIVALENT"
        } else {
            "DIVERGED"
        };
        let _ = writeln!(
            out,
            "COMPARE-SPECS [{}] '{}' vs '{}' (kind={}, seed={}, steps={}, equivalent={}, diverging={})",
            verdict_str,
            self.left_label,
            self.right_label,
            self.kind,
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
    kernel_id: KernelId,
    config: &CompareSpecsConfig,
) -> Result<CompareSpecsReport, String> {
    if config.steps == 0 {
        return Err("compare-specs --steps must be >= 1".to_string());
    }

    let left_ver = cas
        .resolve_verified_app_binary(left.behavior_id, None, kernel_id)
        .map_err(|e| format!("failed to load verified binary for left '{}': {e}", left.name()))?;
    let right_ver = cas
        .resolve_verified_app_binary(right.behavior_id, None, kernel_id)
        .map_err(|e| {
            format!(
                "failed to load verified binary for right '{}': {e}",
                right.name()
            )
        })?;

    if !config.allow_budget_mismatch {
        if left_ver.receipt.body.deploy_id != Some(left.deploy_id) {
            return Err(format!(
                "left verified receipt {} deploy_id mismatch (pass --allow-budget-mismatch to override)",
                left_ver.receipt.receipt_id
            ));
        }
        if right_ver.receipt.body.deploy_id != Some(right.deploy_id) {
            return Err(format!(
                "right verified receipt {} deploy_id mismatch (pass --allow-budget-mismatch to override)",
                right_ver.receipt.receipt_id
            ));
        }
    }

    let left_meta = TargetMeta {
        label: left.name().to_string(),
        behavior_id: Some(left.behavior_id),
        words: &left_ver.words,
        receipt_cost: Some(left_ver.receipt.body.representative_cost),
    };
    let right_meta = TargetMeta {
        label: right.name().to_string(),
        behavior_id: Some(right.behavior_id),
        words: &right_ver.words,
        receipt_cost: Some(right_ver.receipt.body.representative_cost),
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
            if left_words != right_words {
                return Err(format!(
                    "state_word_count mismatch: left '{}' has {left_words} words, right '{}' has {right_words} words",
                    left.name(),
                    right.name()
                ));
            }
            let init_state = match config.init_state.as_ref() {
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
                init_state,
                max_effects,
                MachineGenSource::SpecMeta {
                    handlers: left.handlers(),
                    fields: left.state_fields(),
                },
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
                init_state,
                *max_effects,
                MachineGenSource::Raw {
                    cmd_count: (*cmd_count).max(1),
                    arg_upper_bound: (*arg_upper_bound).max(1),
                },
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
        let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
        let (_, checked_a) = load_and_check_spec(Path::new(spec_a_path), &root)?;
        let (_, checked_b) = load_and_check_spec(Path::new(spec_b_path), &root)?;
        run_compare_specs(&checked_a, &checked_b, &cas, kernel_id, &cfg)?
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

enum MachineGenSource<'a> {
    SpecMeta {
        handlers: &'a [HandlerMeta],
        fields: &'a [StateFieldMeta],
    },
    Raw {
        cmd_count: u64,
        arg_upper_bound: u64,
    },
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
        config,
    )
}

fn compare_pure_raw(
    left: &TargetMeta<'_>,
    right: &TargetMeta<'_>,
    array_bounds: &[(u64, u64)],
    scalar_count: usize,
    out_words: usize,
    out_is_array: bool,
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
    let left_fallback_step = left.receipt_cost.unwrap_or(left_static);
    let right_fallback_step = right.receipt_cost.unwrap_or(right_static);

    let mut rng = SplitMix64::new(config.seed ^ 0xc0a9_a5e5_900d_0001);
    let mut trace = init_compare_trace(left_sha, right_sha, "pure", config.seed, config.steps);

    let mut equivalent_steps = 0usize;
    let mut diverging_steps = 0usize;
    let mut reply_diffs = 0usize;
    let mut post_state_diffs = 0usize;
    let mut divergences = Vec::new();
    let mut left_dynamic_total = CostVec::default();
    let mut right_dynamic_total = CostVec::default();
    let mut left_fallback_total = CostVec::default();
    let mut right_fallback_total = CostVec::default();
    let mut dynamic_comparable = true;

    for step in 0..config.steps {
        let mut flat_inputs = Vec::new();
        let mut meta_args = [0u64; 5];
        let mut meta_idx = 0usize;

        for &(lo, hi) in array_bounds {
            let clamped_hi = hi.min(lo.saturating_add(16)).max(lo);
            let len = if step == 0 && clamped_hi >= 4 && lo <= 4 {
                4
            } else {
                rng.gen_range(lo, clamped_hi)
            };
            meta_args[meta_idx] = len;
            meta_idx += 1;

            // Deliberately mix tie-dense small domains (0..4) with wider values and boundaries
            // so differing tie-breaking policies surface immediately!
            let pattern = step % 4;
            for _ in 0..len {
                let v = match pattern {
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
                };
                flat_inputs.push(v);
            }
        }

        for _ in 0..scalar_count {
            meta_args[meta_idx] = match rng.next_u64() % 4 {
                0 => 0,
                1 => rng.gen_range(0, 5),
                2 => flat_inputs.first().copied().unwrap_or(1),
                _ => rng.gen_range(0, 16),
            };
            meta_idx += 1;
        }

        let elf_mode = ElfMode::Pure {
            meta_args,
            out_words,
            out_is_array,
        };

        let VerifiedRunOutput::Pure(lo) = run_verified_binary(left.words, &flat_inputs, elf_mode)
            .map_err(|e| format!("compare-specs step {step} left QEMU failure: {e}"))?
        else {
            unreachable!();
        };
        let VerifiedRunOutput::Pure(ro) = run_verified_binary(right.words, &flat_inputs, elf_mode)
            .map_err(|e| format!("compare-specs step {step} right QEMU failure: {e}"))?
        else {
            unreachable!();
        };

        let left_dyn = measure_rv64im_dynamic_cost(
            left.words,
            &flat_inputs,
            elf_mode,
            MAX_DYNAMIC_COST_STEPS,
        );
        let right_dyn = measure_rv64im_dynamic_cost(
            right.words,
            &flat_inputs,
            elf_mode,
            MAX_DYNAMIC_COST_STEPS,
        );
        left_fallback_total = add_cost(left_fallback_total, left_fallback_step);
        right_fallback_total = add_cost(right_fallback_total, right_fallback_step);

        // NEVER mix one side's dynamic loop cost against the other side's static/receipt fallback!
        let (left_step_cost, right_step_cost) = match (left_dyn, right_dyn) {
            (Some(lc), Some(rc)) => {
                left_dynamic_total = add_cost(left_dynamic_total, lc);
                right_dynamic_total = add_cost(right_dynamic_total, rc);
                (lc, rc)
            }
            _ => {
                dynamic_comparable = false;
                (left_fallback_step, right_fallback_step)
            }
        };

        let left_out = SideStepOutcome {
            status: 0,
            reply: lo.scalar,
            post_state: lo.out_words,
            effects: Vec::new(),
            cost: left_step_cost,
        };
        let right_out = SideStepOutcome {
            status: 0,
            reply: ro.scalar,
            post_state: ro.out_words,
            effects: Vec::new(),
            cost: right_step_cost,
        };

        let mut diff_fields = Vec::new();
        if left_out.reply != right_out.reply {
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
                        input_words: flat_inputs.clone(),
                        meta_args,
                    },
                    left: left_out.clone(),
                    right: right_out.clone(),
                    diff_fields,
                });
            }
        }

        hash_compare_step(&mut trace, step, &left_out, &right_out);
    }

    let (left_total_cost, right_total_cost, dynamic_verdict, cost_source) = if dynamic_comparable {
        (
            left_dynamic_total,
            right_dynamic_total,
            compare_runtime_cost(left_dynamic_total, right_dynamic_total),
            "rv64im_dynamic".to_string(),
        )
    } else {
        (
            left_fallback_total,
            right_fallback_total,
            DominanceVerdict::Incomparable,
            "static_fallback".to_string(),
        )
    };
    let static_verdict = match (left_static_opt, right_static_opt) {
        (Some(ls), Some(rs)) => compare_runtime_cost(ls, rs),
        _ => DominanceVerdict::Incomparable,
    };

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
        seed: config.seed,
        steps: config.steps,
        equivalent_steps,
        diverging_steps,
        status_diffs: 0,
        reply_diffs,
        post_state_diffs,
        effect_diffs: 0,
        divergences,
        cost,
        trace_digest,
    })
}

fn compare_machine_pair(
    left: &TargetMeta<'_>,
    right: &TargetMeta<'_>,
    kind: &str,
    init_state: Vec<u64>,
    max_effects: usize,
    gen_source: MachineGenSource<'_>,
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
    let left_fallback_step = left.receipt_cost.unwrap_or(left_static);
    let right_fallback_step = right.receipt_cost.unwrap_or(right_static);

    let mut rng = SplitMix64::new(config.seed ^ 0xc0a9_a5e5_900d_0002);
    let mut trace = init_compare_trace(left_sha, right_sha, kind, config.seed, config.steps);

    let mut left_state = init_state.clone();
    let mut right_state = init_state;
    let out_words = left_state.len();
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
    let mut left_fallback_total = CostVec::default();
    let mut right_fallback_total = CostVec::default();
    let mut dynamic_comparable = true;

    for step in 0..config.steps {
        let (cmd, args) = match &gen_source {
            MachineGenSource::SpecMeta { handlers, fields } => generate_sim_message_public(
                &mut rng,
                handlers,
                fields,
                false,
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

        let elf_mode = ElfMode::Machine {
            cmd,
            args,
            out_words,
            max_effects,
        };

        let pre_left = left_state.clone();
        let pre_right = right_state.clone();

        let VerifiedRunOutput::Machine(lo) =
            run_verified_binary(left.words, &pre_left, elf_mode)
                .map_err(|e| format!("compare-specs step {step} left QEMU failure: {e}"))?
        else {
            unreachable!();
        };
        let VerifiedRunOutput::Machine(ro) =
            run_verified_binary(right.words, &pre_right, elf_mode)
                .map_err(|e| format!("compare-specs step {step} right QEMU failure: {e}"))?
        else {
            unreachable!();
        };

        let left_dyn = measure_rv64im_dynamic_cost(
            left.words,
            &pre_left,
            elf_mode,
            MAX_DYNAMIC_COST_STEPS,
        );
        let right_dyn = measure_rv64im_dynamic_cost(
            right.words,
            &pre_right,
            elf_mode,
            MAX_DYNAMIC_COST_STEPS,
        );
        left_fallback_total = add_cost(left_fallback_total, left_fallback_step);
        right_fallback_total = add_cost(right_fallback_total, right_fallback_step);

        // NEVER mix one side's dynamic loop cost against the other side's static/receipt fallback!
        let (left_step_cost, right_step_cost) = match (left_dyn, right_dyn) {
            (Some(lc), Some(rc)) => {
                left_dynamic_total = add_cost(left_dynamic_total, lc);
                right_dynamic_total = add_cost(right_dynamic_total, rc);
                (lc, rc)
            }
            _ => {
                dynamic_comparable = false;
                (left_fallback_step, right_fallback_step)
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
        if left_out.post_state != right_out.post_state {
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
            if config.sync_state_on_diverge {
                right_state = left_state.clone();
            }
        }

        hash_compare_step(&mut trace, step, &left_out, &right_out);
    }

    let (left_total_cost, right_total_cost, dynamic_verdict, cost_source) = if dynamic_comparable {
        (
            left_dynamic_total,
            right_dynamic_total,
            compare_runtime_cost(left_dynamic_total, right_dynamic_total),
            "rv64im_dynamic".to_string(),
        )
    } else {
        (
            left_fallback_total,
            right_fallback_total,
            DominanceVerdict::Incomparable,
            "static_fallback".to_string(),
        )
    };
    let static_verdict = match (left_static_opt, right_static_opt) {
        (Some(ls), Some(rs)) => compare_runtime_cost(ls, rs),
        _ => DominanceVerdict::Incomparable,
    };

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
        seed: config.seed,
        steps: config.steps,
        equivalent_steps,
        diverging_steps,
        status_diffs,
        reply_diffs,
        post_state_diffs,
        effect_diffs,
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

fn hash_compare_step(
    h: &mut Hasher,
    step: usize,
    left: &SideStepOutcome,
    right: &SideStepOutcome,
) {
    h.update(&(step as u64).to_le_bytes());
    hash_side_outcome(h, left);
    hash_side_outcome(h, right);
}

fn finalize_compare_trace(
    mut h: Hasher,
    left_cost: CostVec,
    right_cost: CostVec,
) -> Digest {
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
