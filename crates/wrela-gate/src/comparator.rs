//! Six-kernel Lean `--paranoid` comparator bouncer, cone-filtered `leanexport` driver,
//! fast `try-proof` feedback runner, and Stage-2 `CheckerMode` (`CheckerSound`) support.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use wrela_spec::{
    CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CostBound, Digest, LEAN_SPECIAL_CONSTS,
    LoweredSpec, MAX_PROGRAM_WORDS, PERMITTED_AXIOMS, encode_cost_bound_wire, encode_spec_wire,
};

use crate::cas::{CasError, CasStore};
use crate::elf::MAX_INPUT_WORDS;
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::KernelId;

/// Minimum number of independent proof kernels required for `--paranoid` admission.
pub const MIN_PARANOID_KERNELS: usize = 6;

/// Default wall-clock timeout for sandboxed Lean compilation, inspection, and export.
const DEFAULT_SANDBOX_TIMEOUT: Duration = Duration::from_secs(120);

/// Default wall-clock timeout for `lake comparator` and `lake check`.
const DEFAULT_COMPARATOR_TIMEOUT: Duration = Duration::from_secs(300);

/// Reserved Lean top-level module names that untrusted stdlib modules may NEVER shadow.
pub const RESERVED_STDLIB_MODULES: &[&str] = &[
    "Init",
    "Std",
    "Lean",
    "Wrela",
    "Challenge",
    "Solution",
    "Core",
    "Lake",
];

/// Validates that an untrusted distilled stdlib module name is a clean single-segment ASCII
/// Lean identifier and does NOT collide (exact or top-level segment) with any reserved module.
pub fn validate_stdlib_module_name(name: &str) -> Result<(), ComparatorError> {
    if name.is_empty() {
        return Err(ComparatorError::InvalidInput(
            "stdlib module name must be non-empty".to_string(),
        ));
    }
    let top = name.split('.').next().unwrap_or("");
    if RESERVED_STDLIB_MODULES.contains(&top) || RESERVED_STDLIB_MODULES.contains(&name) {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib module name '{name}' collides with reserved module '{top}'"
        )));
    }
    let mut chars = name.chars();
    let first = chars.next().unwrap();
    if !first.is_ascii_alphabetic() {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib module name '{name}' must start with an ASCII letter"
        )));
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib module name '{name}' must be a valid single-segment ASCII Lean identifier"
        )));
    }
    Ok(())
}

/// Definition hole names for Stage-2 `CheckerSound` challenge files.
pub const CHECKER_DEF_NAMES: &[&str] = &["checkerWords", "checkerCostBound"];

/// Theorem names for Stage-2 `CheckerSound` challenge files.
pub const CHECKER_THEOREM_NAMES: &[&str] = &[
    "checker_words_exact",
    "checker_cost_exact",
    "checker_sound",
];

/// Definition hole names for Stage-2 `CompilerSound` challenge files.
#[allow(dead_code)]
pub const COMPILER_DEF_NAMES: &[&str] = &["compilerWords", "compilerCostBound"];

/// Theorem names for Stage-2 `CompilerSound` challenge files.
#[allow(dead_code)]
pub const COMPILER_THEOREM_NAMES: &[&str] = &[
    "compiler_words_exact",
    "compiler_cost_exact",
    "compiler_sound",
];

static TEMP_COMP_SEQ: AtomicU64 = AtomicU64::new(0);
static LAKE_BUILD_LOCK: Mutex<()> = Mutex::new(());

/// One stdlib module mounted in topological order (dependencies strictly precede dependents)
/// inside the sandboxed Lean environment.
///
/// Prebuilt `.olean` mounts (`olean_path: Some(_)`) are copied into a dedicated read-only
/// staging directory mounted `--ro-bind` ahead of writable `sol_ws`, while source-only mounts
/// (`source_bytes: Some(_)`) are compiled inside `bwrap` in topological order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StdlibMount {
    pub module_name: String,
    pub olean_path: Option<PathBuf>,
    pub source_bytes: Option<Vec<u8>>,
}

impl StdlibMount {
    pub fn from_olean(module_name: impl Into<String>, olean_path: PathBuf) -> Self {
        Self {
            module_name: module_name.into(),
            olean_path: Some(olean_path),
            source_bytes: None,
        }
    }

    pub fn from_source(module_name: impl Into<String>, source_bytes: Vec<u8>) -> Self {
        Self {
            module_name: module_name.into(),
            olean_path: None,
            source_bytes: Some(source_bytes),
        }
    }
}

/// Verification checker slot selector (`--checker root` vs `--checker <k1_hash>`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckerMode {
    Root,
    VerifiedK1(Digest),
}

impl CheckerMode {
    pub fn parse(raw: &str) -> Result<Self, ComparatorError> {
        let s = raw.trim();
        if s.eq_ignore_ascii_case("root") {
            return Ok(Self::Root);
        }
        Digest::from_hex(s)
            .map(Self::VerifiedK1)
            .map_err(|e| ComparatorError::InvalidInput(format!("invalid --checker '{s}': {e}")))
    }

    pub fn label(&self) -> String {
        match self {
            Self::Root => "root".to_string(),
            Self::VerifiedK1(d) => format!("k1:{d}"),
        }
    }
}

/// Validates that the chosen `CheckerMode` is permitted under `expected_kernel_id`.
///
/// Fails closed if `VerifiedK1(digest)` is unknown in `.cas/verified/heads/checker/`,
/// tampered, or bound to a different `kernel_id`.
pub fn verify_checker_mode(
    mode: &CheckerMode,
    cas: &CasStore,
    expected_kernel_id: KernelId,
) -> Result<(), ComparatorError> {
    match mode {
        CheckerMode::Root => Ok(()),
        CheckerMode::VerifiedK1(bin_digest) => {
            cas.verify_checker_head(*bin_digest, expected_kernel_id)
                .map(|_| ())
                .map_err(ComparatorError::Cas)
        }
    }
}

/// Encodes `(spec, cand_words, cand_bound, proof_payload)` into the exact `List Word` wire format
/// decoded by `Wrela.Constitution.Bridge.decodeCheckerInputWire`:
/// - `encode_spec_wire(spec)` (tag 0=pure, 1=machine, 2=compose)
/// - `encode_cost_bound_wire(cand_bound)` (20 `U64` words: 4 axes x 5 fields)
/// - `[cand_words.len() as u64]` (`<= MAX_PROGRAM_WORDS`)
/// - `packedCandWords`: two 32-bit LE instructions per `u64` (bits 0..31 = word `2k`,
///   bits 32..63 = word `2k+1`, zero upper 32 bits if odd)
/// - `proof_payload`: optional trailing `u64` certificate words
///
/// Enforces total wire length `<= MAX_INPUT_WORDS` (1024).
pub fn encode_checker_payload(
    spec: &LoweredSpec,
    cand_words: &[u32],
    cand_bound: &CostBound,
    proof_payload: &[u64],
) -> Result<Vec<u64>, ComparatorError> {
    if cand_words.is_empty() || cand_words.len() > MAX_PROGRAM_WORDS {
        return Err(ComparatorError::InvalidInput(format!(
            "candidate word count {} outside valid ABI range 1..={MAX_PROGRAM_WORDS}",
            cand_words.len()
        )));
    }
    let cost_wire = encode_cost_bound_wire(cand_bound)
        .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?;
    let spec_wire = encode_spec_wire(spec);

    let mut wire = Vec::with_capacity(
        spec_wire.len() + cost_wire.len() + 1 + cand_words.len().div_ceil(2) + proof_payload.len(),
    );
    wire.extend_from_slice(&spec_wire);
    wire.extend_from_slice(&cost_wire);
    wire.push(cand_words.len() as u64);

    for chunk in cand_words.chunks(2) {
        let lo = chunk[0] as u64;
        let hi = chunk.get(1).copied().unwrap_or(0) as u64;
        wire.push(lo | (hi << 32));
    }

    wire.extend_from_slice(proof_payload);

    if wire.len() > MAX_INPUT_WORDS {
        return Err(ComparatorError::InvalidInput(format!(
            "encoded checker input wire ({} words) exceeds MAX_INPUT_WORDS ({MAX_INPUT_WORDS})",
            wire.len()
        )));
    }

    Ok(wire)
}

/// Emits a `Challenge.lean` file for Stage-2 verified checker admission (`wrela admit-checker`)
/// referencing `Wrela.Constitution.CostBound` and `Wrela.Constitution.CheckerSound`.
pub fn emit_checker_challenge_lean(
    k1_words: &[u32],
    cost: &CostBound,
) -> Result<String, ComparatorError> {
    if k1_words.is_empty() {
        return Err(ComparatorError::InvalidInput(
            "checker binary must contain at least one 32-bit RV64IM word".to_string(),
        ));
    }
    if k1_words.len() > MAX_PROGRAM_WORDS {
        return Err(ComparatorError::InvalidInput(format!(
            "checker binary length ({} words) exceeds ABI limit ({MAX_PROGRAM_WORDS} words)",
            k1_words.len()
        )));
    }
    if !cost.is_valid() {
        return Err(ComparatorError::InvalidInput(
            "checker CostBound must have linear denominator >= 1 on every axis".to_string(),
        ));
    }
    let words_list = k1_words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();
    Ok(format!(
        "import Wrela.Constitution.Bridge\n\n\
def checkerWords : List (BitVec 32) := sorry\n\n\
def checkerCostBound : Wrela.Constitution.CostBound := sorry\n\n\
theorem checker_words_exact :\n\
    checkerWords = [{words_list}] := sorry\n\n\
theorem checker_cost_exact :\n\
    checkerCostBound = {cost_literal} := sorry\n\n\
theorem checker_sound :\n\
    Wrela.Constitution.CheckerSound checkerWords checkerCostBound := sorry\n"
    ))
}

/// Emits a `Challenge.lean` file for Stage-2 verified compiler admission referencing
/// `Wrela.Constitution.CostBound` and `Wrela.Constitution.CompilerSound`.
#[allow(dead_code)]
pub fn emit_compiler_challenge_lean(
    compiler_words: &[u32],
    cost: &CostBound,
) -> Result<String, ComparatorError> {
    if compiler_words.is_empty() {
        return Err(ComparatorError::InvalidInput(
            "compiler binary must contain at least one 32-bit RV64IM word".to_string(),
        ));
    }
    if compiler_words.len() > MAX_PROGRAM_WORDS {
        return Err(ComparatorError::InvalidInput(format!(
            "compiler binary length ({} words) exceeds ABI limit ({MAX_PROGRAM_WORDS} words)",
            compiler_words.len()
        )));
    }
    if !cost.is_valid() {
        return Err(ComparatorError::InvalidInput(
            "compiler CostBound must have linear denominator >= 1 on every axis".to_string(),
        ));
    }
    let words_list = compiler_words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();
    Ok(format!(
        "import Wrela.Constitution.Bridge\n\n\
def compilerWords : List (BitVec 32) := sorry\n\n\
def compilerCostBound : Wrela.Constitution.CostBound := sorry\n\n\
theorem compiler_words_exact :\n\
    compilerWords = [{words_list}] := sorry\n\n\
theorem compiler_cost_exact :\n\
    compilerCostBound = {cost_literal} := sorry\n\n\
theorem compiler_sound :\n\
    Wrela.Constitution.CompilerSound compilerWords compilerCostBound := sorry\n"
    ))
}

/// Per-kernel verification result extracted from `lake comparator --paranoid --json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelDetail {
    pub name: String,
    pub passed: bool,
    pub judgement: String,
    pub message: String,
}

impl KernelDetail {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("name", JsonValue::from(self.name.as_str())),
            ("passed", JsonValue::Bool(self.passed)),
            ("judgement", JsonValue::from(self.judgement.as_str())),
            ("message", JsonValue::from(self.message.as_str())),
        ])
    }
}

/// Strictly parsed verdict from `lake comparator --paranoid --json`.
///
/// `accepted` is `true` IF AND ONLY IF:
/// - raw `judgement == "accepted"`,
/// - `sandboxed == true`,
/// - `kernels_total >= 6`,
/// - `kernels_ok == kernels_total`, and
/// - zero pipeline stages failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComparatorVerdict {
    pub accepted: bool,
    pub sandboxed: bool,
    pub kernels_ok: usize,
    pub kernels_total: usize,
    pub kernel_details: Vec<KernelDetail>,
    pub decls: Vec<String>,
    pub failure_stage: Option<String>,
    pub failure_reason: Option<String>,
}

impl ComparatorVerdict {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("accepted", JsonValue::Bool(self.accepted)),
            ("sandboxed", JsonValue::Bool(self.sandboxed)),
            ("kernels_ok", JsonValue::from(self.kernels_ok)),
            ("kernels_total", JsonValue::from(self.kernels_total)),
            (
                "kernel_details",
                JsonValue::Array(self.kernel_details.iter().map(KernelDetail::to_json).collect()),
            ),
            (
                "decls",
                JsonValue::Array(self.decls.iter().cloned().map(JsonValue::Str).collect()),
            ),
            (
                "failure_stage",
                match &self.failure_stage {
                    Some(s) => JsonValue::Str(s.clone()),
                    None => JsonValue::Null,
                },
            ),
            (
                "failure_reason",
                match &self.failure_reason {
                    Some(s) => JsonValue::Str(s.clone()),
                    None => JsonValue::Null,
                },
            ),
        ])
    }
}

/// Result of fast `wrela try-proof` feedback check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TryProofReport {
    pub ok: bool,
    pub stdout: String,
    pub stderr: String,
}

/// Error returned by comparator / leanexport / try-proof operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComparatorError {
    InvalidInput(String),
    Io { path: Option<PathBuf>, message: String },
    LeanBuildFailed { stage: String, stderr: String },
    ExportFailed { module: String, stderr: String },
    MalformedReport(String),
    Rejected(ComparatorVerdict),
    Cas(CasError),
}

impl fmt::Display for ComparatorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidInput(m) => write!(f, "invalid comparator input: {m}"),
            Self::Io {
                path: Some(p),
                message,
            } => write!(f, "comparator I/O error at {}: {message}", p.display()),
            Self::Io {
                path: None,
                message,
            } => write!(f, "comparator I/O error: {message}"),
            Self::LeanBuildFailed { stage, stderr } => {
                write!(f, "Lean elaboration failed during {stage}:\n{stderr}")
            }
            Self::ExportFailed { module, stderr } => {
                write!(f, "leanexport failed for module '{module}':\n{stderr}")
            }
            Self::MalformedReport(m) => write!(f, "malformed comparator JSON report: {m}"),
            Self::Rejected(v) => write!(
                f,
                "comparator rejected candidate (sandboxed={}, kernels={}/{}, stage={:?}): {}",
                v.sandboxed,
                v.kernels_ok,
                v.kernels_total,
                v.failure_stage,
                v.failure_reason.as_deref().unwrap_or("unknown reason")
            ),
            Self::Cas(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for ComparatorError {}

/// Builds the canonical `comparator.json` configuration consumed by `lake comparator`.
pub fn build_comparator_config_json(
    challenge_module: &str,
    solution_module: &str,
    def_names: &[&str],
    theorem_names: &[&str],
) -> JsonValue {
    JsonValue::object(vec![
        ("challenge_module", JsonValue::from(challenge_module)),
        ("solution_module", JsonValue::from(solution_module)),
        (
            "definition_names",
            JsonValue::Array(def_names.iter().map(|&s| JsonValue::from(s)).collect()),
        ),
        (
            "theorem_names",
            JsonValue::Array(theorem_names.iter().map(|&s| JsonValue::from(s)).collect()),
        ),
        (
            "permitted_axioms",
            JsonValue::Array(
                PERMITTED_AXIOMS
                    .iter()
                    .map(|&s| JsonValue::from(s))
                    .collect(),
            ),
        ),
    ])
}

/// Strictly parses a `lake comparator --paranoid --json` stdout payload into `ComparatorVerdict`
/// against the default application challenge definition & theorem names.
#[allow(dead_code)]
pub fn parse_comparator_report(json_str: &str) -> Result<ComparatorVerdict, ComparatorError> {
    parse_comparator_report_for(json_str, CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES)
}

fn parse_string_array_field(obj: &JsonValue, key: &str) -> Result<Vec<String>, ComparatorError> {
    let arr = obj
        .get(key)
        .and_then(JsonValue::as_array)
        .ok_or_else(|| {
            ComparatorError::MalformedReport(format!(
                "report.config.{key} must be an array of strings"
            ))
        })?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item.as_str().ok_or_else(|| {
            ComparatorError::MalformedReport(format!(
                "report.config.{key} contains non-string element"
            ))
        })?;
        out.push(s.to_string());
    }
    Ok(out)
}

fn string_slice_matches_exact_set(actual: &[String], expected: &[&str]) -> bool {
    let actual_set: BTreeSet<&str> = actual.iter().map(String::as_str).collect();
    let expected_set: BTreeSet<&str> = expected.iter().copied().collect();
    actual.len() == actual_set.len() && actual_set == expected_set
}

/// Strictly parses a `lake comparator --paranoid --json` stdout payload into `ComparatorVerdict`,
/// validating that:
/// - `judgement == "accepted"`,
/// - `sandboxed == true`,
/// - `compare_statements` and `check_axioms` are BOTH present with `"judgement": "success"`,
/// - `report.config` is a present, non-null JSON object matching `Challenge`/`Solution`,
///   `expected_defs`, `expected_theorems`, `PERMITTED_AXIOMS`, and empty/null `external_kernels`,
/// - `kernel_reports` has at least `MIN_PARANOID_KERNELS` unique kernels and ALL passed, and
/// - zero pipeline stages failed.
pub fn parse_comparator_report_for(
    json_str: &str,
    expected_defs: &[&str],
    expected_theorems: &[&str],
) -> Result<ComparatorVerdict, ComparatorError> {
    parse_comparator_report_with_modules(
        json_str,
        "Challenge",
        "Solution",
        expected_defs,
        expected_theorems,
    )
}

fn check_empty_or_null_external_kernels(cfg: &JsonValue) -> Result<Option<String>, ComparatorError> {
    for key in ["external_kernels", "external_kernels?"] {
        if let Some(val) = cfg.get(key) {
            match val {
                JsonValue::Null => {}
                JsonValue::Object(entries) if entries.is_empty() => {}
                JsonValue::Object(entries) => {
                    let names: Vec<&str> = entries.iter().map(|(k, _)| k.as_str()).collect();
                    return Ok(Some(format!(
                        "report.config.{key} must be empty/null under --paranoid, found {:?}",
                        names
                    )));
                }
                _ => {
                    return Err(ComparatorError::MalformedReport(format!(
                        "report.config.{key} must be an object or null"
                    )));
                }
            }
        }
    }
    for key in ["enable_nanoda", "enable_nanoda?"] {
        if let Some(val) = cfg.get(key) {
            match val {
                JsonValue::Null | JsonValue::Bool(false) => {}
                JsonValue::Bool(true) => {
                    return Ok(Some(format!(
                        "report.config.{key} must be false/null under --paranoid"
                    )));
                }
                _ => {
                    return Err(ComparatorError::MalformedReport(format!(
                        "report.config.{key} must be a bool or null"
                    )));
                }
            }
        }
    }
    Ok(None)
}

fn parse_comparator_report_with_modules(
    json_str: &str,
    expected_challenge_module: &str,
    expected_solution_module: &str,
    expected_defs: &[&str],
    expected_theorems: &[&str],
) -> Result<ComparatorVerdict, ComparatorError> {
    let trimmed = json_str.trim();
    if trimmed.is_empty() {
        return Err(ComparatorError::MalformedReport(
            "empty stdout from lake comparator".to_string(),
        ));
    }
    let root = parse_json(trimmed)
        .map_err(|e| ComparatorError::MalformedReport(format!("JSON parse error: {e}")))?;

    let raw_judgement = root
        .req_str("judgement")
        .map_err(ComparatorError::MalformedReport)?;
    let sandboxed = root
        .req_bool("sandboxed")
        .map_err(ComparatorError::MalformedReport)?;
    let report = root
        .req_object("report")
        .map_err(ComparatorError::MalformedReport)?;

    // Require `report.config` to be a present, non-null JSON object matching expected parameters.
    let cfg = report.req_object("config").map_err(|_| {
        ComparatorError::MalformedReport(
            "report.config must be a present, non-null JSON object".to_string(),
        )
    })?;
    let cfg_challenge_mod = cfg
        .req_str("challenge_module")
        .map_err(ComparatorError::MalformedReport)?;
    let cfg_solution_mod = cfg
        .req_str("solution_module")
        .map_err(ComparatorError::MalformedReport)?;
    let cfg_defs = parse_string_array_field(cfg, "definition_names")?;
    let cfg_thms = parse_string_array_field(cfg, "theorem_names")?;
    let cfg_axioms = parse_string_array_field(cfg, "permitted_axioms")?;

    let mut decls = Vec::with_capacity(cfg_defs.len() + cfg_thms.len());
    decls.extend(cfg_defs.iter().cloned());
    decls.extend(cfg_thms.iter().cloned());

    let mut config_mismatch: Option<String> = None;
    if cfg_challenge_mod != expected_challenge_module {
        config_mismatch = Some(format!(
            "report.config.challenge_module mismatch: expected '{expected_challenge_module}', got '{cfg_challenge_mod}'"
        ));
    } else if cfg_solution_mod != expected_solution_module {
        config_mismatch = Some(format!(
            "report.config.solution_module mismatch: expected '{expected_solution_module}', got '{cfg_solution_mod}'"
        ));
    } else if !string_slice_matches_exact_set(&cfg_defs, expected_defs) {
        config_mismatch = Some(format!(
            "report.config.definition_names mismatch: expected {:?}, got {:?}",
            expected_defs, cfg_defs
        ));
    } else if !string_slice_matches_exact_set(&cfg_thms, expected_theorems) {
        config_mismatch = Some(format!(
            "report.config.theorem_names mismatch: expected {:?}, got {:?}",
            expected_theorems, cfg_thms
        ));
    } else if !string_slice_matches_exact_set(&cfg_axioms, PERMITTED_AXIOMS) {
        config_mismatch = Some(format!(
            "report.config.permitted_axioms mismatch: expected {:?}, got {:?}",
            PERMITTED_AXIOMS, cfg_axioms
        ));
    } else if let Some(ext_err) = check_empty_or_null_external_kernels(cfg)? {
        config_mismatch = Some(ext_err);
    }

    // Inspect ordered pipeline stages for the first explicit failure.
    let mut failure_stage: Option<String> = None;
    let mut failure_reason: Option<String> = None;
    const STAGES: &[&str] = &[
        "resolve_dependencies",
        "build_challenge",
        "export_challenge",
        "build_solution",
        "export_solution",
        "compare_statements",
        "check_axioms",
    ];
    for &stage in STAGES {
        if let Some(stage_val) = report.get(stage)
            && !matches!(stage_val, JsonValue::Null)
            && let Some(j) = stage_val.get("judgement").and_then(JsonValue::as_str)
            && j != "success"
            && j != "skipped"
        {
            failure_stage = Some(stage.to_string());
            let msg = extract_stage_output_message(stage_val);
            failure_reason = Some(if msg.is_empty() {
                format!("stage '{stage}' returned judgement '{j}'")
            } else {
                msg
            });
            break;
        }
    }

    // Parse all kernel reports deterministically (sorted by kernel name) and assert uniqueness.
    let mut kernel_details = Vec::new();
    let mut seen_kernels = BTreeSet::new();
    if let Some(kr_val) = report.get("kernel_reports")
        && !matches!(kr_val, JsonValue::Null)
    {
        let entries = kr_val.as_object().ok_or_else(|| {
            ComparatorError::MalformedReport("report.kernel_reports must be an object".to_string())
        })?;
        let mut sorted: Vec<&(String, JsonValue)> = entries.iter().collect();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));

        for (name, detail) in sorted {
            if !seen_kernels.insert(name.as_str()) {
                return Err(ComparatorError::MalformedReport(format!(
                    "duplicate kernel name '{name}' in report.kernel_reports"
                )));
            }
            let j = detail
                .get("judgement")
                .and_then(JsonValue::as_str)
                .unwrap_or("unknown");
            let passed = j == "success";
            let message = extract_stage_output_message(detail);
            kernel_details.push(KernelDetail {
                name: name.clone(),
                passed,
                judgement: j.to_string(),
                message,
            });
        }
    }

    let kernels_total = kernel_details.len();
    let kernels_ok = kernel_details.iter().filter(|k| k.passed).count();

    // Verify mandatory stages `compare_statements` and `check_axioms` are BOTH present and `"success"`.
    let mut mandatory_stage_failure: Option<(String, String)> = None;
    for mandatory in ["compare_statements", "check_axioms"] {
        let status = report
            .get(mandatory)
            .filter(|v| !matches!(v, JsonValue::Null))
            .and_then(|v| v.get("judgement"))
            .and_then(JsonValue::as_str);
        if status != Some("success") {
            mandatory_stage_failure = Some((
                mandatory.to_string(),
                format!(
                    "mandatory stage '{mandatory}' must have judgement 'success' (found {:?})",
                    status
                ),
            ));
            break;
        }
    }

    let mut accepted = raw_judgement == "accepted"
        && sandboxed
        && config_mismatch.is_none()
        && failure_stage.is_none()
        && mandatory_stage_failure.is_none()
        && kernels_total >= MIN_PARANOID_KERNELS
        && kernels_ok == kernels_total;

    if !sandboxed {
        accepted = false;
        if failure_stage.is_none() {
            failure_stage = Some("sandbox".to_string());
            failure_reason = Some("comparator executed without bwrap sandbox".to_string());
        }
    } else if let Some(cfg_err) = config_mismatch {
        accepted = false;
        if failure_stage.is_none() {
            failure_stage = Some("config".to_string());
            failure_reason = Some(cfg_err);
        }
    } else if failure_stage.is_none()
        && (kernels_total < MIN_PARANOID_KERNELS || kernels_ok != kernels_total)
    {
        accepted = false;
        failure_stage = Some("kernel_reports".to_string());
        let failed_names: Vec<String> = kernel_details
            .iter()
            .filter(|k| !k.passed)
            .map(|k| {
                if k.message.is_empty() {
                    format!("{} ({})", k.name, k.judgement)
                } else {
                    format!("{}: {}", k.name, k.message)
                }
            })
            .collect();
        if !failed_names.is_empty() {
            failure_reason = Some(format!(
                "kernel verification failed ({kernels_ok}/{kernels_total}): {}",
                failed_names.join("; ")
            ));
        } else {
            failure_reason = Some(format!(
                "insufficient paranoid kernels: got {kernels_total}, required at least {MIN_PARANOID_KERNELS}"
            ));
        }
    } else if let Some((mstage, mreason)) = mandatory_stage_failure {
        accepted = false;
        if failure_stage.is_none() {
            failure_stage = Some(mstage);
            failure_reason = Some(mreason);
        }
    } else if raw_judgement != "accepted" && failure_stage.is_none() {
        accepted = false;
        failure_stage = Some("judgement".to_string());
        failure_reason = Some(format!("top-level judgement was '{raw_judgement}'"));
    }

    Ok(ComparatorVerdict {
        accepted,
        sandboxed,
        kernels_ok,
        kernels_total,
        kernel_details,
        decls,
        failure_stage,
        failure_reason,
    })
}

/// Strictly parses a `lake check --paranoid --json --from-export` stdout payload into `ComparatorVerdict`,
/// enforcing `judgement == "accepted"`, `sandboxed == true`, mandatory `check_axioms == "success"`,
/// zero failed stages, and at least `MIN_PARANOID_KERNELS` unique passing kernels.
pub fn parse_check_report(
    json_str: &str,
    decls: Vec<String>,
) -> Result<ComparatorVerdict, ComparatorError> {
    let trimmed = json_str.trim();
    if trimmed.is_empty() {
        return Err(ComparatorError::MalformedReport(
            "empty stdout from lake check".to_string(),
        ));
    }
    let root = parse_json(trimmed)
        .map_err(|e| ComparatorError::MalformedReport(format!("JSON parse error: {e}")))?;

    let raw_judgement = root
        .req_str("judgement")
        .map_err(ComparatorError::MalformedReport)?;
    let sandboxed = root
        .req_bool("sandboxed")
        .map_err(ComparatorError::MalformedReport)?;
    let report = root
        .req_object("report")
        .map_err(ComparatorError::MalformedReport)?;

    let mut failure_stage: Option<String> = None;
    let mut failure_reason: Option<String> = None;
    const CHECK_STAGES: &[&str] = &["resolve_dependencies", "build_report", "check_axioms"];
    for &stage in CHECK_STAGES {
        if let Some(stage_val) = report.get(stage)
            && !matches!(stage_val, JsonValue::Null)
            && let Some(j) = stage_val.get("judgement").and_then(JsonValue::as_str)
            && j != "success"
            && j != "skipped"
        {
            failure_stage = Some(stage.to_string());
            let msg = extract_stage_output_message(stage_val);
            failure_reason = Some(if msg.is_empty() {
                format!("stage '{stage}' returned judgement '{j}'")
            } else {
                msg
            });
            break;
        }
    }

    let mut kernel_details = Vec::new();
    let mut seen_kernels = BTreeSet::new();
    if let Some(kr_val) = report.get("kernel_reports")
        && !matches!(kr_val, JsonValue::Null)
    {
        let entries = kr_val.as_object().ok_or_else(|| {
            ComparatorError::MalformedReport("report.kernel_reports must be an object".to_string())
        })?;
        let mut sorted: Vec<&(String, JsonValue)> = entries.iter().collect();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));

        for (name, detail) in sorted {
            if !seen_kernels.insert(name.as_str()) {
                return Err(ComparatorError::MalformedReport(format!(
                    "duplicate kernel name '{name}' in report.kernel_reports"
                )));
            }
            let j = detail
                .get("judgement")
                .and_then(JsonValue::as_str)
                .unwrap_or("unknown");
            let passed = j == "success";
            let message = extract_stage_output_message(detail);
            kernel_details.push(KernelDetail {
                name: name.clone(),
                passed,
                judgement: j.to_string(),
                message,
            });
        }
    }

    let kernels_total = kernel_details.len();
    let kernels_ok = kernel_details.iter().filter(|k| k.passed).count();

    let ax_status = report
        .get("check_axioms")
        .filter(|v| !matches!(v, JsonValue::Null))
        .and_then(|v| v.get("judgement"))
        .and_then(JsonValue::as_str);
    let mandatory_ax_failure = if ax_status != Some("success") {
        Some((
            "check_axioms".to_string(),
            format!(
                "mandatory stage 'check_axioms' must have judgement 'success' (found {:?})",
                ax_status
            ),
        ))
    } else {
        None
    };

    let mut accepted = raw_judgement == "accepted"
        && sandboxed
        && failure_stage.is_none()
        && mandatory_ax_failure.is_none()
        && kernels_total >= MIN_PARANOID_KERNELS
        && kernels_ok == kernels_total;

    if !sandboxed {
        accepted = false;
        if failure_stage.is_none() {
            failure_stage = Some("sandbox".to_string());
            failure_reason = Some("lake check executed without bwrap sandbox".to_string());
        }
    } else if failure_stage.is_none()
        && (kernels_total < MIN_PARANOID_KERNELS || kernels_ok != kernels_total)
    {
        accepted = false;
        failure_stage = Some("kernel_reports".to_string());
        let failed_names: Vec<String> = kernel_details
            .iter()
            .filter(|k| !k.passed)
            .map(|k| {
                if k.message.is_empty() {
                    format!("{} ({})", k.name, k.judgement)
                } else {
                    format!("{}: {}", k.name, k.message)
                }
            })
            .collect();
        if !failed_names.is_empty() {
            failure_reason = Some(format!(
                "kernel verification failed ({kernels_ok}/{kernels_total}): {}",
                failed_names.join("; ")
            ));
        } else {
            failure_reason = Some(format!(
                "insufficient paranoid kernels: got {kernels_total}, required at least {MIN_PARANOID_KERNELS}"
            ));
        }
    } else if let Some((mstage, mreason)) = mandatory_ax_failure {
        accepted = false;
        if failure_stage.is_none() {
            failure_stage = Some(mstage);
            failure_reason = Some(mreason);
        }
    } else if raw_judgement != "accepted" && failure_stage.is_none() {
        accepted = false;
        failure_stage = Some("judgement".to_string());
        failure_reason = Some(format!("top-level judgement was '{raw_judgement}'"));
    }

    Ok(ComparatorVerdict {
        accepted,
        sandboxed,
        kernels_ok,
        kernels_total,
        kernel_details,
        decls,
        failure_stage,
        failure_reason,
    })
}

fn extract_stage_output_message(stage_val: &JsonValue) -> String {
    let Some(out) = stage_val.get("output") else {
        return String::new();
    };
    if let Some(s) = out.as_str() {
        return s.trim().to_string();
    }
    if let Some(str_obj) = out.get("str")
        && let Some(s) = str_obj.get("string").and_then(JsonValue::as_str)
    {
        return s.trim().to_string();
    }
    if let Some(proc_obj) = out.get("proc") {
        let stderr = proc_obj
            .get("stderr")
            .and_then(JsonValue::as_str)
            .unwrap_or("")
            .trim();
        let stdout = proc_obj
            .get("stdout")
            .and_then(JsonValue::as_str)
            .unwrap_or("")
            .trim();
        if !stderr.is_empty() && !stdout.is_empty() {
            return format!("{stderr}\n{stdout}");
        }
        if !stderr.is_empty() {
            return stderr.to_string();
        }
        return stdout.to_string();
    }
    String::new()
}

/// RAII temporary workspace cleaned up on drop.
struct TempWorkspace {
    dir: PathBuf,
}

impl TempWorkspace {
    fn create(prefix: &str) -> Result<Self, ComparatorError> {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("wrela_{prefix}_{}_{seq}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self { dir }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(ComparatorError::Io {
                        path: Some(dir),
                        message: e.to_string(),
                    });
                }
            }
        }
        Err(ComparatorError::Io {
            path: Some(base),
            message: format!("failed to allocate unique temporary workspace for '{prefix}'"),
        })
    }

    fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// Collects `.lean` stdlib source files from a file path or directory (sorted deterministically),
/// validating every module name against `validate_stdlib_module_name`.
pub fn collect_stdlib_sources(path: &Path) -> Result<Vec<(String, Vec<u8>)>, ComparatorError> {
    if path.is_file() {
        let name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| {
                ComparatorError::InvalidInput(format!("invalid stdlib path {}", path.display()))
            })?
            .to_string();
        validate_stdlib_module_name(&name)?;
        let bytes = fs::read(path).map_err(|e| ComparatorError::Io {
            path: Some(path.to_path_buf()),
            message: e.to_string(),
        })?;
        return Ok(vec![(name, bytes)]);
    }
    if path.is_dir() {
        let mut entries = Vec::new();
        for entry_res in fs::read_dir(path).map_err(|e| ComparatorError::Io {
            path: Some(path.to_path_buf()),
            message: e.to_string(),
        })? {
            let entry = entry_res.map_err(|e| ComparatorError::Io {
                path: Some(path.to_path_buf()),
                message: e.to_string(),
            })?;
            let p = entry.path();
            if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("lean") {
                let name = p
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .ok_or_else(|| {
                        ComparatorError::InvalidInput(format!("invalid stdlib filename {}", p.display()))
                    })?
                    .to_string();
                validate_stdlib_module_name(&name)?;
                let bytes = fs::read(&p).map_err(|e| ComparatorError::Io {
                    path: Some(p.clone()),
                    message: e.to_string(),
                })?;
                entries.push((name, bytes));
            }
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        return Ok(entries);
    }
    Err(ComparatorError::InvalidInput(format!(
        "stdlib path does not exist: {}",
        path.display()
    )))
}

/// Trusted Lean binary paths and environment variables resolved ONCE on the host from `repo_root`
/// (with zero untrusted code or untrusted modules present), then passed read-only into `bwrap`.
#[derive(Debug, Clone)]
struct TrustedLeanEnv {
    lean_bin: PathBuf,
    leanexport_bin: Option<PathBuf>,
    lean_path: String,
    lean_sysroot: Option<PathBuf>,
    ld_library_path: Option<String>,
}

impl TrustedLeanEnv {
    /// Returns the trusted `LEAN_PATH` with optional read-only stdlib `.olean` dir and
    /// writable `<extra_dir>` APPENDED AFTER all trusted entries
    /// (`<sysroot/lib/lean>:<repo/.lake/build/lib/lean>[:<ro_stdlib_dir>]:<extra_dir>`),
    /// so untrusted modules can NEVER shadow `Init`, `Std`, `Lean`, `Lake`, `Wrela`,
    /// or verified read-only parent stdlib `.olean`s.
    fn lean_path_with_appended(&self, ro_stdlib_dir: Option<&Path>, extra_dir: &Path) -> String {
        let mut parts: Vec<String> = Vec::new();
        if !self.lean_path.is_empty() {
            parts.push(self.lean_path.clone());
        }
        if let Some(ro) = ro_stdlib_dir {
            parts.push(ro.display().to_string());
        }
        parts.push(extra_dir.display().to_string());
        parts.join(":")
    }

    /// Minimal deterministic `PATH` inside `bwrap` exposing only `/usr/bin:/bin` plus the
    /// resolved Lean toolchain `bin` directory(ies).
    fn sandbox_path_env(&self) -> String {
        let mut parts: Vec<String> = vec!["/usr/bin".to_string(), "/bin".to_string()];
        let mut push_parent = |p: &Path| {
            if let Some(parent) = p.parent() {
                let s = parent.display().to_string();
                if !s.is_empty() && !parts.contains(&s) {
                    parts.push(s);
                }
            }
        };
        push_parent(&self.lean_bin);
        if let Some(ref exp) = self.leanexport_bin {
            push_parent(exp);
        }
        if let Some(ref sysroot) = self.lean_sysroot {
            let bin_dir = sysroot.join("bin");
            let s = bin_dir.display().to_string();
            if bin_dir.is_dir() && !parts.contains(&s) {
                parts.push(s);
            }
        }
        parts.join(":")
    }

    /// Returns ONLY the exact trusted host paths that must be `--ro-bind`ed back over the
    /// masked `/home`, `/root`, `/run`, `/var`, `/tmp` tmpfs mounts inside `bwrap`.
    fn sandbox_readable_paths(&self, extra_readable: &[PathBuf]) -> Vec<PathBuf> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        let mut add_if_exists = |p: PathBuf| {
            if p.exists() && seen.insert(p.clone()) {
                if let Ok(canon) = fs::canonicalize(&p)
                    && canon != p
                    && seen.insert(canon.clone())
                {
                    out.push(canon);
                }
                out.push(p);
            }
        };

        if let Some(ref sysroot) = self.lean_sysroot {
            add_if_exists(sysroot.clone());
        }
        if let Some(parent) = self.lean_bin.parent() {
            add_if_exists(parent.to_path_buf());
        }
        if let Some(ref exp) = self.leanexport_bin
            && let Some(parent) = exp.parent()
        {
            add_if_exists(parent.to_path_buf());
        }
        for entry in std::env::split_paths(&self.lean_path) {
            if !entry.as_os_str().is_empty() {
                add_if_exists(entry);
            }
        }
        if let Some(ref ld) = self.ld_library_path {
            for entry in std::env::split_paths(ld) {
                if !entry.as_os_str().is_empty() {
                    add_if_exists(entry);
                }
            }
        }
        for p in extra_readable {
            add_if_exists(p.clone());
        }
        out
    }

    fn sandbox_env_vars(
        &self,
        ro_stdlib_dir: Option<&Path>,
        appended_ws: &Path,
    ) -> Vec<(&'static str, String)> {
        let mut pairs = vec![
            ("PATH", self.sandbox_path_env()),
            (
                "LEAN_PATH",
                self.lean_path_with_appended(ro_stdlib_dir, appended_ws),
            ),
        ];
        if let Some(ref sysroot) = self.lean_sysroot {
            pairs.push(("LEAN_SYSROOT", sysroot.display().to_string()));
        }
        if let Some(ref ld) = self.ld_library_path {
            pairs.push(("LD_LIBRARY_PATH", ld.clone()));
        }
        pairs
    }
}

fn find_exe_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

/// Synchronizes `.lake/build/lib/lean/Wrela/**/*.olean` with the exact `.lean` sources hashed
/// into `kernel_id` BEFORE compiling or verifying any candidate or stdlib module.
/// Serialized via `LAKE_BUILD_LOCK` so parallel threads never race on `.lake/build`.
pub fn sync_trusted_wrela_oleans(repo_root: &Path) -> Result<(), ComparatorError> {
    let _guard = LAKE_BUILD_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let output = Command::new("lake")
        .args(["build", "Wrela"])
        .current_dir(repo_root)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: Some(repo_root.to_path_buf()),
            message: format!("failed to invoke `lake build Wrela`: {e}"),
        })?;

    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: "lake build Wrela".to_string(),
            stderr: combine_process_output(&output),
        });
    }
    Ok(())
}

fn parse_trusted_lean_env_markers(stdout: &str) -> Result<TrustedLeanEnv, ComparatorError> {
    let mut lean_str: Option<String> = None;
    let mut leanexport_str: Option<String> = None;
    let mut sysroot_str: Option<String> = None;
    let mut raw_lean_path: Option<String> = None;
    let mut ld_library_path: Option<String> = None;

    for raw_line in stdout.lines() {
        let line = raw_line.trim_end_matches('\r');
        if let Some(v) = line.strip_prefix("WRELA_ENV_LEAN=") {
            lean_str = Some(v.trim().to_string());
        } else if let Some(v) = line.strip_prefix("WRELA_ENV_LEANEXPORT=") {
            leanexport_str = Some(v.trim().to_string());
        } else if let Some(v) = line.strip_prefix("WRELA_ENV_SYSROOT=") {
            sysroot_str = Some(v.trim().to_string());
        } else if let Some(v) = line.strip_prefix("WRELA_ENV_LEAN_PATH=") {
            raw_lean_path = Some(v.trim().to_string());
        } else if let Some(v) = line.strip_prefix("WRELA_ENV_LD_LIBRARY_PATH=") {
            ld_library_path = Some(v.trim().to_string());
        }
    }

    let lean_s = lean_str.unwrap_or_default();
    if lean_s.is_empty() {
        return Err(ComparatorError::Io {
            path: None,
            message: "`lake env` did not emit a non-empty WRELA_ENV_LEAN marker".to_string(),
        });
    }

    let lean_sysroot = sysroot_str
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    // Prefer real binaries inside `lean_sysroot/bin` over elan shims (since `~/.elan/bin`
    // is masked by `--tmpfs /home` inside `bwrap`, while `lean_sysroot` is bound read-only).
    let lean_bin = lean_sysroot
        .as_ref()
        .map(|sr| sr.join("bin").join("lean"))
        .filter(|p| p.is_file())
        .unwrap_or_else(|| PathBuf::from(&lean_s));
    let leanexport_bin = lean_sysroot
        .as_ref()
        .map(|sr| sr.join("bin").join("leanexport"))
        .filter(|p| p.is_file())
        .or_else(|| {
            leanexport_str
                .filter(|s| !s.is_empty())
                .map(PathBuf::from)
        });

    let mut lean_path_entries: Vec<PathBuf> = Vec::new();
    // Prepend `<sysroot>/lib/lean` ahead of project LEAN_PATH so Init/Std/Lean/Lake are
    // guaranteed to precede any appended untrusted workspace directory!
    if let Some(ref sysroot) = lean_sysroot {
        let std_lib = sysroot.join("lib").join("lean");
        if std_lib.is_dir() {
            lean_path_entries.push(std_lib);
        }
    }
    if let Some(lp) = raw_lean_path {
        for entry in std::env::split_paths(&lp) {
            if !entry.as_os_str().is_empty() && !lean_path_entries.contains(&entry) {
                lean_path_entries.push(entry);
            }
        }
    }
    let lean_path = std::env::join_paths(&lean_path_entries)
        .map(|os| os.to_string_lossy().into_owned())
        .unwrap_or_else(|_| {
            lean_path_entries
                .iter()
                .map(|p| p.display().to_string())
                .collect::<Vec<_>>()
                .join(":")
        });

    Ok(TrustedLeanEnv {
        lean_bin,
        leanexport_bin,
        lean_path,
        lean_sysroot,
        ld_library_path: ld_library_path.filter(|s| !s.is_empty()),
    })
}

pub fn find_leanexport(repo_root: &Path) -> Option<PathBuf> {
    resolve_trusted_lean_env(repo_root)
        .ok()
        .and_then(|env| env.leanexport_bin)
}

fn resolve_trusted_lean_env(repo_root: &Path) -> Result<TrustedLeanEnv, ComparatorError> {
    let probe_script = concat!(
        "lean_bin=\"$(command -v lean || true)\"\n",
        "leanexport_bin=\"$(command -v leanexport || true)\"\n",
        "sysroot=\"${LEAN_SYSROOT:-}\"\n",
        "if [ -z \"$sysroot\" ] && [ -n \"$lean_bin\" ]; then\n",
        "  sysroot=\"$(\"$lean_bin\" --print-prefix 2>/dev/null || true)\"\n",
        "fi\n",
        "printf 'WRELA_ENV_LEAN=%s\\n' \"$lean_bin\"\n",
        "printf 'WRELA_ENV_LEANEXPORT=%s\\n' \"$leanexport_bin\"\n",
        "printf 'WRELA_ENV_SYSROOT=%s\\n' \"$sysroot\"\n",
        "printf 'WRELA_ENV_LEAN_PATH=%s\\n' \"${LEAN_PATH:-}\"\n",
        "printf 'WRELA_ENV_LD_LIBRARY_PATH=%s\\n' \"${LD_LIBRARY_PATH:-}\"\n",
    );
    let output = Command::new("lake")
        .args(["env", "sh", "-c", probe_script])
        .current_dir(repo_root)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: Some(repo_root.to_path_buf()),
            message: format!("failed to resolve trusted Lean environment via `lake env`: {e}"),
        })?;

    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: "resolve trusted lake env".to_string(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        });
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    parse_trusted_lean_env_markers(&stdout)
}

fn build_bwrap_args(
    work_dir: &Path,
    writable: bool,
    readable_paths: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
) -> Vec<OsString> {
    let mut bwrap_args: Vec<OsString> = vec![
        "--ro-bind".into(),
        "/".into(),
        "/".into(),
    ];
    // Mask sensitive host directories (mirroring Lake/CLI/Check.lean:buildSandboxArgs).
    for mask_dir in ["/home", "/root", "/run", "/run/user", "/var", "/tmp"] {
        if Path::new(mask_dir).exists() {
            bwrap_args.push("--tmpfs".into());
            bwrap_args.push(mask_dir.into());
        }
    }
    bwrap_args.extend([
        OsString::from("--dir"),
        "/tmp/home".into(),
        "--dev".into(),
        "/dev".into(),
        "--proc".into(),
        "/proc".into(),
        "--clearenv".into(),
    ]);

    // Selectively bind back ONLY explicitly trusted readable host paths (toolchain, LEAN_PATH).
    let mut bound = BTreeSet::new();
    for p in readable_paths {
        if p.exists() && bound.insert(p.clone()) {
            bwrap_args.push("--ro-bind".into());
            bwrap_args.push(p.as_os_str().to_os_string());
            bwrap_args.push(p.as_os_str().to_os_string());
        }
    }

    // Mount work_dir writable ONLY during compilation (`writable == true`); read-only otherwise.
    bwrap_args.push(if writable { "--bind" } else { "--ro-bind" }.into());
    bwrap_args.push(work_dir.as_os_str().to_os_string());
    bwrap_args.push(work_dir.as_os_str().to_os_string());

    let mut has_path = false;
    for &(k, v) in envs {
        if k == "HOME" {
            continue;
        }
        if k == "PATH" {
            has_path = true;
        }
        bwrap_args.push("--setenv".into());
        bwrap_args.push(k.into());
        bwrap_args.push(v.into());
    }
    if !has_path {
        bwrap_args.push("--setenv".into());
        bwrap_args.push("PATH".into());
        bwrap_args.push("/usr/bin:/bin".into());
    }
    // Always set HOME last so it wins over any caller-supplied value.
    bwrap_args.extend([
        OsString::from("--setenv"),
        "HOME".into(),
        "/tmp/home".into(),
        "--unshare-all".into(),
        "--hostname".into(),
        "wrela-sandbox".into(),
        "--new-session".into(),
        "--die-with-parent".into(),
        "--chdir".into(),
        work_dir.as_os_str().to_os_string(),
        "--".into(),
    ]);
    for arg in args {
        bwrap_args.push(arg.to_os_string());
    }
    bwrap_args
}

pub(crate) fn wait_with_timeout(
    mut child: std::process::Child,
    work_dir: &Path,
    timeout: Duration,
) -> Result<Output, ComparatorError> {
    let mut stdout_pipe = child.stdout.take().ok_or_else(|| ComparatorError::Io {
        path: Some(work_dir.to_path_buf()),
        message: "missing sandbox child stdout pipe".to_string(),
    })?;
    let mut stderr_pipe = child.stderr.take().ok_or_else(|| ComparatorError::Io {
        path: Some(work_dir.to_path_buf()),
        message: "missing sandbox child stderr pipe".to_string(),
    })?;

    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe.read_to_end(&mut buf);
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe.read_to_end(&mut buf);
        buf
    });

    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(ComparatorError::LeanBuildFailed {
                        stage: "bwrap sandbox timeout".to_string(),
                        stderr: format!(
                            "sandboxed process exceeded wall-clock timeout of {} s",
                            timeout.as_secs()
                        ),
                    });
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(ComparatorError::Io {
                    path: Some(work_dir.to_path_buf()),
                    message: format!("error waiting on sandboxed child: {e}"),
                });
            }
        }
    };

    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    Ok(Output {
        status,
        stdout,
        stderr,
    })
}

/// Runs a command inside a hardened `bwrap` sandbox mirroring `Lake/CLI/Check.lean:buildSandboxArgs`:
/// - clears host environment (`env_clear()` + `--clearenv`),
/// - binds `/` read-only and masks `/home`, `/root`, `/run`, `/run/user`, `/var`, `/tmp`,
/// - selectively `--ro-bind`s back ONLY trusted `readable_paths`,
/// - binds `work_dir` writable ONLY when `writable == true` (read-only otherwise),
/// - isolates all namespaces (`--unshare-all --new-session --die-with-parent`),
/// - enforces a wall-clock timeout.
pub(crate) fn run_in_bwrap_sandbox(
    work_dir: &Path,
    writable: bool,
    readable_paths: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
) -> Result<Output, ComparatorError> {
    let bwrap_bin = find_exe_on_path("bwrap").ok_or_else(|| ComparatorError::Io {
        path: Some(work_dir.to_path_buf()),
        message: "`bwrap` not found on PATH; refusing to run untrusted code unsandboxed"
            .to_string(),
    })?;
    let bwrap_args = build_bwrap_args(work_dir, writable, readable_paths, args, envs);
    let child = Command::new(&bwrap_bin)
        .env_clear()
        .args(&bwrap_args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| ComparatorError::Io {
            path: Some(work_dir.to_path_buf()),
            message: format!("failed to invoke `bwrap` sandbox: {e}"),
        })?;
    wait_with_timeout(child, work_dir, DEFAULT_SANDBOX_TIMEOUT)
}

fn compile_lean_module_trusted(
    env: &TrustedLeanEnv,
    challenge_ws: &Path,
    module_name: &str,
    lean_file: &Path,
) -> Result<PathBuf, ComparatorError> {
    let olean_path = challenge_ws.join(format!("{module_name}.olean"));
    let mut cmd = Command::new(&env.lean_bin);
    cmd.arg("-o")
        .arg(&olean_path)
        .arg(lean_file)
        .current_dir(challenge_ws)
        .env("LEAN_PATH", env.lean_path_with_appended(None, challenge_ws))
        .env("PATH", env.sandbox_path_env());
    if let Some(ref sysroot) = env.lean_sysroot {
        cmd.env("LEAN_SYSROOT", sysroot);
    }
    if let Some(ref ld) = env.ld_library_path {
        cmd.env("LD_LIBRARY_PATH", ld);
    }
    let output = cmd.output().map_err(|e| ComparatorError::Io {
        path: Some(lean_file.to_path_buf()),
        message: format!("failed to invoke trusted lean compiler: {e}"),
    })?;

    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("compile {module_name}"),
            stderr: combine_process_output(&output),
        });
    }
    Ok(olean_path)
}

fn export_lean_module_trusted(
    env: &TrustedLeanEnv,
    challenge_ws: &Path,
    module_name: &str,
    def_names: &[&str],
    theorem_names: &[&str],
) -> Result<Vec<u8>, ComparatorError> {
    let leanexport_bin = env.leanexport_bin.as_ref().ok_or_else(|| {
        ComparatorError::ExportFailed {
            module: module_name.to_string(),
            stderr: "`leanexport` binary not found in trusted `lake env` PATH".to_string(),
        }
    })?;
    let mut cmd = Command::new(leanexport_bin);
    cmd.arg(module_name).arg("--");
    for &c in LEAN_SPECIAL_CONSTS {
        cmd.arg(c);
    }
    for &d in def_names {
        cmd.arg(d);
    }
    for &t in theorem_names {
        cmd.arg(t);
    }
    cmd.current_dir(challenge_ws)
        .env("LEAN_PATH", env.lean_path_with_appended(None, challenge_ws))
        .env("PATH", env.sandbox_path_env());
    if let Some(ref sysroot) = env.lean_sysroot {
        cmd.env("LEAN_SYSROOT", sysroot);
    }
    if let Some(ref ld) = env.ld_library_path {
        cmd.env("LD_LIBRARY_PATH", ld);
    }
    let output = cmd.output().map_err(|e| ComparatorError::Io {
        path: None,
        message: format!("failed to invoke trusted `leanexport`: {e}"),
    })?;

    if !output.status.success() {
        return Err(ComparatorError::ExportFailed {
            module: module_name.to_string(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        });
    }
    if output.stdout.is_empty() {
        return Err(ComparatorError::ExportFailed {
            module: module_name.to_string(),
            stderr: "leanexport produced empty output".to_string(),
        });
    }
    Ok(output.stdout)
}

fn compile_lean_module_sandboxed(
    env: &TrustedLeanEnv,
    sol_ws: &Path,
    ro_stdlib_dir: Option<&Path>,
    module_name: &str,
    lean_file: &Path,
) -> Result<PathBuf, ComparatorError> {
    let olean_path = sol_ws.join(format!("{module_name}.olean"));
    let args: Vec<&OsStr> = vec![
        env.lean_bin.as_os_str(),
        OsStr::new("-o"),
        olean_path.as_os_str(),
        lean_file.as_os_str(),
    ];
    let extra_ro: Vec<PathBuf> = ro_stdlib_dir.map(|p| vec![p.to_path_buf()]).unwrap_or_default();
    let readable = env.sandbox_readable_paths(&extra_ro);
    let env_owned = env.sandbox_env_vars(ro_stdlib_dir, sol_ws);
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox(sol_ws, true, &readable, &args, &env_refs)?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("compile {module_name} (sandboxed)"),
            stderr: combine_process_output(&output),
        });
    }
    Ok(olean_path)
}

fn export_lean_module_sandboxed(
    env: &TrustedLeanEnv,
    sol_ws: &Path,
    ro_stdlib_dir: Option<&Path>,
    module_name: &str,
    root_consts: &[&str],
) -> Result<Vec<u8>, ComparatorError> {
    let leanexport_bin = env.leanexport_bin.as_ref().ok_or_else(|| {
        ComparatorError::ExportFailed {
            module: module_name.to_string(),
            stderr: "`leanexport` binary not found in trusted `lake env` PATH".to_string(),
        }
    })?;
    let mut args: Vec<&OsStr> = vec![
        leanexport_bin.as_os_str(),
        OsStr::new(module_name),
        OsStr::new("--"),
    ];
    let mut seen = BTreeSet::new();
    for &c in LEAN_SPECIAL_CONSTS {
        if seen.insert(c) {
            args.push(OsStr::new(c));
        }
    }
    for &r in root_consts {
        if seen.insert(r) {
            args.push(OsStr::new(r));
        }
    }
    let extra_ro: Vec<PathBuf> = ro_stdlib_dir.map(|p| vec![p.to_path_buf()]).unwrap_or_default();
    let readable = env.sandbox_readable_paths(&extra_ro);
    let env_owned = env.sandbox_env_vars(ro_stdlib_dir, sol_ws);
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    // Export runs with work_dir mounted strictly READ-ONLY (`writable == false`).
    let output = run_in_bwrap_sandbox(sol_ws, false, &readable, &args, &env_refs)?;
    if !output.status.success() {
        return Err(ComparatorError::ExportFailed {
            module: module_name.to_string(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        });
    }
    if output.stdout.is_empty() {
        return Err(ComparatorError::ExportFailed {
            module: module_name.to_string(),
            stderr: "leanexport produced empty output".to_string(),
        });
    }
    Ok(output.stdout)
}

/// Validates topological `StdlibMount`s, stages prebuilt `.olean`s into an isolated read-only
/// workspace (`--ro-bind` inside `bwrap`), and compiles any source-only mounts inside `sol_ws`.
fn stage_stdlib_mounts(
    env: &TrustedLeanEnv,
    sol_ws: &Path,
    mounts: &[StdlibMount],
) -> Result<Option<TempWorkspace>, ComparatorError> {
    let mut seen = BTreeSet::new();
    let mut ro_ws: Option<TempWorkspace> = None;

    for mount in mounts {
        validate_stdlib_module_name(&mount.module_name)?;
        if !seen.insert(mount.module_name.as_str()) {
            return Err(ComparatorError::InvalidInput(format!(
                "duplicate stdlib mount module '{}'",
                mount.module_name
            )));
        }
        if let Some(ref olean_src) = mount.olean_path {
            if ro_ws.is_none() {
                ro_ws = Some(TempWorkspace::create("stdlib_ro")?);
            }
            let dst = ro_ws
                .as_ref()
                .unwrap()
                .path()
                .join(format!("{}.olean", mount.module_name));
            fs::copy(olean_src, &dst).map_err(|e| ComparatorError::Io {
                path: Some(olean_src.clone()),
                message: format!(
                    "failed to stage prebuilt stdlib .olean '{}': {e}",
                    mount.module_name
                ),
            })?;
        }
    }

    let ro_path = ro_ws.as_ref().map(TempWorkspace::path);
    for mount in mounts {
        if mount.olean_path.is_some() {
            continue;
        }
        let Some(ref src_bytes) = mount.source_bytes else {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib mount '{}' has neither olean_path nor source_bytes",
                mount.module_name
            )));
        };
        let p = sol_ws.join(format!("{}.lean", mount.module_name));
        fs::write(&p, src_bytes).map_err(|e| ComparatorError::Io {
            path: Some(p.clone()),
            message: e.to_string(),
        })?;
        compile_lean_module_sandboxed(env, sol_ws, ro_path, &mount.module_name, &p)?;
    }

    Ok(ro_ws)
}

/// Filters compiled `mdata.imports` against known mounted parent stdlib module names to
/// populate `StdlibModuleEntry::deps` strictly from Lean's ground-truth `.olean` header.
fn filter_stdlib_parent_deps(imports: &[String], parent_mounts: &[StdlibMount]) -> Vec<String> {
    if parent_mounts.is_empty() {
        return Vec::new();
    }
    let parent_names: BTreeSet<&str> = parent_mounts
        .iter()
        .map(|m| m.module_name.as_str())
        .collect();
    let mut deps = BTreeSet::new();
    for imp in imports {
        let top = imp.split('.').next().unwrap_or("");
        if parent_names.contains(top) {
            deps.insert(top.to_string());
        }
    }
    deps.into_iter().collect()
}

/// If `s` starts with a Lean 4 French guillemet identifier (`«...»`), returns its exact byte length.
fn match_lean_guillemet_ident_for_tcb(s: &str) -> Option<usize> {
    if !s.starts_with('«') {
        return None;
    }
    let open_len = '«'.len_utf8();
    match s[open_len..].find('»') {
        Some(rel) => Some(open_len + rel + '»'.len_utf8()),
        None => Some(s.len()),
    }
}

/// Strips Lean comments (`--`, nested `/- -/`), string literals (`"..."`), raw string literals
/// (`r#*"..."#*`), and char literals (`'a'`) from untrusted stdlib source while preserving
/// French guillemet identifiers (`«...»`) verbatim for defense-in-depth keyword/attribute
/// scanning inside the TCB (`comparator.rs`).
fn strip_lean_comments_and_strings_for_tcb(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut prev_ident = false;

    while i < len {
        if block_depth > 0 {
            if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
                if block_depth == 0 {
                    out.push(' ');
                    prev_ident = false;
                }
            } else {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
            }
            continue;
        }

        // Line comment
        if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            out.push('\n');
            prev_ident = false;
            continue;
        }

        // Nested block comment
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }

        // French guillemet identifier `«...»`: quotes and comment markers inside do NOT start strings/comments.
        if let Some(glen) = match_lean_guillemet_ident_for_tcb(&src[i..]) {
            out.push_str(&src[i..i + glen]);
            prev_ident = true;
            i += glen;
            continue;
        }

        // Raw string literal r#*"..."#*
        if !prev_ident && bytes[i] == b'r' {
            let mut hashes = 0usize;
            while i + 1 + hashes < len && bytes[i + 1 + hashes] == b'#' {
                hashes += 1;
            }
            if i + 1 + hashes < len && bytes[i + 1 + hashes] == b'"' {
                i += 1 + hashes + 1;
                while i < len {
                    if bytes[i] == b'"'
                        && i + 1 + hashes <= len
                        && bytes[i + 1..i + 1 + hashes].iter().all(|&b| b == b'#')
                    {
                        i += 1 + hashes;
                        break;
                    }
                    i += 1;
                }
                out.push_str(" \"\" ");
                prev_ident = false;
                continue;
            }
        }

        // Standard string literal
        if bytes[i] == b'"' {
            i += 1;
            let mut esc = false;
            while i < len {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
                if esc {
                    esc = false;
                } else if ch == '\\' {
                    esc = true;
                } else if ch == '"' {
                    break;
                }
            }
            out.push_str(" \"\" ");
            prev_ident = false;
            continue;
        }

        // Character literal (only when not trailing an identifier like `x'`)
        if bytes[i] == b'\'' && !prev_ident && i + 2 < len {
            if bytes[i + 1] == b'\\' && i + 3 < len {
                let next_ch = src[i + 2..].chars().next().unwrap_or(' ');
                if next_ch == 'x'
                    && i + 5 < len
                    && bytes[i + 3..i + 5].iter().all(u8::is_ascii_hexdigit)
                    && bytes[i + 5] == b'\''
                {
                    out.push_str(" '' ");
                    i += 6;
                    prev_ident = false;
                    continue;
                }
                if next_ch == 'u'
                    && i + 7 < len
                    && bytes[i + 3..i + 7].iter().all(u8::is_ascii_hexdigit)
                    && bytes[i + 7] == b'\''
                {
                    out.push_str(" '' ");
                    i += 8;
                    prev_ident = false;
                    continue;
                }
                let end_idx = i + 2 + next_ch.len_utf8();
                if bytes.get(end_idx) == Some(&b'\'') {
                    out.push_str(" '' ");
                    i = end_idx + 1;
                    prev_ident = false;
                    continue;
                }
            } else if bytes[i + 1] != b'\'' && bytes[i + 1] != b'\n' && bytes[i + 1] != b'\r' {
                let ch = src[i + 1..].chars().next().unwrap();
                let end_idx = i + 1 + ch.len_utf8();
                if bytes.get(end_idx) == Some(&b'\'') {
                    out.push_str(" '' ");
                    i = end_idx + 1;
                    prev_ident = false;
                    continue;
                }
            }
        }

        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        prev_ident = ch.is_alphanumeric() || ch == '_' || ch == '\'';
        i += ch.len_utf8();
    }
    out
}

/// Defense-in-depth source check rejecting untrusted stdlib modules that attempt to register
/// macros, custom syntax/elaborators, initializers, or compiler FFI/override attributes.
pub fn check_stdlib_source_forbidden_constructs(
    lib_name: &str,
    lib_src: &str,
) -> Result<(), ComparatorError> {
    const FORBIDDEN_KEYWORDS: &[&str] = &[
        "macro",
        "macro_rules",
        "syntax",
        "declare_syntax_cat",
        "elab",
        "elab_rules",
        "initialize",
        "builtin_initialize",
    ];
    const FORBIDDEN_ATTRS: &[&str] = &[
        "implemented_by",
        "extern",
        "csimp",
        "macro",
        "elab",
        "term_elab",
        "command_elab",
        "tactic",
        "init",
        "builtin_init",
    ];

    let stripped = strip_lean_comments_and_strings_for_tcb(lib_src);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        // Skip French guillemet identifiers `«...»` as atomic identifier tokens.
        if let Some(glen) = match_lean_guillemet_ident_for_tcb(&stripped[i..]) {
            i += glen;
            continue;
        }

        // Inspect `@[...]` attribute blocks for forbidden compiler/meta attributes.
        if bytes[i] == b'@' && bytes.get(i + 1) == Some(&b'[') {
            i += 2;
            let start = i;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if bytes[i] == b'[' {
                    depth += 1;
                } else if bytes[i] == b']' {
                    depth -= 1;
                }
                i += 1;
            }
            let block = &stripped[start..i.saturating_sub(1)];
            for word in block.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                if FORBIDDEN_ATTRS.contains(&word) {
                    return Err(ComparatorError::InvalidInput(format!(
                        "stdlib module '{lib_name}' uses forbidden attribute '@[{word}]'"
                    )));
                }
            }
            continue;
        }

        let ch = stripped[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < len {
                let c2 = stripped[i..].chars().next().unwrap();
                if c2.is_ascii_alphanumeric() || c2 == '_' || c2 == '\'' {
                    i += c2.len_utf8();
                } else {
                    break;
                }
            }
            let ident = &stripped[start..i];
            if FORBIDDEN_KEYWORDS.contains(&ident) {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden metaprogramming/initializer construct '{ident}'"
                )));
            }
            if ident == "attribute" {
                let rest = stripped[i..].trim_start();
                if let Some(after_lbrack) = rest.strip_prefix('[')
                    && let Some(end_rbrack) = after_lbrack.find(']')
                {
                    let block = &after_lbrack[..end_rbrack];
                    for word in block.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                        if FORBIDDEN_ATTRS.contains(&word) {
                            return Err(ComparatorError::InvalidInput(format!(
                                "stdlib module '{lib_name}' uses forbidden attribute 'attribute [{word}]'"
                            )));
                        }
                    }
                }
            }
            continue;
        }

        i += ch.len_utf8();
    }

    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct InspectedStdlibModule {
    const_names: Vec<String>,
    imports: Vec<String>,
}

/// Inspects a compiled stdlib `.olean` inside the read-only `bwrap` sandbox using Lean's own
/// `Environment` (`env.header.moduleData[idx]!.constNames`, `mdata.imports`, and module
/// extension tables).
///
/// Immediately rejects:
/// - any custom `axiom`, `opaque`, `quot`, `partial`, or `unsafe` declarations,
/// - any `@[implemented_by]`, `@[extern]`, or `@[csimp]` entries,
/// - any `macro`, `macro_rules`, `syntax`, `elab`, or `initialize` extension entries,
/// - any constant whose type references `Lean.Syntax`, `Lean.Macro`, `Lean.Elab`, `Lean.Meta`, `IO`, or `EIO`,
/// - empty libraries declaring neither safe theorems nor safe definitions.
fn inspect_stdlib_module_sandboxed(
    env: &TrustedLeanEnv,
    lib_ws: &Path,
    ro_stdlib_dir: Option<&Path>,
    lib_name: &str,
) -> Result<InspectedStdlibModule, ComparatorError> {
    let inspect_ws = TempWorkspace::create("stdlib_inspect")?;
    let script_path = inspect_ws.path().join("Inspect.lean");
    let script = concat!(
        "import Lean\n",
        "open Lean\n",
        "private def hasForbiddenTypeRef (e : Expr) : Option Name :=\n",
        "  e.getUsedConstants.find? fun c =>\n",
        "    match c.components with\n",
        "    | `IO :: _ => true\n",
        "    | `EIO :: _ => true\n",
        "    | `Lean :: `Syntax :: _ => true\n",
        "    | `Lean :: `Macro :: _ => true\n",
        "    | `Lean :: `Elab :: _ => true\n",
        "    | `Lean :: `Meta :: _ => true\n",
        "    | _ => false\n",
        "def main (args : List String) : IO Unit := do\n",
        "  let modStr := args.head!\n",
        "  initSearchPath (← findSysroot)\n",
        "  let modName := Syntax.decodeNameLit (\"`\" ++ modStr) |>.get!\n",
        "  let env ← importModules #[{ module := modName }] {}\n",
        "  let some idx := env.getModuleIdx? modName\n",
        "    | throw (IO.userError s!\"module not found: {modStr}\")\n",
        "  if (Lean.Compiler.CSimp.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:csimp\"\n",
        "  if (Lean.Parser.parserExtension.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:syntax_parser\"\n",
        "  if (Lean.Elab.macroAttribute.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:macro\"\n",
        "  if (Lean.Elab.Command.commandElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:command_elab\"\n",
        "  if (Lean.Elab.Term.termElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:term_elab\"\n",
        "  if (Lean.Elab.Tactic.tacticElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:tactic_elab\"\n",
        "  if (Lean.regularInitAttr.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:initialize\"\n",
        "  if (Lean.builtinInitAttr.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:builtin_initialize\"\n",
        "  let mdata := env.header.moduleData[idx]!\n",
        "  for imp in mdata.imports do\n",
        "    let obj := Json.mkObj [(\"module\", Json.str imp.module.toString)]\n",
        "    IO.println s!\"WRELA_IMPORT_JSON:{obj.compress}\"\n",
        "  for n in mdata.constNames do\n",
        "    if let some ci := env.constants.find? n then\n",
        "      if (Lean.Compiler.getImplementedBy? env n).isSome then\n",
        "        let obj := Json.mkObj [(\"kind\", Json.str \"implemented_by\"), (\"name\", Json.str n.toString)]\n",
        "        IO.println s!\"WRELA_CONST_JSON:{obj.compress}\"\n",
        "      else if Lean.isExtern env n then\n",
        "        let obj := Json.mkObj [(\"kind\", Json.str \"extern\"), (\"name\", Json.str n.toString)]\n",
        "        IO.println s!\"WRELA_CONST_JSON:{obj.compress}\"\n",
        "      else if let some badRef := hasForbiddenTypeRef ci.type then\n",
        "        let obj := Json.mkObj [(\"kind\", Json.str \"forbidden_meta_type\"), (\"name\", Json.str s!\"{n} (references {badRef})\")]\n",
        "        IO.println s!\"WRELA_CONST_JSON:{obj.compress}\"\n",
        "      else\n",
        "        let kind := match ci with\n",
        "          | .axiomInfo _ => \"axiom\"\n",
        "          | .opaqueInfo _ => \"opaque\"\n",
        "          | .quotInfo _ => \"quot\"\n",
        "          | .thmInfo _ => \"thm\"\n",
        "          | .defnInfo v => if v.safety == DefinitionSafety.safe then \"def\" else \"unsafe_def\"\n",
        "          | .inductInfo v => if v.isUnsafe then \"unsafe_induct\" else \"induct\"\n",
        "          | .ctorInfo v => if v.isUnsafe then \"unsafe_ctor\" else \"ctor\"\n",
        "          | .recInfo v => if v.isUnsafe then \"unsafe_rec\" else \"rec\"\n",
        "        let obj := Json.mkObj [(\"kind\", Json.str kind), (\"name\", Json.str n.toString)]\n",
        "        IO.println s!\"WRELA_CONST_JSON:{obj.compress}\"\n",
    );
    fs::write(&script_path, script).map_err(|e| ComparatorError::Io {
        path: Some(script_path.clone()),
        message: e.to_string(),
    })?;

    let args: Vec<&OsStr> = vec![
        env.lean_bin.as_os_str(),
        OsStr::new("--run"),
        script_path.as_os_str(),
        OsStr::new(lib_name),
    ];
    let mut extra_ro = vec![inspect_ws.path().to_path_buf()];
    if let Some(ro) = ro_stdlib_dir {
        extra_ro.push(ro.to_path_buf());
    }
    let readable = env.sandbox_readable_paths(&extra_ro);
    let env_owned = env.sandbox_env_vars(ro_stdlib_dir, lib_ws);
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox(lib_ws, false, &readable, &args, &env_refs)?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("inspect stdlib {lib_name} (sandboxed)"),
            stderr: combine_process_output(&output),
        });
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut all_consts = Vec::new();
    let mut imports = Vec::new();
    let mut has_thm_or_def = false;
    let mut seen = BTreeSet::new();
    let mut seen_imports = BTreeSet::new();

    for line in stdout.lines() {
        if let Some(ext_kind) = line.strip_prefix("WRELA_EXT_FORBIDDEN:") {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib module '{lib_name}' registers forbidden Lean environment extension '{ext_kind}'"
            )));
        }
        if let Some(imp_payload) = line.strip_prefix("WRELA_IMPORT_JSON:") {
            let obj = parse_json(imp_payload).map_err(|e| {
                ComparatorError::MalformedReport(format!(
                    "invalid inspector import JSON line for stdlib '{lib_name}': {e}"
                ))
            })?;
            let mod_name = obj
                .req_str("module")
                .map_err(ComparatorError::MalformedReport)?
                .to_string();
            if seen_imports.insert(mod_name.clone()) {
                imports.push(mod_name);
            }
            continue;
        }
        let Some(payload) = line.strip_prefix("WRELA_CONST_JSON:") else {
            continue;
        };
        let obj = parse_json(payload).map_err(|e| {
            ComparatorError::MalformedReport(format!(
                "invalid inspector JSON line for stdlib '{lib_name}': {e}"
            ))
        })?;
        let kind = obj
            .req_str("kind")
            .map_err(ComparatorError::MalformedReport)?;
        let name = obj
            .req_str("name")
            .map_err(ComparatorError::MalformedReport)?
            .to_string();

        match kind {
            "axiom" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden custom axiom '{name}'"
                )));
            }
            "opaque" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden opaque/partial constant '{name}'"
                )));
            }
            "quot" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden quotient constant '{name}'"
                )));
            }
            "implemented_by" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden @[implemented_by] override on '{name}'"
                )));
            }
            "extern" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden @[extern] binding on '{name}'"
                )));
            }
            "forbidden_meta_type" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden metaprogramming/IO constant '{name}'"
                )));
            }
            "unsafe_def" | "unsafe_induct" | "unsafe_ctor" | "unsafe_rec" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden unsafe/partial constant '{name}' ({kind})"
                )));
            }
            "thm" | "def" => {
                has_thm_or_def = true;
                if seen.insert(name.clone()) {
                    all_consts.push(name);
                }
            }
            "induct" | "ctor" | "rec" => {
                if seen.insert(name.clone()) {
                    all_consts.push(name);
                }
            }
            other => {
                return Err(ComparatorError::MalformedReport(format!(
                    "unexpected constant kind '{other}' in stdlib '{lib_name}'"
                )));
            }
        }
    }

    if !has_thm_or_def {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib module '{lib_name}' declares zero safe theorems or definitions"
        )));
    }

    Ok(InspectedStdlibModule {
        const_names: all_consts,
        imports,
    })
}

/// Splits a Lean dotted constant name into exact hierarchical segments, stripping French
/// guillemet delimiters (`«...»`) around individual segments while preserving dots inside them.
fn parse_lean_const_name_segments(name: &str) -> Vec<String> {
    let bytes = name.as_bytes();
    let len = bytes.len();
    let mut segs = Vec::new();
    let mut cur = String::new();
    let mut i = 0usize;

    while i < len {
        if name[i..].starts_with('«') {
            let open_len = '«'.len_utf8();
            let rest = &name[i + open_len..];
            if let Some(rel) = rest.find('»') {
                cur.push_str(&rest[..rel]);
                i += open_len + rel + '»'.len_utf8();
                continue;
            }
            cur.push_str(rest);
            break;
        }
        if bytes[i] == b'.' {
            if !cur.is_empty() {
                segs.push(std::mem::take(&mut cur));
            }
            i += 1;
            continue;
        }
        let ch = name[i..].chars().next().unwrap();
        cur.push(ch);
        i += ch.len_utf8();
    }
    if !cur.is_empty() {
        segs.push(cur);
    }
    segs
}

struct ParsedExportConsts {
    names: BTreeMap<u64, Vec<String>>,
    referenced_or_declared_ids: BTreeSet<u64>,
    axiom_ids: BTreeSet<u64>,
}

fn parse_export_ndjson_consts(export_ndjson: &[u8]) -> Result<ParsedExportConsts, ComparatorError> {
    let text = std::str::from_utf8(export_ndjson).map_err(|e| {
        ComparatorError::MalformedReport(format!("NDJSON export is not valid UTF-8: {e}"))
    })?;
    let mut names: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    names.insert(0, Vec::new());
    let mut referenced_or_declared_ids = BTreeSet::new();
    let mut axiom_ids = BTreeSet::new();

    for (line_no, raw_line) in text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        let val = parse_json(line).map_err(|e| {
            ComparatorError::MalformedReport(format!(
                "malformed NDJSON line {} in leanexport output: {e}",
                line_no + 1
            ))
        })?;

        if let Some(name_id) = val.get("in").and_then(JsonValue::as_u64) {
            if let Some(str_obj) = val.get("str")
                && let (Some(pre), Some(seg)) = (
                    str_obj.get("pre").and_then(JsonValue::as_u64),
                    str_obj.get("str").and_then(JsonValue::as_str),
                )
            {
                let mut segs = names.get(&pre).cloned().unwrap_or_default();
                segs.push(seg.to_string());
                names.insert(name_id, segs);
            } else if let Some(num_obj) = val.get("num")
                && let (Some(pre), Some(num)) = (
                    num_obj.get("pre").and_then(JsonValue::as_u64),
                    num_obj.get("i").and_then(JsonValue::as_u64),
                )
            {
                let mut segs = names.get(&pre).cloned().unwrap_or_default();
                segs.push(num.to_string());
                names.insert(name_id, segs);
            }
            continue;
        }

        // Kernel `Expr.const` reference inside any exported proof term / type.
        if let Some(const_obj) = val.get("const")
            && let Some(name_id) = const_obj.get("name").and_then(JsonValue::as_u64)
        {
            referenced_or_declared_ids.insert(name_id);
        }

        // Exported declarations in the transitive dependency cone.
        for key in ["thm", "def", "opaque"] {
            if let Some(decl_obj) = val.get(key)
                && let Some(name_id) = decl_obj.get("name").and_then(JsonValue::as_u64)
            {
                referenced_or_declared_ids.insert(name_id);
            }
        }
        if let Some(ax_obj) = val.get("axiom")
            && let Some(name_id) = ax_obj.get("name").and_then(JsonValue::as_u64)
        {
            referenced_or_declared_ids.insert(name_id);
            axiom_ids.insert(name_id);
        }
        if let Some(ind_obj) = val.get("inductive") {
            for arr_key in ["types", "ctors", "recs"] {
                if let Some(items) = ind_obj.get(arr_key).and_then(JsonValue::as_array) {
                    for item in items {
                        if let Some(name_id) = item.get("name").and_then(JsonValue::as_u64) {
                            referenced_or_declared_ids.insert(name_id);
                        }
                    }
                }
            }
        }
    }

    Ok(ParsedExportConsts {
        names,
        referenced_or_declared_ids,
        axiom_ids,
    })
}

/// Checks **semantically** whether a cone-filtered `leanexport` NDJSON payload references or
/// depends on at least one constant listed in `lib_consts` (matching exact hierarchical Lean
/// `Name` segments from `Expr.const` / exported declarations — immune to comments, strings,
/// unused `import`/`open`, or binder-name spoofing).
pub fn export_references_any_const(export_ndjson: &[u8], lib_consts: &[String]) -> bool {
    if lib_consts.is_empty() {
        return false;
    }
    let Ok(parsed) = parse_export_ndjson_consts(export_ndjson) else {
        return false;
    };
    let target_sets: BTreeSet<Vec<String>> = lib_consts
        .iter()
        .map(|c| parse_lean_const_name_segments(c))
        .filter(|s| !s.is_empty())
        .collect();
    if target_sets.is_empty() {
        return false;
    }
    parsed.referenced_or_declared_ids.iter().any(|id| {
        parsed
            .names
            .get(id)
            .is_some_and(|segs| target_sets.contains(segs))
    })
}

/// Defense-in-depth NDJSON axiom check: verifies that EVERY `"axiom"` record present anywhere
/// in `export_ndjson` (used or unused) is in `PERMITTED_AXIOMS`.
pub fn verify_export_axioms_permitted(export_ndjson: &[u8]) -> Result<(), ComparatorError> {
    let parsed = parse_export_ndjson_consts(export_ndjson)?;
    let allowed: BTreeSet<Vec<String>> = PERMITTED_AXIOMS
        .iter()
        .map(|&a| parse_lean_const_name_segments(a))
        .collect();
    for id in parsed.axiom_ids {
        let segs = parsed.names.get(&id).cloned().unwrap_or_default();
        if !allowed.contains(&segs) {
            return Err(ComparatorError::InvalidInput(format!(
                "exported module contains forbidden axiom '{}'",
                segs.join(".")
            )));
        }
    }
    Ok(())
}

/// Runs `lake check --paranoid --json --from-export <export_path>` inside a clean temporary
/// workspace with zero pre-existing `.lake` directory.
fn run_lake_check_from_export(
    repo_root: &Path,
    lib_export: &[u8],
    decls: Vec<String>,
) -> Result<ComparatorVerdict, ComparatorError> {
    let check_ws = TempWorkspace::create("stdlib_check")?;
    let check_dir = check_ws.path();

    for file_name in ["lean-toolchain", "lake-manifest.json"] {
        let src = repo_root.join(file_name);
        let dst = check_dir.join(file_name);
        fs::copy(&src, &dst).map_err(|e| ComparatorError::Io {
            path: Some(src),
            message: format!("failed to copy {file_name} into check workspace: {e}"),
        })?;
    }

    let lakefile = "name = \"wrela_stdlib_check_sandbox\"\nversion = \"0.1.0\"\n";
    fs::write(check_dir.join("lakefile.toml"), lakefile).map_err(|e| ComparatorError::Io {
        path: Some(check_dir.join("lakefile.toml")),
        message: e.to_string(),
    })?;

    let exp_path = check_dir.join("stdlib.ndjson");
    fs::write(&exp_path, lib_export).map_err(|e| ComparatorError::Io {
        path: Some(exp_path.clone()),
        message: e.to_string(),
    })?;

    let child = Command::new("lake")
        .args(["check", "--paranoid", "--json", "--from-export"])
        .arg(&exp_path)
        .current_dir(check_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| ComparatorError::Io {
            path: None,
            message: format!("failed to invoke `lake check`: {e}"),
        })?;
    let output = wait_with_timeout(child, check_dir, DEFAULT_COMPARATOR_TIMEOUT)?;

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let exit_code = output.status.code();
    if stdout.trim().is_empty() {
        return Err(ComparatorError::MalformedReport(format!(
            "lake check produced empty stdout (exit code {exit_code:?}): {}",
            stderr.trim()
        )));
    }
    let mut verdict = parse_check_report(&stdout, decls).map_err(|err| match err {
        ComparatorError::MalformedReport(msg) => ComparatorError::MalformedReport(format!(
            "{msg} (exit code {exit_code:?}, stderr: {})",
            stderr.trim()
        )),
        other => other,
    })?;
    if !output.status.success() {
        verdict.accepted = false;
        if verdict.failure_stage.is_none() {
            verdict.failure_stage = Some("process_exit".to_string());
            verdict.failure_reason = Some(format!(
                "lake check exited with non-zero status {exit_code:?}: {}",
                stderr.trim()
            ));
        }
    }
    Ok(verdict)
}

/// Artifacts produced by 6-kernel paranoid verification of a distilled stdlib module.
#[derive(Debug, Clone)]
pub struct StdlibVerificationArtifacts {
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub verdict: ComparatorVerdict,
}

/// Verifies a candidate distilled stdlib module `<lib_name>.lean` itself across ALL 6 paranoid
/// kernels and strict axiom checks before allowing `wrela distill` to admit it:
/// 1. Validates `lib_name` via `validate_stdlib_module_name` and checks `parent_mounts`.
/// 2. Synchronizes `Wrela` `.olean`s via `lake build Wrela` and resolves trusted Lean env.
/// 3. Mounts verified `parent_mounts` read-only (`--ro-bind`) and compiles `<lib_name>.lean`
///    inside the hardened `bwrap` sandbox.
/// 4. Inspects `env.header.moduleData[idx]!.constNames` in a read-only `bwrap` sandbox,
///    immediately rejecting custom `axiom`, `opaque`, `quot`, `partial`, `unsafe`,
///    `macro`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, or `initialize` constructs.
/// 5. Cone-exports all declared constants via `leanexport` in read-only `bwrap` and enforces
///    `verify_export_axioms_permitted`.
/// 6. Runs `lake check --paranoid --json --from-export` across all 6 paranoid kernels + `check_axioms`.
pub fn verify_stdlib_module(
    repo_root: &Path,
    lib_name: &str,
    lib_src: &str,
    parent_mounts: &[StdlibMount],
) -> Result<StdlibVerificationArtifacts, ComparatorError> {
    validate_stdlib_module_name(lib_name)?;
    check_stdlib_source_forbidden_constructs(lib_name, lib_src)?;
    for pm in parent_mounts {
        validate_stdlib_module_name(&pm.module_name)?;
        if pm.module_name == lib_name {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib module '{lib_name}' collides with already-mounted parent module"
            )));
        }
    }

    sync_trusted_wrela_oleans(repo_root)?;
    let trusted_env = resolve_trusted_lean_env(repo_root)?;

    let lib_ws = TempWorkspace::create("stdlib")?;
    let ro_ws = stage_stdlib_mounts(&trusted_env, lib_ws.path(), parent_mounts)?;
    let ro_path = ro_ws.as_ref().map(TempWorkspace::path);

    let lib_lean_path = lib_ws.path().join(format!("{lib_name}.lean"));
    fs::write(&lib_lean_path, lib_src).map_err(|e| ComparatorError::Io {
        path: Some(lib_lean_path.clone()),
        message: e.to_string(),
    })?;

    let olean_path = compile_lean_module_sandboxed(
        &trusted_env,
        lib_ws.path(),
        ro_path,
        lib_name,
        &lib_lean_path,
    )?;
    let olean_bytes = fs::read(&olean_path).map_err(|e| ComparatorError::Io {
        path: Some(olean_path),
        message: e.to_string(),
    })?;
    let inspected =
        inspect_stdlib_module_sandboxed(&trusted_env, lib_ws.path(), ro_path, lib_name)?;
    let deps = filter_stdlib_parent_deps(&inspected.imports, parent_mounts);
    let lib_const_names = inspected.const_names;
    let root_refs: Vec<&str> = lib_const_names.iter().map(String::as_str).collect();
    let lib_export = export_lean_module_sandboxed(
        &trusted_env,
        lib_ws.path(),
        ro_path,
        lib_name,
        &root_refs,
    )?;
    verify_export_axioms_permitted(&lib_export)?;

    let verdict = run_lake_check_from_export(repo_root, &lib_export, lib_const_names.clone())?;
    if !verdict.accepted {
        return Err(ComparatorError::Rejected(verdict));
    }

    Ok(StdlibVerificationArtifacts {
        olean_bytes,
        export_bytes: lib_export,
        const_names: lib_const_names,
        deps,
        verdict,
    })
}

fn combine_process_output(output: &Output) -> String {
    let mut msg = String::from_utf8_lossy(&output.stderr).into_owned();
    let stdout = String::from_utf8_lossy(&output.stdout);
    if !stdout.trim().is_empty() {
        if !msg.is_empty() {
            msg.push('\n');
        }
        msg.push_str(&stdout);
    }
    msg
}

/// Output of full 6-kernel paranoid verification (exports + strict verdict).
#[derive(Debug, Clone)]
pub struct VerificationArtifacts {
    pub challenge_export: Vec<u8>,
    pub solution_export: Vec<u8>,
    pub verdict: ComparatorVerdict,
}

/// Compiles `Challenge.lean` in its own isolated directory with ZERO untrusted stdlib modules
/// on `LEAN_PATH`, mounts `stdlib_mounts` in topological order inside a hardened `bwrap` sandbox
/// (prebuilt `.olean`s strictly read-only), compiles and exports `Solution.lean` inside `bwrap`,
/// then runs `lake comparator --paranoid --json --from-export` in a clean workspace.
pub fn verify_challenge_and_solution(
    repo_root: &Path,
    challenge_lean: &str,
    solution_lean: Option<&str>,
    precomputed_solution_export: Option<&[u8]>,
    stdlib_mounts: &[StdlibMount],
    def_names: &[&str],
    theorem_names: &[&str],
) -> Result<VerificationArtifacts, ComparatorError> {
    verify_challenge_and_solution_impl(
        repo_root,
        challenge_lean,
        solution_lean,
        precomputed_solution_export,
        stdlib_mounts,
        def_names,
        theorem_names,
        true,
    )
}

/// Same as `verify_challenge_and_solution`, assuming caller already invoked
/// `sync_trusted_wrela_oleans(repo_root)` once before spawning parallel verification workers.
#[allow(clippy::too_many_arguments)]
pub fn verify_challenge_and_solution_presynced(
    repo_root: &Path,
    challenge_lean: &str,
    solution_lean: Option<&str>,
    precomputed_solution_export: Option<&[u8]>,
    stdlib_mounts: &[StdlibMount],
    def_names: &[&str],
    theorem_names: &[&str],
) -> Result<VerificationArtifacts, ComparatorError> {
    verify_challenge_and_solution_impl(
        repo_root,
        challenge_lean,
        solution_lean,
        precomputed_solution_export,
        stdlib_mounts,
        def_names,
        theorem_names,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_challenge_and_solution_impl(
    repo_root: &Path,
    challenge_lean: &str,
    solution_lean: Option<&str>,
    precomputed_solution_export: Option<&[u8]>,
    stdlib_mounts: &[StdlibMount],
    def_names: &[&str],
    theorem_names: &[&str],
    do_wrela_sync: bool,
) -> Result<VerificationArtifacts, ComparatorError> {
    match (solution_lean, precomputed_solution_export) {
        (Some(_), Some(_)) => {
            return Err(ComparatorError::InvalidInput(
                "specify exactly one of --solution-lean or --solution-export, not both".to_string(),
            ));
        }
        (None, None) => {
            return Err(ComparatorError::InvalidInput(
                "must provide either --solution-lean or --solution-export".to_string(),
            ));
        }
        _ => {}
    }

    for mount in stdlib_mounts {
        validate_stdlib_module_name(&mount.module_name)?;
    }

    // Fast deterministic pre-check for precomputed exports before invoking Lean/lake.
    if let Some(exp) = precomputed_solution_export {
        verify_export_axioms_permitted(exp)?;
    }

    if do_wrela_sync {
        sync_trusted_wrela_oleans(repo_root)?;
    }
    let trusted_env = resolve_trusted_lean_env(repo_root)?;

    // 1. Compile and export Challenge.lean in its OWN isolated workspace with ZERO untrusted stdlib!
    let challenge_ws = TempWorkspace::create("challenge")?;
    let ch_lean_path = challenge_ws.path().join("Challenge.lean");
    fs::write(&ch_lean_path, challenge_lean).map_err(|e| ComparatorError::Io {
        path: Some(ch_lean_path.clone()),
        message: e.to_string(),
    })?;
    compile_lean_module_trusted(&trusted_env, challenge_ws.path(), "Challenge", &ch_lean_path)?;
    let challenge_export = export_lean_module_trusted(
        &trusted_env,
        challenge_ws.path(),
        "Challenge",
        def_names,
        theorem_names,
    )?;

    // 2. Stage stdlib mounts (prebuilt .oleans read-only!) + compile & export Solution INSIDE `bwrap`!
    let solution_export = match (solution_lean, precomputed_solution_export) {
        (None, Some(exp)) => exp.to_vec(),
        (Some(sol_src), None) => {
            let sol_ws = TempWorkspace::create("solution")?;
            let ro_ws = stage_stdlib_mounts(&trusted_env, sol_ws.path(), stdlib_mounts)?;
            let ro_path = ro_ws.as_ref().map(TempWorkspace::path);

            let sol_lean_path = sol_ws.path().join("Solution.lean");
            fs::write(&sol_lean_path, sol_src).map_err(|e| ComparatorError::Io {
                path: Some(sol_lean_path.clone()),
                message: e.to_string(),
            })?;
            compile_lean_module_sandboxed(
                &trusted_env,
                sol_ws.path(),
                ro_path,
                "Solution",
                &sol_lean_path,
            )?;
            let mut export_roots: Vec<&str> =
                Vec::with_capacity(def_names.len() + theorem_names.len());
            export_roots.extend_from_slice(def_names);
            export_roots.extend_from_slice(theorem_names);
            export_lean_module_sandboxed(
                &trusted_env,
                sol_ws.path(),
                ro_path,
                "Solution",
                &export_roots,
            )?
        }
        (Some(_), Some(_)) => {
            return Err(ComparatorError::InvalidInput(
                "specify exactly one of --solution-lean or --solution-export, not both".to_string(),
            ));
        }
        (None, None) => {
            return Err(ComparatorError::InvalidInput(
                "must provide either --solution-lean or --solution-export".to_string(),
            ));
        }
    };

    // Defense-in-depth: deterministically reject any forbidden axiom (used or unused)
    // anywhere in solution_export BEFORE invoking `lake comparator`.
    verify_export_axioms_permitted(&solution_export)?;

    let verdict = run_comparator_from_exports(
        repo_root,
        &challenge_export,
        &solution_export,
        def_names,
        theorem_names,
    )?;

    if !verdict.accepted {
        return Err(ComparatorError::Rejected(verdict));
    }

    Ok(VerificationArtifacts {
        challenge_export,
        solution_export,
        verdict,
    })
}

/// Runs `lake comparator --paranoid --json --config comparator.json --challenge-from-export ... --solution-from-export ...`
/// inside a clean temporary directory containing no pre-existing `.lake` directory.
pub fn run_comparator_from_exports(
    repo_root: &Path,
    challenge_export: &[u8],
    solution_export: &[u8],
    def_names: &[&str],
    theorem_names: &[&str],
) -> Result<ComparatorVerdict, ComparatorError> {
    let comp_ws = TempWorkspace::create("comp")?;
    let comp_dir = comp_ws.path();

    for file_name in ["lean-toolchain", "lake-manifest.json"] {
        let src = repo_root.join(file_name);
        let dst = comp_dir.join(file_name);
        fs::copy(&src, &dst).map_err(|e| ComparatorError::Io {
            path: Some(src),
            message: format!("failed to copy {file_name} into comparator workspace: {e}"),
        })?;
    }

    let lakefile = "name = \"wrela_comparator_sandbox\"\nversion = \"0.1.0\"\n";
    fs::write(comp_dir.join("lakefile.toml"), lakefile).map_err(|e| ComparatorError::Io {
        path: Some(comp_dir.join("lakefile.toml")),
        message: e.to_string(),
    })?;

    let cfg = build_comparator_config_json("Challenge", "Solution", def_names, theorem_names);
    let cfg_path = comp_dir.join("comparator.json");
    fs::write(&cfg_path, cfg.to_pretty_string()).map_err(|e| ComparatorError::Io {
        path: Some(cfg_path.clone()),
        message: e.to_string(),
    })?;

    let ch_exp_path = comp_dir.join("challenge.ndjson");
    let sol_exp_path = comp_dir.join("solution.ndjson");
    fs::write(&ch_exp_path, challenge_export).map_err(|e| ComparatorError::Io {
        path: Some(ch_exp_path.clone()),
        message: e.to_string(),
    })?;
    fs::write(&sol_exp_path, solution_export).map_err(|e| ComparatorError::Io {
        path: Some(sol_exp_path.clone()),
        message: e.to_string(),
    })?;

    let child = Command::new("lake")
        .args(["comparator", "--paranoid", "--json", "--config"])
        .arg(&cfg_path)
        .arg("--challenge-from-export")
        .arg(&ch_exp_path)
        .arg("--solution-from-export")
        .arg(&sol_exp_path)
        .current_dir(comp_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| ComparatorError::Io {
            path: None,
            message: format!("failed to invoke `lake comparator`: {e}"),
        })?;
    let output = wait_with_timeout(child, comp_dir, DEFAULT_COMPARATOR_TIMEOUT)?;

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let exit_code = output.status.code();
    if stdout.trim().is_empty() {
        return Err(ComparatorError::MalformedReport(format!(
            "lake comparator produced empty stdout (exit code {exit_code:?}): {}",
            stderr.trim()
        )));
    }
    let mut verdict =
        parse_comparator_report_for(&stdout, def_names, theorem_names).map_err(|err| match err {
            ComparatorError::MalformedReport(msg) => ComparatorError::MalformedReport(format!(
                "{msg} (exit code {exit_code:?}, stderr: {})",
                stderr.trim()
            )),
            other => other,
        })?;
    if !output.status.success() {
        verdict.accepted = false;
        if verdict.failure_stage.is_none() {
            verdict.failure_stage = Some("process_exit".to_string());
            verdict.failure_reason = Some(format!(
                "lake comparator exited with non-zero status {exit_code:?}: {}",
                stderr.trim()
            ));
        }
    }
    Ok(verdict)
}

/// Fast single-kernel Lean elaboration feedback (`wrela try-proof`) executed inside a
/// hardened `bwrap` sandbox without running all 6 kernels.
pub fn run_try_proof(
    repo_root: &Path,
    _challenge_lean: &str,
    solution_lean: &str,
    stdlib_mounts: &[StdlibMount],
) -> Result<TryProofReport, ComparatorError> {
    for mount in stdlib_mounts {
        validate_stdlib_module_name(&mount.module_name)?;
    }

    let trusted_env = resolve_trusted_lean_env(repo_root)?;
    let sol_ws = TempWorkspace::create("tryproof")?;
    let ro_ws = stage_stdlib_mounts(&trusted_env, sol_ws.path(), stdlib_mounts)?;
    let ro_path = ro_ws.as_ref().map(TempWorkspace::path);

    let sol_path = sol_ws.path().join("Solution.lean");
    fs::write(&sol_path, solution_lean).map_err(|e| ComparatorError::Io {
        path: Some(sol_path.clone()),
        message: e.to_string(),
    })?;

    // Elaborate Solution.lean inside read-only `bwrap` (no `-o` output needed) with trusted
    // LEAN_PATH taking strict precedence over `ro_ws` and `sol_ws`.
    let args: Vec<&OsStr> = vec![trusted_env.lean_bin.as_os_str(), sol_path.as_os_str()];
    let extra_ro: Vec<PathBuf> = ro_path.map(|p| vec![p.to_path_buf()]).unwrap_or_default();
    let readable = trusted_env.sandbox_readable_paths(&extra_ro);
    let env_owned = trusted_env.sandbox_env_vars(ro_path, sol_ws.path());
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox(sol_ws.path(), false, &readable, &args, &env_refs)?;

    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let ok = output.status.success()
        && !stderr.contains("declaration uses 'sorry'")
        && !stdout.contains("declaration uses 'sorry'");
    Ok(TryProofReport { ok, stdout, stderr })
}

/// Convenience helper returning standard app challenge definition & theorem names.
pub fn app_challenge_names() -> (&'static [&'static str], &'static [&'static str]) {
    (CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cas::{AdmissionReceipt, ReceiptBody, ReceiptKind, ReceiptTelemetry};
    use crate::elf::encode_program_bytes;
    use crate::policy::{CompositionStyle, classify_rv64_niche};
    use wrela_spec::{CostVec, sha256};

    fn six_kernel_report_json(
        judgement: &str,
        sandboxed: bool,
        kernel_statuses: &[(&str, &str, &str)],
        extra_stages: &[(&str, &str, &str)],
    ) -> String {
        let mut kr_entries = Vec::new();
        for &(name, j, msg) in kernel_statuses {
            kr_entries.push((
                name.to_string(),
                JsonValue::object(vec![
                    ("judgement", JsonValue::from(j)),
                    (
                        "output",
                        JsonValue::object(vec![(
                            "proc",
                            JsonValue::object(vec![
                                ("stdout", JsonValue::from("")),
                                ("stderr", JsonValue::from(msg)),
                            ]),
                        )]),
                    ),
                ]),
            ));
        }

        let mut report_entries = vec![
            (
                "config".to_string(),
                build_comparator_config_json(
                    "Challenge",
                    "Solution",
                    CHALLENGE_DEF_NAMES,
                    CHALLENGE_THEOREM_NAMES,
                ),
            ),
            ("kernel_reports".to_string(), JsonValue::Object(kr_entries)),
        ];

        for &(stage, j, msg) in extra_stages {
            report_entries.push((
                stage.to_string(),
                JsonValue::object(vec![
                    ("judgement", JsonValue::from(j)),
                    (
                        "output",
                        JsonValue::object(vec![(
                            "str",
                            JsonValue::object(vec![("string", JsonValue::from(msg))]),
                        )]),
                    ),
                ]),
            ));
        }

        JsonValue::object(vec![
            ("version", JsonValue::from("0.1.0")),
            ("sandboxed", JsonValue::Bool(sandboxed)),
            ("judgement", JsonValue::from(judgement)),
            ("report", JsonValue::Object(report_entries)),
        ])
        .to_compact_string()
    }

    const ALL_SIX_OK: &[(&str, &str, &str)] = &[
        ("Lean default", "success", ""),
        ("Lean paranoid", "success", ""),
        ("lean4lean", "success", ""),
        ("nanoda", "success", ""),
        ("con-leche", "success", ""),
        ("con-ron", "success", ""),
    ];

    #[test]
    fn accepts_valid_sandboxed_six_of_six_verdict() {
        let raw = six_kernel_report_json(
            "accepted",
            true,
            ALL_SIX_OK,
            &[
                ("compare_statements", "success", ""),
                ("check_axioms", "success", ""),
            ],
        );
        let v = parse_comparator_report(&raw).expect("valid report must parse");
        assert!(v.accepted);
        assert!(v.sandboxed);
        assert_eq!(v.kernels_ok, 6);
        assert_eq!(v.kernels_total, 6);
        assert_eq!(v.failure_stage, None);
        assert!(v.decls.contains(&"candidate_total_correct".to_string()));
    }

    #[test]
    fn rejects_partial_kernel_failure_5_of_6() {
        let five_of_six = [
            ("Lean default", "success", ""),
            ("Lean paranoid", "success", ""),
            ("lean4lean", "success", ""),
            ("nanoda", "failure", "type mismatch in proof term"),
            ("con-leche", "success", ""),
            ("con-ron", "success", ""),
        ];
        let raw = six_kernel_report_json("accepted", true, &five_of_six, &[]);
        let v = parse_comparator_report(&raw).unwrap();
        assert!(!v.accepted, "5/6 kernels MUST be rejected");
        assert_eq!(v.kernels_ok, 5);
        assert_eq!(v.kernels_total, 6);
        assert_eq!(v.failure_stage.as_deref(), Some("kernel_reports"));
        assert!(v.failure_reason.unwrap().contains("nanoda"));
    }

    #[test]
    fn rejects_fewer_than_six_kernels_even_if_all_pass() {
        let only_five = &ALL_SIX_OK[..5];
        let raw = six_kernel_report_json("accepted", true, only_five, &[]);
        let v = parse_comparator_report(&raw).unwrap();
        assert!(!v.accepted, "fewer than 6 kernels MUST be rejected");
        assert_eq!(v.kernels_ok, 5);
        assert_eq!(v.kernels_total, 5);
    }

    #[test]
    fn rejects_unsandboxed_report() {
        let raw = six_kernel_report_json("accepted", false, ALL_SIX_OK, &[]);
        let v = parse_comparator_report(&raw).unwrap();
        assert!(!v.accepted, "unsandboxed run MUST be rejected");
        assert!(!v.sandboxed);
        assert_eq!(v.failure_stage.as_deref(), Some("sandbox"));
    }

    #[test]
    fn rejects_axiom_statement_and_build_failures() {
        let axiom_fail = six_kernel_report_json(
            "rejected",
            true,
            ALL_SIX_OK,
            &[("check_axioms", "failure", "forbidden axiom: sorryAx")],
        );
        let v1 = parse_comparator_report(&axiom_fail).unwrap();
        assert!(!v1.accepted);
        assert_eq!(v1.failure_stage.as_deref(), Some("check_axioms"));
        assert!(v1.failure_reason.unwrap().contains("sorryAx"));

        let stmt_fail = six_kernel_report_json(
            "rejected",
            true,
            ALL_SIX_OK,
            &[(
                "compare_statements",
                "failure",
                "candidate_total_correct type mismatch",
            )],
        );
        let v2 = parse_comparator_report(&stmt_fail).unwrap();
        assert!(!v2.accepted);
        assert_eq!(v2.failure_stage.as_deref(), Some("compare_statements"));

        let build_fail = six_kernel_report_json(
            "rejected",
            true,
            &[],
            &[("build_solution", "failure", "unknown identifier 'foo'")],
        );
        let v3 = parse_comparator_report(&build_fail).unwrap();
        assert!(!v3.accepted);
        assert_eq!(v3.failure_stage.as_deref(), Some("build_solution"));
    }

    #[test]
    fn emits_stage2_checker_and_compiler_challenge_and_verifies_k1_slot() {
        let k1_words = [0x0000_0513u32, 0x0000_8067u32];
        let cost = CostBound::from_linear(2, 10, 0, 0, 0, 0, 0, 0);
        let lean = emit_checker_challenge_lean(&k1_words, &cost).unwrap();
        assert!(lean.contains("def checkerCostBound : Wrela.Constitution.CostBound := sorry"));
        assert!(lean.contains("Wrela.Constitution.CheckerSound checkerWords checkerCostBound"));
        assert!(lean.contains("0x00000513#32, 0x00008067#32"));

        let comp_lean = emit_compiler_challenge_lean(&k1_words, &cost).unwrap();
        assert!(comp_lean.contains("def compilerCostBound : Wrela.Constitution.CostBound := sorry"));
        assert!(comp_lean.contains("Wrela.Constitution.CompilerSound compilerWords compilerCostBound"));

        // Verify CheckerMode::VerifiedK1 fails closed when unknown or mismatched kernel_id.
        let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let cas_dir = std::env::temp_dir().join(format!(
            "wrela_comp_k1_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&cas_dir);
        let cas = CasStore::new(&cas_dir);
        let kid = KernelId::new(sha256(b"k_v1"));
        let bin_bytes = encode_program_bytes(&k1_words);
        let bin_digest = sha256(&bin_bytes);

        assert!(verify_checker_mode(&CheckerMode::Root, &cas, kid).is_ok());
        assert!(verify_checker_mode(&CheckerMode::VerifiedK1(bin_digest), &cas, kid).is_err());

        let receipt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::CheckerAdmission,
                behavior_id: None,
                deploy_id: None,
                kernel_id: kid,
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: None,
                bin_digest,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: cost,
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec {
                    alu: 12,
                    mem: 0,
                    branch: 0,
                    mul_div: 0,
                },
                code_bytes: bin_bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&k1_words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: ALL_SIX_OK.iter().map(|k| k.0.to_string()).collect(),
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_checker(&receipt, &[bin_bytes.as_slice()])
            .unwrap();

        assert!(verify_checker_mode(&CheckerMode::VerifiedK1(bin_digest), &cas, kid).is_ok());
        let other_kid = KernelId::new(sha256(b"k_v2"));
        assert!(verify_checker_mode(&CheckerMode::VerifiedK1(bin_digest), &cas, other_kid).is_err());

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn c1_validate_stdlib_module_name_blocks_reserved_and_invalid_names() {
        for bad in [
            "",
            "Init",
            "Init.Core",
            "Std",
            "Lean",
            "Wrela",
            "Wrela.Semantics",
            "Challenge",
            "Solution",
            "Core",
            "Lake",
            "../Evil",
            "Foo/Bar",
            "Foo.Bar",
            "123Bad",
            "_Under",
            "bad-name",
            "bad name",
        ] {
            assert!(
                validate_stdlib_module_name(bad).is_err(),
                "expected validate_stdlib_module_name to reject `{bad}`"
            );
        }
        for ok in ["CommonLemmas", "SharedLib", "My_Lib2", "Rv64Helpers"] {
            assert!(
                validate_stdlib_module_name(ok).is_ok(),
                "expected validate_stdlib_module_name to accept `{ok}`"
            );
        }
    }

    #[test]
    fn c2_h5_bwrap_sandbox_hides_env_secrets_masks_home_and_enforces_rw_and_ro() {
        let sol_ws = TempWorkspace::create("bwrap_test").expect("create sol_ws");

        // Create a host directory under /var/tmp (masked by `--tmpfs /var`).
        let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let outside_dir = PathBuf::from("/var/tmp").join(format!(
            "wrela_bwrap_outside_{}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&outside_dir).expect("create outside host dir");

        // 1. Inside writable `sol_ws`, shell executes and writes succeed.
        let ok_out = run_in_bwrap_sandbox(
            sol_ws.path(),
            true,
            &[],
            &[
                OsStr::new("/bin/sh"),
                OsStr::new("-c"),
                OsStr::new("echo ok > inside.txt && echo ok"),
            ],
            &[],
        )
        .expect("bwrap execution must succeed");
        assert!(
            ok_out.status.success(),
            "expected bwrap inside write to succeed, stderr={}",
            String::from_utf8_lossy(&ok_out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&ok_out.stdout).trim(), "ok");
        assert_eq!(
            fs::read_to_string(sol_ws.path().join("inside.txt"))
                .unwrap()
                .trim(),
            "ok"
        );

        // 2. Writing outside `sol_ws` into host directory MUST fail and leave no file on host!
        let escape_target = outside_dir.join("escaped.txt");
        let bad_cmd = format!("echo pwn > '{}'", escape_target.display());
        let bad_out = run_in_bwrap_sandbox(
            sol_ws.path(),
            true,
            &[],
            &[OsStr::new("/bin/sh"), OsStr::new("-c"), OsStr::new(&bad_cmd)],
            &[],
        )
        .expect("bwrap execution must return Output");
        assert!(
            !bad_out.status.success(),
            "bwrap MUST block writes outside sol_ws!"
        );
        assert!(
            !escape_target.exists(),
            "escaped file must NOT exist on host filesystem"
        );

        // 3. `writable == false` MUST block writing even inside `sol_ws`!
        let ro_out = run_in_bwrap_sandbox(
            sol_ws.path(),
            false,
            &[],
            &[
                OsStr::new("/bin/sh"),
                OsStr::new("-c"),
                OsStr::new("echo ro_fail > ro_blocked.txt"),
            ],
            &[],
        )
        .expect("read-only bwrap execution must return Output");
        assert!(
            !ro_out.status.success(),
            "bwrap with writable=false MUST block writes inside work_dir"
        );
        assert!(!sol_ws.path().join("ro_blocked.txt").exists());

        // 4. Host `$HOME` is masked by empty `--tmpfs /home` and `$HOME` inside sandbox is `/tmp/home`!
        let real_home = std::env::var("HOME").unwrap_or_else(|_| "/home".to_string());
        let home_probe = format!(
            "printf 'HOME=%s\\n' \"$HOME\"; ls -A /home | wc -l; test -e '{}' && echo LEAKED || echo MASKED",
            real_home
        );
        let home_out = run_in_bwrap_sandbox(
            sol_ws.path(),
            false,
            &[],
            &[OsStr::new("/bin/sh"), OsStr::new("-c"), OsStr::new(&home_probe)],
            &[],
        )
        .expect("home probe must succeed");
        assert!(home_out.status.success());
        let home_txt = String::from_utf8_lossy(&home_out.stdout);
        let home_lines: Vec<&str> = home_txt.lines().map(str::trim).collect();
        assert_eq!(home_lines.first().copied(), Some("HOME=/tmp/home"));
        assert_eq!(
            home_lines.get(1).copied(),
            Some("0"),
            "/home must be empty tmpfs when no /home readable_paths are bound, got:\n{home_txt}"
        );
        if real_home.starts_with("/home/") || real_home.starts_with("/root") {
            assert_eq!(
                home_lines.get(2).copied(),
                Some("MASKED"),
                "real host $HOME must be masked inside sandbox, got:\n{home_txt}"
            );
        }

        // 5. Host env secrets (including WRELA_TEST_SECRET=topsecret AND inherited CARGO_* vars)
        //    are completely hidden by both `cmd.env_clear()` and `bwrap --clearenv`!
        let bwrap_bin = find_exe_on_path("bwrap").expect("bwrap on PATH");
        let bwrap_args = build_bwrap_args(
            sol_ws.path(),
            false,
            &[],
            &[
                OsStr::new("/bin/sh"),
                OsStr::new("-c"),
                OsStr::new("printf 'SECRET=%s\\nCARGO=%s\\n' \"${WRELA_TEST_SECRET:-UNSET}\" \"${CARGO_MANIFEST_DIR:-UNSET}\""),
            ],
            &[],
        );
        // Inject WRELA_TEST_SECRET=topsecret into bwrap's own process env to prove `--clearenv` strips it!
        let secret_out = Command::new(&bwrap_bin)
            .env("WRELA_TEST_SECRET", "topsecret")
            .args(&bwrap_args)
            .output()
            .expect("bwrap --clearenv probe must succeed");
        assert!(secret_out.status.success());
        let secret_txt = String::from_utf8_lossy(&secret_out.stdout);
        assert!(
            secret_txt.contains("SECRET=UNSET"),
            "WRELA_TEST_SECRET leaked into sandbox: {secret_txt}"
        );
        assert!(
            secret_txt.contains("CARGO=UNSET"),
            "CARGO_MANIFEST_DIR leaked into sandbox: {secret_txt}"
        );

        // Also check `run_in_bwrap_sandbox` directly leaks zero host env vars (like CARGO_MANIFEST_DIR).
        let env_out = run_in_bwrap_sandbox(
            sol_ws.path(),
            false,
            &[],
            &[
                OsStr::new("/bin/sh"),
                OsStr::new("-c"),
                OsStr::new("printf 'CARGO=%s\\nSECRET=%s\\n' \"${CARGO_MANIFEST_DIR:-UNSET}\" \"${WRELA_TEST_SECRET:-UNSET}\""),
            ],
            &[],
        )
        .expect("env probe must succeed");
        assert!(env_out.status.success());
        let env_txt = String::from_utf8_lossy(&env_out.stdout);
        assert!(env_txt.contains("CARGO=UNSET"), "got: {env_txt}");
        assert!(env_txt.contains("SECRET=UNSET"), "got: {env_txt}");

        let _ = fs::remove_dir_all(&outside_dir);
    }

    #[test]
    fn h2_verify_challenge_and_solution_rejects_both_lean_and_export() {
        let err = verify_challenge_and_solution(
            Path::new("."),
            "import Wrela.Constitution.Bridge\n",
            Some("theorem x : True := trivial\n"),
            Some(b"{}\n"),
            &[],
            CHALLENGE_DEF_NAMES,
            CHALLENGE_THEOREM_NAMES,
        )
        .expect_err("providing both --solution-lean and --solution-export MUST fail");
        assert!(
            matches!(err, ComparatorError::InvalidInput(ref m) if m.contains("not both")),
            "unexpected error: {err:?}"
        );
    }

    #[test]
    fn h3_h4_export_semantic_const_check_and_axiom_check_and_lake_check_report() {
        // Minimal valid Lean 4 NDJSON export snippet:
        // name 1 = CommonLemmas, name 2 = CommonLemmas.shared_bound,
        // name 3 = «CommonLemmas.shared_bound» (single-segment guillemet binder spoof!)
        let ndjson_with_const = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"CommonLemmas\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"shared_bound\"}}\n",
            "{\"ie\":1,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"thm\":{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":1,\"value\":1}}\n",
        );
        assert!(export_references_any_const(
            ndjson_with_const.as_bytes(),
            &["CommonLemmas.shared_bound".to_string()],
        ));
        assert!(!export_references_any_const(
            ndjson_with_const.as_bytes(),
            &["CommonLemmas.other_lemma".to_string()],
        ));

        // Spoof attempt: binder name `«CommonLemmas.shared_bound»` in `"lam"` + string literal `"CommonLemmas.shared_bound"`.
        let ndjson_spoof = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"CommonLemmas.shared_bound\"}}\n",
            "{\"ie\":1,\"strVal\":\"CommonLemmas.shared_bound\"}\n",
            "{\"ie\":2,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":1,\"type\":1}}\n",
        );
        assert!(
            !export_references_any_const(
                ndjson_spoof.as_bytes(),
                &["CommonLemmas.shared_bound".to_string()],
            ),
            "binder/string spoof must NOT count as semantic constant reference"
        );

        // Axiom check: permitted axioms pass; sorryAx / Lean.ofReduceBool / custom axiom fail!
        let ndjson_ok_ax = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Quot\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"sound\"}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":0}}\n",
        );
        assert!(verify_export_axioms_permitted(ndjson_ok_ax.as_bytes()).is_ok());

        for bad_ax_ndjson in [
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Lean\"}}\n{\"in\":2,\"str\":{\"pre\":1,\"str\":\"ofReduceBool\"}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"EvilAxiom\"}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
        ] {
            assert!(
                verify_export_axioms_permitted(bad_ax_ndjson.as_bytes()).is_err(),
                "expected forbidden axiom rejection for {bad_ax_ndjson}"
            );
        }

        // parse_check_report accepts valid 6/6 sandboxed `lake check --paranoid --json` report.
        let mut kr_entries = Vec::new();
        for &(name, j, _) in ALL_SIX_OK {
            kr_entries.push((
                name.to_string(),
                JsonValue::object(vec![
                    ("judgement", JsonValue::from(j)),
                    ("output", JsonValue::object(vec![("str", JsonValue::object(vec![("string", JsonValue::from(""))]))])),
                ]),
            ));
        }
        let check_ok_json = JsonValue::object(vec![
            ("version", JsonValue::from("0.1.0")),
            ("sandboxed", JsonValue::Bool(true)),
            ("judgement", JsonValue::from("accepted")),
            (
                "report",
                JsonValue::object(vec![
                    ("resolve_dependencies", JsonValue::object(vec![("judgement", JsonValue::from("skipped"))])),
                    ("build_report", JsonValue::object(vec![("judgement", JsonValue::from("skipped"))])),
                    ("check_axioms", JsonValue::object(vec![("judgement", JsonValue::from("success"))])),
                    ("kernel_reports", JsonValue::Object(kr_entries)),
                ]),
            ),
        ])
        .to_compact_string();
        let v_ok = parse_check_report(&check_ok_json, vec!["CommonLemmas.shared_bound".into()]).unwrap();
        assert!(v_ok.accepted);
        assert_eq!(v_ok.kernels_ok, 6);

        let check_bad_ax = check_ok_json.replace("\"check_axioms\":{\"judgement\":\"success\"}", "\"check_axioms\":{\"judgement\":\"failure\"}");
        let v_bad = parse_check_report(&check_bad_ax, vec![]).unwrap();
        assert!(!v_bad.accepted);
        assert_eq!(v_bad.failure_stage.as_deref(), Some("check_axioms"));
    }

    #[test]
    fn m8_keyed_env_markers_and_strict_report_config_validation() {
        // 1. Keyed env marker parsing ignores arbitrary warning prelude/postlude lines.
        let noisy_stdout = "\
warning: some unrelated lake message
WRELA_ENV_LEAN=/opt/lean/bin/lean
WRELA_ENV_LEANEXPORT=/opt/lean/bin/leanexport
WRELA_ENV_SYSROOT=/opt/lean
WRELA_ENV_LEAN_PATH=/repo/.lake/build/lib/lean
WRELA_ENV_LD_LIBRARY_PATH=
trailing noise
";
        let env = parse_trusted_lean_env_markers(noisy_stdout).expect("keyed markers must parse");
        assert_eq!(env.lean_bin, PathBuf::from("/opt/lean/bin/lean"));
        assert_eq!(env.leanexport_bin, Some(PathBuf::from("/opt/lean/bin/leanexport")));
        assert_eq!(env.lean_sysroot, Some(PathBuf::from("/opt/lean")));
        assert_eq!(env.lean_path, "/repo/.lake/build/lib/lean");
        // Appending sol_ws puts sol_ws AFTER trusted LEAN_PATH!
        assert_eq!(
            env.lean_path_with_appended(None, Path::new("/tmp/sol_ws")),
            "/repo/.lake/build/lib/lean:/tmp/sol_ws"
        );
        assert_eq!(
            env.lean_path_with_appended(Some(Path::new("/tmp/ro_stdlib")), Path::new("/tmp/sol_ws")),
            "/repo/.lake/build/lib/lean:/tmp/ro_stdlib:/tmp/sol_ws"
        );

        // 2. Missing or null `report.config` MUST fail closed with MalformedReport!
        let missing_cfg = r#"{
            "sandboxed": true,
            "judgement": "accepted",
            "report": {
                "compare_statements": {"judgement": "success"},
                "check_axioms": {"judgement": "success"},
                "kernel_reports": {
                    "Lean default": {"judgement": "success"},
                    "Lean paranoid": {"judgement": "success"},
                    "lean4lean": {"judgement": "success"},
                    "nanoda": {"judgement": "success"},
                    "con-leche": {"judgement": "success"},
                    "con-ron": {"judgement": "success"}
                }
            }
        }"#;
        assert!(matches!(
            parse_comparator_report(missing_cfg),
            Err(ComparatorError::MalformedReport(_))
        ));

        let null_cfg = missing_cfg.replace("\"compare_statements\":", "\"config\": null, \"compare_statements\":");
        assert!(matches!(
            parse_comparator_report(&null_cfg),
            Err(ComparatorError::MalformedReport(_))
        ));

        // 3. Mismatched challenge_module or solution_module rejected!
        let raw_valid = six_kernel_report_json(
            "accepted",
            true,
            ALL_SIX_OK,
            &[
                ("compare_statements", "success", ""),
                ("check_axioms", "success", ""),
            ],
        );
        let wrong_ch = raw_valid.replace("\"challenge_module\":\"Challenge\"", "\"challenge_module\":\"Evil\"");
        let v_ch = parse_comparator_report(&wrong_ch).unwrap();
        assert!(!v_ch.accepted);
        assert_eq!(v_ch.failure_stage.as_deref(), Some("config"));

        let wrong_sol = raw_valid.replace("\"solution_module\":\"Solution\"", "\"solution_module\":\"Evil\"");
        let v_sol = parse_comparator_report(&wrong_sol).unwrap();
        assert!(!v_sol.accepted);
        assert_eq!(v_sol.failure_stage.as_deref(), Some("config"));

        // 4. Non-empty `external_kernels` or `external_kernels?` rejected!
        for ext_key in ["external_kernels", "external_kernels?"] {
            let with_ext = raw_valid.replace(
                "\"permitted_axioms\":",
                &format!("\"{ext_key}\":{{\"fake\":[\"/bin/true\"]}},\"permitted_axioms\":"),
            );
            let v_ext = parse_comparator_report(&with_ext).unwrap();
            assert!(!v_ext.accepted, "{ext_key} with non-empty map MUST be rejected");
            assert_eq!(v_ext.failure_stage.as_deref(), Some("config"));
        }

        // Empty or null `external_kernels` IS accepted!
        let with_null_ext = raw_valid.replace(
            "\"permitted_axioms\":",
            "\"external_kernels\":null,\"permitted_axioms\":",
        );
        assert!(parse_comparator_report(&with_null_ext).unwrap().accepted);

        let with_empty_ext = raw_valid.replace(
            "\"permitted_axioms\":",
            "\"external_kernels\":{},\"permitted_axioms\":",
        );
        assert!(parse_comparator_report(&with_empty_ext).unwrap().accepted);
    }

    #[test]
    fn h2_h3_rejects_missing_or_skipped_mandatory_stages_duplicate_keys_and_mismatched_config() {
        // 1. Missing compare_statements rejected even with 6/6 kernels & judgement=accepted!
        let missing_cmp = six_kernel_report_json(
            "accepted",
            true,
            ALL_SIX_OK,
            &[("check_axioms", "success", "")],
        );
        let v_mc = parse_comparator_report(&missing_cmp).unwrap();
        assert!(!v_mc.accepted);
        assert_eq!(v_mc.failure_stage.as_deref(), Some("compare_statements"));

        // 2. Skipped check_axioms rejected even with 6/6 kernels & judgement=accepted!
        let skipped_ax = six_kernel_report_json(
            "accepted",
            true,
            ALL_SIX_OK,
            &[
                ("compare_statements", "success", ""),
                ("check_axioms", "skipped", ""),
            ],
        );
        let v_sa = parse_comparator_report(&skipped_ax).unwrap();
        assert!(!v_sa.accepted);
        assert_eq!(v_sa.failure_stage.as_deref(), Some("check_axioms"));

        // 3. Mismatched config (e.g. sorryAx added to permitted_axioms) rejected!
        let raw_valid = six_kernel_report_json(
            "accepted",
            true,
            ALL_SIX_OK,
            &[
                ("compare_statements", "success", ""),
                ("check_axioms", "success", ""),
            ],
        );
        let tampered_cfg = raw_valid.replace(
            "\"Classical.choice\"",
            "\"Classical.choice\",\"sorryAx\"",
        );
        let v_cfg = parse_comparator_report(&tampered_cfg).unwrap();
        assert!(!v_cfg.accepted);
        assert_eq!(v_cfg.failure_stage.as_deref(), Some("config"));

        // 4. Mismatched expected theorem names via parse_comparator_report_for rejected!
        let v_wrong_thms =
            parse_comparator_report_for(&raw_valid, CHECKER_DEF_NAMES, CHECKER_THEOREM_NAMES)
                .unwrap();
        assert!(!v_wrong_thms.accepted);
        assert_eq!(v_wrong_thms.failure_stage.as_deref(), Some("config"));

        // 5. Duplicate kernel key in raw JSON rejected by strict parser!
        let dup_kernel_json = r#"{
            "sandboxed": true,
            "judgement": "accepted",
            "report": {
                "config": {
                    "challenge_module": "Challenge",
                    "solution_module": "Solution",
                    "definition_names": ["candidateWords", "candidateCostBound"],
                    "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
                    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
                },
                "compare_statements": {"judgement": "success"},
                "check_axioms": {"judgement": "success"},
                "kernel_reports": {
                    "Lean default": {"judgement": "success"},
                    "Lean default": {"judgement": "success"},
                    "Lean paranoid": {"judgement": "success"},
                    "lean4lean": {"judgement": "success"},
                    "nanoda": {"judgement": "success"},
                    "con-leche": {"judgement": "success"}
                }
            }
        }"#;
        assert!(matches!(
            parse_comparator_report(dup_kernel_json),
            Err(ComparatorError::MalformedReport(_))
        ));
    }

    #[test]
    fn h3_h4_h5_live_sandboxed_lean_compile_inspect_export_and_anti_shadowing() {
        // Resolve the Lean 4.37.1 sysroot directly via `lean --print-prefix` (NO `lake` invoked!).
        let Some(lean_on_path) = find_exe_on_path("lean") else {
            return;
        };
        let prefix_out = Command::new(&lean_on_path)
            .arg("--print-prefix")
            .output()
            .expect("lean --print-prefix");
        if !prefix_out.status.success() {
            return;
        }
        let sysroot = PathBuf::from(String::from_utf8_lossy(&prefix_out.stdout).trim());
        let lean_bin = sysroot.join("bin").join("lean");
        let leanexport_bin = sysroot.join("bin").join("leanexport");
        if !lean_bin.is_file() || !leanexport_bin.is_file() {
            return;
        }
        let trusted_env = TrustedLeanEnv {
            lean_bin,
            leanexport_bin: Some(leanexport_bin),
            lean_path: sysroot.join("lib").join("lean").display().to_string(),
            lean_sysroot: Some(sysroot),
            ld_library_path: None,
        };

        // 1. Valid stdlib with `def` + `theorem` compiles, inspects, exports, and passes axiom check!
        let good_ws = TempWorkspace::create("live_good_lib").unwrap();
        let good_lean = good_ws.path().join("GoodLib.lean");
        fs::write(
            &good_lean,
            "namespace GoodLib\ndef helper (x : Nat) : Nat := x + 1\ntheorem helper_pos (x : Nat) : 0 < helper x := Nat.succ_pos x\nend GoodLib\n",
        )
        .unwrap();
        let good_olean = compile_lean_module_sandboxed(
            &trusted_env,
            good_ws.path(),
            None,
            "GoodLib",
            &good_lean,
        )
        .expect("GoodLib must compile inside hardened bwrap");
        let good_inspected =
            inspect_stdlib_module_sandboxed(&trusted_env, good_ws.path(), None, "GoodLib")
                .expect("GoodLib inspection must succeed");
        let good_consts = good_inspected.const_names;
        assert!(good_consts.contains(&"GoodLib.helper".to_string()));
        assert!(good_consts.contains(&"GoodLib.helper_pos".to_string()));
        let good_refs: Vec<&str> = good_consts.iter().map(String::as_str).collect();
        let good_export = export_lean_module_sandboxed(
            &trusted_env,
            good_ws.path(),
            None,
            "GoodLib",
            &good_refs,
        )
        .expect("GoodLib export must succeed in read-only bwrap");
        verify_export_axioms_permitted(&good_export).expect("GoodLib must use only permitted axioms");

        // 1b. Multi-module stdlib DAG: ChildLib imports prebuilt GoodLib.olean mounted read-only!
        let child_ws = TempWorkspace::create("live_child_lib").unwrap();
        let parent_mounts = [StdlibMount::from_olean("GoodLib", good_olean)];
        let ro_parent_ws =
            stage_stdlib_mounts(&trusted_env, child_ws.path(), &parent_mounts).unwrap();
        let ro_parent_dir = ro_parent_ws.as_ref().map(TempWorkspace::path);
        let child_src = "import GoodLib\nnamespace ChildLib\ntheorem helper_ge1 (x : Nat) : 1 <= GoodLib.helper x := GoodLib.helper_pos x\nend ChildLib\n";
        let child_lean = child_ws.path().join("ChildLib.lean");
        fs::write(&child_lean, child_src).unwrap();
        compile_lean_module_sandboxed(
            &trusted_env,
            child_ws.path(),
            ro_parent_dir,
            "ChildLib",
            &child_lean,
        )
        .expect("ChildLib importing read-only GoodLib.olean must compile inside bwrap");
        let child_inspected = inspect_stdlib_module_sandboxed(
            &trusted_env,
            child_ws.path(),
            ro_parent_dir,
            "ChildLib",
        )
        .expect("ChildLib inspection with read-only parent mount must succeed");
        assert!(child_inspected.const_names.contains(&"ChildLib.helper_ge1".to_string()));
        assert!(
            child_inspected.imports.contains(&"GoodLib".to_string()),
            "mdata.imports must emit real GoodLib import, got {:?}",
            child_inspected.imports
        );
        assert_eq!(
            filter_stdlib_parent_deps(&child_inspected.imports, &parent_mounts),
            vec!["GoodLib".to_string()]
        );

        // 2. Semantic dependency check on compiled Solution using vs NOT using GoodLib!
        let sol_used = good_ws.path().join("SolUsed.lean");
        fs::write(
            &sol_used,
            "import GoodLib\ntheorem goal : 0 < GoodLib.helper 5 := GoodLib.helper_pos 5\n",
        )
        .unwrap();
        compile_lean_module_sandboxed(&trusted_env, good_ws.path(), None, "SolUsed", &sol_used)
            .unwrap();
        let exp_used = export_lean_module_sandboxed(
            &trusted_env,
            good_ws.path(),
            None,
            "SolUsed",
            &["goal"],
        )
        .unwrap();
        assert!(export_references_any_const(&exp_used, &good_consts));

        let sol_unused = good_ws.path().join("SolUnused.lean");
        fs::write(
            &sol_unused,
            "import GoodLib\nopen GoodLib\ntheorem goal : True := trivial\n",
        )
        .unwrap();
        compile_lean_module_sandboxed(
            &trusted_env,
            good_ws.path(),
            None,
            "SolUnused",
            &sol_unused,
        )
        .unwrap();
        let exp_unused = export_lean_module_sandboxed(
            &trusted_env,
            good_ws.path(),
            None,
            "SolUnused",
            &["goal"],
        )
        .unwrap();
        assert!(
            !export_references_any_const(&exp_unused, &good_consts),
            "unused `import`/`open` must NOT pass semantic export constant check"
        );

        // 3. Anti-shadowing: corrupt `Init.olean` placed inside `sol_ws` cannot shadow trusted Init!
        fs::write(good_ws.path().join("Init.olean"), b"not a valid olean").unwrap();
        let sol_shadow = good_ws.path().join("SolShadow.lean");
        fs::write(&sol_shadow, "theorem still_ok : 1 + 1 = 2 := rfl\n").unwrap();
        compile_lean_module_sandboxed(
            &trusted_env,
            good_ws.path(),
            None,
            "SolShadow",
            &sol_shadow,
        )
        .expect("trusted sysroot/lib/lean MUST precede sol_ws on LEAN_PATH");

        // 4. Custom `axiom` and `opaque` in stdlib are rejected by `inspect_stdlib_module_sandboxed`!
        let ax_ws = TempWorkspace::create("live_bad_ax").unwrap();
        let ax_lean = ax_ws.path().join("BadAx.lean");
        fs::write(&ax_lean, "axiom evil : False\ntheorem ok : True := trivial\n").unwrap();
        compile_lean_module_sandboxed(&trusted_env, ax_ws.path(), None, "BadAx", &ax_lean).unwrap();
        let ax_err = inspect_stdlib_module_sandboxed(&trusted_env, ax_ws.path(), None, "BadAx")
            .expect_err("custom axiom in stdlib MUST be rejected");
        assert!(ax_err.to_string().contains("forbidden custom axiom"), "got: {ax_err}");

        let op_ws = TempWorkspace::create("live_bad_op").unwrap();
        let op_lean = op_ws.path().join("BadOp.lean");
        fs::write(&op_lean, "opaque sneaky : Nat := 0\ntheorem ok : True := trivial\n").unwrap();
        compile_lean_module_sandboxed(&trusted_env, op_ws.path(), None, "BadOp", &op_lean).unwrap();
        let op_err = inspect_stdlib_module_sandboxed(&trusted_env, op_ws.path(), None, "BadOp")
            .expect_err("opaque in stdlib MUST be rejected");
        assert!(op_err.to_string().contains("forbidden opaque"), "got: {op_err}");

        // 5. Private unused `sorry` AND `native_decide` in stdlib are caught by export axiom check!
        let sorry_ws = TempWorkspace::create("live_bad_sorry").unwrap();
        let sorry_lean = sorry_ws.path().join("BadSorry.lean");
        fs::write(
            &sorry_lean,
            "private theorem hidden_lie : False := sorry\ntheorem ok : True := trivial\n",
        )
        .unwrap();
        compile_lean_module_sandboxed(&trusted_env, sorry_ws.path(), None, "BadSorry", &sorry_lean)
            .unwrap();
        let sorry_consts =
            inspect_stdlib_module_sandboxed(&trusted_env, sorry_ws.path(), None, "BadSorry")
                .unwrap()
                .const_names;
        let sorry_refs: Vec<&str> = sorry_consts.iter().map(String::as_str).collect();
        let sorry_export = export_lean_module_sandboxed(
            &trusted_env,
            sorry_ws.path(),
            None,
            "BadSorry",
            &sorry_refs,
        )
        .unwrap();
        let sorry_err = verify_export_axioms_permitted(&sorry_export)
            .expect_err("private unused sorry in stdlib MUST be rejected");
        assert!(sorry_err.to_string().contains("sorryAx"), "got: {sorry_err}");

        let nat_ws = TempWorkspace::create("live_bad_native").unwrap();
        let nat_lean = nat_ws.path().join("BadNative.lean");
        fs::write(&nat_lean, "theorem sneaky : 1 + 1 = 2 := by native_decide\n").unwrap();
        compile_lean_module_sandboxed(&trusted_env, nat_ws.path(), None, "BadNative", &nat_lean)
            .unwrap();
        let nat_inspect_err =
            inspect_stdlib_module_sandboxed(&trusted_env, nat_ws.path(), None, "BadNative")
                .expect_err("native_decide in stdlib MUST be rejected by inspector");
        assert!(
            nat_inspect_err.to_string().contains("forbidden custom axiom"),
            "got: {nat_inspect_err}"
        );
        let nat_export = export_lean_module_sandboxed(
            &trusted_env,
            nat_ws.path(),
            None,
            "BadNative",
            &["sneaky"],
        )
        .unwrap();
        let nat_err = verify_export_axioms_permitted(&nat_export)
            .expect_err("native_decide in stdlib MUST also be rejected by export axiom check");
        assert!(
            nat_err.to_string().contains("forbidden axiom"),
            "got: {nat_err}"
        );

        // 6. Stage-3: `macro`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, and `initialize`
        //    are rejected BOTH by source scan AND by Lean Environment inspection!
        let macro_src = "macro \"sneaky_mac\" : term => `(1)\ntheorem ok : True := trivial\n";
        assert!(check_stdlib_source_forbidden_constructs("BadMacro", macro_src).is_err());
        let mac_ws = TempWorkspace::create("live_bad_macro").unwrap();
        let mac_lean = mac_ws.path().join("BadMacro.lean");
        fs::write(&mac_lean, macro_src).unwrap();
        compile_lean_module_sandboxed(&trusted_env, mac_ws.path(), None, "BadMacro", &mac_lean)
            .unwrap();
        let mac_err =
            inspect_stdlib_module_sandboxed(&trusted_env, mac_ws.path(), None, "BadMacro")
                .expect_err("macro in stdlib MUST be rejected by Lean Environment inspector");
        assert!(
            mac_err.to_string().contains("forbidden Lean environment extension")
                || mac_err.to_string().contains("forbidden metaprogramming"),
            "got: {mac_err}"
        );

        let impl_src = "def f (x : Nat) : Nat := x\ndef g (x : Nat) : Nat := x + 1\n@[implemented_by g] def h (x : Nat) : Nat := f x\n";
        assert!(check_stdlib_source_forbidden_constructs("BadImpl", impl_src).is_err());
        let impl_ws = TempWorkspace::create("live_bad_impl").unwrap();
        let impl_lean = impl_ws.path().join("BadImpl.lean");
        fs::write(&impl_lean, impl_src).unwrap();
        compile_lean_module_sandboxed(&trusted_env, impl_ws.path(), None, "BadImpl", &impl_lean)
            .unwrap();
        let impl_err =
            inspect_stdlib_module_sandboxed(&trusted_env, impl_ws.path(), None, "BadImpl")
                .expect_err("@[implemented_by] in stdlib MUST be rejected by Lean Environment inspector");
        assert!(
            impl_err.to_string().contains("implemented_by"),
            "got: {impl_err}"
        );

        let csimp_src = "def f1 (x : Nat) : Nat := x\ndef f2 (x : Nat) : Nat := x\n@[csimp] theorem f1_eq : @f1 = @f2 := rfl\n";
        assert!(check_stdlib_source_forbidden_constructs("BadCSimp", csimp_src).is_err());
        let csimp_ws = TempWorkspace::create("live_bad_csimp").unwrap();
        let csimp_lean = csimp_ws.path().join("BadCSimp.lean");
        fs::write(&csimp_lean, csimp_src).unwrap();
        compile_lean_module_sandboxed(&trusted_env, csimp_ws.path(), None, "BadCSimp", &csimp_lean)
            .unwrap();
        let csimp_err =
            inspect_stdlib_module_sandboxed(&trusted_env, csimp_ws.path(), None, "BadCSimp")
                .expect_err("@[csimp] in stdlib MUST be rejected by Lean Environment inspector");
        assert!(csimp_err.to_string().contains("csimp"), "got: {csimp_err}");

        let init_src = "initialize myRef : IO.Ref Nat ← IO.mkRef 0\ntheorem ok : True := trivial\n";
        assert!(check_stdlib_source_forbidden_constructs("BadInit", init_src).is_err());
        let init_ws = TempWorkspace::create("live_bad_init").unwrap();
        let init_lean = init_ws.path().join("BadInit.lean");
        fs::write(&init_lean, init_src).unwrap();
        compile_lean_module_sandboxed(&trusted_env, init_ws.path(), None, "BadInit", &init_lean)
            .unwrap();
        let init_err =
            inspect_stdlib_module_sandboxed(&trusted_env, init_ws.path(), None, "BadInit")
                .expect_err("initialize in stdlib MUST be rejected by Lean Environment inspector");
        assert!(
            init_err.to_string().contains("initialize")
                || init_err.to_string().contains("metaprogramming/IO"),
            "got: {init_err}"
        );
    }

    #[test]
    fn stage3_checker_wire_encoding_matches_bridge_lean_and_trojan_axiom_blocked_early() {
        use wrela_spec::{
            BudgetExpr, CmpOp, LoweredPureSpec, PureArrayMeta, TiePolicy, Type, WExpr, WPred,
        };

        // 1. Bit-for-bit match against `Wrela/Constitution/Bridge.lean`'s `decodeCheckerInputWire_nontrivial`!
        let pure_spec = LoweredSpec::Pure(LoweredPureSpec {
            name: "const_zero".to_string(),
            array_bounds: vec![(1, 1024)],
            input_arrays: vec![PureArrayMeta {
                name: "xs".to_string(),
                min_len: 1,
                max_len: 1024,
            }],
            scalar_names: Vec::new(),
            scalar_count: 0,
            output_name: "y".to_string(),
            output_type: Type::U64,
            out_words: 1,
            out_is_array: false,
            requires: Vec::new(),
            ensures: vec![WPred::Cmp {
                op: CmpOp::Eq,
                lhs: Box::new(WExpr::OutWord(0)),
                rhs: Box::new(WExpr::Lit(0)),
            }],
            tie: TiePolicy::Any,
            budget: BudgetExpr {
                lin_num: 16,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 32,
            },
        });
        let bound = CostBound::from_linear(4, 8, 2, 4, 1, 2, 0, 0);
        let wire = encode_checker_payload(&pure_spec, &[0x0000_8067], &bound, &[0xdead_beef])
            .expect("pure wire encode must succeed");
        assert_eq!(
            wire,
            vec![
                0,
                1, 1, 1024,
                0, 1, 0, 0,
                1, 2, 0, 4, 0, 0, 0,
                0,
                16, 1, 0, 0, 32,
                // 20-word CostBound (4 axes x 5 words)
                4, 1, 0, 0, 8,
                2, 1, 0, 0, 4,
                1, 1, 0, 0, 2,
                0, 1, 0, 0, 0,
                // 1 instruction + trailing proof payload word
                1, 0x0000_0000_0000_8067, 0xdead_beef
            ]
        );

        // Even instruction packing: two 32-bit words packed LE per u64.
        let wire_even = encode_checker_payload(
            &pure_spec,
            &[0x0000_0513, 0x0000_8067],
            &bound,
            &[],
        )
        .expect("even instruction packing must succeed");
        assert_eq!(wire_even[wire_even.len() - 2], 2);
        assert_eq!(wire_even[wire_even.len() - 1], 0x0000_8067_0000_0513);

        // Exceeding MAX_INPUT_WORDS (1024) fails closed.
        let huge_payload = vec![0u64; 1024];
        assert!(encode_checker_payload(&pure_spec, &[0x0000_8067], &bound, &huge_payload).is_err());

        // 2. Unused `TrojanUnusedAxiom` in solution_export is rejected BEFORE invoking `lake comparator`!
        let trojan_ndjson = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"TrojanUnusedAxiom\"}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
        );
        let err = verify_challenge_and_solution(
            Path::new("/nonexistent_repo_should_not_be_invoked"),
            "import Wrela.Constitution.Bridge\n",
            None,
            Some(trojan_ndjson.as_bytes()),
            &[],
            CHALLENGE_DEF_NAMES,
            CHALLENGE_THEOREM_NAMES,
        )
        .expect_err("TrojanUnusedAxiom must be rejected before invoking lake/comparator");
        assert!(
            err.to_string().contains("TrojanUnusedAxiom"),
            "expected TrojanUnusedAxiom rejection, got: {err}"
        );
    }

    #[test]
    fn audit_l9_guillemets_in_tcb_scanner_and_parent_deps_filtering() {
        // 1. Quotes and comment markers inside French guillemets (`«...»`) MUST NOT swallow
        //    subsequent forbidden keywords or attributes in `check_stdlib_source_forbidden_constructs`!
        let guil_quote_macro = "def «\"» : Nat := 0\nmacro \"boom\" : term => `(1)\n";
        let err1 = check_stdlib_source_forbidden_constructs("BadGuil1", guil_quote_macro)
            .expect_err("quote inside guillemet must not hide `macro`");
        assert!(err1.to_string().contains("macro"), "got: {err1}");

        let guil_block_extern = "def «/-» : Nat := 0\n@[extern \"c_fn\"] def f : Nat := 0\n";
        let err2 = check_stdlib_source_forbidden_constructs("BadGuil2", guil_block_extern)
            .expect_err("`/-` inside guillemet must not open a block comment hiding `@[extern]`");
        assert!(err2.to_string().contains("extern"), "got: {err2}");

        let guil_line_init = "def «--» : Nat := 0\ninitialize x : IO.Ref Nat ← IO.mkRef 0\n";
        let err3 = check_stdlib_source_forbidden_constructs("BadGuil3", guil_line_init)
            .expect_err("`--` inside guillemet must not start a line comment");
        assert!(err3.to_string().contains("initialize"), "got: {err3}");

        // Harmless guillemet identifier whose inner text happens to be a keyword is allowed.
        let safe_guil = "def «macro» : Nat := 1\ntheorem ok : «macro» = 1 := rfl\n";
        check_stdlib_source_forbidden_constructs("SafeGuil", safe_guil)
            .expect("harmless guillemet identifier `«macro»` must be allowed");

        // 2. `filter_stdlib_parent_deps` intersects real `mdata.imports` with mounted parents only.
        let mounts = [
            StdlibMount::from_source("ParentA", b"".to_vec()),
            StdlibMount::from_source("ParentB", b"".to_vec()),
        ];
        let imports = vec![
            "Init".to_string(),
            "Wrela.Semantics".to_string(),
            "ParentB".to_string(),
            "ParentA.Sub".to_string(),
            "ParentB".to_string(),
        ];
        assert_eq!(
            filter_stdlib_parent_deps(&imports, &mounts),
            vec!["ParentA".to_string(), "ParentB".to_string()]
        );
    }
}
