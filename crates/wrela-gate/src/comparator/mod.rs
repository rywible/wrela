//! Six-kernel Lean `--paranoid` comparator bouncer, cone-filtered `leanexport` driver,
//! fast `try-proof` feedback runner, and Stage-2 `CheckerMode` (`CheckerSound`) support.

use std::collections::BTreeSet;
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

mod inspect;

pub use self::inspect::{
    check_stdlib_source_forbidden_constructs, export_references_any_const,
    validate_stdlib_module_name, verify_export_axioms_permitted,
};
use self::inspect::inspect_stdlib_module_sandboxed;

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
#[path = "../tests/comparator_tests.rs"]
mod tests;
