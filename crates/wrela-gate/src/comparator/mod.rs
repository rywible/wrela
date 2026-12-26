//! Six-kernel Lean `--paranoid` comparator bouncer, cone-filtered `leanexport` driver,
//! fast `try-proof` feedback runner, and Stage-2 `CheckerMode` (`CheckerSound`) support.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use wrela_spec::{
    BehaviorId, CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CostBound, CostVec, Digest, Hasher,
    LEAN_SPECIAL_CONSTS, LoweredSpec, MAX_PROGRAM_WORDS, PERMITTED_AXIOMS, emit_wrela_spec_lean,
    encode_cost_bound_wire, encode_spec_wire, sha256,
};

use crate::cas::{
    AdmissionReceipt, CasError, CasStore, LiftAdmissionOutcome, LiftReceipt, ReceiptBody,
    ReceiptKind, ReceiptTelemetry, RefutationAdmissionOutcome, atomic_write,
};
use crate::elf::{MAX_INPUT_WORDS, decode_program_bytes};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{
    CoreKernelId, TargetConeId, compute_target_cone_identity, core_kernel_identity_digest,
    parse_wrela_lean_imports, parse_wrela_lean_imports_strict, reject_shadowing_configs,
    target_cone_identity_digest, validate_target_module_name,
};
use crate::tcb_policy::{
    CompositionStyle, ControlStyle, IsaProfile, NicheKey, ReuseBucket, SizeBucket,
};
use crate::zstd_codec::{is_zstd_bytes, zstd_compress};

/// Minimum number of independent proof kernels required for `--paranoid` admission.
pub const MIN_PARANOID_KERNELS: usize = 6;

/// Default wall-clock timeout for sandboxed Lean compilation, inspection, and export.
const DEFAULT_SANDBOX_TIMEOUT: Duration = Duration::from_secs(120);

/// Default wall-clock timeout for `lake comparator` and `lake check`.
const DEFAULT_COMPARATOR_TIMEOUT: Duration = Duration::from_secs(300);

/// Maximum bytes captured from each child pipe (`stdout` and `stderr`) in `wait_with_timeout`
/// (prevents `#eval` / runaway output OOM bombs while draining excess bytes safely).
pub const MAX_CAPTURE_BYTES: usize = 32 * 1024 * 1024;

/// Maximum bytes captured from read-only `leanexport` stdout (256 MiB, aligned with
/// `MAX_ZSTD_OUTPUT_BYTES` so large v3/v4/v5 `V3Semantics` proof cones export cleanly
/// while remaining strictly bounded against OOM bombs).
pub const MAX_LEANEXPORT_CAPTURE_BYTES: usize = crate::zstd_codec::MAX_ZSTD_OUTPUT_BYTES;

/// Maximum tmpfs size (64 MiB) applied to every `bwrap --tmpfs` mask mount.
pub const BWRAP_TMPFS_SIZE_BYTES: &str = "67108864";

mod inspect;

pub use self::inspect::{
    InspectedStdlibModule, check_solution_source_forbidden_constructs,
    check_stdlib_source_forbidden_constructs, export_references_any_const,
    export_references_any_const_from_roots, inspect_stdlib_module_sandboxed,
    validate_stdlib_module_name, verify_export_axioms_permitted,
};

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

/// Definition hole names for CAS refutation (`Wrela.Constitution.Lift.SpecImpossible`) challenges.
pub const REFUTE_DEF_NAMES: &[&str] = &[];

/// Theorem names for CAS refutation (`Wrela.Constitution.Lift.SpecImpossible`) challenges.
pub const REFUTE_THEOREM_NAMES: &[&str] = &["spec_impossible"];

/// Definition hole names for prior-epoch v2 -> v3 receipt lifting (`totalCorrect_v2_to_v3`).
pub const LIFT_DEF_NAMES: &[&str] = &["liftedWords", "liftedCostBound"];

/// Theorem names for prior-epoch v2 -> v3 receipt lifting (`totalCorrect_v2_to_v3`).
pub const LIFT_THEOREM_NAMES: &[&str] = &[
    "lifted_words_exact",
    "lifted_cost_exact",
    "lifted_total_correct_v2_to_v3",
    "lifted_within_budget_v2_to_v3",
];

static TEMP_COMP_SEQ: AtomicU64 = AtomicU64::new(0);
static LAKE_BUILD_LOCK: Mutex<()> = Mutex::new(());
static BASE_CONE_BUILD_LOCK: Mutex<()> = Mutex::new(());
static TRUSTED_LEAN_ENV_CACHE: OnceLock<Mutex<BTreeMap<PathBuf, TrustedLeanEnv>>> = OnceLock::new();
static BASE_CONE_CACHE: OnceLock<Mutex<BTreeMap<(PathBuf, CoreKernelId), BaseConeCacheInfo>>> =
    OnceLock::new();

/// Bundled independent kernels run in parallel alongside `lake comparator` / `lake check`
/// (which runs `Lean default`, `compare_statements`, and `check_axioms`).
/// Matches `Lake/CLI/Check.lean:871-879` verbatim.
pub const BUNDLED_PARALLEL_KERNELS: &[(&str, &str, &[&str], bool)] = &[
    (
        "Lean paranoid",
        "leanchecker-paranoid",
        &["--silent", "--from-export"],
        false,
    ),
    ("lean4lean", "lean4lean", &["--import"], false),
    ("nanoda", "nanoda_bin", &[], true),
    ("con-leche", "con-leche", &["--jobs=2"], false),
    ("con-ron", "con-ron", &["--jobs=2"], false),
];

/// Root constants exported from `WrelaCore.Constitution.Bridge` for the per-`kernel_id`
/// cached base cone stored under `.wrela-runtime/cache/<kernel_id>/base_cone.ndjson.zst`.
pub const BASE_CONE_ROOT_CONSTS: &[&str] = &[
    "WrelaCore.Constitution.TotalCorrect",
    "WrelaCore.Constitution.WithinBudget",
    "WrelaCore.Constitution.NonVacuous",
    "WrelaCore.Constitution.CheckerSound",
    "WrelaCore.Constitution.CompilerSound",
    "WrelaCore.Constitution.CostBound",
];

/// Verified metadata for a cached per-`core_kernel_id` `WrelaCore.Constitution.Bridge` base cone.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BaseConeCacheInfo {
    pub core_kernel_id: CoreKernelId,
    pub zst_path: PathBuf,
    pub meta_path: PathBuf,
    pub raw_sha256: Digest,
    pub raw_bytes: u64,
    pub zst_sha256: Digest,
    pub zst_bytes: u64,
}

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

    /// Mounts a prebuilt verified `.olean` while also retaining its verified `.lean` source so
    /// transitive `WrelaCore*` / `WrelaTargets.*` imports are included in the sandbox cone.
    pub fn from_olean_with_source(
        module_name: impl Into<String>,
        olean_path: PathBuf,
        source_bytes: Vec<u8>,
    ) -> Self {
        Self {
            module_name: module_name.into(),
            olean_path: Some(olean_path),
            source_bytes: Some(source_bytes),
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

/// Validates that the chosen `CheckerMode` is permitted under `expected_core_kernel_id`.
///
/// Fails closed if `VerifiedK1(digest)` is unknown in `.cas/heads/checker/`,
/// tampered, or bound to a different `core_kernel_id`.
pub fn verify_checker_mode(
    mode: &CheckerMode,
    cas: &CasStore,
    expected_core_kernel_id: CoreKernelId,
) -> Result<(), ComparatorError> {
    match mode {
        CheckerMode::Root => Ok(()),
        CheckerMode::VerifiedK1(bin_digest) => {
            cas.verify_checker_head(*bin_digest, expected_core_kernel_id)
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
        "import WrelaCore.Constitution.Bridge\n\n\
def checkerWords : List (BitVec 32) := sorry\n\n\
def checkerCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem checker_words_exact :\n\
    checkerWords = [{words_list}] := sorry\n\n\
theorem checker_cost_exact :\n\
    checkerCostBound = {cost_literal} := sorry\n\n\
theorem checker_sound :\n\
    WrelaCore.Constitution.CheckerSound checkerWords checkerCostBound := sorry\n"
    ))
}

/// Emits a `Challenge.lean` file for Stage-2 verified compiler admission referencing
/// `WrelaCore.Constitution.CostBound` and `WrelaCore.Constitution.CompilerSound`.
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
        "import WrelaCore.Constitution.Bridge\n\n\
def compilerWords : List (BitVec 32) := sorry\n\n\
def compilerCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem compiler_words_exact :\n\
    compilerWords = [{words_list}] := sorry\n\n\
theorem compiler_cost_exact :\n\
    compilerCostBound = {cost_literal} := sorry\n\n\
theorem compiler_sound :\n\
    WrelaCore.Constitution.CompilerSound compilerWords compilerCostBound := sorry\n"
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
        MIN_PARANOID_KERNELS,
    )
}

fn parse_comparator_base_report_for(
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
        1,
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
    min_kernels: usize,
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
        && kernels_total >= min_kernels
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
        && (kernels_total < min_kernels || kernels_ok != kernels_total)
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
                "insufficient paranoid kernels: got {kernels_total}, required at least {min_kernels}"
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
    parse_check_report_with_min(json_str, decls, MIN_PARANOID_KERNELS)
}

fn parse_check_base_report(
    json_str: &str,
    decls: Vec<String>,
) -> Result<ComparatorVerdict, ComparatorError> {
    parse_check_report_with_min(json_str, decls, 1)
}

fn parse_check_report_with_min(
    json_str: &str,
    decls: Vec<String>,
    min_kernels: usize,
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
        && kernels_total >= min_kernels
        && kernels_ok == kernels_total;

    if !sandboxed {
        accepted = false;
        if failure_stage.is_none() {
            failure_stage = Some("sandbox".to_string());
            failure_reason = Some("lake check executed without bwrap sandbox".to_string());
        }
    } else if failure_stage.is_none()
        && (kernels_total < min_kernels || kernels_ok != kernels_total)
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
                "insufficient paranoid kernels: got {kernels_total}, required at least {min_kernels}"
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
pub struct TempWorkspace {
    dir: PathBuf,
}

impl TempWorkspace {
    pub fn create(prefix: &str) -> Result<Self, ComparatorError> {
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

    pub fn path(&self) -> &Path {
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
pub struct TrustedLeanEnv {
    pub lean_bin: PathBuf,
    pub leanexport_bin: Option<PathBuf>,
    pub lean_path: String,
    pub lean_sysroot: Option<PathBuf>,
    pub ld_library_path: Option<String>,
    /// Project `.lake/build/lib/lean` directory to mask with `--tmpfs` inside `bwrap` so
    /// untrusted Lean code can NEVER read unverified, stale, or out-of-cone `.olean`s on disk.
    pub project_olean_dir: Option<PathBuf>,
    /// Exact HMAC-verified `.olean` / `.olean.server` / `.olean.private` / `.ilean` files
    /// individually `--ro-bind`ed inside `project_olean_dir` after the `--tmpfs` mask.
    /// Defaults to `Some(Vec::new())` (fail-closed) when `project_olean_dir` is set until
    /// explicitly scoped via `with_verified_olean_cone`.
    pub allowed_project_olean_files: Option<Vec<PathBuf>>,
}

impl TrustedLeanEnv {
    /// Returns a cloned `TrustedLeanEnv` whose `bwrap` sandbox masks `<repo>/.lake/build/lib/lean`
    /// with `--tmpfs` and individually `--ro-bind`s ONLY the exact HMAC-verified `.olean`,
    /// `.olean.server`, `.olean.private`, and `.ilean` files for `core_target` (`WrelaCore*`)
    /// plus the exact sorted transitive `target_cone_modules` (`WrelaTargets.*`).
    ///
    /// Fails closed if either the core or target cone HMAC manifest is missing/unverified or
    /// any mounted file is a symlink or non-regular file.
    pub fn with_verified_olean_cone(
        &self,
        repo_root: &Path,
        core_target: &OleanTarget,
        target_cone_modules: &[String],
    ) -> Result<Self, ComparatorError> {
        if !verify_olean_manifest(repo_root, core_target) {
            return Err(ComparatorError::InvalidInput(format!(
                "refusing to mount unverified core .olean manifest '{}' into bwrap sandbox",
                core_target.slug()
            )));
        }
        let (_, mut expected_oleans) = collect_target_olean_closure(repo_root, core_target)?;

        if !target_cone_modules.is_empty() {
            let target_cone = OleanTarget::target_cone(target_cone_modules)?;
            if !verify_olean_manifest(repo_root, &target_cone) {
                return Err(ComparatorError::InvalidInput(format!(
                    "refusing to mount unverified WrelaTargets .olean manifest '{}' into bwrap sandbox",
                    target_cone.slug()
                )));
            }
            let (_, target_oleans) = collect_target_olean_closure(repo_root, &target_cone)?;
            expected_oleans.extend(target_oleans);
        }

        let canon_repo = canonical_repo_root_for_cache(repo_root);
        let olean_root = canon_repo.join(".lake").join("build").join("lib").join("lean");
        let mut allowed_files: Vec<PathBuf> = Vec::new();
        for rel_olean in &expected_oleans {
            let olean_path = olean_root.join(rel_olean);
            ensure_regular_non_symlink(&olean_path)?;
            allowed_files.push(olean_path);

            let stem = rel_olean.strip_suffix(".olean").unwrap_or(rel_olean);
            for suffix in [".olean.server", ".olean.private", ".ilean"] {
                let sidecar_path = olean_root.join(format!("{stem}{suffix}"));
                match fs::symlink_metadata(&sidecar_path) {
                    Ok(meta) => {
                        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                            return Err(ComparatorError::InvalidInput(format!(
                                "refusing symlink or non-regular sidecar in bwrap mount: {}",
                                sidecar_path.display()
                            )));
                        }
                        allowed_files.push(sidecar_path);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => {
                        return Err(ComparatorError::Io {
                            path: Some(sidecar_path),
                            message: e.to_string(),
                        });
                    }
                }
            }
        }

        let mut scoped = self.clone();
        scoped.project_olean_dir = Some(olean_root);
        scoped.allowed_project_olean_files = Some(allowed_files);
        Ok(scoped)
    }

    /// Returns `<repo>/.lake/build/lib/lean` paths that must be masked with `--tmpfs` inside
    /// `bwrap` BEFORE individually binding verified `.olean` files.
    pub(crate) fn sandbox_masked_tmpfs_dirs(&self) -> Vec<PathBuf> {
        let mut masks = Vec::new();
        if let Some(ref olean_dir) = self.project_olean_dir {
            if let Ok(canon) = fs::canonicalize(olean_dir)
                && canon != *olean_dir
            {
                masks.push(canon);
            }
            masks.push(olean_dir.clone());
        }
        masks
    }

    /// Returns the exact verified `.olean` / sidecar files individually `--ro-bind`ed inside
    /// `project_olean_dir` after the `--tmpfs` mask.
    pub(crate) fn sandbox_verified_olean_files(&self) -> &[PathBuf] {
        self.allowed_project_olean_files
            .as_deref()
            .unwrap_or(&[])
    }

    /// Returns the trusted `LEAN_PATH` with optional read-only stdlib `.olean` dir and
    /// writable `<extra_dir>` APPENDED AFTER all trusted entries
    /// (`<sysroot/lib/lean>:<repo/.lake/build/lib/lean>[:<ro_stdlib_dir>]:<extra_dir>`),
    /// so untrusted modules can NEVER shadow `Init`, `Std`, `Lean`, `Lake`, `Wrela`,
    /// or verified read-only parent stdlib `.olean`s.
    pub fn lean_path_with_appended(&self, ro_stdlib_dir: Option<&Path>, extra_dir: &Path) -> String {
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
    ///
    /// When `self.project_olean_dir` is set, NEVER binds `.lake/build/lib/lean` (or any parent
    /// directory such as `.lake/build/lib`) wholesale; only individual HMAC-verified `.olean`
    /// files in `self.allowed_project_olean_files` are bound after the `--tmpfs` mask.
    pub(crate) fn sandbox_readable_paths(&self, extra_readable: &[PathBuf]) -> Vec<PathBuf> {
        let masked_canon: Option<PathBuf> = self
            .project_olean_dir
            .as_ref()
            .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()));
        let is_masked_or_ancestor = |p: &Path| -> bool {
            let Some(ref olean_dir) = self.project_olean_dir else {
                return false;
            };
            if p == olean_dir || olean_dir.starts_with(p) {
                return true;
            }
            if let Some(ref mc) = masked_canon {
                let pc = fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
                if pc == *mc || mc.starts_with(&pc) {
                    return true;
                }
            }
            false
        };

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
            if !entry.as_os_str().is_empty() && !is_masked_or_ancestor(&entry) {
                add_if_exists(entry);
            }
        }
        if let Some(ref ld) = self.ld_library_path {
            for entry in std::env::split_paths(ld) {
                if !entry.as_os_str().is_empty() && !is_masked_or_ancestor(&entry) {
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

pub fn find_exe_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

/// Verifies via `fs::symlink_metadata` (NO symlink traversal) that `path` is a regular file
/// and NOT a symlink, directory, FIFO, or device node.
pub fn ensure_regular_non_symlink(path: &Path) -> Result<(), ComparatorError> {
    let meta = fs::symlink_metadata(path).map_err(|e| ComparatorError::Io {
        path: Some(path.to_path_buf()),
        message: format!("failed to inspect file metadata without following symlinks: {e}"),
    })?;
    let ft = meta.file_type();
    if ft.is_symlink() {
        return Err(ComparatorError::InvalidInput(format!(
            "refusing to follow symlink planted at {}",
            path.display()
        )));
    }
    if !ft.is_file() {
        return Err(ComparatorError::InvalidInput(format!(
            "expected regular file at {}",
            path.display()
        )));
    }
    Ok(())
}

/// Reads a regular file only after confirming via `fs::symlink_metadata` that it is NOT a symlink.
pub fn read_regular_non_symlink(path: &Path) -> Result<Vec<u8>, ComparatorError> {
    ensure_regular_non_symlink(path)?;
    fs::read(path).map_err(|e| ComparatorError::Io {
        path: Some(path.to_path_buf()),
        message: e.to_string(),
    })
}

/// Environment variable allowing tests or operators to relocate the private `0700` TCB `.olean`
/// manifest cache directory (always validated to lie strictly OUTSIDE `<repo_root>/.lake/`).
pub const TCB_OLEAN_CACHE_ENV: &str = "WRELA_TCB_OLEAN_CACHE_DIR";

/// Sidecar suffixes authenticated alongside `.olean` files inside private `0700` HMAC manifests.
const AUTHENTICATED_OLEAN_SIDECAR_SUFFIXES: &[&str] = &[
    ".olean.server",
    ".olean.private",
    ".ilean",
    ".hash",
];

/// File suffixes purged for every unverified module prior to invoking `lake build`.
const PURGE_OLEAN_SIDECAR_SUFFIXES: &[&str] = &[
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ilean",
    ".trace",
    ".hash",
];

/// Target `.olean` closure tracked by HMAC-SHA256 authenticated manifests in a private `0700`
/// TCB-owned cache directory strictly OUTSIDE `.lake/build/`, keyed on
/// `(core_kernel_id, target_cone_id)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OleanTarget {
    Wrela,
    Lift,
    V3Semantics,
    FullCore,
    TargetCone(Vec<String>),
}

impl OleanTarget {
    /// Builds a validated, canonically sorted and deduplicated `OleanTarget::TargetCone`.
    pub fn target_cone(modules: &[String]) -> Result<Self, ComparatorError> {
        let mut sorted: Vec<String> = modules.to_vec();
        sorted.sort();
        sorted.dedup();
        if sorted.is_empty() {
            return Err(ComparatorError::InvalidInput(
                "OleanTarget::target_cone requires at least one WrelaTargets module".to_string(),
            ));
        }
        for m in &sorted {
            validate_target_module_name(m).map_err(|e| {
                ComparatorError::InvalidInput(format!("invalid WrelaTargets module '{m}': {e}"))
            })?;
        }
        Ok(Self::TargetCone(sorted))
    }

    pub fn slug(&self) -> String {
        match self {
            Self::Wrela => "wrela".to_string(),
            Self::Lift => "lift".to_string(),
            Self::V3Semantics => "v3_semantics".to_string(),
            Self::FullCore => "full_core".to_string(),
            Self::TargetCone(mods) => {
                let mut sorted: Vec<&str> = mods.iter().map(String::as_str).collect();
                sorted.sort_unstable();
                sorted.dedup();
                let slug_hash = sha256(sorted.join("\n").as_bytes()).to_hex();
                format!("target_cone_{}", &slug_hash[..24])
            }
        }
    }

    pub fn root_modules(&self) -> Vec<String> {
        match self {
            Self::Wrela => vec!["WrelaCore".to_string()],
            Self::Lift => vec![
                "WrelaCore".to_string(),
                "WrelaCore.Constitution.Lift".to_string(),
            ],
            Self::V3Semantics => vec![
                "WrelaCore".to_string(),
                "WrelaCore.Constitution.ExtendedSpec".to_string(),
            ],
            Self::FullCore => vec![
                "WrelaCore".to_string(),
                "WrelaCore.Constitution.Lift".to_string(),
                "WrelaCore.Constitution.SpecBridge".to_string(),
                "WrelaCore.Constitution.ExtendedSpec".to_string(),
            ],
            Self::TargetCone(mods) => {
                let mut sorted = mods.clone();
                sorted.sort();
                sorted.dedup();
                sorted
            }
        }
    }

    fn allows_targets(&self) -> bool {
        matches!(self, Self::TargetCone(_))
    }

    /// Returns the private TCB cache manifest path for `(repo_root, core_kernel_id, target_cone_id, target)`
    /// strictly outside `.lake/build/`.
    pub fn manifest_path(&self, repo_root: &Path) -> PathBuf {
        let (core_kid_hex, target_cone_hex) = collect_target_olean_closure(repo_root, self)
            .and_then(|(lean_hashes, _)| {
                compute_manifest_identity_hexes(repo_root, self, &lean_hashes)
            })
            .unwrap_or_else(|_| ("unresolved".to_string(), "unresolved".to_string()));
        resolve_tcb_olean_cache_dir_unchecked(repo_root)
            .join("manifests")
            .join(manifest_filename_for(
                repo_root,
                &core_kid_hex,
                &target_cone_hex,
                &self.slug(),
            ))
    }

    /// Legacy untrusted path inside `.lake/build/` that is NEVER read or trusted, only purged.
    fn legacy_untrusted_lake_manifest_path(&self, repo_root: &Path) -> PathBuf {
        repo_root
            .join(".lake")
            .join("build")
            .join(format!("wrela_olean_manifest_{}.json", self.slug()))
    }
}

fn canonical_repo_root_for_cache(repo_root: &Path) -> PathBuf {
    fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf())
}

fn manifest_filename_for(
    repo_root: &Path,
    core_kid_hex: &str,
    target_cone_hex: &str,
    slug: &str,
) -> String {
    let canon = canonical_repo_root_for_cache(repo_root);
    let repo_hash = sha256(canon.as_os_str().as_encoded_bytes()).to_hex();
    let mut key_h = Hasher::new();
    key_h.update_domain("wrela.olean_manifest_key.v3");
    key_h.update(core_kid_hex.as_bytes());
    key_h.update(b":");
    key_h.update(target_cone_hex.as_bytes());
    let key_hash = key_h.finalize().to_hex();
    format!(
        "olean_manifest_{}_{}_{}.json",
        &repo_hash[..24],
        &key_hash[..24],
        slug
    )
}

fn path_is_inside_dot_lake(candidate: &Path, repo_root: &Path) -> bool {
    let lake_dir = canonical_repo_root_for_cache(repo_root).join(".lake");
    let norm_cand = fs::canonicalize(candidate).unwrap_or_else(|_| candidate.to_path_buf());
    if norm_cand.starts_with(&lake_dir) || candidate.starts_with(repo_root.join(".lake")) {
        return true;
    }
    candidate
        .components()
        .any(|c| matches!(c, std::path::Component::Normal(s) if s == OsStr::new(".lake")))
}

fn resolve_tcb_olean_cache_dir_unchecked(repo_root: &Path) -> PathBuf {
    if let Some(custom) = std::env::var_os(TCB_OLEAN_CACHE_ENV)
        && !custom.is_empty()
    {
        return PathBuf::from(custom);
    }
    if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return PathBuf::from(xdg).join("wrela").join("tcb_olean_cache");
    }
    if let Some(home) = std::env::var_os("HOME")
        && !home.is_empty()
    {
        return PathBuf::from(home)
            .join(".cache")
            .join("wrela")
            .join("tcb_olean_cache");
    }
    canonical_repo_root_for_cache(repo_root)
        .join(".wrela-runtime")
        .join("tcb_olean_cache")
}

/// Ensures `dir` exists as a real non-symlink private `0700` directory strictly outside `.lake/`.
fn ensure_private_tcb_cache_dir(
    repo_root: &Path,
    create_if_missing: bool,
) -> Result<Option<PathBuf>, ComparatorError> {
    let dir = resolve_tcb_olean_cache_dir_unchecked(repo_root);
    if path_is_inside_dot_lake(&dir, repo_root) {
        return Err(ComparatorError::InvalidInput(format!(
            "refusing to place TCB .olean cache inside untrusted .lake/ directory: {}",
            dir.display()
        )));
    }
    match fs::symlink_metadata(&dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(ComparatorError::InvalidInput(format!(
                    "TCB .olean cache path {} must be a regular directory (not a symlink/file)",
                    dir.display()
                )));
            }
            #[cfg(unix)]
            if (meta.permissions().mode() & 0o077) != 0 {
                if create_if_missing {
                    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).map_err(|e| {
                        ComparatorError::Io {
                            path: Some(dir.clone()),
                            message: format!("failed to tighten TCB cache permissions to 0700: {e}"),
                        }
                    })?;
                } else {
                    return Ok(None);
                }
            }
            Ok(Some(dir))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if !create_if_missing {
                return Ok(None);
            }
            if let Some(parent) = dir.parent()
                && !parent.as_os_str().is_empty()
            {
                fs::create_dir_all(parent).map_err(|err| ComparatorError::Io {
                    path: Some(parent.to_path_buf()),
                    message: format!("failed to create parent dir for TCB .olean cache: {err}"),
                })?;
            }
            let mut builder = DirBuilder::new();
            builder.recursive(true);
            #[cfg(unix)]
            builder.mode(0o700);
            builder.create(&dir).map_err(|err| ComparatorError::Io {
                path: Some(dir.clone()),
                message: format!("failed to create private TCB .olean cache dir: {err}"),
            })?;
            #[cfg(unix)]
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).map_err(|err| {
                ComparatorError::Io {
                    path: Some(dir.clone()),
                    message: format!("failed to set 0700 permissions on TCB .olean cache dir: {err}"),
                }
            })?;
            let meta = fs::symlink_metadata(&dir).map_err(|err| ComparatorError::Io {
                path: Some(dir.clone()),
                message: err.to_string(),
            })?;
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(ComparatorError::InvalidInput(format!(
                    "TCB .olean cache path {} is not a regular directory",
                    dir.display()
                )));
            }
            Ok(Some(dir))
        }
        Err(e) => Err(ComparatorError::Io {
            path: Some(dir),
            message: format!("failed to inspect TCB .olean cache dir: {e}"),
        }),
    }
}

/// Pure-Rust RFC 2104 HMAC-SHA256 built directly on `wrela_spec::Hasher` / `sha256`
/// (zero external Cargo dependencies, zero `unsafe`).
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> Digest {
    const BLOCK_SIZE: usize = 64;
    let mut k_block = [0u8; BLOCK_SIZE];
    if key.len() > BLOCK_SIZE {
        let kh = sha256(key);
        k_block[..32].copy_from_slice(kh.as_bytes());
    } else {
        k_block[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; BLOCK_SIZE];
    let mut opad = [0x5cu8; BLOCK_SIZE];
    for i in 0..BLOCK_SIZE {
        ipad[i] ^= k_block[i];
        opad[i] ^= k_block[i];
    }

    let mut inner = Hasher::new();
    inner.update(&ipad);
    inner.update(msg);
    let inner_digest = inner.finalize();

    let mut outer = Hasher::new();
    outer.update(&opad);
    outer.update(inner_digest.as_bytes());
    outer.finalize()
}

fn ct_eq_digest(a: Digest, b: Digest) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= ab[i] ^ bb[i];
    }
    diff == 0
}

fn load_or_create_tcb_hmac_key(
    cache_dir: &Path,
    create_if_missing: bool,
) -> Result<Option<[u8; 32]>, ComparatorError> {
    let key_path = cache_dir.join("hmac_key.bin");
    if let Ok(meta) = fs::symlink_metadata(&key_path) {
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return Err(ComparatorError::InvalidInput(format!(
                "TCB HMAC key {} must be a regular non-symlink file",
                key_path.display()
            )));
        }
        #[cfg(unix)]
        if (meta.permissions().mode() & 0o077) != 0 {
            return Err(ComparatorError::InvalidInput(format!(
                "refusing TCB HMAC key {} with overly permissive mode {:o} (must be 0600)",
                key_path.display(),
                meta.permissions().mode() & 0o777
            )));
        }
        let bytes = fs::read(&key_path).map_err(|e| ComparatorError::Io {
            path: Some(key_path.clone()),
            message: format!("failed to read TCB HMAC key: {e}"),
        })?;
        if bytes.len() != 32 {
            return Err(ComparatorError::InvalidInput(format!(
                "corrupt TCB HMAC key length {} at {} (expected 32 bytes)",
                bytes.len(),
                key_path.display()
            )));
        }
        let mut key = [0u8; 32];
        key.copy_from_slice(&bytes);
        return Ok(Some(key));
    }

    if !create_if_missing {
        return Ok(None);
    }

    let mut rand_key = [0u8; 32];
    let mut urand = fs::File::open("/dev/urandom").map_err(|e| ComparatorError::Io {
        path: Some(PathBuf::from("/dev/urandom")),
        message: format!("failed to open /dev/urandom for TCB HMAC key generation: {e}"),
    })?;
    urand
        .read_exact(&mut rand_key)
        .map_err(|e| ComparatorError::Io {
            path: Some(PathBuf::from("/dev/urandom")),
            message: format!("failed to read 32 bytes from /dev/urandom: {e}"),
        })?;

    let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_key = cache_dir.join(format!("hmac_key.{}.{seq}.tmp", std::process::id()));
    let write_res = (|| -> Result<(), ComparatorError> {
        let mut opts = OpenOptions::new();
        opts.create_new(true).write(true);
        #[cfg(unix)]
        opts.mode(0o600);
        let mut f = opts.open(&tmp_key).map_err(|e| ComparatorError::Io {
            path: Some(tmp_key.clone()),
            message: e.to_string(),
        })?;
        f.write_all(&rand_key).map_err(|e| ComparatorError::Io {
            path: Some(tmp_key.clone()),
            message: e.to_string(),
        })?;
        f.sync_all().map_err(|e| ComparatorError::Io {
            path: Some(tmp_key.clone()),
            message: e.to_string(),
        })?;
        Ok(())
    })();
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_key);
        return Err(e);
    }

    // Atomic race-free link into place: if another thread/process won the race, discard our temp
    // key and read the winning key cleanly without ever overwriting it!
    match fs::hard_link(&tmp_key, &key_path) {
        Ok(()) => {
            let _ = fs::remove_file(&tmp_key);
            Ok(Some(rand_key))
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            let _ = fs::remove_file(&tmp_key);
            load_or_create_tcb_hmac_key(cache_dir, false)
        }
        Err(_) => {
            // Fallback on filesystems without hard_link support.
            fs::rename(&tmp_key, &key_path).map_err(|err| {
                let _ = fs::remove_file(&tmp_key);
                ComparatorError::Io {
                    path: Some(key_path),
                    message: format!("failed to install TCB HMAC key: {err}"),
                }
            })?;
            Ok(Some(rand_key))
        }
    }
}

fn push_len_prefixed_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
}

#[allow(clippy::too_many_arguments)]
fn build_olean_manifest_mac_input(
    canon_repo_root: &str,
    core_kid_hex: &str,
    target_cone_hex: &str,
    slug: &str,
    lean_hashes: &BTreeMap<String, Digest>,
    olean_hashes: &BTreeMap<String, Digest>,
    sidecar_hashes: &BTreeMap<String, Digest>,
) -> Vec<u8> {
    let mut msg = Vec::with_capacity(4096);
    push_len_prefixed_bytes(&mut msg, b"wrela.tcb.olean_manifest.hmac.v3");
    push_len_prefixed_bytes(&mut msg, canon_repo_root.as_bytes());
    push_len_prefixed_bytes(&mut msg, core_kid_hex.as_bytes());
    push_len_prefixed_bytes(&mut msg, target_cone_hex.as_bytes());
    push_len_prefixed_bytes(&mut msg, slug.as_bytes());
    msg.extend_from_slice(&(lean_hashes.len() as u64).to_le_bytes());
    for (k, d) in lean_hashes {
        push_len_prefixed_bytes(&mut msg, k.as_bytes());
        push_len_prefixed_bytes(&mut msg, d.as_bytes());
    }
    msg.extend_from_slice(&(olean_hashes.len() as u64).to_le_bytes());
    for (k, d) in olean_hashes {
        push_len_prefixed_bytes(&mut msg, k.as_bytes());
        push_len_prefixed_bytes(&mut msg, d.as_bytes());
    }
    msg.extend_from_slice(&(sidecar_hashes.len() as u64).to_le_bytes());
    for (k, d) in sidecar_hashes {
        push_len_prefixed_bytes(&mut msg, k.as_bytes());
        push_len_prefixed_bytes(&mut msg, d.as_bytes());
    }
    msg
}

fn atomic_write_private_0600(path: &Path, bytes: &[u8]) -> Result<(), ComparatorError> {
    let parent = path.parent().ok_or_else(|| ComparatorError::Io {
        path: Some(path.to_path_buf()),
        message: "manifest path has no parent directory".to_string(),
    })?;
    let mut builder = DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(parent).map_err(|e| ComparatorError::Io {
        path: Some(parent.to_path_buf()),
        message: e.to_string(),
    })?;
    #[cfg(unix)]
    let _ = fs::set_permissions(parent, fs::Permissions::from_mode(0o700));

    let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let fname = path
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "manifest.json".to_string());
    let tmp = parent.join(format!("{fname}.{}.{seq}.tmp", std::process::id()));
    let write_res = (|| -> Result<(), ComparatorError> {
        let mut opts = OpenOptions::new();
        opts.create_new(true).write(true);
        #[cfg(unix)]
        opts.mode(0o600);
        let mut f = opts.open(&tmp).map_err(|e| ComparatorError::Io {
            path: Some(tmp.clone()),
            message: e.to_string(),
        })?;
        f.write_all(bytes).map_err(|e| ComparatorError::Io {
            path: Some(tmp.clone()),
            message: e.to_string(),
        })?;
        f.sync_all().map_err(|e| ComparatorError::Io {
            path: Some(tmp.clone()),
            message: e.to_string(),
        })?;
        Ok(())
    })();
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    fs::rename(&tmp, path).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        ComparatorError::Io {
            path: Some(path.to_path_buf()),
            message: e.to_string(),
        }
    })?;
    Ok(())
}

/// Maps a `WrelaCore` / `WrelaTargets` Lean module name to its repository-relative `.lean`
/// source path under `lean/core/` or `lean/targets/`. Returns `None` for non-TCB / `WrelaCI`
/// or malformed module names.
fn lean_module_rel_source_path(mod_name: &str) -> Option<String> {
    if mod_name.is_empty() {
        return None;
    }
    for seg in mod_name.split('.') {
        if seg.is_empty()
            || !seg.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
            || !seg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return None;
        }
    }
    let rel_stem = mod_name.replace('.', "/");
    if mod_name == "WrelaCore" || mod_name.starts_with("WrelaCore.") {
        Some(format!("lean/core/{rel_stem}.lean"))
    } else if mod_name.starts_with("WrelaTargets.") {
        Some(format!("lean/targets/{rel_stem}.lean"))
    } else {
        None
    }
}

/// Validates that none of the provided Lean sources have malformed header syntax, use
/// guillemet-obfuscated imports, or import internal CI modules (`WrelaCI*`) or bare
/// `WrelaTargets`, and returns all sorted, deduplicated `WrelaTargets.*` imports referenced
/// across them.
fn collect_and_validate_target_imports(sources: &[&str]) -> Result<Vec<String>, ComparatorError> {
    let mut targets: BTreeSet<String> = BTreeSet::new();
    for src in sources {
        let imports = parse_wrela_lean_imports_strict(src).map_err(|e| {
            ComparatorError::InvalidInput(format!("invalid Lean import header: {e}"))
        })?;
        for imp in imports {
            if imp == "WrelaTargets" || imp.starts_with("WrelaTargets.") {
                validate_target_module_name(&imp).map_err(|e| {
                    ComparatorError::InvalidInput(format!("invalid WrelaTargets import: {e}"))
                })?;
                targets.insert(imp);
            }
        }
    }
    Ok(targets.into_iter().collect())
}

/// Selects the minimal Tier 0A `WrelaCore` `.olean` target required by the tokenized Lean 4
/// imports across `sources` (zero naive substring matching).
fn select_core_olean_target(sources: &[&str]) -> OleanTarget {
    let mut needs_spec_bridge = false;
    let mut needs_v3_semantics = false;
    let mut needs_lift = false;
    let mut needs_lift_or_v3 = false;
    for src in sources {
        for imp in parse_wrela_lean_imports(src) {
            if imp == "WrelaCore.Constitution.SpecBridge" {
                needs_spec_bridge = true;
            } else if imp == "WrelaCore.Constitution.ExtendedSpec" {
                needs_v3_semantics = true;
            } else if imp == "WrelaCore.Constitution.Lift" {
                needs_lift = true;
            } else if imp == "WrelaCore.Core.DataAndStreams"
                || imp == "WrelaCore.Core.HyperProbReflect"
            {
                needs_lift_or_v3 = true;
            }
        }
    }
    if needs_spec_bridge || (needs_lift && needs_v3_semantics) {
        OleanTarget::FullCore
    } else if needs_v3_semantics {
        OleanTarget::V3Semantics
    } else if needs_lift || needs_lift_or_v3 {
        OleanTarget::Lift
    } else {
        OleanTarget::Wrela
    }
}

/// Collects the exact transitive `.lean` + build-config source SHA-256 map and expected
/// `.olean` relative paths starting from `root_modules`.
///
/// Unimported Tier 0B target plugins (e.g. `lean/targets/WrelaTargets/Isa/Quantum.lean`) are
/// NOT part of `OleanTarget::Wrela`'s transitive closure and therefore NEVER invalidate core
/// freshness; core targets strictly forbid importing any `WrelaTargets.*` or `WrelaCI*` module.
fn collect_modules_olean_closure(
    repo_root: &Path,
    root_modules: &[String],
    allow_targets: bool,
) -> Result<(BTreeMap<String, Digest>, BTreeSet<String>), ComparatorError> {
    reject_shadowing_configs(repo_root)
        .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?;

    let mut lean_hashes: BTreeMap<String, Digest> = BTreeMap::new();
    let mut expected_oleans: BTreeSet<String> = BTreeSet::new();

    for required_cfg in ["lakefile.toml", "lean-toolchain"] {
        let cfg_path = repo_root.join(required_cfg);
        let bytes = read_regular_non_symlink(&cfg_path)?;
        lean_hashes.insert(required_cfg.to_string(), sha256(&bytes));
    }
    let manifest_cfg = repo_root.join("lake-manifest.json");
    if manifest_cfg.exists() || fs::symlink_metadata(&manifest_cfg).is_ok() {
        let bytes = read_regular_non_symlink(&manifest_cfg)?;
        lean_hashes.insert("lake-manifest.json".to_string(), sha256(&bytes));
    }

    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    for root_mod in root_modules {
        if visited.insert(root_mod.clone()) {
            queue.push_back(root_mod.clone());
        }
    }

    while let Some(mod_name) = queue.pop_front() {
        if !allow_targets && mod_name.starts_with("WrelaTargets.") {
            return Err(ComparatorError::InvalidInput(format!(
                "Tier 0A core .olean closure cannot import Tier 0B target module '{mod_name}'"
            )));
        }
        let Some(rel_lean) = lean_module_rel_source_path(&mod_name) else {
            return Err(ComparatorError::InvalidInput(format!(
                "unsupported or non-TCB Lean module '{mod_name}' in .olean closure"
            )));
        };
        let lean_path = repo_root.join(&rel_lean);
        let bytes = read_regular_non_symlink(&lean_path)?;
        lean_hashes.insert(rel_lean, sha256(&bytes));
        let rel_stem = mod_name.replace('.', "/");
        expected_oleans.insert(format!("{rel_stem}.olean"));

        let src = std::str::from_utf8(&bytes).map_err(|e| ComparatorError::Io {
            path: Some(lean_path),
            message: format!("non-UTF-8 Lean source in .olean closure: {e}"),
        })?;
        let imports = parse_wrela_lean_imports_strict(src).map_err(|e| {
            ComparatorError::InvalidInput(format!("invalid Lean import in '{mod_name}': {e}"))
        })?;
        for imp in imports {
            if visited.insert(imp.clone()) {
                queue.push_back(imp);
            }
        }
    }

    Ok((lean_hashes, expected_oleans))
}

fn collect_target_olean_closure(
    repo_root: &Path,
    target: &OleanTarget,
) -> Result<(BTreeMap<String, Digest>, BTreeSet<String>), ComparatorError> {
    let roots = target.root_modules();
    collect_modules_olean_closure(repo_root, &roots, target.allows_targets())
}

/// Computes the cryptographic `(core_kernel_id_hex, target_cone_id_hex)` pair bound into
/// private `0700` `.olean` manifests.
///
/// On real Wrela repositories (any repo containing `Cargo.toml` or `crates/`), `core_kernel_id`
/// MUST succeed via `core_kernel_identity_digest(repo_root)` (failing closed if any Tier 0A TCB
/// file is missing). Only on minimal synthetic Lean-only test fixtures lacking `Cargo.toml` and
/// `crates/` does it derive a deterministic synthetic digest over the core (non-target) tracked
/// `.lean`/config hashes. `target_cone_id` is ALWAYS computed via `TargetConeId::empty()` for
/// core targets and `target_cone_identity_digest(repo_root, mods)` for `OleanTarget::TargetCone`.
fn compute_manifest_identity_hexes(
    repo_root: &Path,
    target: &OleanTarget,
    lean_hashes: &BTreeMap<String, Digest>,
) -> Result<(String, String), ComparatorError> {
    let core_kid_hex = if repo_root.join("Cargo.toml").exists() || repo_root.join("crates").exists() {
        core_kernel_identity_digest(repo_root)
            .map_err(|e| {
                ComparatorError::InvalidInput(format!("failed to compute TCB core_kernel_id: {e}"))
            })?
            .to_hex()
    } else {
        let mut preimage = Vec::new();
        preimage.extend_from_slice(b"wrela-synthetic-olean-manifest-v3\n");
        for (rel, digest) in lean_hashes {
            if rel.starts_with("lean/targets/") {
                continue;
            }
            preimage.extend_from_slice(rel.as_bytes());
            preimage.push(b':');
            preimage.extend_from_slice(digest.to_hex().as_bytes());
            preimage.push(b'\n');
        }
        format!("synthetic:{}", sha256(&preimage).to_hex())
    };

    let target_cone_hex = match target {
        OleanTarget::Wrela
        | OleanTarget::Lift
        | OleanTarget::V3Semantics
        | OleanTarget::FullCore => TargetConeId::empty().to_hex(),
        OleanTarget::TargetCone(mods) => {
            if mods.is_empty() {
                TargetConeId::empty().to_hex()
            } else {
                target_cone_identity_digest(repo_root, mods)
                    .map_err(|e| {
                        ComparatorError::InvalidInput(format!(
                            "failed to compute target_cone_id for .olean manifest: {e}"
                        ))
                    })?
                    .to_hex()
            }
        }
    };

    Ok((core_kid_hex, target_cone_hex))
}

fn is_valid_sidecar_for_closure(rel_sidecar: &str, expected_oleans: &BTreeSet<String>) -> bool {
    for suffix in AUTHENTICATED_OLEAN_SIDECAR_SUFFIXES {
        if let Some(stem) = rel_sidecar.strip_suffix(suffix)
            && expected_oleans.contains(&format!("{stem}.olean"))
        {
            return true;
        }
    }
    false
}

/// Writes an HMAC-SHA256 authenticated `.olean` manifest for `target` into the private `0700`
/// TCB-owned cache directory strictly OUTSIDE `.lake/build/`, binding
/// `(repo_root, core_kernel_id, target_cone_id, target, lean_hashes, olean_hashes, sidecar_hashes)`
/// under the per-host `0600` HMAC key and verifying every tracked `.lean`, `.olean`, and
/// sibling sidecar (`.olean.server`, `.olean.private`, `.ilean`, `.hash`) is a regular non-symlink file.
pub fn record_trusted_olean_manifest(
    repo_root: &Path,
    target: &OleanTarget,
) -> Result<(), ComparatorError> {
    let cache_dir = ensure_private_tcb_cache_dir(repo_root, true)?.ok_or_else(|| {
        ComparatorError::InvalidInput("failed to initialize TCB .olean cache dir".to_string())
    })?;
    let hmac_key = load_or_create_tcb_hmac_key(&cache_dir, true)?.ok_or_else(|| {
        ComparatorError::InvalidInput("failed to initialize TCB HMAC key".to_string())
    })?;

    let slug = target.slug();
    let (lean_hashes, expected_oleans) = collect_target_olean_closure(repo_root, target)?;
    let (core_kid_hex, target_cone_hex) =
        compute_manifest_identity_hexes(repo_root, target, &lean_hashes)?;
    let canon_repo = canonical_repo_root_for_cache(repo_root);
    let canon_repo_str = canon_repo.to_string_lossy().into_owned();
    let olean_root = repo_root.join(".lake").join("build").join("lib").join("lean");

    let mut olean_hashes: BTreeMap<String, Digest> = BTreeMap::new();
    let mut sidecar_hashes: BTreeMap<String, Digest> = BTreeMap::new();
    for rel_olean in &expected_oleans {
        let olean_path = olean_root.join(rel_olean);
        let bytes = read_regular_non_symlink(&olean_path)?;
        olean_hashes.insert(rel_olean.clone(), sha256(&bytes));

        let stem = rel_olean.strip_suffix(".olean").unwrap_or(rel_olean);
        for suffix in AUTHENTICATED_OLEAN_SIDECAR_SUFFIXES {
            let rel_sidecar = format!("{stem}{suffix}");
            let sidecar_path = olean_root.join(&rel_sidecar);
            match fs::symlink_metadata(&sidecar_path) {
                Ok(_) => {
                    let sbytes = read_regular_non_symlink(&sidecar_path)?;
                    sidecar_hashes.insert(rel_sidecar, sha256(&sbytes));
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(ComparatorError::Io {
                        path: Some(sidecar_path),
                        message: e.to_string(),
                    });
                }
            }
        }
    }

    let mac_input = build_olean_manifest_mac_input(
        &canon_repo_str,
        &core_kid_hex,
        &target_cone_hex,
        &slug,
        &lean_hashes,
        &olean_hashes,
        &sidecar_hashes,
    );
    let mac = hmac_sha256(&hmac_key, &mac_input);

    let lean_obj = JsonValue::Object(
        lean_hashes
            .into_iter()
            .map(|(k, d)| (k, JsonValue::Str(d.to_hex())))
            .collect(),
    );
    let olean_obj = JsonValue::Object(
        olean_hashes
            .into_iter()
            .map(|(k, d)| (k, JsonValue::Str(d.to_hex())))
            .collect(),
    );
    let sidecar_obj = JsonValue::Object(
        sidecar_hashes
            .into_iter()
            .map(|(k, d)| (k, JsonValue::Str(d.to_hex())))
            .collect(),
    );
    let manifest_json = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(3)),
        ("repo_root", JsonValue::Str(canon_repo_str)),
        ("target", JsonValue::Str(slug.clone())),
        ("core_kernel_id", JsonValue::Str(core_kid_hex.clone())),
        ("target_cone_id", JsonValue::Str(target_cone_hex.clone())),
        ("lean_hashes", lean_obj),
        ("olean_hashes", olean_obj),
        ("sidecar_hashes", sidecar_obj),
        ("hmac_sha256", JsonValue::Str(mac.to_hex())),
    ]);
    let manifest_path = cache_dir.join("manifests").join(manifest_filename_for(
        repo_root,
        &core_kid_hex,
        &target_cone_hex,
        &slug,
    ));
    atomic_write_private_0600(&manifest_path, manifest_json.to_pretty_string().as_bytes())
}

fn verify_olean_manifest(repo_root: &Path, target: &OleanTarget) -> bool {
    let Ok(Some(cache_dir)) = ensure_private_tcb_cache_dir(repo_root, false) else {
        return false;
    };
    let Ok(Some(hmac_key)) = load_or_create_tcb_hmac_key(&cache_dir, false) else {
        return false;
    };
    let slug = target.slug();
    let Ok((live_lean_hashes, expected_oleans)) = collect_target_olean_closure(repo_root, target)
    else {
        return false;
    };
    let Ok((live_core_kid, live_target_cone)) =
        compute_manifest_identity_hexes(repo_root, target, &live_lean_hashes)
    else {
        return false;
    };
    let canon_repo_str = canonical_repo_root_for_cache(repo_root)
        .to_string_lossy()
        .into_owned();

    // STRICTLY read from private `0700` TCB cache outside `.lake/build/` (NEVER `.lake/build/`!).
    let manifest_path = cache_dir.join("manifests").join(manifest_filename_for(
        repo_root,
        &live_core_kid,
        &live_target_cone,
        &slug,
    ));
    let Ok(manifest_bytes) = read_regular_non_symlink(&manifest_path) else {
        return false;
    };
    let Ok(manifest_str) = std::str::from_utf8(&manifest_bytes) else {
        return false;
    };
    let Ok(root) = parse_json(manifest_str) else {
        return false;
    };
    if root.req_u64("schema_version").ok() != Some(3)
        || root.req_str("target").ok() != Some(slug.as_str())
        || root.req_str("repo_root").ok() != Some(canon_repo_str.as_str())
    {
        return false;
    }
    if root.req_str("core_kernel_id").ok() != Some(live_core_kid.as_str())
        || root.req_str("target_cone_id").ok() != Some(live_target_cone.as_str())
    {
        return false;
    }
    let Ok(recorded_hmac_hex) = root.req_str("hmac_sha256") else {
        return false;
    };
    let Ok(recorded_hmac) = Digest::from_hex(recorded_hmac_hex) else {
        return false;
    };

    let Some(recorded_lean_entries) = root.get("lean_hashes").and_then(JsonValue::as_object) else {
        return false;
    };
    if recorded_lean_entries.len() != live_lean_hashes.len() {
        return false;
    }
    for (k, v) in recorded_lean_entries {
        let Some(rec_hex) = v.as_str() else {
            return false;
        };
        let Some(live_digest) = live_lean_hashes.get(k) else {
            return false;
        };
        if live_digest.to_hex() != rec_hex {
            return false;
        }
    }

    let Some(recorded_olean_entries) = root.get("olean_hashes").and_then(JsonValue::as_object)
    else {
        return false;
    };
    if recorded_olean_entries.len() != expected_oleans.len() {
        return false;
    }
    let mut recorded_olean_map: BTreeMap<String, Digest> = BTreeMap::new();
    for (rel_olean, v) in recorded_olean_entries {
        if !expected_oleans.contains(rel_olean) {
            return false;
        }
        let Some(rec_hex) = v.as_str() else {
            return false;
        };
        let Ok(rec_dig) = Digest::from_hex(rec_hex) else {
            return false;
        };
        recorded_olean_map.insert(rel_olean.clone(), rec_dig);
    }

    let Some(recorded_sidecar_entries) = root.get("sidecar_hashes").and_then(JsonValue::as_object)
    else {
        return false;
    };
    let mut recorded_sidecar_map: BTreeMap<String, Digest> = BTreeMap::new();
    for (rel_sidecar, v) in recorded_sidecar_entries {
        if !is_valid_sidecar_for_closure(rel_sidecar, &expected_oleans) {
            return false;
        }
        let Some(rec_hex) = v.as_str() else {
            return false;
        };
        let Ok(rec_dig) = Digest::from_hex(rec_hex) else {
            return false;
        };
        recorded_sidecar_map.insert(rel_sidecar.clone(), rec_dig);
    }

    // Authenticate manifest via constant-time HMAC-SHA256 BEFORE trusting any recorded hashes!
    let expected_mac_input = build_olean_manifest_mac_input(
        &canon_repo_str,
        &live_core_kid,
        &live_target_cone,
        &slug,
        &live_lean_hashes,
        &recorded_olean_map,
        &recorded_sidecar_map,
    );
    let expected_mac = hmac_sha256(&hmac_key, &expected_mac_input);
    if !ct_eq_digest(recorded_hmac, expected_mac) {
        return false;
    }

    // Verify every `.olean` and sibling sidecar (`.olean.server`, `.olean.private`, `.ilean`, `.hash`)
    // on disk is a regular non-symlink file matching its authenticated digest (or absent if unrecorded).
    let olean_root = repo_root.join(".lake").join("build").join("lib").join("lean");
    for (rel_olean, rec_dig) in &recorded_olean_map {
        let olean_path = olean_root.join(rel_olean);
        let Ok(disk_bytes) = read_regular_non_symlink(&olean_path) else {
            return false;
        };
        if sha256(&disk_bytes) != *rec_dig {
            return false;
        }

        let stem = rel_olean.strip_suffix(".olean").unwrap_or(rel_olean);
        for suffix in AUTHENTICATED_OLEAN_SIDECAR_SUFFIXES {
            let rel_sidecar = format!("{stem}{suffix}");
            let sidecar_path = olean_root.join(&rel_sidecar);
            if let Some(expected_sdig) = recorded_sidecar_map.get(&rel_sidecar) {
                let Ok(sbytes) = read_regular_non_symlink(&sidecar_path) else {
                    return false;
                };
                if sha256(&sbytes) != *expected_sdig {
                    return false;
                }
            } else {
                match fs::symlink_metadata(&sidecar_path) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    _ => return false,
                }
            }
        }
    }

    true
}

/// Deletes ALL unverified or HMAC/hash-mismatched `.olean`s (plus sibling Lake
/// `.olean.server`/`.olean.private`/`.ilean`/`.trace`/`.hash` sidecars) across the target
/// closure before invoking `lake build`, guaranteeing that a poisoned `.olean` (even paired
/// with a forged `.lake/build/wrela_olean_manifest_*.json` and bumped `mtime`) can NEVER be
/// silently reused by Lake.
pub fn purge_unverified_oleans_before_build(repo_root: &Path, target: &OleanTarget) {
    let Ok((live_lean_hashes, expected_oleans)) = collect_target_olean_closure(repo_root, target)
    else {
        return;
    };
    // Preserve `.olean`s already HMAC-authenticated under core targets (`WrelaCore` / `Lift` /
    // `V3Semantics`) when building a superset target (`Lift`, `V3Semantics`, or `TargetCone`),
    // while ALWAYS purging EVERY `WrelaTargets.*` `.olean` + sidecar in an unverified target cone!
    let mut trusted_core_oleans: BTreeSet<String> = BTreeSet::new();
    match target {
        OleanTarget::Wrela => {}
        OleanTarget::Lift | OleanTarget::V3Semantics => {
            if verify_olean_manifest(repo_root, &OleanTarget::Wrela)
                && let Ok((_, wrela_oleans)) =
                    collect_target_olean_closure(repo_root, &OleanTarget::Wrela)
            {
                trusted_core_oleans = wrela_oleans;
            }
        }
        OleanTarget::FullCore => {
            for core_target in [
                OleanTarget::V3Semantics,
                OleanTarget::Lift,
                OleanTarget::Wrela,
            ] {
                if verify_olean_manifest(repo_root, &core_target)
                    && let Ok((_, core_oleans)) =
                        collect_target_olean_closure(repo_root, &core_target)
                {
                    trusted_core_oleans.extend(core_oleans);
                }
            }
        }
        OleanTarget::TargetCone(_) => {
            for core_target in [
                OleanTarget::FullCore,
                OleanTarget::V3Semantics,
                OleanTarget::Lift,
                OleanTarget::Wrela,
            ] {
                if verify_olean_manifest(repo_root, &core_target)
                    && let Ok((_, core_oleans)) =
                        collect_target_olean_closure(repo_root, &core_target)
                {
                    trusted_core_oleans.extend(core_oleans);
                }
            }
        }
    }

    let olean_root = repo_root.join(".lake").join("build").join("lib").join("lean");
    for rel_olean in &expected_oleans {
        if !rel_olean.starts_with("WrelaTargets/") && trusted_core_oleans.contains(rel_olean) {
            continue;
        }
        let stem = rel_olean.strip_suffix(".olean").unwrap_or(rel_olean);
        for suffix in PURGE_OLEAN_SIDECAR_SUFFIXES {
            let p = olean_root.join(format!("{stem}{suffix}"));
            let _ = fs::remove_file(&p);
        }
    }
    // Also remove any untrusted legacy `.lake/build/wrela_olean_manifest_*.json` file.
    let _ = fs::remove_file(target.legacy_untrusted_lake_manifest_path(repo_root));
    if let Ok((core_kid_hex, target_cone_hex)) =
        compute_manifest_identity_hexes(repo_root, target, &live_lean_hashes)
        && let Ok(Some(cache_dir)) = ensure_private_tcb_cache_dir(repo_root, false)
    {
        let _ = fs::remove_file(cache_dir.join("manifests").join(manifest_filename_for(
            repo_root,
            &core_kid_hex,
            &target_cone_hex,
            &target.slug(),
        )));
    }
}

/// Constructs a `lake` `Command` with `.env_clear()` and ONLY an explicit trusted allowlist
/// of host environment variables (never forwarding arbitrary attacker env vars or `LEAN_PATH`).
fn trusted_lake_command(lake_bin: &Path, trusted_env: Option<&TrustedLeanEnv>) -> Command {
    let mut cmd = Command::new(lake_bin);
    cmd.env_clear();

    let mut path_parts: Vec<String> = Vec::new();
    if let Some(env) = trusted_env {
        for p in env.sandbox_path_env().split(':') {
            if !p.is_empty() && !path_parts.iter().any(|x| x == p) {
                path_parts.push(p.to_string());
            }
        }
    }
    if let Some(host_path) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&host_path) {
            let s = dir.display().to_string();
            if !s.is_empty() && !path_parts.iter().any(|x| x == &s) {
                path_parts.push(s);
            }
        }
    }
    if path_parts.is_empty() {
        path_parts.push("/usr/local/bin".to_string());
        path_parts.push("/usr/bin".to_string());
        path_parts.push("/bin".to_string());
    }
    cmd.env("PATH", path_parts.join(":"));

    for key in ["HOME", "ELAN_HOME", "LEAN_NUM_THREADS", "TMPDIR", "USER", "LANG", "LC_ALL"] {
        if let Some(val) = std::env::var_os(key) {
            cmd.env(key, val);
        }
    }
    if let Some(env) = trusted_env {
        if let Some(ref sysroot) = env.lean_sysroot {
            cmd.env("LEAN_SYSROOT", sysroot);
        }
        if let Some(ref ld) = env.ld_library_path {
            cmd.env("LD_LIBRARY_PATH", ld);
        }
    }
    cmd
}

/// Returns `true` iff the cryptographic HMAC-SHA256 `.olean` manifest for `WrelaCore` exists,
/// matches the current `(core_kernel_id, TargetConeId::empty())`, and EVERY transitive `.lean`
/// source, compiled `.olean`, and sibling sidecar on disk (non-symlink) matches its digest.
pub fn wrela_oleans_fresh(repo_root: &Path) -> bool {
    verify_olean_manifest(repo_root, &OleanTarget::Wrela)
}

/// Cross-process + intra-process RAII lock serializing `.lake/build` purges, `lake build`
/// invocations, and HMAC `.olean` manifest updates per canonical repository root.
struct LakeBuildLockGuard {
    file: Option<File>,
    _guard: std::sync::MutexGuard<'static, ()>,
}

impl Drop for LakeBuildLockGuard {
    fn drop(&mut self) {
        if let Some(ref f) = self.file {
            let _ = f.unlock();
        }
    }
}

fn acquire_lake_build_lock(repo_root: &Path) -> Result<LakeBuildLockGuard, ComparatorError> {
    let guard = LAKE_BUILD_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let cache_dir = ensure_private_tcb_cache_dir(repo_root, true)?.ok_or_else(|| {
        ComparatorError::InvalidInput("failed to initialize TCB .olean cache dir".to_string())
    })?;
    let canon_repo = canonical_repo_root_for_cache(repo_root);
    let lock_hash = sha256(canon_repo.to_string_lossy().as_bytes()).to_hex();
    let lock_path = cache_dir.join(format!("lake_build_{}.lock", &lock_hash[..16]));
    if let Ok(meta) = fs::symlink_metadata(&lock_path)
        && meta.file_type().is_symlink()
    {
        return Err(ComparatorError::Io {
            path: Some(lock_path),
            message: "refusing symlink at TCB lake build lock path".to_string(),
        });
    }
    let mut opts = OpenOptions::new();
    opts.create(true).read(true).write(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let file = opts.open(&lock_path).map_err(|e| ComparatorError::Io {
        path: Some(lock_path.clone()),
        message: format!("failed to open cross-process lake build lock: {e}"),
    })?;
    file.lock().map_err(|e| ComparatorError::Io {
        path: Some(lock_path),
        message: format!("failed to acquire cross-process lake build lock: {e}"),
    })?;
    Ok(LakeBuildLockGuard {
        file: Some(file),
        _guard: guard,
    })
}

/// Synchronizes `.lake/build/lib/lean/WrelaCore/**/*.olean` with the exact `.lean` sources hashed
/// into `core_kernel_id` BEFORE compiling or verifying any candidate or stdlib module.
/// Verifies cryptographic HMAC-SHA256 `.olean` manifests, purges any unverified/tampered `.olean`s
/// before running `lake build WrelaCore` (with `.env_clear()`), and writes the signed manifest.
/// Serialized intra- and cross-process via `acquire_lake_build_lock` so parallel invocations never
/// race on `.lake/build`.
pub fn sync_trusted_wrela_oleans(repo_root: &Path) -> Result<(), ComparatorError> {
    let _guard = acquire_lake_build_lock(repo_root)?;
    if wrela_oleans_fresh(repo_root) {
        return Ok(());
    }
    purge_unverified_oleans_before_build(repo_root, &OleanTarget::Wrela);
    let output = trusted_lake_command(Path::new("lake"), None)
        .args(["build", "WrelaCore"])
        .current_dir(repo_root)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: Some(repo_root.to_path_buf()),
            message: format!("failed to invoke `lake build WrelaCore`: {e}"),
        })?;

    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: "lake build WrelaCore".to_string(),
            stderr: combine_process_output(&output),
        });
    }
    record_trusted_olean_manifest(repo_root, &OleanTarget::Wrela)?;
    // Invalidate any cached TrustedLeanEnv entry for this repo_root so fresh `.lake/build` paths are picked up.
    if let Some(cache) = TRUSTED_LEAN_ENV_CACHE.get() {
        let key = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
        let mut guard = cache.lock().unwrap_or_else(|p| p.into_inner());
        guard.remove(&key);
    }
    Ok(())
}

/// Returns `true` iff the cryptographic HMAC-SHA256 `.olean` manifest for
/// `WrelaCore.Constitution.Lift` exists, matches `(core_kernel_id, TargetConeId::empty())`,
/// and every transitive `.lean`, `.olean`, and sibling sidecar on disk matches its digest.
pub fn wrela_lift_oleans_fresh(repo_root: &Path) -> bool {
    verify_olean_manifest(repo_root, &OleanTarget::Lift)
}

/// Synchronizes `WrelaCore` AND `WrelaCore.Constitution.Lift` `.olean`s (required by CAS refutation
/// proofs `SpecImpossible` and prior-epoch receipt lifting `totalCorrect_lift`).
/// Serialized intra- and cross-process via `acquire_lake_build_lock`.
pub fn sync_trusted_wrela_lift_oleans(repo_root: &Path) -> Result<(), ComparatorError> {
    let _guard = acquire_lake_build_lock(repo_root)?;
    if wrela_lift_oleans_fresh(repo_root) {
        return Ok(());
    }
    purge_unverified_oleans_before_build(repo_root, &OleanTarget::Lift);
    let output = trusted_lake_command(Path::new("lake"), None)
        .args(["build", "WrelaCore", "WrelaCore.Constitution.Lift"])
        .current_dir(repo_root)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: Some(repo_root.to_path_buf()),
            message: format!("failed to invoke `lake build WrelaCore WrelaCore.Constitution.Lift`: {e}"),
        })?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: "lake build WrelaCore WrelaCore.Constitution.Lift".to_string(),
            stderr: combine_process_output(&output),
        });
    }
    record_trusted_olean_manifest(repo_root, &OleanTarget::Wrela)?;
    record_trusted_olean_manifest(repo_root, &OleanTarget::Lift)?;
    if let Some(cache) = TRUSTED_LEAN_ENV_CACHE.get() {
        let key = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
        let mut guard = cache.lock().unwrap_or_else(|p| p.into_inner());
        guard.remove(&key);
    }
    Ok(())
}

/// Returns `true` iff the cryptographic HMAC-SHA256 `.olean` manifest for
/// `WrelaCore.Constitution.ExtendedSpec` exists, matches `(core_kernel_id, TargetConeId::empty())`,
/// and every transitive `.lean`, `.olean`, and sibling sidecar on disk matches its digest.
pub fn wrela_v3_semantics_oleans_fresh(repo_root: &Path) -> bool {
    verify_olean_manifest(repo_root, &OleanTarget::V3Semantics)
}

/// Synchronizes `WrelaCore` AND `WrelaCore.Constitution.ExtendedSpec` `.olean`s (required by native
/// v3/v4/v5 `wrela admit`, `wrela try-proof`, and `wrela refute` verification).
/// Serialized intra- and cross-process via `acquire_lake_build_lock` and invalidates
/// `TRUSTED_LEAN_ENV_CACHE` on rebuild.
pub fn sync_trusted_wrela_v3_semantics_oleans(repo_root: &Path) -> Result<(), ComparatorError> {
    let _guard = acquire_lake_build_lock(repo_root)?;
    if wrela_v3_semantics_oleans_fresh(repo_root) {
        return Ok(());
    }
    purge_unverified_oleans_before_build(repo_root, &OleanTarget::V3Semantics);
    let output = trusted_lake_command(Path::new("lake"), None)
        .args(["build", "WrelaCore", "WrelaCore.Constitution.ExtendedSpec"])
        .current_dir(repo_root)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: Some(repo_root.to_path_buf()),
            message: format!(
                "failed to invoke `lake build WrelaCore WrelaCore.Constitution.ExtendedSpec`: {e}"
            ),
        })?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: "lake build WrelaCore WrelaCore.Constitution.ExtendedSpec".to_string(),
            stderr: combine_process_output(&output),
        });
    }
    record_trusted_olean_manifest(repo_root, &OleanTarget::Wrela)?;
    record_trusted_olean_manifest(repo_root, &OleanTarget::Lift)?;
    record_trusted_olean_manifest(repo_root, &OleanTarget::V3Semantics)?;
    if let Some(cache) = TRUSTED_LEAN_ENV_CACHE.get() {
        let key = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
        let mut guard = cache.lock().unwrap_or_else(|p| p.into_inner());
        guard.remove(&key);
    }
    Ok(())
}

/// Returns `true` iff the cryptographic HMAC-SHA256 `.olean` manifest for the full Tier 0A
/// `WrelaCore` union (`WrelaCore`, `Lift`, `SpecBridge`, `ExtendedSpec`) exists, matches
/// `(core_kernel_id, TargetConeId::empty())`, and every transitive `.lean`, `.olean`, and
/// sibling sidecar on disk matches its digest.
pub fn wrela_full_core_oleans_fresh(repo_root: &Path) -> bool {
    verify_olean_manifest(repo_root, &OleanTarget::FullCore)
}

/// Synchronizes all 4 Tier 0A `WrelaCore` roots (`WrelaCore`, `WrelaCore.Constitution.Lift`,
/// `WrelaCore.Constitution.SpecBridge`, `WrelaCore.Constitution.ExtendedSpec`) so proofs
/// importing `SpecBridge` or combining `Lift` + `ExtendedSpec` have their complete verified
/// Tier 0A `.olean` closure mounted inside `bwrap`.
/// Serialized intra- and cross-process via `acquire_lake_build_lock`.
pub fn sync_trusted_wrela_full_core_oleans(repo_root: &Path) -> Result<(), ComparatorError> {
    let _guard = acquire_lake_build_lock(repo_root)?;
    if wrela_full_core_oleans_fresh(repo_root) {
        return Ok(());
    }
    purge_unverified_oleans_before_build(repo_root, &OleanTarget::FullCore);
    let output = trusted_lake_command(Path::new("lake"), None)
        .args([
            "build",
            "WrelaCore",
            "WrelaCore.Constitution.Lift",
            "WrelaCore.Constitution.SpecBridge",
            "WrelaCore.Constitution.ExtendedSpec",
        ])
        .current_dir(repo_root)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: Some(repo_root.to_path_buf()),
            message: format!(
                "failed to invoke `lake build WrelaCore WrelaCore.Constitution.Lift WrelaCore.Constitution.SpecBridge WrelaCore.Constitution.ExtendedSpec`: {e}"
            ),
        })?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: "lake build WrelaCore WrelaCore.Constitution.Lift WrelaCore.Constitution.SpecBridge WrelaCore.Constitution.ExtendedSpec".to_string(),
            stderr: combine_process_output(&output),
        });
    }
    record_trusted_olean_manifest(repo_root, &OleanTarget::Wrela)?;
    record_trusted_olean_manifest(repo_root, &OleanTarget::Lift)?;
    record_trusted_olean_manifest(repo_root, &OleanTarget::V3Semantics)?;
    record_trusted_olean_manifest(repo_root, &OleanTarget::FullCore)?;
    if let Some(cache) = TRUSTED_LEAN_ENV_CACHE.get() {
        let key = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
        let mut guard = cache.lock().unwrap_or_else(|p| p.into_inner());
        guard.remove(&key);
    }
    Ok(())
}

/// Returns `true` iff the cryptographic HMAC-SHA256 `.olean` manifest for the transitive
/// `WrelaTargets.*` cone of `target_modules` exists, matches `(core_kernel_id, target_cone_id)`,
/// and EVERY transitive `.lean`, `.olean`, and sibling sidecar (`.ilean`, `.hash`,
/// `.olean.server`, `.olean.private`) on disk matches its authenticated digest.
pub fn wrela_target_oleans_fresh(repo_root: &Path, target_modules: &[String]) -> bool {
    if target_modules.is_empty() {
        return true;
    }
    let Ok(target) = OleanTarget::target_cone(target_modules) else {
        return false;
    };
    verify_olean_manifest(repo_root, &target)
}

/// Synchronizes any imported `WrelaTargets.*` plugin `.olean`s using HMAC-authenticated content
/// manifests keyed on `(core_kernel_id, target_cone_id)` stored strictly outside `.lake/build/`
/// (zero `mtime` trust), purging every unverified/tampered transitive target `.olean` and sidecar
/// before invoking `lake build`. Serialized intra- and cross-process via `acquire_lake_build_lock`.
pub fn sync_trusted_wrela_target_oleans(
    repo_root: &Path,
    target_modules: &[String],
) -> Result<(), ComparatorError> {
    if target_modules.is_empty() {
        return Ok(());
    }
    let target = OleanTarget::target_cone(target_modules)?;
    let sorted = target.root_modules();

    let _guard = acquire_lake_build_lock(repo_root)?;
    if verify_olean_manifest(repo_root, &target) {
        return Ok(());
    }

    purge_unverified_oleans_before_build(repo_root, &target);

    let mut cmd = trusted_lake_command(Path::new("lake"), None);
    cmd.arg("build");
    for m in &sorted {
        cmd.arg(m);
    }
    let output = cmd.current_dir(repo_root).output().map_err(|e| ComparatorError::Io {
        path: Some(repo_root.to_path_buf()),
        message: format!("failed to invoke `lake build {}`: {e}", sorted.join(" ")),
    })?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("lake build {}", sorted.join(" ")),
            stderr: combine_process_output(&output),
        });
    }
    record_trusted_olean_manifest(repo_root, &target)?;
    if let Some(cache) = TRUSTED_LEAN_ENV_CACHE.get() {
        let key = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
        let mut guard = cache.lock().unwrap_or_else(|p| p.into_inner());
        guard.remove(&key);
    }
    Ok(())
}

pub fn parse_trusted_lean_env_markers(stdout: &str) -> Result<TrustedLeanEnv, ComparatorError> {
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
        project_olean_dir: None,
        allowed_project_olean_files: None,
    })
}

pub fn find_leanexport(repo_root: &Path) -> Option<PathBuf> {
    resolve_trusted_lean_env(repo_root)
        .ok()
        .and_then(|env| env.leanexport_bin)
}

fn try_resolve_trusted_lean_env_fast(repo_root: &Path) -> Option<TrustedLeanEnv> {
    let toolchain_raw = fs::read_to_string(repo_root.join("lean-toolchain")).ok()?;
    let toolchain = toolchain_raw.trim();
    if toolchain.is_empty() {
        return None;
    }
    let packages_dir = repo_root.join(".lake").join("packages");
    if packages_dir.is_dir() && fs::read_dir(&packages_dir).ok()?.next().is_some() {
        // External Lake packages present; defer to `lake env` to resolve package LEAN_PATHs.
        return None;
    }
    let project_olean_dir = repo_root.join(".lake").join("build").join("lib").join("lean");
    if !project_olean_dir.is_dir() {
        return None;
    }

    let sanitized = toolchain.replace('/', "--").replace(':', "---");
    let elan_home = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))?;
    let sysroot = elan_home.join("toolchains").join(sanitized);
    let lean_bin = sysroot.join("bin").join("lean");
    let std_lib = sysroot.join("lib").join("lean");
    if !lean_bin.is_file() || !std_lib.is_dir() {
        return None;
    }
    let leanexport_bin = Some(sysroot.join("bin").join("leanexport")).filter(|p| p.is_file());

    let lean_path = std::env::join_paths([&std_lib, &project_olean_dir])
        .ok()
        .map(|os| os.to_string_lossy().into_owned())
        .unwrap_or_else(|| format!("{}:{}", std_lib.display(), project_olean_dir.display()));

    let mut ld_entries = vec![std_lib.clone(), sysroot.join("lib")];
    let project_lib = repo_root.join(".lake").join("build").join("lib");
    if project_lib.is_dir() {
        ld_entries.push(project_lib);
    }
    let ld_library_path = std::env::join_paths(&ld_entries)
        .ok()
        .map(|os| os.to_string_lossy().into_owned());

    Some(TrustedLeanEnv {
        lean_bin,
        leanexport_bin,
        lean_path,
        lean_sysroot: Some(sysroot),
        ld_library_path,
        project_olean_dir: Some(project_olean_dir),
        allowed_project_olean_files: Some(Vec::new()),
    })
}

pub fn resolve_trusted_lean_env(repo_root: &Path) -> Result<TrustedLeanEnv, ComparatorError> {
    let key = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
    let cache = TRUSTED_LEAN_ENV_CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    {
        let guard = cache.lock().unwrap_or_else(|p| p.into_inner());
        if let Some(env) = guard.get(&key) {
            return Ok(env.clone());
        }
    }

    let mut resolved = if let Some(fast) = try_resolve_trusted_lean_env_fast(&key) {
        fast
    } else {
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
        let output = trusted_lake_command(Path::new("lake"), None)
            .args(["env", "sh", "-c", probe_script])
            .current_dir(&key)
            .output()
            .map_err(|e| ComparatorError::Io {
                path: Some(key.clone()),
                message: format!("failed to resolve trusted Lean environment via `lake env`: {e}"),
            })?;

        if !output.status.success() {
            return Err(ComparatorError::LeanBuildFailed {
                stage: "resolve trusted lake env".to_string(),
                stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
            });
        }

        let stdout = String::from_utf8_lossy(&output.stdout);
        parse_trusted_lean_env_markers(&stdout)?
    };
    resolved.project_olean_dir = Some(key.join(".lake").join("build").join("lib").join("lean"));
    resolved.allowed_project_olean_files = Some(Vec::new());

    let mut guard = cache.lock().unwrap_or_else(|p| p.into_inner());
    guard.insert(key, resolved.clone());
    Ok(resolved)
}

/// Ensures the exported `WrelaCore.Constitution.Bridge` base cone for `core_kernel_id` is cached
/// and SHA-256 verified at `<repo_root>/.wrela-runtime/cache/<core_kernel_id>/base_cone.ndjson.zst`
/// (strictly outside `.cas/`).
pub fn ensure_base_cone_cache(
    repo_root: &Path,
    core_kernel_id: CoreKernelId,
    env: &TrustedLeanEnv,
) -> Result<BaseConeCacheInfo, ComparatorError> {
    let key_root = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
    let mem_cache = BASE_CONE_CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    {
        let guard = mem_cache.lock().unwrap_or_else(|p| p.into_inner());
        if let Some(info) = guard.get(&(key_root.clone(), core_kernel_id))
            && info.zst_path.is_file()
            && info.meta_path.is_file()
        {
            return Ok(info.clone());
        }
    }

    let _build_guard = BASE_CONE_BUILD_LOCK
        .lock()
        .unwrap_or_else(|p| p.into_inner());

    let cache_dir = key_root
        .join(".wrela-runtime")
        .join("cache")
        .join(core_kernel_id.to_hex());
    let zst_path = cache_dir.join("base_cone.ndjson.zst");
    let meta_path = cache_dir.join("base_cone.meta.json");

    if zst_path.is_file()
        && meta_path.is_file()
        && let Ok(meta_text) = fs::read_to_string(&meta_path)
        && let Ok(val) = parse_json(&meta_text)
        && val.req_u64("schema_version").ok() == Some(2)
        && val.req_str("core_kernel_id").ok() == Some(core_kernel_id.to_hex().as_str())
        && val.req_str("module").ok() == Some("WrelaCore.Constitution.Bridge")
        && let (Ok(raw_hex), Ok(raw_bytes), Ok(zst_hex), Ok(zst_bytes_len)) = (
            val.req_str("raw_sha256"),
            val.req_u64("raw_bytes"),
            val.req_str("zst_sha256"),
            val.req_u64("zst_bytes"),
        )
        && let (Ok(raw_sha256), Ok(zst_sha256)) =
            (Digest::from_hex(raw_hex), Digest::from_hex(zst_hex))
        && let Ok(disk_zst) = fs::read(&zst_path)
        && disk_zst.len() as u64 == zst_bytes_len
        && is_zstd_bytes(&disk_zst)
        && sha256(&disk_zst) == zst_sha256
    {
        let info = BaseConeCacheInfo {
            core_kernel_id,
            zst_path,
            meta_path,
            raw_sha256,
            raw_bytes,
            zst_sha256,
            zst_bytes: zst_bytes_len,
        };
        let mut guard = mem_cache.lock().unwrap_or_else(|p| p.into_inner());
        guard.insert((key_root, core_kernel_id), info.clone());
        return Ok(info);
    }

    // Export WrelaCore.Constitution.Bridge base cone and persist zstd + SHA-256 verification metadata.
    let leanexport_bin = env.leanexport_bin.as_ref().ok_or_else(|| {
        ComparatorError::ExportFailed {
            module: "WrelaCore.Constitution.Bridge".to_string(),
            stderr: "`leanexport` binary not found in trusted Lean env".to_string(),
        }
    })?;
    let mut cmd = Command::new(leanexport_bin);
    cmd.env_clear();
    cmd.arg("WrelaCore.Constitution.Bridge").arg("--");
    let mut seen = BTreeSet::new();
    for &c in LEAN_SPECIAL_CONSTS {
        if seen.insert(c) {
            cmd.arg(c);
        }
    }
    for &r in BASE_CONE_ROOT_CONSTS {
        if seen.insert(r) {
            cmd.arg(r);
        }
    }
    cmd.current_dir(&key_root)
        .env("LEAN_PATH", &env.lean_path)
        .env("PATH", env.sandbox_path_env());
    if let Some(ref sysroot) = env.lean_sysroot {
        cmd.env("LEAN_SYSROOT", sysroot);
    }
    if let Some(ref ld) = env.ld_library_path {
        cmd.env("LD_LIBRARY_PATH", ld);
    }
    if let Some(tmp) = std::env::var_os("TMPDIR") {
        cmd.env("TMPDIR", tmp);
    }
    let output = cmd.output().map_err(|e| ComparatorError::Io {
        path: Some(key_root.clone()),
        message: format!("failed to export WrelaCore.Constitution.Bridge base cone: {e}"),
    })?;
    if !output.status.success() || output.stdout.is_empty() {
        return Err(ComparatorError::ExportFailed {
            module: "WrelaCore.Constitution.Bridge".to_string(),
            stderr: combine_process_output(&output),
        });
    }

    let raw_ndjson = output.stdout;
    let raw_sha256 = sha256(&raw_ndjson);
    let raw_bytes = raw_ndjson.len() as u64;
    let zst_bytes_vec = zstd_compress(&raw_ndjson).map_err(|e| ComparatorError::Io {
        path: Some(zst_path.clone()),
        message: format!("failed to compress base cone with zstd: {e}"),
    })?;
    let zst_sha256 = sha256(&zst_bytes_vec);
    let zst_bytes = zst_bytes_vec.len() as u64;

    atomic_write(&zst_path, &zst_bytes_vec).map_err(ComparatorError::Cas)?;
    let meta_json = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(2)),
        ("core_kernel_id", JsonValue::Str(core_kernel_id.to_hex())),
        ("module", JsonValue::from("WrelaCore.Constitution.Bridge")),
        ("raw_sha256", JsonValue::Str(raw_sha256.to_hex())),
        ("raw_bytes", JsonValue::Uint(raw_bytes)),
        ("zst_sha256", JsonValue::Str(zst_sha256.to_hex())),
        ("zst_bytes", JsonValue::Uint(zst_bytes)),
    ]);
    atomic_write(&meta_path, meta_json.to_pretty_string().as_bytes())
        .map_err(ComparatorError::Cas)?;

    let info = BaseConeCacheInfo {
        core_kernel_id,
        zst_path,
        meta_path,
        raw_sha256,
        raw_bytes,
        zst_sha256,
        zst_bytes,
    };
    let mut guard = mem_cache.lock().unwrap_or_else(|p| p.into_inner());
    guard.insert((key_root, core_kernel_id), info.clone());
    Ok(info)
}

pub fn build_bwrap_args(
    work_dir: &Path,
    writable: bool,
    readable_paths: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
) -> Vec<OsString> {
    build_bwrap_args_with_masks(work_dir, writable, readable_paths, &[], &[], args, envs)
}

/// Constructs hardened `bwrap` arguments with optional directory `--tmpfs` masks (e.g.
/// `<repo>/.lake/build/lib/lean`) applied AFTER general readable directories and BEFORE
/// individually `--ro-bind`ed HMAC-verified `.olean` / sidecar files.
pub fn build_bwrap_args_with_masks(
    work_dir: &Path,
    writable: bool,
    readable_paths: &[PathBuf],
    masked_tmpfs_dirs: &[PathBuf],
    ro_bind_files_after_masks: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
) -> Vec<OsString> {
    let mut bwrap_args: Vec<OsString> = vec![
        "--ro-bind".into(),
        "/".into(),
        "/".into(),
    ];
    // Mask sensitive host directories with explicit size-capped tmpfs mounts (64 MiB each)
    // to prevent tmpfs RAM exhaustion inside `bwrap` (mirroring Lake/CLI/Check.lean).
    for mask_dir in ["/home", "/root", "/run", "/run/user", "/var", "/tmp"] {
        if Path::new(mask_dir).exists() {
            bwrap_args.push("--size".into());
            bwrap_args.push(BWRAP_TMPFS_SIZE_BYTES.into());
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

    // Explicitly mask project `.lake/build/lib/lean` with an empty size-capped tmpfs so NO
    // unverified, stale, or out-of-cone `.olean` file on disk is ever visible inside `bwrap`
    // (even when the repository lives outside `/home`).
    let mut masked_set = BTreeSet::new();
    for mask_dir in masked_tmpfs_dirs {
        if mask_dir.exists() && masked_set.insert(mask_dir.clone()) {
            bwrap_args.push("--size".into());
            bwrap_args.push(BWRAP_TMPFS_SIZE_BYTES.into());
            bwrap_args.push("--tmpfs".into());
            bwrap_args.push(mask_dir.as_os_str().to_os_string());
        }
    }

    // Individually `--ro-bind` ONLY the exact HMAC-verified `.olean`/sidecar files into the
    // masked `.lake/build/lib/lean` tmpfs!
    for f in ro_bind_files_after_masks {
        if f.is_file() && bound.insert(f.clone()) {
            bwrap_args.push("--ro-bind".into());
            bwrap_args.push(f.as_os_str().to_os_string());
            bwrap_args.push(f.as_os_str().to_os_string());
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

fn read_pipe_bounded<R: Read>(
    mut pipe: R,
    cap: usize,
    overflow_flag: Arc<AtomicBool>,
) -> (Vec<u8>, bool) {
    let mut buf = Vec::new();
    let mut scratch = [0u8; 8192];
    let mut truncated = false;
    loop {
        match pipe.read(&mut scratch) {
            Ok(0) => break,
            Ok(n) => {
                if !truncated {
                    let remaining = cap.saturating_sub(buf.len());
                    if n <= remaining {
                        buf.extend_from_slice(&scratch[..n]);
                    } else {
                        buf.extend_from_slice(&scratch[..remaining]);
                        truncated = true;
                        overflow_flag.store(true, Ordering::Relaxed);
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    (buf, truncated)
}

pub fn wait_with_timeout(
    child: std::process::Child,
    work_dir: &Path,
    timeout: Duration,
) -> Result<Output, ComparatorError> {
    wait_with_timeout_bounded(child, work_dir, timeout, MAX_CAPTURE_BYTES)
}

/// Waits for `child` with a strict wall-clock `timeout` AND strict per-pipe byte cap
/// `max_capture_bytes` on BOTH `stdout` and `stderr`, killing the child immediately if it
/// overflows either cap while draining pipes safely (preventing both OOM bombs and pipe deadlocks).
pub fn wait_with_timeout_bounded(
    mut child: std::process::Child,
    work_dir: &Path,
    timeout: Duration,
    max_capture_bytes: usize,
) -> Result<Output, ComparatorError> {
    let stdout_pipe = child.stdout.take().ok_or_else(|| ComparatorError::Io {
        path: Some(work_dir.to_path_buf()),
        message: "missing sandbox child stdout pipe".to_string(),
    })?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| ComparatorError::Io {
        path: Some(work_dir.to_path_buf()),
        message: "missing sandbox child stderr pipe".to_string(),
    })?;

    let out_overflow = Arc::new(AtomicBool::new(false));
    let err_overflow = Arc::new(AtomicBool::new(false));
    let out_flag_clone = Arc::clone(&out_overflow);
    let err_flag_clone = Arc::clone(&err_overflow);

    let out_handle =
        thread::spawn(move || read_pipe_bounded(stdout_pipe, max_capture_bytes, out_flag_clone));
    let err_handle =
        thread::spawn(move || read_pipe_bounded(stderr_pipe, max_capture_bytes, err_flag_clone));

    let start = Instant::now();
    let status = loop {
        if out_overflow.load(Ordering::Relaxed) || err_overflow.load(Ordering::Relaxed) {
            let _ = child.kill();
            let _ = child.wait();
            let _ = out_handle.join();
            let _ = err_handle.join();
            let which = if out_overflow.load(Ordering::Relaxed) {
                "stdout"
            } else {
                "stderr"
            };
            return Err(ComparatorError::LeanBuildFailed {
                stage: "bwrap sandbox output limit".to_string(),
                stderr: format!(
                    "sandboxed process exceeded maximum {which} capture limit of {max_capture_bytes} bytes"
                ),
            });
        }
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

    let (stdout, out_trunc) = out_handle.join().unwrap_or_default();
    let (stderr, err_trunc) = err_handle.join().unwrap_or_default();
    if out_trunc || err_trunc {
        let which = if out_trunc { "stdout" } else { "stderr" };
        return Err(ComparatorError::LeanBuildFailed {
            stage: "bwrap sandbox output limit".to_string(),
            stderr: format!(
                "sandboxed process exceeded maximum {which} capture limit of {max_capture_bytes} bytes"
            ),
        });
    }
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
pub fn run_in_bwrap_sandbox(
    work_dir: &Path,
    writable: bool,
    readable_paths: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
) -> Result<Output, ComparatorError> {
    run_in_bwrap_sandbox_with_timeout(
        work_dir,
        writable,
        readable_paths,
        args,
        envs,
        DEFAULT_SANDBOX_TIMEOUT,
    )
}

pub fn run_in_bwrap_sandbox_with_timeout(
    work_dir: &Path,
    writable: bool,
    readable_paths: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
    timeout: Duration,
) -> Result<Output, ComparatorError> {
    run_in_bwrap_sandbox_with_timeout_and_limit(
        work_dir,
        writable,
        readable_paths,
        args,
        envs,
        timeout,
        MAX_CAPTURE_BYTES,
    )
}

pub fn run_in_bwrap_sandbox_with_timeout_and_limit(
    work_dir: &Path,
    writable: bool,
    readable_paths: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
    timeout: Duration,
    max_capture_bytes: usize,
) -> Result<Output, ComparatorError> {
    run_in_bwrap_sandbox_full(
        work_dir,
        writable,
        readable_paths,
        &[],
        &[],
        args,
        envs,
        timeout,
        max_capture_bytes,
    )
}

#[allow(clippy::too_many_arguments)]
fn run_in_bwrap_sandbox_full(
    work_dir: &Path,
    writable: bool,
    readable_paths: &[PathBuf],
    masked_tmpfs_dirs: &[PathBuf],
    ro_bind_files_after_masks: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
    timeout: Duration,
    max_capture_bytes: usize,
) -> Result<Output, ComparatorError> {
    let bwrap_bin = find_exe_on_path("bwrap").ok_or_else(|| ComparatorError::Io {
        path: Some(work_dir.to_path_buf()),
        message: "`bwrap` not found on PATH; refusing to run untrusted code unsandboxed"
            .to_string(),
    })?;
    let bwrap_args = build_bwrap_args_with_masks(
        work_dir,
        writable,
        readable_paths,
        masked_tmpfs_dirs,
        ro_bind_files_after_masks,
        args,
        envs,
    );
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
    wait_with_timeout_bounded(child, work_dir, timeout, max_capture_bytes)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_in_bwrap_sandbox_for_env(
    env: &TrustedLeanEnv,
    work_dir: &Path,
    writable: bool,
    extra_ro: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
    timeout: Duration,
    max_capture_bytes: usize,
) -> Result<Output, ComparatorError> {
    let readable = env.sandbox_readable_paths(extra_ro);
    let masks = env.sandbox_masked_tmpfs_dirs();
    let olean_files = env.sandbox_verified_olean_files();
    run_in_bwrap_sandbox_full(
        work_dir,
        writable,
        &readable,
        &masks,
        olean_files,
        args,
        envs,
        timeout,
        max_capture_bytes,
    )
}

/// Builds the exact `nanoda_bin` JSON configuration matching `Lake/CLI/Check.lean:565-573`.
pub fn build_nanoda_config_json(solution_export_path: &Path) -> JsonValue {
    let num_threads = std::env::var("LEAN_NUM_THREADS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .map(|n| n.clamp(1, 4))
        .unwrap_or(2);
    JsonValue::object(vec![
        ("use_stdin", JsonValue::Bool(false)),
        (
            "export_file_path",
            JsonValue::Str(solution_export_path.display().to_string()),
        ),
        (
            "permitted_axioms",
            JsonValue::Array(
                PERMITTED_AXIOMS
                    .iter()
                    .map(|&a| JsonValue::from(a))
                    .collect(),
            ),
        ),
        ("unpermitted_axiom_hard_error", JsonValue::Bool(false)),
        ("num_threads", JsonValue::Uint(num_threads)),
        ("nat_extension", JsonValue::Bool(true)),
        ("string_extension", JsonValue::Bool(true)),
    ])
}

/// Runs one of the 5 bundled independent kernels inside our hardened read-only `bwrap`
/// sandbox, matching `Lake/CLI/Check.lean:560-631` (`LEAN_ABORT_ON_PANIC=1`, read-only
/// mounts, `--unshare-all`, `nanoda` config JSON).
fn run_bundled_kernel_sandboxed(
    env: &TrustedLeanEnv,
    work_dir: &Path,
    spec: (&str, &str, &[&str], bool),
    solution_export_path: &Path,
    nanoda_config_path: &Path,
) -> Result<KernelDetail, ComparatorError> {
    let (kernel_name, exe_name, extra_args, is_nanoda) = spec;
    let Some(ref sysroot) = env.lean_sysroot else {
        return Ok(KernelDetail {
            name: kernel_name.to_string(),
            passed: false,
            judgement: "failure".to_string(),
            message: format!("missing LEAN_SYSROOT; cannot locate bundled kernel '{exe_name}'"),
        });
    };
    let kernel_exe = sysroot.join("bin").join(exe_name);
    if !kernel_exe.is_file() {
        return Ok(KernelDetail {
            name: kernel_name.to_string(),
            passed: false,
            judgement: "failure".to_string(),
            message: format!(
                "missing bundled kernel binary '{}' at {}",
                exe_name,
                kernel_exe.display()
            ),
        });
    }

    let mut args: Vec<&OsStr> = Vec::with_capacity(extra_args.len() + 2);
    args.push(kernel_exe.as_os_str());
    for &a in extra_args {
        args.push(OsStr::new(a));
    }
    if is_nanoda {
        args.push(nanoda_config_path.as_os_str());
    } else {
        args.push(solution_export_path.as_os_str());
    }

    let lean_threads = std::env::var("LEAN_NUM_THREADS")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "2".to_string());
    let path_env = env.sandbox_path_env();
    let mut env_owned: Vec<(&'static str, String)> = vec![
        ("PATH", path_env),
        ("LEAN_ABORT_ON_PANIC", "1".to_string()),
        ("LEAN_NUM_THREADS", lean_threads),
    ];
    if let Some(ref ld) = env.ld_library_path {
        env_owned.push(("LD_LIBRARY_PATH", ld.clone()));
    }
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();

    // Strictly read-only (`writable = false`) hardened `bwrap` sandbox.
    match run_in_bwrap_sandbox_for_env(
        env,
        work_dir,
        false,
        &[],
        &args,
        &env_refs,
        DEFAULT_COMPARATOR_TIMEOUT,
        MAX_CAPTURE_BYTES,
    ) {
        Ok(output) => {
            if output.status.success() {
                Ok(KernelDetail {
                    name: kernel_name.to_string(),
                    passed: true,
                    judgement: "success".to_string(),
                    message: String::new(),
                })
            } else {
                let msg = combine_process_output(&output);
                let reason = if msg.trim().is_empty() {
                    format!("{kernel_name} exited with {:?}", output.status.code())
                } else {
                    msg.trim().to_string()
                };
                Ok(KernelDetail {
                    name: kernel_name.to_string(),
                    passed: false,
                    judgement: "failure".to_string(),
                    message: reason,
                })
            }
        }
        Err(ComparatorError::LeanBuildFailed { stage, stderr }) => Ok(KernelDetail {
            name: kernel_name.to_string(),
            passed: false,
            judgement: "failure".to_string(),
            message: format!("{stage}: {stderr}"),
        }),
        Err(err) => Err(err),
    }
}

/// Aggregates the base `lake comparator` / `lake check` verdict (`compare_statements`,
/// `check_axioms`, `Lean default`, `sandboxed`) with the 5 parallel sandboxed bundled
/// kernel verdicts into a strict 6/6 `ComparatorVerdict`.
pub fn merge_parallel_kernel_verdicts(
    mut base: ComparatorVerdict,
    base_exit_ok: bool,
    base_exit_code: Option<i32>,
    base_stderr: &str,
    extra_kernels: Vec<KernelDetail>,
) -> Result<ComparatorVerdict, ComparatorError> {
    if !base_exit_ok {
        base.accepted = false;
        if base.failure_stage.is_none() {
            base.failure_stage = Some("process_exit".to_string());
            base.failure_reason = Some(format!(
                "lake verifier exited with non-zero status {base_exit_code:?}: {}",
                base_stderr.trim()
            ));
        }
    }

    let mut all_kernels = base.kernel_details;
    let mut seen: BTreeSet<String> = all_kernels.iter().map(|k| k.name.clone()).collect();
    for kd in extra_kernels {
        if !seen.insert(kd.name.clone()) {
            return Err(ComparatorError::MalformedReport(format!(
                "duplicate kernel name '{}' during parallel kernel aggregation",
                kd.name
            )));
        }
        all_kernels.push(kd);
    }
    all_kernels.sort_by(|a, b| a.name.cmp(&b.name));

    let kernels_total = all_kernels.len();
    let kernels_ok = all_kernels.iter().filter(|k| k.passed).count();

    let mut accepted = base.accepted
        && base_exit_ok
        && base.sandboxed
        && kernels_total >= MIN_PARANOID_KERNELS
        && kernels_ok == kernels_total;

    let mut failure_stage = base.failure_stage;
    let mut failure_reason = base.failure_reason;

    if !base.sandboxed {
        accepted = false;
        if failure_stage.is_none() {
            failure_stage = Some("sandbox".to_string());
            failure_reason = Some("verifier executed without bwrap sandbox".to_string());
        }
    } else if failure_stage.is_none()
        && (kernels_total < MIN_PARANOID_KERNELS || kernels_ok != kernels_total)
    {
        accepted = false;
        failure_stage = Some("kernel_reports".to_string());
        let failed_names: Vec<String> = all_kernels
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
    }

    Ok(ComparatorVerdict {
        accepted,
        sandboxed: base.sandboxed,
        kernels_ok,
        kernels_total,
        kernel_details: all_kernels,
        decls: base.decls,
        failure_stage,
        failure_reason,
    })
}

fn compile_lean_module_trusted(
    env: &TrustedLeanEnv,
    challenge_ws: &Path,
    module_name: &str,
    lean_file: &Path,
) -> Result<PathBuf, ComparatorError> {
    let olean_path = challenge_ws.join(format!("{module_name}.olean"));
    let mut cmd = Command::new(&env.lean_bin);
    cmd.env_clear()
        .arg("-Dlinter.all=false")
        .arg("-o")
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
    if let Some(tmp) = std::env::var_os("TMPDIR") {
        cmd.env("TMPDIR", tmp);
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
    ensure_regular_non_symlink(&olean_path)?;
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
    cmd.env_clear().arg(module_name).arg("--");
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
    if let Some(tmp) = std::env::var_os("TMPDIR") {
        cmd.env("TMPDIR", tmp);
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

pub fn compile_lean_module_sandboxed(
    env: &TrustedLeanEnv,
    sol_ws: &Path,
    ro_stdlib_dir: Option<&Path>,
    module_name: &str,
    lean_file: &Path,
) -> Result<PathBuf, ComparatorError> {
    ensure_regular_non_symlink(lean_file)?;
    let olean_path = sol_ws.join(format!("{module_name}.olean"));
    let args: Vec<&OsStr> = vec![
        env.lean_bin.as_os_str(),
        OsStr::new("-Dlinter.all=false"),
        OsStr::new("-o"),
        olean_path.as_os_str(),
        lean_file.as_os_str(),
    ];
    let extra_ro: Vec<PathBuf> = ro_stdlib_dir.map(|p| vec![p.to_path_buf()]).unwrap_or_default();
    let env_owned = env.sandbox_env_vars(ro_stdlib_dir, sol_ws);
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox_for_env(
        env,
        sol_ws,
        true,
        &extra_ro,
        &args,
        &env_refs,
        DEFAULT_SANDBOX_TIMEOUT,
        MAX_CAPTURE_BYTES,
    )?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("compile {module_name} (sandboxed)"),
            stderr: combine_process_output(&output),
        });
    }
    // Reject any symlink planted at `<module_name>.olean` inside the writable sandbox!
    ensure_regular_non_symlink(&olean_path)?;
    Ok(olean_path)
}

pub fn export_lean_module_sandboxed(
    env: &TrustedLeanEnv,
    sol_ws: &Path,
    ro_stdlib_dir: Option<&Path>,
    module_name: &str,
    root_consts: &[&str],
) -> Result<Vec<u8>, ComparatorError> {
    let olean_path = sol_ws.join(format!("{module_name}.olean"));
    ensure_regular_non_symlink(&olean_path)?;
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
    let env_owned = env.sandbox_env_vars(ro_stdlib_dir, sol_ws);
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    // Export runs with work_dir mounted strictly READ-ONLY (`writable == false`) and a
    // 256 MiB stdout cap aligned with `MAX_ZSTD_OUTPUT_BYTES` so large `V3Semantics` cones fit.
    let output = run_in_bwrap_sandbox_for_env(
        env,
        sol_ws,
        false,
        &extra_ro,
        &args,
        &env_refs,
        DEFAULT_SANDBOX_TIMEOUT,
        MAX_LEANEXPORT_CAPTURE_BYTES,
    )?;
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

/// Validates topological `StdlibMount`s and stages ALL resulting `.olean`s into a dedicated
/// read-only workspace (`ro_ws`) mounted `--ro-bind` for downstream modules and `Solution.lean`.
///
/// Security invariant (P0 §1.2):
/// - NEVER writes to `_sol_ws` or passes `_sol_ws` writable to `bwrap`.
/// - Prebuilt `.olean` mounts are verified via `read_regular_non_symlink` before copying into `ro_ws`.
/// - Each source-only mount compiles in its OWN brand-new disposable `TempWorkspace` (`mod_ws`)
///   with all prior compiled `.olean`s mounted strictly `--ro-bind` from `ro_ws`, writing the
///   single `.lean` file BEFORE launching `bwrap` and copying out ONLY the verified non-symlink
///   `.olean` bytes via `read_regular_non_symlink` before immediately dropping `mod_ws`.
pub fn stage_stdlib_mounts(
    env: &TrustedLeanEnv,
    _sol_ws: &Path,
    mounts: &[StdlibMount],
) -> Result<Option<TempWorkspace>, ComparatorError> {
    if mounts.is_empty() {
        return Ok(None);
    }

    let mut seen = BTreeSet::new();
    let ro_ws = TempWorkspace::create("stdlib_ro")?;

    for mount in mounts {
        validate_stdlib_module_name(&mount.module_name)?;
        if !seen.insert(mount.module_name.as_str()) {
            return Err(ComparatorError::InvalidInput(format!(
                "duplicate stdlib mount module '{}'",
                mount.module_name
            )));
        }

        let dst_olean = ro_ws.path().join(format!("{}.olean", mount.module_name));
        if let Some(ref olean_src) = mount.olean_path {
            let bytes = read_regular_non_symlink(olean_src)?;
            fs::write(&dst_olean, &bytes).map_err(|e| ComparatorError::Io {
                path: Some(dst_olean),
                message: format!(
                    "failed to stage prebuilt stdlib .olean '{}': {e}",
                    mount.module_name
                ),
            })?;
        } else if let Some(ref src_bytes) = mount.source_bytes {
            // Compile each source-only stdlib module in its OWN fresh disposable sandbox dir
            // so a malicious module can NEVER plant symlinks into another module's or Solution's dir!
            let mod_ws = TempWorkspace::create("stdlib_src")?;
            let lean_path = mod_ws.path().join(format!("{}.lean", mount.module_name));
            fs::write(&lean_path, src_bytes).map_err(|e| ComparatorError::Io {
                path: Some(lean_path.clone()),
                message: e.to_string(),
            })?;
            let compiled_olean = compile_lean_module_sandboxed(
                env,
                mod_ws.path(),
                Some(ro_ws.path()),
                &mount.module_name,
                &lean_path,
            )?;
            let olean_bytes = read_regular_non_symlink(&compiled_olean)?;
            fs::write(&dst_olean, &olean_bytes).map_err(|e| ComparatorError::Io {
                path: Some(dst_olean),
                message: format!(
                    "failed to copy verified stdlib .olean '{}' to read-only staging dir: {e}",
                    mount.module_name
                ),
            })?;
        } else {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib mount '{}' has neither olean_path nor source_bytes",
                mount.module_name
            )));
        }
    }

    Ok(Some(ro_ws))
}

/// Filters compiled `mdata.imports` against known mounted parent stdlib module names to
/// populate `StdlibModuleEntry::deps` strictly from Lean's ground-truth `.olean` header.
pub fn filter_stdlib_parent_deps(imports: &[String], parent_mounts: &[StdlibMount]) -> Vec<String> {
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

/// Runs `lake check --json --from-export <export_path>` (without `--paranoid`, executing
/// `check_axioms` and `Lean default` inside `bwrap`) CONCURRENTLY with all 5 bundled
/// independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`)
/// inside our hardened read-only `bwrap` sandbox, aggregating into a strict 6/6 verdict.
fn run_lake_check_from_export(
    repo_root: &Path,
    trusted_env: &TrustedLeanEnv,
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

    let nanoda_cfg_path = check_dir.join("nanoda_config.json");
    let nanoda_cfg = build_nanoda_config_json(&exp_path);
    fs::write(&nanoda_cfg_path, nanoda_cfg.to_canonical_string()).map_err(|e| {
        ComparatorError::Io {
            path: Some(nanoda_cfg_path.clone()),
            message: e.to_string(),
        }
    })?;

    let lake_bin = trusted_env
        .lean_sysroot
        .as_ref()
        .map(|sr| sr.join("bin").join("lake"))
        .filter(|p| p.is_file())
        .unwrap_or_else(|| PathBuf::from("lake"));

    let (base_res, kernel_results) = thread::scope(|scope| {
        let base_handle = scope.spawn(|| {
            let child = trusted_lake_command(&lake_bin, Some(trusted_env))
                .args(["check", "--json", "--from-export"])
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
            wait_with_timeout(child, check_dir, DEFAULT_COMPARATOR_TIMEOUT)
        });

        let kernel_handles: Vec<_> = BUNDLED_PARALLEL_KERNELS
            .iter()
            .map(|&spec| {
                let exp_ref = &exp_path;
                let nanoda_ref = &nanoda_cfg_path;
                scope.spawn(move || {
                    run_bundled_kernel_sandboxed(
                        trusted_env,
                        check_dir,
                        spec,
                        exp_ref,
                        nanoda_ref,
                    )
                })
            })
            .collect();

        let base_res = base_handle.join().unwrap_or_else(|_| {
            Err(ComparatorError::Io {
                path: None,
                message: "lake check worker thread panicked".to_string(),
            })
        });
        let mut extra = Vec::with_capacity(kernel_handles.len());
        for h in kernel_handles {
            extra.push(h.join().unwrap_or_else(|_| {
                Err(ComparatorError::Io {
                    path: None,
                    message: "parallel kernel worker thread panicked".to_string(),
                })
            }));
        }
        (base_res, extra)
    });

    let output = base_res?;
    let mut extra_kernels = Vec::with_capacity(kernel_results.len());
    for res in kernel_results {
        extra_kernels.push(res?);
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let exit_code = output.status.code();
    if stdout.trim().is_empty() {
        return Err(ComparatorError::MalformedReport(format!(
            "lake check produced empty stdout (exit code {exit_code:?}): {}",
            stderr.trim()
        )));
    }
    let base_verdict = parse_check_base_report(&stdout, decls).map_err(|err| match err {
        ComparatorError::MalformedReport(msg) => ComparatorError::MalformedReport(format!(
            "{msg} (exit code {exit_code:?}, stderr: {})",
            stderr.trim()
        )),
        other => other,
    })?;

    merge_parallel_kernel_verdicts(
        base_verdict,
        output.status.success(),
        exit_code,
        &stderr,
        extra_kernels,
    )
}

/// Artifacts produced by 6-kernel paranoid verification of a distilled stdlib module.
#[derive(Debug, Clone)]
pub struct StdlibVerificationArtifacts {
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub verdict: ComparatorVerdict,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
}

/// Verifies a candidate distilled stdlib module `<lib_name>.lean` itself across ALL 6 paranoid
/// kernels and strict axiom checks before allowing `wrela distill` to admit it:
/// 1. Validates `lib_name` via `validate_stdlib_module_name` and checks `parent_mounts`.
/// 2. Synchronizes `WrelaCore` (and any imported `WrelaTargets.*`) `.olean`s and resolves trusted Lean env.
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
    let mut scan_sources: Vec<&str> = vec![lib_src];
    for pm in parent_mounts {
        validate_stdlib_module_name(&pm.module_name)?;
        if pm.module_name == lib_name {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib module '{lib_name}' collides with already-mounted parent module"
            )));
        }
        if let Some(ref src_bytes) = pm.source_bytes
            && let Ok(s) = std::str::from_utf8(src_bytes)
        {
            scan_sources.push(s);
        }
    }

    let core_target = select_core_olean_target(&scan_sources);
    let source_target_imports = collect_and_validate_target_imports(&scan_sources)?;
    let target_cone_before = compute_target_cone_identity(repo_root, &source_target_imports)
        .map_err(|e| ComparatorError::InvalidInput(format!("failed to compute target_cone_id: {e}")))?;

    match core_target {
        OleanTarget::FullCore => sync_trusted_wrela_full_core_oleans(repo_root)?,
        OleanTarget::V3Semantics => sync_trusted_wrela_v3_semantics_oleans(repo_root)?,
        OleanTarget::Lift => sync_trusted_wrela_lift_oleans(repo_root)?,
        OleanTarget::Wrela | OleanTarget::TargetCone(_) => sync_trusted_wrela_oleans(repo_root)?,
    }
    if !target_cone_before.modules.is_empty() {
        sync_trusted_wrela_target_oleans(repo_root, &target_cone_before.modules)?;
    }
    let trusted_env = resolve_trusted_lean_env(repo_root)?.with_verified_olean_cone(
        repo_root,
        &core_target,
        &target_cone_before.modules,
    )?;

    let ro_ws = stage_stdlib_mounts(&trusted_env, Path::new(""), parent_mounts)?;
    let ro_path = ro_ws.as_ref().map(TempWorkspace::path);

    // Create brand-new never-previously-executed workspace for `<lib_name>.lean`!
    let lib_ws = TempWorkspace::create("stdlib")?;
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
    let olean_bytes = read_regular_non_symlink(&olean_path)?;
    let inspected =
        inspect_stdlib_module_sandboxed(&trusted_env, lib_ws.path(), ro_path, lib_name)?;
    let verified_target_set: BTreeSet<&str> = target_cone_before
        .modules
        .iter()
        .map(String::as_str)
        .collect();
    for imp in &inspected.imports {
        if imp == "WrelaCI" || imp.starts_with("WrelaCI.") {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib module '{lib_name}' imports forbidden non-TCB module '{imp}'"
            )));
        }
        if imp == "WrelaTargets" {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib module '{lib_name}' imports invalid bare module 'WrelaTargets'"
            )));
        }
        if imp.starts_with("WrelaTargets.") {
            validate_target_module_name(imp).map_err(|e| {
                ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' reported invalid WrelaTargets import '{imp}': {e}"
                ))
            })?;
            if !verified_target_set.contains(imp.as_str()) {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' loaded unverified WrelaTargets import '{imp}' not present in pre-synced target cone {:?}",
                    target_cone_before.modules
                )));
            }
        }
    }
    let target_cone_after = compute_target_cone_identity(repo_root, &target_cone_before.modules)
        .map_err(|e| {
            ComparatorError::InvalidInput(format!("failed to recompute target_cone_id: {e}"))
        })?;
    if target_cone_after.target_cone_id != target_cone_before.target_cone_id
        || target_cone_after.modules != target_cone_before.modules
    {
        return Err(ComparatorError::InvalidInput(format!(
            "target_cone_id drifted during stdlib verification (before={}, after={})",
            target_cone_before.target_cone_id, target_cone_after.target_cone_id
        )));
    }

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

    let verdict =
        run_lake_check_from_export(repo_root, &trusted_env, &lib_export, lib_const_names.clone())?;
    if !verdict.accepted {
        return Err(ComparatorError::Rejected(verdict));
    }

    Ok(StdlibVerificationArtifacts {
        olean_bytes,
        export_bytes: lib_export,
        const_names: lib_const_names,
        deps,
        verdict,
        target_cone_id: target_cone_after.target_cone_id,
        target_modules: target_cone_after.modules,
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

/// Output of full 6-kernel paranoid verification (exports, strict verdict, and cone-scoped
/// `TargetConeId` over all transitive `WrelaTargets.*` imports).
#[derive(Debug, Clone)]
pub struct VerificationArtifacts {
    pub challenge_export: Vec<u8>,
    pub solution_export: Vec<u8>,
    pub verdict: ComparatorVerdict,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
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
        None,
    )
}

/// Same as `verify_challenge_and_solution`, additionally requiring the exported solution cone to
/// semantically reference at least one constant in `required_solution_consts` BEFORE invoking
/// the 6 parallel kernels (fail-fast for `--composition-style modular`).
#[allow(clippy::too_many_arguments)]
pub fn verify_challenge_and_solution_requiring_consts(
    repo_root: &Path,
    challenge_lean: &str,
    solution_lean: Option<&str>,
    precomputed_solution_export: Option<&[u8]>,
    stdlib_mounts: &[StdlibMount],
    def_names: &[&str],
    theorem_names: &[&str],
    required_solution_consts: &[&str],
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
        Some(required_solution_consts),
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
        None,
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
    required_solution_consts: Option<&[&str]>,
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

    let mut target_scan_sources: Vec<&str> = vec![challenge_lean];
    if let Some(sol) = solution_lean {
        target_scan_sources.push(sol);
    }
    for mount in stdlib_mounts {
        if let Some(ref src_bytes) = mount.source_bytes
            && let Ok(s) = std::str::from_utf8(src_bytes)
        {
            target_scan_sources.push(s);
        }
    }
    let target_imports = collect_and_validate_target_imports(&target_scan_sources)?;
    let core_target = select_core_olean_target(&target_scan_sources);
    match core_target {
        OleanTarget::FullCore => {
            if !wrela_full_core_oleans_fresh(repo_root) {
                sync_trusted_wrela_full_core_oleans(repo_root)?;
            }
        }
        OleanTarget::V3Semantics => sync_trusted_wrela_v3_semantics_oleans(repo_root)?,
        OleanTarget::Lift => {
            if !wrela_lift_oleans_fresh(repo_root) {
                sync_trusted_wrela_lift_oleans(repo_root)?;
            }
        }
        OleanTarget::Wrela | OleanTarget::TargetCone(_) => {
            if do_wrela_sync || !wrela_oleans_fresh(repo_root) {
                sync_trusted_wrela_oleans(repo_root)?;
            }
        }
    }
    let target_cone_before = compute_target_cone_identity(repo_root, &target_imports)
        .map_err(|e| ComparatorError::InvalidInput(format!("failed to compute target_cone_id: {e}")))?;
    if !target_cone_before.modules.is_empty() {
        sync_trusted_wrela_target_oleans(repo_root, &target_cone_before.modules)?;
    }
    let trusted_env = resolve_trusted_lean_env(repo_root)?.with_verified_olean_cone(
        repo_root,
        &core_target,
        &target_cone_before.modules,
    )?;

    // 1 & 2. Parallelize Challenge.lean (trusted isolated dir, ZERO untrusted stdlib) AND
    // Solution.lean (hardened `bwrap` sandbox in a brand-new never-executed dir with
    // strictly read-only staged stdlib `.olean`s) compilation + `leanexport`!
    let (challenge_res, solution_res) = thread::scope(|scope| {
        let ch_handle = scope.spawn(|| -> Result<Vec<u8>, ComparatorError> {
            let challenge_ws = TempWorkspace::create("challenge")?;
            let ch_lean_path = challenge_ws.path().join("Challenge.lean");
            fs::write(&ch_lean_path, challenge_lean).map_err(|e| ComparatorError::Io {
                path: Some(ch_lean_path.clone()),
                message: e.to_string(),
            })?;
            compile_lean_module_trusted(&trusted_env, challenge_ws.path(), "Challenge", &ch_lean_path)?;
            export_lean_module_trusted(
                &trusted_env,
                challenge_ws.path(),
                "Challenge",
                def_names,
                theorem_names,
            )
        });

        let sol_handle = scope.spawn(|| -> Result<Vec<u8>, ComparatorError> {
            match (solution_lean, precomputed_solution_export) {
                (None, Some(exp)) => Ok(exp.to_vec()),
                (Some(sol_src), None) => {
                    let ro_ws = stage_stdlib_mounts(&trusted_env, Path::new(""), stdlib_mounts)?;
                    let ro_path = ro_ws.as_ref().map(TempWorkspace::path);

                    // Write `Solution.lean` into a brand-new never-previously-executed dir
                    // strictly BEFORE launching `bwrap` (closes P0 §1.2 symlink-planting).
                    let sol_ws = TempWorkspace::create("solution")?;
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
                    )
                }
                (Some(_), Some(_)) => Err(ComparatorError::InvalidInput(
                    "specify exactly one of --solution-lean or --solution-export, not both"
                        .to_string(),
                )),
                (None, None) => Err(ComparatorError::InvalidInput(
                    "must provide either --solution-lean or --solution-export".to_string(),
                )),
            }
        });

        let ch_res = ch_handle.join().unwrap_or_else(|_| {
            Err(ComparatorError::Io {
                path: None,
                message: "Challenge compile/export thread panicked".to_string(),
            })
        });
        let sol_res = sol_handle.join().unwrap_or_else(|_| {
            Err(ComparatorError::Io {
                path: None,
                message: "Solution compile/export thread panicked".to_string(),
            })
        });
        (ch_res, sol_res)
    });

    let challenge_export = challenge_res?;
    let solution_export = solution_res?;

    // Defense-in-depth: deterministically reject any forbidden axiom (used or unused)
    // anywhere in solution_export BEFORE invoking the 6 parallel kernels.
    verify_export_axioms_permitted(&solution_export)?;

    // Fail-fast graph-reachable semantic constant check (e.g. `--composition-style modular`
    // requiring `RelocatableContract` / `relocatable_call_lemma` reachable from theorem roots)
    // BEFORE invoking the 6 parallel kernels.
    if let Some(req_consts) = required_solution_consts
        && !req_consts.is_empty()
    {
        let owned: Vec<String> = req_consts.iter().map(|s| (*s).to_string()).collect();
        let roots = if theorem_names.is_empty() {
            def_names
        } else {
            theorem_names
        };
        if !export_references_any_const_from_roots(&solution_export, roots, &owned) {
            return Err(ComparatorError::InvalidInput(format!(
                "exported solution does not semantically reference any required symbol ({})",
                req_consts.join(", ")
            )));
        }
    }

    let verdict = run_comparator_from_exports_with_env(
        repo_root,
        &trusted_env,
        &challenge_export,
        &solution_export,
        def_names,
        theorem_names,
    )?;

    if !verdict.accepted {
        return Err(ComparatorError::Rejected(verdict));
    }

    // TOCTOU defense: verify target cone files did not change during verification.
    if !target_cone_before.modules.is_empty() {
        let target_cone_after = compute_target_cone_identity(repo_root, &target_cone_before.modules)
            .map_err(|e| {
                ComparatorError::InvalidInput(format!("failed to recompute target_cone_id: {e}"))
            })?;
        if target_cone_after.target_cone_id != target_cone_before.target_cone_id {
            return Err(ComparatorError::InvalidInput(format!(
                "WrelaTargets target_cone_id drifted during verification (before={}, after={}); aborting",
                target_cone_before.target_cone_id, target_cone_after.target_cone_id
            )));
        }
    }

    Ok(VerificationArtifacts {
        challenge_export,
        solution_export,
        verdict,
        target_cone_id: target_cone_before.target_cone_id,
        target_modules: target_cone_before.modules,
    })
}

/// Runs `lake comparator --json --config comparator.json --challenge-from-export ... --solution-from-export ...`
/// (without `--paranoid`, executing `compare_statements`, `check_axioms`, and `Lean default` in `bwrap`)
/// CONCURRENTLY with all 5 bundled independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`,
/// `con-leche`, `con-ron`) in hardened read-only `bwrap` sandboxes, aggregating into a strict 6/6 verdict.
pub fn run_comparator_from_exports(
    repo_root: &Path,
    challenge_export: &[u8],
    solution_export: &[u8],
    def_names: &[&str],
    theorem_names: &[&str],
) -> Result<ComparatorVerdict, ComparatorError> {
    let trusted_env = resolve_trusted_lean_env(repo_root)?;
    run_comparator_from_exports_with_env(
        repo_root,
        &trusted_env,
        challenge_export,
        solution_export,
        def_names,
        theorem_names,
    )
}

fn run_comparator_from_exports_with_env(
    repo_root: &Path,
    trusted_env: &TrustedLeanEnv,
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

    let nanoda_cfg_path = comp_dir.join("nanoda_config.json");
    let nanoda_cfg = build_nanoda_config_json(&sol_exp_path);
    fs::write(&nanoda_cfg_path, nanoda_cfg.to_canonical_string()).map_err(|e| {
        ComparatorError::Io {
            path: Some(nanoda_cfg_path.clone()),
            message: e.to_string(),
        }
    })?;

    let lake_bin = trusted_env
        .lean_sysroot
        .as_ref()
        .map(|sr| sr.join("bin").join("lake"))
        .filter(|p| p.is_file())
        .unwrap_or_else(|| PathBuf::from("lake"));

    let (base_res, kernel_results) = thread::scope(|scope| {
        let base_handle = scope.spawn(|| {
            let child = trusted_lake_command(&lake_bin, Some(trusted_env))
                .args(["comparator", "--json", "--config"])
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
            wait_with_timeout(child, comp_dir, DEFAULT_COMPARATOR_TIMEOUT)
        });

        let kernel_handles: Vec<_> = BUNDLED_PARALLEL_KERNELS
            .iter()
            .map(|&spec| {
                let sol_ref = &sol_exp_path;
                let nanoda_ref = &nanoda_cfg_path;
                scope.spawn(move || {
                    run_bundled_kernel_sandboxed(
                        trusted_env,
                        comp_dir,
                        spec,
                        sol_ref,
                        nanoda_ref,
                    )
                })
            })
            .collect();

        let base_res = base_handle.join().unwrap_or_else(|_| {
            Err(ComparatorError::Io {
                path: None,
                message: "lake comparator worker thread panicked".to_string(),
            })
        });
        let mut extra = Vec::with_capacity(kernel_handles.len());
        for h in kernel_handles {
            extra.push(h.join().unwrap_or_else(|_| {
                Err(ComparatorError::Io {
                    path: None,
                    message: "parallel kernel worker thread panicked".to_string(),
                })
            }));
        }
        (base_res, extra)
    });

    let output = base_res?;
    let mut extra_kernels = Vec::with_capacity(kernel_results.len());
    for res in kernel_results {
        extra_kernels.push(res?);
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let exit_code = output.status.code();
    if stdout.trim().is_empty() {
        return Err(ComparatorError::MalformedReport(format!(
            "lake comparator produced empty stdout (exit code {exit_code:?}): {}",
            stderr.trim()
        )));
    }
    let base_verdict =
        parse_comparator_base_report_for(&stdout, def_names, theorem_names).map_err(|err| {
            match err {
                ComparatorError::MalformedReport(msg) => ComparatorError::MalformedReport(format!(
                    "{msg} (exit code {exit_code:?}, stderr: {})",
                    stderr.trim()
                )),
                other => other,
            }
        })?;

    merge_parallel_kernel_verdicts(
        base_verdict,
        output.status.success(),
        exit_code,
        &stderr,
        extra_kernels,
    )
}

/// Parses top-level `def <name> : <type> := sorry` and `theorem <name> : <type> := sorry`
/// declarations from a trusted Wrela `Challenge.lean` and emits a lightweight `_WrelaCheck.lean`
/// importing `Solution` (WITHOUT heavy `import Lean`) that typechecks every required declaration
/// against `Challenge.lean`'s exact types and prints `#print axioms` for every declaration.
fn build_fast_try_proof_check_lean(challenge_lean: &str) -> Option<(String, Vec<String>)> {
    let mut imports: Vec<String> = Vec::new();
    let mut decl_blocks: Vec<String> = Vec::new();
    let mut current_block = String::new();
    let mut in_decl = false;

    for line in challenge_lean.lines() {
        let trimmed = line.trim();
        if !in_decl {
            if trimmed.is_empty() || trimmed.starts_with("--") {
                continue;
            }
            if trimmed.starts_with("import ") {
                imports.push(trimmed.to_string());
                continue;
            }
            if trimmed.starts_with("def ") || trimmed.starts_with("theorem ") {
                in_decl = true;
                current_block.clear();
                current_block.push_str(line);
                current_block.push('\n');
                continue;
            }
            // Non-standard top-level command (e.g. `open`, `section`, `inductive`): fall back.
            return None;
        } else {
            if trimmed.starts_with("def ") || trimmed.starts_with("theorem ") {
                decl_blocks.push(std::mem::take(&mut current_block));
                current_block.push_str(line);
                current_block.push('\n');
            } else {
                current_block.push_str(line);
                current_block.push('\n');
            }
        }
    }
    if in_decl && !current_block.trim().is_empty() {
        decl_blocks.push(current_block);
    }
    if decl_blocks.is_empty() {
        return None;
    }

    let mut script = String::new();
    for imp in &imports {
        script.push_str(imp);
        script.push('\n');
    }
    script.push_str("import Solution\n\nnamespace _WrelaTryVerify\n");

    let mut checked_symbols: Vec<String> = Vec::with_capacity(decl_blocks.len());
    for block in &decl_blocks {
        let trimmed = block.trim();
        let (is_thm, rest) = if let Some(r) = trimmed.strip_prefix("def ") {
            (false, r.trim_start())
        } else {
            let r = trimmed.strip_prefix("theorem ")?;
            (true, r.trim_start())
        };

        let name_end = rest
            .find(|c: char| c.is_whitespace() || c == ':')
            .unwrap_or(rest.len());
        let decl_name = &rest[..name_end];
        if decl_name.is_empty()
            || !decl_name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        {
            return None;
        }
        let after_name = rest[name_end..].trim_start();
        let after_colon = after_name.strip_prefix(':')?.trim_start();
        let type_str = after_colon
            .trim_end()
            .strip_suffix("sorry")?
            .trim_end()
            .strip_suffix(":=")?
            .trim();
        if type_str.is_empty() {
            return None;
        }

        if is_thm {
            let sym = format!("_WrelaTryVerify._check_thm_{decl_name}");
            script.push_str(&format!(
                "theorem _check_thm_{decl_name} : ({type_str}) := @_root_.{decl_name}\n"
            ));
            checked_symbols.push(sym);
        } else {
            let sym = format!("_WrelaTryVerify._check_def_{decl_name}");
            script.push_str(&format!(
                "def _check_def_{decl_name} : ({type_str}) := @_root_.{decl_name}\n"
            ));
            checked_symbols.push(sym);
        }
    }

    script.push_str("end _WrelaTryVerify\n\n");
    for sym in &checked_symbols {
        script.push_str(&format!("#print axioms {sym}\n"));
    }
    Some((script, checked_symbols))
}

/// Strictly parses `#print axioms` output from `_WrelaCheck.lean`, verifying that EVERY
/// expected checked symbol has an axiom report line AND depends ONLY on `PERMITTED_AXIOMS`.
fn verify_print_axioms_stdout(stdout: &str, expected_symbols: &[String]) -> Result<(), String> {
    let permitted: BTreeSet<&str> = PERMITTED_AXIOMS.iter().copied().collect();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut errors: Vec<String> = Vec::new();

    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if !line.starts_with('\'') {
            continue;
        }
        let Some(end_quote) = line[1..].find('\'') else {
            continue;
        };
        let sym = &line[1..1 + end_quote];
        let rest = line[2 + end_quote..].trim();
        if rest == "does not depend on any axioms" {
            seen.insert(sym.to_string());
        } else if let Some(list_part) = rest.strip_prefix("depends on axioms:") {
            let trimmed = list_part.trim();
            let inner = trimmed
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| format!("malformed #print axioms line: {line}"))?;
            seen.insert(sym.to_string());
            for tok in inner.split(',') {
                let ax = tok.trim();
                if !ax.is_empty() && !permitted.contains(ax) {
                    errors.push(format!(
                        "try-proof error: declaration '{sym}' depends on forbidden axiom '{ax}'"
                    ));
                }
            }
        }
    }

    for exp in expected_symbols {
        if !seen.contains(exp) {
            errors.push(format!(
                "try-proof error: missing #print axioms verification output for '{exp}'"
            ));
        }
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

/// Fast single-kernel Lean verification (`wrela try-proof`) executed inside hardened `bwrap`
/// sandboxes without running all 6 kernels (`< 2.0s` on `specs/search_argmin.wrela`):
/// 1. Compiles `Solution.lean` inside a brand-new never-previously-executed sandboxed `sol_ws`
///    with strictly read-only staged stdlib `.olean`s and verifies non-symlink `Solution.olean`.
/// 2. Runs a read-only sandboxed Lean check verifying EVERY definition & theorem declared in
///    `Challenge.lean` exists in `Solution`, matches its exact type, and transitively depends
///    ONLY on `PERMITTED_AXIOMS` (`propext`, `Quot.sound`, `Classical.choice`) — rejecting
///    empty files, wrong specs, `sorry`, `axiom cheat : False`, and `native_decide`!
pub fn run_try_proof(
    repo_root: &Path,
    challenge_lean: &str,
    solution_lean: &str,
    stdlib_mounts: &[StdlibMount],
) -> Result<TryProofReport, ComparatorError> {
    for mount in stdlib_mounts {
        validate_stdlib_module_name(&mount.module_name)?;
    }

    // M-1: Screen untrusted `Solution.lean` source with our comment/string/guillemet-aware
    // forbidden-construct scanner BEFORE compiling or running `_WrelaCheck.lean` (blocking
    // `elab_rules`/`macro`/`syntax` `#print axioms` spoofing, `opaque`/`partial`/`unsafe`,
    // `@[implemented_by]`/`@[extern]`/`@[csimp]`, `#eval`/`run_cmd`, `ofReduceBool`/`native_decide`/`bv_decide`).
    if let Err(err) = check_solution_source_forbidden_constructs(solution_lean) {
        return Ok(TryProofReport {
            ok: false,
            stdout: String::new(),
            stderr: format!("try-proof rejected forbidden construct in Solution.lean: {err}"),
        });
    }

    let mut target_scan_sources: Vec<&str> = vec![challenge_lean, solution_lean];
    for mount in stdlib_mounts {
        if let Some(ref src_bytes) = mount.source_bytes
            && let Ok(s) = std::str::from_utf8(src_bytes)
        {
            target_scan_sources.push(s);
        }
    }
    let target_imports = collect_and_validate_target_imports(&target_scan_sources)?;
    let core_target = select_core_olean_target(&target_scan_sources);
    match core_target {
        OleanTarget::FullCore => {
            if !wrela_full_core_oleans_fresh(repo_root) {
                sync_trusted_wrela_full_core_oleans(repo_root)?;
            }
        }
        OleanTarget::V3Semantics => {
            if !wrela_v3_semantics_oleans_fresh(repo_root) {
                sync_trusted_wrela_v3_semantics_oleans(repo_root)?;
            }
        }
        OleanTarget::Lift => {
            if !wrela_lift_oleans_fresh(repo_root) {
                sync_trusted_wrela_lift_oleans(repo_root)?;
            }
        }
        OleanTarget::Wrela | OleanTarget::TargetCone(_) => {
            if !wrela_oleans_fresh(repo_root) {
                sync_trusted_wrela_oleans(repo_root)?;
            }
        }
    }
    let target_cone_before = compute_target_cone_identity(repo_root, &target_imports)
        .map_err(|e| ComparatorError::InvalidInput(format!("failed to compute target_cone_id: {e}")))?;
    if !target_cone_before.modules.is_empty() {
        sync_trusted_wrela_target_oleans(repo_root, &target_cone_before.modules)?;
    }
    let trusted_env = resolve_trusted_lean_env(repo_root)?.with_verified_olean_cone(
        repo_root,
        &core_target,
        &target_cone_before.modules,
    )?;

    let ro_ws = stage_stdlib_mounts(&trusted_env, Path::new(""), stdlib_mounts)?;
    let ro_path = ro_ws.as_ref().map(TempWorkspace::path);

    // Brand-new never-previously-executed workspace for Solution.lean (P0 §1.2).
    let sol_ws = TempWorkspace::create("tryproof_sol")?;
    let sol_path = sol_ws.path().join("Solution.lean");
    fs::write(&sol_path, solution_lean).map_err(|e| ComparatorError::Io {
        path: Some(sol_path.clone()),
        message: e.to_string(),
    })?;

    // Fast path (~1.3s total): lightweight `_WrelaCheck.lean` (zero `import Lean`) + `#print axioms`!
    if let Some((check_script, expected_syms)) = build_fast_try_proof_check_lean(challenge_lean) {
        let sol_olean = sol_ws.path().join("Solution.olean");
        let sol_args: Vec<&OsStr> = vec![
            trusted_env.lean_bin.as_os_str(),
            OsStr::new("-Dlinter.all=false"),
            OsStr::new("-o"),
            sol_olean.as_os_str(),
            sol_path.as_os_str(),
        ];
        let extra_ro: Vec<PathBuf> = ro_path.map(|p| vec![p.to_path_buf()]).unwrap_or_default();
        let env_owned = trusted_env.sandbox_env_vars(ro_path, sol_ws.path());
        let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
        let sol_out = run_in_bwrap_sandbox_for_env(
            &trusted_env,
            sol_ws.path(),
            true,
            &extra_ro,
            &sol_args,
            &env_refs,
            DEFAULT_SANDBOX_TIMEOUT,
            MAX_CAPTURE_BYTES,
        )?;

        let compile_stdout = String::from_utf8_lossy(&sol_out.stdout).into_owned();
        let compile_stderr = String::from_utf8_lossy(&sol_out.stderr).into_owned();
        if !sol_out.status.success() {
            return Ok(TryProofReport {
                ok: false,
                stdout: compile_stdout,
                stderr: compile_stderr,
            });
        }
        ensure_regular_non_symlink(&sol_olean)?;

        let check_ws = TempWorkspace::create("tryproof_check")?;
        let check_file = check_ws.path().join("_WrelaCheck.lean");
        fs::write(&check_file, &check_script).map_err(|e| ComparatorError::Io {
            path: Some(check_file.clone()),
            message: e.to_string(),
        })?;

        let mut check_ro = vec![sol_ws.path().to_path_buf()];
        if let Some(ro) = ro_path {
            check_ro.push(ro.to_path_buf());
        }
        let check_env_owned = trusted_env.sandbox_env_vars(ro_path, sol_ws.path());
        let check_env_refs: Vec<(&str, &str)> = check_env_owned
            .iter()
            .map(|(k, v)| (*k, v.as_str()))
            .collect();
        let check_args: Vec<&OsStr> = vec![
            trusted_env.lean_bin.as_os_str(),
            OsStr::new("-Dlinter.all=false"),
            check_file.as_os_str(),
        ];
        // Strictly READ-ONLY `bwrap` over `check_ws`, `sol_ws`, and `ro_ws`!
        let check_out = run_in_bwrap_sandbox_for_env(
            &trusted_env,
            check_ws.path(),
            false,
            &check_ro,
            &check_args,
            &check_env_refs,
            DEFAULT_SANDBOX_TIMEOUT,
            MAX_CAPTURE_BYTES,
        )?;

        let mut stdout = compile_stdout;
        let mut stderr = compile_stderr;
        let chk_stdout = String::from_utf8_lossy(&check_out.stdout);
        let chk_stderr = String::from_utf8_lossy(&check_out.stderr);
        if !chk_stdout.is_empty() {
            if !stdout.is_empty() && !stdout.ends_with('\n') {
                stdout.push('\n');
            }
            stdout.push_str(&chk_stdout);
        }
        if !chk_stderr.is_empty() {
            if !stderr.is_empty() && !stderr.ends_with('\n') {
                stderr.push('\n');
            }
            stderr.push_str(&chk_stderr);
        }

        if !check_out.status.success() {
            return Ok(TryProofReport {
                ok: false,
                stdout,
                stderr,
            });
        }
        if let Err(ax_err) = verify_print_axioms_stdout(&chk_stdout, &expected_syms) {
            if !stderr.is_empty() && !stderr.ends_with('\n') {
                stderr.push('\n');
            }
            stderr.push_str(&ax_err);
            return Ok(TryProofReport {
                ok: false,
                stdout,
                stderr,
            });
        }
        return Ok(TryProofReport {
            ok: true,
            stdout,
            stderr,
        });
    }

    // Fallback path for non-standard `Challenge.lean` shapes: compile both in parallel and
    // run full `MetaM` + `Lean.collectAxioms` inspection inside read-only `bwrap`.
    let ch_ws = TempWorkspace::create("tryproof_ch")?;
    let ch_path = ch_ws.path().join("Challenge.lean");
    fs::write(&ch_path, challenge_lean).map_err(|e| ComparatorError::Io {
        path: Some(ch_path.clone()),
        message: e.to_string(),
    })?;

    let (ch_res, sol_res) = thread::scope(|scope| {
        let ch_handle = scope.spawn(|| {
            compile_lean_module_trusted(&trusted_env, ch_ws.path(), "Challenge", &ch_path)
        });
        let sol_handle = scope.spawn(|| -> Result<Output, ComparatorError> {
            let sol_olean = sol_ws.path().join("Solution.olean");
            let args: Vec<&OsStr> = vec![
                trusted_env.lean_bin.as_os_str(),
                OsStr::new("-Dlinter.all=false"),
                OsStr::new("-o"),
                sol_olean.as_os_str(),
                sol_path.as_os_str(),
            ];
            let extra_ro: Vec<PathBuf> =
                ro_path.map(|p| vec![p.to_path_buf()]).unwrap_or_default();
            let env_owned = trusted_env.sandbox_env_vars(ro_path, sol_ws.path());
            let env_refs: Vec<(&str, &str)> =
                env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
            run_in_bwrap_sandbox_for_env(
                &trusted_env,
                sol_ws.path(),
                true,
                &extra_ro,
                &args,
                &env_refs,
                DEFAULT_SANDBOX_TIMEOUT,
                MAX_CAPTURE_BYTES,
            )
        });

        let ch_r = ch_handle.join().unwrap_or_else(|_| {
            Err(ComparatorError::Io {
                path: None,
                message: "try-proof Challenge compile thread panicked".to_string(),
            })
        });
        let sol_r = sol_handle.join().unwrap_or_else(|_| {
            Err(ComparatorError::Io {
                path: None,
                message: "try-proof Solution compile thread panicked".to_string(),
            })
        });
        (ch_r, sol_r)
    });

    let _ch_olean = ch_res?;
    let sol_compile_out = sol_res?;
    let compile_stdout = String::from_utf8_lossy(&sol_compile_out.stdout).into_owned();
    let compile_stderr = String::from_utf8_lossy(&sol_compile_out.stderr).into_owned();
    if !sol_compile_out.status.success() {
        return Ok(TryProofReport {
            ok: false,
            stdout: compile_stdout,
            stderr: compile_stderr,
        });
    }

    // Reject any symlink planted at `Solution.olean` inside `sol_ws`!
    let sol_olean = sol_ws.path().join("Solution.olean");
    ensure_regular_non_symlink(&sol_olean)?;

    // 2. Run read-only sandboxed Lean harness comparing EVERY Challenge def/theorem against
    //    Solution via `Meta.isDefEq` (holding challenge hole defs opaque) + `CollectAxioms`.
    let check_ws = TempWorkspace::create("tryproof_check")?;
    let script_path = check_ws.path().join("TryCheck.lean");
    let script = concat!(
        "import Lean\n",
        "open Lean Meta\n",
        "private def isPermittedAxiom (n : Name) : Bool :=\n",
        "  n == `propext || n == `Quot.sound || n == `Classical.choice\n",
        "private def isUserDecl (n : Name) : Bool :=\n",
        "  !n.isInternalDetail && !isPrivateName n\n",
        "private def replaceHoles (holeMap : Std.HashMap Name Expr) (e : Expr) : Expr :=\n",
        "  e.replace fun sub =>\n",
        "    match sub with\n",
        "    | .const n _ => holeMap[n]?\n",
        "    | _ => none\n",
        "private partial def withHoleLocals\n",
        "    (holes : List (Name × Expr))\n",
        "    (holeMap : Std.HashMap Name Expr)\n",
        "    (k : Std.HashMap Name Expr → MetaM Bool) : MetaM Bool :=\n",
        "  match holes with\n",
        "  | [] => k holeMap\n",
        "  | (nm, ty) :: rest =>\n",
        "    let tyAbs := replaceHoles holeMap ty\n",
        "    withLocalDeclD nm tyAbs fun fvar =>\n",
        "      withHoleLocals rest (holeMap.insert nm fvar) k\n",
        "def main : IO Unit := do\n",
        "  initSearchPath (← findSysroot)\n",
        "  let envCh ← importModules #[{ module := `Challenge }] {}\n",
        "  let envSol ← importModules #[{ module := `Solution }] {}\n",
        "  let some chIdx := envCh.getModuleIdx? `Challenge\n",
        "    | throw (IO.userError \"Challenge module not found\")\n",
        "  let chData := envCh.header.moduleData[chIdx]!\n",
        "  let mut reqDecls : Array (Name × ConstantInfo) := #[]\n",
        "  let mut holeDefs : List (Name × Expr) := []\n",
        "  for n in chData.constNames do\n",
        "    if isUserDecl n then\n",
        "      if let some ci := envCh.constants.find? n then\n",
        "        match ci with\n",
        "        | .defnInfo v =>\n",
        "          reqDecls := reqDecls.push (n, ci)\n",
        "          if v.value.getUsedConstants.contains `sorryAx then\n",
        "            holeDefs := holeDefs ++ [(n, v.type)]\n",
        "        | .thmInfo _ =>\n",
        "          reqDecls := reqDecls.push (n, ci)\n",
        "        | _ => pure ()\n",
        "  if reqDecls.isEmpty then\n",
        "    throw (IO.userError \"try-proof: Challenge.lean declares zero user definitions or theorems\")\n",
        "  let mut errors : Array String := #[]\n",
        "  if let some solIdx := envSol.getModuleIdx? `Solution then\n",
        "    if (Lean.Compiler.CSimp.ext.ext.getModuleEntries envSol solIdx).size > 0 then\n",
        "      errors := errors.push \"Solution registers forbidden @[csimp] extension\"\n",
        "    if (Lean.Parser.parserExtension.ext.getModuleEntries envSol solIdx).size > 0 then\n",
        "      errors := errors.push \"Solution registers forbidden custom syntax/parser extension\"\n",
        "    if (Lean.Elab.macroAttribute.ext.ext.getModuleEntries envSol solIdx).size > 0 then\n",
        "      errors := errors.push \"Solution registers forbidden macro extension\"\n",
        "    if (Lean.Elab.Command.commandElabAttribute.ext.ext.getModuleEntries envSol solIdx).size > 0 then\n",
        "      errors := errors.push \"Solution registers forbidden command elaborator extension\"\n",
        "    if (Lean.Elab.Term.termElabAttribute.ext.ext.getModuleEntries envSol solIdx).size > 0 then\n",
        "      errors := errors.push \"Solution registers forbidden term elaborator extension\"\n",
        "    if (Lean.Elab.Tactic.tacticElabAttribute.ext.ext.getModuleEntries envSol solIdx).size > 0 then\n",
        "      errors := errors.push \"Solution registers forbidden tactic elaborator extension\"\n",
        "    if (Lean.regularInitAttr.ext.getModuleEntries envSol solIdx).size > 0 then\n",
        "      errors := errors.push \"Solution registers forbidden initialize extension\"\n",
        "    if (Lean.builtinInitAttr.ext.getModuleEntries envSol solIdx).size > 0 then\n",
        "      errors := errors.push \"Solution registers forbidden builtin_initialize extension\"\n",
        "    let solData := envSol.header.moduleData[solIdx]!\n",
        "    for sn in solData.constNames do\n",
        "      if let some sci := envSol.constants.find? sn then\n",
        "        if (Lean.Compiler.getImplementedBy? envSol sn).isSome then\n",
        "          errors := errors.push s!\"Solution declaration '{sn}' uses forbidden @[implemented_by]\"\n",
        "        if Lean.isExtern envSol sn then\n",
        "          errors := errors.push s!\"Solution declaration '{sn}' uses forbidden @[extern]\"\n",
        "        match sci with\n",
        "        | .opaqueInfo _ =>\n",
        "          errors := errors.push s!\"Solution declaration '{sn}' uses forbidden opaque/partial constant\"\n",
        "        | .defnInfo v =>\n",
        "          if v.safety != DefinitionSafety.safe then\n",
        "            errors := errors.push s!\"Solution declaration '{sn}' has non-safe DefinitionSafety\"\n",
        "        | .inductInfo v =>\n",
        "          if v.isUnsafe then errors := errors.push s!\"Solution declaration '{sn}' is unsafe inductive\"\n",
        "        | .ctorInfo v =>\n",
        "          if v.isUnsafe then errors := errors.push s!\"Solution declaration '{sn}' is unsafe ctor\"\n",
        "        | .recInfo v =>\n",
        "          if v.isUnsafe then errors := errors.push s!\"Solution declaration '{sn}' is unsafe rec\"\n",
        "        | _ => pure ()\n",
        "  let coreCtx : Core.Context := { fileName := \"TryCheck.lean\", fileMap := FileMap.ofString \"\" }\n",
        "  let coreState : Core.State := { env := envSol }\n",
        "  for (n, ciCh) in reqDecls do\n",
        "    match envSol.constants.find? n with\n",
        "    | none =>\n",
        "      errors := errors.push s!\"missing required declaration '{n}' in Solution.lean\"\n",
        "    | some ciSol =>\n",
        "      if (Lean.Compiler.getImplementedBy? envSol n).isSome then\n",
        "        errors := errors.push s!\"declaration '{n}' uses forbidden @[implemented_by]\"\n",
        "      if Lean.isExtern envSol n then\n",
        "        errors := errors.push s!\"declaration '{n}' uses forbidden @[extern]\"\n",
        "      let kindOk := match ciCh, ciSol with\n",
        "        | .defnInfo _, .defnInfo v => v.safety == DefinitionSafety.safe\n",
        "        | .thmInfo _, .thmInfo _ => true\n",
        "        | _, _ => false\n",
        "      if !kindOk then\n",
        "        errors := errors.push s!\"declaration '{n}' has incompatible or unsafe kind in Solution.lean\"\n",
        "      else if ciCh.levelParams.length != ciSol.levelParams.length then\n",
        "        errors := errors.push s!\"declaration '{n}' universe parameter count mismatch\"\n",
        "      else\n",
        "        let chType :=\n",
        "          if ciCh.levelParams == ciSol.levelParams then ciCh.type\n",
        "          else ciCh.type.instantiateLevelParams ciCh.levelParams (ciSol.levelParams.map Level.param)\n",
        "        let isHole := match ciCh with\n",
        "          | .defnInfo v => v.value.getUsedConstants.contains `sorryAx\n",
        "          | _ => false\n",
        "        let checkAction : MetaM Bool := do\n",
        "          if isHole then\n",
        "            Meta.isDefEq chType ciSol.type\n",
        "          else\n",
        "            withHoleLocals holeDefs {} fun hmap => do\n",
        "              let t1 := replaceHoles hmap chType\n",
        "              let t2 := replaceHoles hmap ciSol.type\n",
        "              Meta.isDefEq t1 t2\n",
        "        match ← (checkAction.run'.toIO coreCtx coreState).toBaseIO with\n",
        "        | .error e =>\n",
        "          errors := errors.push s!\"type comparison failed for '{n}': {e}\"\n",
        "        | .ok (false, _) =>\n",
        "          errors := errors.push s!\"statement type mismatch for '{n}' against Challenge.lean\"\n",
        "        | .ok (true, _) => pure ()\n",
        "        let axAction : CoreM (Array Name) := Lean.collectAxioms n\n",
        "        match ← (axAction.toIO coreCtx coreState).toBaseIO with\n",
        "        | .error e =>\n",
        "          errors := errors.push s!\"axiom inspection failed for '{n}': {e}\"\n",
        "        | .ok (axs, _) =>\n",
        "          for ax in axs do\n",
        "            if !isPermittedAxiom ax then\n",
        "              errors := errors.push s!\"declaration '{n}' depends on forbidden axiom '{ax}'\"\n",
        "  if !errors.isEmpty then\n",
        "    for err in errors do\n",
        "      IO.eprintln s!\"try-proof error: {err}\"\n",
        "    IO.Process.exit 1\n",
    );
    fs::write(&script_path, script).map_err(|e| ComparatorError::Io {
        path: Some(script_path.clone()),
        message: e.to_string(),
    })?;

    // Order LEAN_PATH: <trusted>[:<ro_ws>]:<ch_ws>:<sol_ws> so Challenge.olean in ch_ws can
    // NEVER be shadowed by anything in sol_ws, and mount ALL workspaces strictly READ-ONLY!
    let mut lp_parts: Vec<String> = Vec::new();
    if !trusted_env.lean_path.is_empty() {
        lp_parts.push(trusted_env.lean_path.clone());
    }
    if let Some(ro) = ro_path {
        lp_parts.push(ro.display().to_string());
    }
    lp_parts.push(ch_ws.path().display().to_string());
    lp_parts.push(sol_ws.path().display().to_string());
    let check_lean_path = lp_parts.join(":");

    let mut env_owned: Vec<(&'static str, String)> = vec![
        ("PATH", trusted_env.sandbox_path_env()),
        ("LEAN_PATH", check_lean_path),
    ];
    if let Some(ref sysroot) = trusted_env.lean_sysroot {
        env_owned.push(("LEAN_SYSROOT", sysroot.display().to_string()));
    }
    if let Some(ref ld) = trusted_env.ld_library_path {
        env_owned.push(("LD_LIBRARY_PATH", ld.clone()));
    }
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();

    let mut extra_ro = vec![ch_ws.path().to_path_buf(), sol_ws.path().to_path_buf()];
    if let Some(ro) = ro_path {
        extra_ro.push(ro.to_path_buf());
    }
    let check_args: Vec<&OsStr> = vec![
        trusted_env.lean_bin.as_os_str(),
        OsStr::new("--run"),
        script_path.as_os_str(),
    ];
    let check_out = run_in_bwrap_sandbox_for_env(
        &trusted_env,
        check_ws.path(),
        false,
        &extra_ro,
        &check_args,
        &env_refs,
        DEFAULT_SANDBOX_TIMEOUT,
        MAX_CAPTURE_BYTES,
    )?;

    let mut stdout = compile_stdout;
    let mut stderr = compile_stderr;
    let check_stdout = String::from_utf8_lossy(&check_out.stdout);
    let check_stderr = String::from_utf8_lossy(&check_out.stderr);
    if !check_stdout.is_empty() {
        if !stdout.is_empty() && !stdout.ends_with('\n') {
            stdout.push('\n');
        }
        stdout.push_str(&check_stdout);
    }
    if !check_stderr.is_empty() {
        if !stderr.is_empty() && !stderr.ends_with('\n') {
            stderr.push('\n');
        }
        stderr.push_str(&check_stderr);
    }

    let ok = check_out.status.success();
    Ok(TryProofReport { ok, stdout, stderr })
}

/// Convenience helper returning standard app challenge definition & theorem names.
pub fn app_challenge_names() -> (&'static [&'static str], &'static [&'static str]) {
    (CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES)
}

// ---------------------------------------------------------------------------
// CAS Refutation Proofs (`Wrela.Constitution.Lift.SpecImpossible`)
// ---------------------------------------------------------------------------

/// Emits a `Challenge.lean` file for 6-kernel CAS refutation proof verification
/// referencing `Wrela.Constitution.Lift.SpecImpossible` on the lowered spec term.
pub fn emit_refute_challenge_lean(spec: &LoweredSpec) -> Result<String, ComparatorError> {
    let spec_term = emit_wrela_spec_lean(spec);
    emit_refute_challenge_lean_from_term(&spec_term)
}

/// Internal helper emitting `Challenge.lean` for `SpecImpossible` with defensive parenthesization.
fn emit_refute_challenge_lean_from_term(spec_term: &str) -> Result<String, ComparatorError> {
    let trimmed = spec_term.trim();
    if trimmed.is_empty() {
        return Err(ComparatorError::InvalidInput(
            "refutation spec term must be non-empty".to_string(),
        ));
    }
    Ok(format!(
        "import WrelaCore.Constitution.Lift\n\n\
theorem spec_impossible :\n\
    WrelaCore.Constitution.Lift.SpecImpossible ({trimmed}) := sorry\n"
    ))
}

/// Verifies a `WrelaCore.Constitution.Lift.SpecImpossible` refutation proof for `spec` across
/// ALL **6/6 independent parallel sandboxed kernels** (`Lean default`, `Lean paranoid`,
/// `lean4lean`, `nanoda`, `con-leche`, `con-ron`), enforcing strict axiom hygiene and
/// semantic presence of `WrelaCore.Constitution.Lift.SpecImpossible` in the exported proof cone.
pub fn verify_refutation_proof(
    repo_root: &Path,
    spec: &LoweredSpec,
    solution_lean: Option<&str>,
    precomputed_solution_export: Option<&[u8]>,
    stdlib_mounts: &[StdlibMount],
) -> Result<VerificationArtifacts, ComparatorError> {
    let challenge_lean = emit_refute_challenge_lean(spec)?;
    sync_trusted_wrela_lift_oleans(repo_root)?;
    verify_challenge_and_solution_impl(
        repo_root,
        &challenge_lean,
        solution_lean,
        precomputed_solution_export,
        stdlib_mounts,
        REFUTE_DEF_NAMES,
        REFUTE_THEOREM_NAMES,
        false,
        Some(&["WrelaCore.Constitution.Lift.SpecImpossible"]),
    )
}

/// Verifies a native v3/v4/v5 `WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt` refutation
/// proof for `spec` across ALL **6/6 independent parallel sandboxed kernels** (`Lean default`,
/// `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`), enforcing strict axiom
/// hygiene and semantic presence of `WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt` in the
/// exported proof cone.
pub fn verify_refutation_proof_v3(
    repo_root: &Path,
    spec: &wrela_spec::LoweredSpecV3,
    solution_lean: Option<&str>,
    precomputed_solution_export: Option<&[u8]>,
    stdlib_mounts: &[StdlibMount],
) -> Result<VerificationArtifacts, ComparatorError> {
    let challenge_lean = wrela_spec::emit_v3_refute_challenge_lean(spec);
    sync_trusted_wrela_v3_semantics_oleans(repo_root)?;
    verify_challenge_and_solution_impl(
        repo_root,
        &challenge_lean,
        solution_lean,
        precomputed_solution_export,
        stdlib_mounts,
        REFUTE_DEF_NAMES,
        REFUTE_THEOREM_NAMES,
        false,
        Some(&["WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt"]),
    )
}

/// Output of end-to-end 6-kernel refutation verification + CAS admission.
#[derive(Debug, Clone)]
pub struct AdmittedRefutation {
    pub outcome: RefutationAdmissionOutcome,
    pub receipt: AdmissionReceipt,
    pub verdict: ComparatorVerdict,
}

/// Verifies a `Wrela.Constitution.Lift.SpecImpossible` (v2) OR
/// `Wrela.Constitution.V3Semantics.SpecImpossibleV3` (native v3/v4/v5) refutation proof across
/// all **6/6 independent parallel sandboxed kernels** and atomically admits the verified
/// `RefutationAdmission` receipt + zstd-compressed proof exports into
/// `.cas/heads/refutation/<behavior_id>`.
///
/// Enforces `expected_kernel_id` BEFORE running Lean AND strictly BEFORE mutating `.cas/`
/// (preventing TOCTOU `kernel_id` drift), fails closed on unlowered/vocab-only v3+ specs,
/// records `stdlib_digest`, and persists any out-of-band stdlib blob into `.cas/objects/`.
#[allow(clippy::too_many_arguments)]
pub fn verify_and_admit_refutation(
    repo_root: &Path,
    cas: &CasStore,
    behavior_id: BehaviorId,
    spec: &LoweredSpec,
    spec_bytes: &[u8],
    solution_lean: Option<&str>,
    precomputed_solution_export: Option<&[u8]>,
    stdlib_mounts: &[StdlibMount],
    stdlib_digest: Option<Digest>,
    stdlib_out_of_band_blob: Option<&[u8]>,
    expected_core_kernel_id: CoreKernelId,
) -> Result<AdmittedRefutation, ComparatorError> {
    let start = Instant::now();

    let before_kid = core_kernel_identity_digest(repo_root).map_err(|e| {
        ComparatorError::InvalidInput(format!("failed to compute core_kernel_id: {e}"))
    })?;
    if before_kid != expected_core_kernel_id {
        return Err(ComparatorError::InvalidInput(format!(
            "TCB core_kernel_id mismatch before refutation verification (expected={expected_core_kernel_id}, actual={before_kid}); aborting"
        )));
    }

    // Cryptographically bind `spec_bytes` -> `checked.behavior_id` and `checked.lowered`
    // so an attacker can NEVER admit a refutation under a mismatched `behavior_id` or `LoweredSpec`.
    let defaults_path = repo_root.join("wrela").join("defaults.wrela");
    let defaults_bytes = fs::read(&defaults_path).map_err(|e| ComparatorError::Io {
        path: Some(defaults_path),
        message: format!("failed to read wrela/defaults.wrela: {e}"),
    })?;
    let spec_src = std::str::from_utf8(spec_bytes).map_err(|e| {
        ComparatorError::InvalidInput(format!("refutation spec_bytes is not valid UTF-8: {e}"))
    })?;
    let checked = wrela_spec::check_source(spec_src, &defaults_bytes).map_err(|e| {
        ComparatorError::InvalidInput(format!(
            "refutation spec_bytes failed wrela_spec::check_source: {e}"
        ))
    })?;
    if checked.behavior_id != behavior_id {
        return Err(ComparatorError::InvalidInput(format!(
            "refutation behavior_id mismatch: supplied {behavior_id}, parsed spec_bytes has {}",
            checked.behavior_id
        )));
    }
    if checked.lowered != *spec {
        return Err(ComparatorError::InvalidInput(format!(
            "refutation LoweredSpec mismatch: supplied spec '{}' diverges from parsed spec_bytes '{}'",
            spec.name(),
            checked.lowered.name()
        )));
    }

    let artifacts = if checked.v3_meta.has_v3_plus_behavior {
        let Some(ref v3_spec) = checked.lowered_v3 else {
            return Err(ComparatorError::InvalidInput(format!(
                "refusing to refute unlowered/vocab-only v3+ spec '{}': specification has no executable LoweredSpecV3 lowering",
                checked.name()
            )));
        };
        verify_refutation_proof_v3(
            repo_root,
            v3_spec,
            solution_lean,
            precomputed_solution_export,
            stdlib_mounts,
        )?
    } else {
        verify_refutation_proof(
            repo_root,
            &checked.lowered,
            solution_lean,
            precomputed_solution_export,
            stdlib_mounts,
        )?
    };

    // Check TOCTOU TCB core_kernel_id drift STRICTLY BEFORE any `.cas/` mutation!
    let after_kid = core_kernel_identity_digest(repo_root).map_err(|e| {
        ComparatorError::InvalidInput(format!("failed to compute core_kernel_id: {e}"))
    })?;
    if after_kid != expected_core_kernel_id {
        return Err(ComparatorError::InvalidInput(format!(
            "TCB core_kernel_id drifted during refutation verification (before={expected_core_kernel_id}, after={after_kid}); aborting before CAS mutation"
        )));
    }

    // Hash UNCOMPRESSED export NDJSON bytes so ReceiptBody digests are independent of zstd framing.
    let spec_digest = sha256(spec_bytes);
    let ch_digest = sha256(&artifacts.challenge_export);
    let sol_digest = sha256(&artifacts.solution_export);
    let sol_src_digest = solution_lean.map(|s| sha256(s.as_bytes()));

    let kernel_names: Vec<String> = artifacts
        .verdict
        .kernel_details
        .iter()
        .map(|k| k.name.clone())
        .collect();
    let k_ok = artifacts.verdict.kernels_ok as u64;
    let k_total = artifacts.verdict.kernels_total as u64;

    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::RefutationAdmission,
            behavior_id: Some(behavior_id),
            deploy_id: None,
            core_kernel_id: expected_core_kernel_id,
            target_cone_id: artifacts.target_cone_id,
            target_modules: artifacts.target_modules.clone(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(spec_digest),
            bin_digest: spec_digest,
            challenge_export_digest: Some(ch_digest),
            proof_export_digest: Some(sol_digest),
            solution_source_digest: sol_src_digest,
            stdlib_digest,
            cost_bound: CostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec::default(),
            code_bytes: spec_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: NicheKey {
                control_style: ControlStyle::Branchless,
                isa_profile: IsaProfile::Rv64I,
                size_bucket: SizeBucket::Tiny,
                reuse_bucket: ReuseBucket::Standalone,
                composition_style: CompositionStyle::Standalone,
            },
            kernels_ok: k_ok,
            kernels_total: k_total,
            kernel_names,
        },
        ReceiptTelemetry::now(start.elapsed().as_millis() as u64),
    );

    let mut blobs: Vec<&[u8]> = vec![
        spec_bytes,
        &artifacts.challenge_export,
        &artifacts.solution_export,
    ];
    if let Some(src) = solution_lean {
        blobs.push(src.as_bytes());
    }
    if let Some(oob) = stdlib_out_of_band_blob {
        blobs.push(oob);
    }
    let refutation_kind = if checked.v3_meta.has_v3_plus_behavior {
        "SpecImpossibleExt"
    } else {
        "SpecImpossible"
    };
    let outcome = cas
        .admit_verified_refutation(
            &receipt,
            &blobs,
            format!(
                "verified {refutation_kind} refutation for behavior {behavior_id} (receipt {})",
                receipt.receipt_id
            ),
        )
        .map_err(ComparatorError::Cas)?;

    Ok(AdmittedRefutation {
        outcome,
        receipt,
        verdict: artifacts.verdict,
    })
}

// ---------------------------------------------------------------------------
// Prior-Epoch Receipt Lifting (`Wrela.Constitution.Lift.totalCorrect_v2_to_v3`)
// ---------------------------------------------------------------------------

/// Emits a `Challenge.lean` file instantiating conservative v2 -> v3 receipt lifting
/// (`Wrela.Constitution.Lift.TotalCorrectV3` and `WithinBudgetV3`) for `(spec, words, cost)`.
pub fn emit_lift_challenge_lean(
    spec: &LoweredSpec,
    words: &[u32],
    cost: &CostBound,
) -> Result<String, ComparatorError> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(ComparatorError::InvalidInput(format!(
            "lifted binary length ({} words) outside valid ABI range 1..={MAX_PROGRAM_WORDS}",
            words.len()
        )));
    }
    if !cost.is_valid() {
        return Err(ComparatorError::InvalidInput(
            "lifted CostBound must have linear denominator >= 1 on every axis".to_string(),
        ));
    }
    let spec_term = emit_wrela_spec_lean(spec);
    let words_list = words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();

    Ok(format!(
        "import WrelaCore.Constitution.Lift\n\n\
def liftedWords : List (BitVec 32) := sorry\n\n\
def liftedCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem lifted_words_exact :\n\
    liftedWords = [{words_list}] := sorry\n\n\
theorem lifted_cost_exact :\n\
    liftedCostBound = {cost_literal} := sorry\n\n\
theorem lifted_total_correct_v2_to_v3 :\n\
    WrelaCore.Constitution.TotalCorrect {spec_term} liftedWords liftedCostBound → \
    WrelaCore.Constitution.Lift.TotalCorrectLifted (WrelaCore.Constitution.Lift.liftBaseSpec {spec_term}) liftedWords liftedCostBound := sorry\n\n\
theorem lifted_within_budget_v2_to_v3 :\n\
    WrelaCore.Constitution.WithinBudget {spec_term} liftedCostBound → \
    WrelaCore.Constitution.Lift.WithinBudgetLifted (WrelaCore.Constitution.Lift.liftBaseSpec {spec_term}) ({{ maxStepsPerChunk := none, expectedBound := none }} : WrelaCore.Constitution.Lift.DeployBudget) liftedWords liftedCostBound := sorry\n"
    ))
}

/// Emits the canonical constructive zero-sorry Lean `Solution.lean` lifting a verified receipt
/// via `WrelaCore.Constitution.Lift.totalCorrect_lift` and `withinBudget_lift`.
pub fn emit_lift_solution_lean(
    spec: &LoweredSpec,
    words: &[u32],
    cost: &CostBound,
) -> Result<String, ComparatorError> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(ComparatorError::InvalidInput(format!(
            "lifted binary length ({} words) outside valid ABI range 1..={MAX_PROGRAM_WORDS}",
            words.len()
        )));
    }
    if !cost.is_valid() {
        return Err(ComparatorError::InvalidInput(
            "lifted CostBound must have linear denominator >= 1 on every axis".to_string(),
        ));
    }
    let spec_term = emit_wrela_spec_lean(spec);
    let words_list = words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();

    Ok(format!(
        "import WrelaCore.Constitution.Lift\n\n\
def liftedWords : List (BitVec 32) := [{words_list}]\n\n\
def liftedCostBound : WrelaCore.Constitution.CostBound := {cost_literal}\n\n\
theorem lifted_words_exact :\n\
    liftedWords = [{words_list}] := rfl\n\n\
theorem lifted_cost_exact :\n\
    liftedCostBound = {cost_literal} := rfl\n\n\
theorem lifted_total_correct_v2_to_v3 :\n\
    WrelaCore.Constitution.TotalCorrect {spec_term} liftedWords liftedCostBound → \
    WrelaCore.Constitution.Lift.TotalCorrectLifted (WrelaCore.Constitution.Lift.liftBaseSpec {spec_term}) liftedWords liftedCostBound :=\n  \
WrelaCore.Constitution.Lift.totalCorrect_lift {spec_term} liftedWords liftedCostBound\n\n\
theorem lifted_within_budget_v2_to_v3 :\n\
    WrelaCore.Constitution.WithinBudget {spec_term} liftedCostBound → \
    WrelaCore.Constitution.Lift.WithinBudgetLifted (WrelaCore.Constitution.Lift.liftBaseSpec {spec_term}) ({{ maxStepsPerChunk := none, expectedBound := none }} : WrelaCore.Constitution.Lift.DeployBudget) liftedWords liftedCostBound :=\n  \
WrelaCore.Constitution.Lift.withinBudget_lift {spec_term} liftedWords liftedCostBound\n"
    ))
}

/// Output of end-to-end 6-kernel prior-epoch receipt lifting (`verify_and_lift_receipt`).
#[derive(Debug, Clone)]
pub struct AdmittedLift {
    pub outcome: LiftAdmissionOutcome,
    pub receipt: AdmissionReceipt,
    pub lift_manifest: LiftReceipt,
    pub verdict: ComparatorVerdict,
}

/// Cryptographically validates a verified `AppAdmission` receipt in `.cas/` whose
/// `source_kernel_id` equals the current `target_kernel_id` (refusing arbitrary untrusted or
/// revoked prior epochs unless explicitly attested via `verify_and_lift_receipt_with_trusted_epochs`),
/// verifies `Wrela.Constitution.Lift.totalCorrect_v2_to_v3` + `withinBudget_v2_to_v3` across ALL
/// **6/6 independent parallel sandboxed kernels**, and atomically admits a verified `LiftReceipt`
/// + `LiftAdmission` receipt into `.cas/heads/lift/<behavior_id>`.
pub fn verify_and_lift_receipt(
    repo_root: &Path,
    cas: &CasStore,
    source_receipt_id: Digest,
    expected_behavior_id: BehaviorId,
    spec: &LoweredSpec,
) -> Result<AdmittedLift, ComparatorError> {
    let target_core_kernel_id = core_kernel_identity_digest(repo_root).map_err(|e| {
        ComparatorError::InvalidInput(format!("failed to compute core_kernel_id: {e}"))
    })?;
    verify_and_lift_receipt_with_trusted_epochs(
        repo_root,
        cas,
        source_receipt_id,
        expected_behavior_id,
        spec,
        &[target_core_kernel_id],
        target_core_kernel_id,
    )
}

/// Cryptographically validates an anchored prior-epoch verified v2 `AppAdmission` receipt in
/// `.cas/` whose `source_core_kernel_id` is explicitly attested in `trusted_source_core_kernel_ids`,
/// verifies `source_receipt.body.behavior_id == Some(expected_behavior_id)`, parses & binds its
/// verified `spec_digest` blob via `wrela_spec::check_source`, checks `cost_bound.within_budget(spec)`
/// and transitive `checker_mode` trust (preserving `source_receipt.body.checker_mode` without
/// laundering), verifies `WrelaCore.Constitution.Lift.totalCorrect_lift` + `withinBudget_lift`
/// across ALL **6/6 independent parallel sandboxed kernels**, checks TOCTOU `expected_core_kernel_id`
/// drift strictly BEFORE mutating `.cas/`, and atomically chains & admits a verified
/// `LiftReceipt` + `LiftAdmission` receipt into `.cas/heads/lift/<behavior_id>`.
pub fn verify_and_lift_receipt_with_trusted_epochs(
    repo_root: &Path,
    cas: &CasStore,
    source_receipt_id: Digest,
    expected_behavior_id: BehaviorId,
    spec: &LoweredSpec,
    trusted_source_core_kernel_ids: &[CoreKernelId],
    expected_core_kernel_id: CoreKernelId,
) -> Result<AdmittedLift, ComparatorError> {
    let start = Instant::now();

    let before_kid = core_kernel_identity_digest(repo_root).map_err(|e| {
        ComparatorError::InvalidInput(format!("failed to compute core_kernel_id: {e}"))
    })?;
    if before_kid != expected_core_kernel_id {
        return Err(ComparatorError::InvalidInput(format!(
            "TCB core_kernel_id mismatch before lift verification (expected={expected_core_kernel_id}, actual={before_kid}); aborting"
        )));
    }

    // 1. Validate prior-epoch source v2 receipt integrity, behavior_id match, App/Archive
    //    anchoring, `checker_mode` trust, required digests, and ALL referenced objects in `.cas/`.
    let raw_source = cas
        .get_verified_receipt(source_receipt_id)
        .map_err(ComparatorError::Cas)?;
    if raw_source.body.kind != ReceiptKind::AppAdmission {
        return Err(ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} must be an AppAdmission receipt (found '{}')",
            raw_source.body.kind.as_str()
        )));
    }
    let behavior_id = raw_source.body.behavior_id.ok_or_else(|| {
        ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} missing behavior_id"
        ))
    })?;
    if behavior_id != expected_behavior_id {
        return Err(ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} behavior_id ({behavior_id}) does not match supplied spec behavior_id ({expected_behavior_id})"
        )));
    }
    let source_receipt = cas
        .verify_source_app_receipt_for_lift(behavior_id, source_receipt_id)
        .map_err(ComparatorError::Cas)?;

    // 2. Enforce attested `trusted_source_core_kernel_ids` epoch allowlist (rejects untrusted/revoked epochs).
    if !trusted_source_core_kernel_ids.contains(&source_receipt.body.core_kernel_id) {
        return Err(ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} core_kernel_id {} is not in trusted_source_core_kernel_ids allowlist",
            source_receipt.body.core_kernel_id
        )));
    }

    // 3. Parse verified spec blob at `source_receipt.body.spec_digest` and cryptographically bind
    //    `behavior_id`, `deploy_id`, `LoweredSpec`, and `cost_bound.within_budget(spec)`.
    let spec_digest = source_receipt.body.spec_digest.ok_or_else(|| {
        ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} missing required spec_digest"
        ))
    })?;
    let spec_bytes = cas
        .get_verified_object(spec_digest)
        .map_err(ComparatorError::Cas)?;
    let spec_src = std::str::from_utf8(&spec_bytes).map_err(|e| {
        ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} spec blob is not valid UTF-8: {e}"
        ))
    })?;
    let defaults_path = repo_root.join("wrela").join("defaults.wrela");
    let defaults_bytes = fs::read(&defaults_path).map_err(|e| ComparatorError::Io {
        path: Some(defaults_path),
        message: format!("failed to read wrela/defaults.wrela: {e}"),
    })?;
    let checked = wrela_spec::check_source(spec_src, &defaults_bytes).map_err(|e| {
        ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} spec blob failed wrela_spec::check_source: {e}"
        ))
    })?;
    if checked.v3_meta.has_v3_plus_behavior {
        return Err(ComparatorError::InvalidInput(format!(
            "refusing to lift v3+ behavioral spec '{}': v3+ behavioral constructs lower to a stub LoweredSpec without full Lean semantics",
            checked.name()
        )));
    }
    if checked.behavior_id != behavior_id {
        return Err(ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} behavior_id {behavior_id} diverges from parsed spec blob {}",
            checked.behavior_id
        )));
    }
    if source_receipt.body.deploy_id != Some(checked.deploy_id) {
        return Err(ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} deploy_id {:?} diverges from parsed spec blob {}",
            source_receipt.body.deploy_id, checked.deploy_id
        )));
    }
    if checked.lowered != *spec {
        return Err(ComparatorError::InvalidInput(format!(
            "lift LoweredSpec mismatch: supplied spec '{}' diverges from source receipt spec '{}'",
            spec.name(),
            checked.lowered.name()
        )));
    }
    if !source_receipt.body.cost_bound.within_budget(&checked.lowered) {
        return Err(ComparatorError::InvalidInput(format!(
            "source receipt {source_receipt_id} cost_bound {} exceeds budget of spec '{}'",
            source_receipt.body.cost_bound.to_csv(),
            checked.lowered.name()
        )));
    }

    let bin_bytes = cas
        .get_verified_object(source_receipt.body.bin_digest)
        .map_err(ComparatorError::Cas)?;
    let words = decode_program_bytes(&bin_bytes)
        .map_err(|e| ComparatorError::InvalidInput(format!("invalid source binary: {e}")))?;

    // 4. Emit lift Challenge.lean + Solution.lean invoking `WrelaCore.Constitution.Lift.totalCorrect_lift`.
    let challenge_lean =
        emit_lift_challenge_lean(&checked.lowered, &words, &source_receipt.body.cost_bound)?;
    let solution_lean =
        emit_lift_solution_lean(&checked.lowered, &words, &source_receipt.body.cost_bound)?;

    // 5. Verify across ALL 6/6 independent parallel sandboxed kernels!
    sync_trusted_wrela_lift_oleans(repo_root)?;
    let artifacts = verify_challenge_and_solution_impl(
        repo_root,
        &challenge_lean,
        Some(&solution_lean),
        None,
        &[],
        LIFT_DEF_NAMES,
        LIFT_THEOREM_NAMES,
        false,
        Some(&["WrelaCore.Constitution.Lift.totalCorrect_lift"]),
    )?;

    // 6. Check TOCTOU TCB core_kernel_id drift STRICTLY BEFORE any `.cas/` mutation!
    let after_kid = core_kernel_identity_digest(repo_root).map_err(|e| {
        ComparatorError::InvalidInput(format!("failed to compute core_kernel_id: {e}"))
    })?;
    if after_kid != expected_core_kernel_id {
        return Err(ComparatorError::InvalidInput(format!(
            "TCB core_kernel_id drifted during lift verification (before={expected_core_kernel_id}, after={after_kid}); aborting before CAS mutation"
        )));
    }
    let target_core_kernel_id = expected_core_kernel_id;

    // Hash UNCOMPRESSED export NDJSON bytes so LiftReceipt and ReceiptBody digests are
    // invariant to zstd compression level/version.
    let lift_ch_digest = sha256(&artifacts.challenge_export);
    let lift_sol_digest = sha256(&artifacts.solution_export);
    let lift_src_digest = sha256(solution_lean.as_bytes());

    let lift_manifest = LiftReceipt {
        schema_version: 2,
        behavior_id,
        source_receipt_id,
        source_core_kernel_id: source_receipt.body.core_kernel_id,
        source_target_cone_id: source_receipt.body.target_cone_id,
        target_core_kernel_id,
        target_cone_id: artifacts.target_cone_id,
        bin_digest: source_receipt.body.bin_digest,
        cost_bound: source_receipt.body.cost_bound,
        lift_challenge_export_digest: lift_ch_digest,
        lift_proof_export_digest: lift_sol_digest,
        lift_solution_source_digest: lift_src_digest,
    };
    let lift_manifest_digest = lift_manifest.digest();

    let kernel_names: Vec<String> = artifacts
        .verdict
        .kernel_details
        .iter()
        .map(|k| k.name.clone())
        .collect();
    let k_ok = artifacts.verdict.kernels_ok as u64;
    let k_total = artifacts.verdict.kernels_total as u64;

    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::LiftAdmission,
            behavior_id: Some(behavior_id),
            deploy_id: source_receipt.body.deploy_id,
            core_kernel_id: target_core_kernel_id,
            target_cone_id: artifacts.target_cone_id,
            target_modules: artifacts.target_modules.clone(),
            // Preserve verified source `checker_mode` verbatim (never launder `k1:<hex>` -> `"root"`).
            checker_mode: source_receipt.body.checker_mode.clone(),
            sandboxed: true,
            spec_digest: source_receipt.body.spec_digest,
            bin_digest: source_receipt.body.bin_digest,
            challenge_export_digest: Some(lift_ch_digest),
            proof_export_digest: Some(lift_sol_digest),
            solution_source_digest: Some(lift_manifest_digest),
            stdlib_digest: None,
            cost_bound: source_receipt.body.cost_bound,
            min_n: source_receipt.body.min_n,
            representative_n: source_receipt.body.representative_n,
            representative_cost: source_receipt.body.representative_cost,
            code_bytes: source_receipt.body.code_bytes,
            composition_style: source_receipt.body.composition_style,
            niche: source_receipt.body.niche,
            kernels_ok: k_ok,
            kernels_total: k_total,
            kernel_names,
        },
        ReceiptTelemetry::now(start.elapsed().as_millis() as u64),
    );

    let blobs: Vec<&[u8]> = vec![
        &artifacts.challenge_export,
        &artifacts.solution_export,
        solution_lean.as_bytes(),
    ];
    let outcome = cas
        .admit_verified_lift(
            &receipt,
            &lift_manifest,
            &blobs,
            format!(
                "lifted v2 receipt {source_receipt_id} (epoch {}) to epoch {target_core_kernel_id} via totalCorrect_lift",
                source_receipt.body.core_kernel_id
            ),
        )
        .map_err(ComparatorError::Cas)?;

    Ok(AdmittedLift {
        outcome,
        receipt,
        lift_manifest,
        verdict: artifacts.verdict,
    })
}
