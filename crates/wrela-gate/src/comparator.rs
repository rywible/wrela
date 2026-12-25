//! Six-kernel Lean `--paranoid` comparator bouncer, cone-filtered `leanexport` driver,
//! fast `try-proof` feedback runner, and Stage-2 `CheckerMode` (`CheckerSound`) support.

use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_spec::{
    CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, Digest, LEAN_SPECIAL_CONSTS, LinearCostBound,
    MAX_PROGRAM_WORDS, PERMITTED_AXIOMS,
};

use crate::cas::{CasError, CasStore};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::KernelId;

/// Minimum number of independent proof kernels required for `--paranoid` admission.
pub const MIN_PARANOID_KERNELS: usize = 6;

/// Definition hole names for Stage-2 `CheckerSound` challenge files.
pub const CHECKER_DEF_NAMES: &[&str] = &["checkerWords", "checkerCostBound"];

/// Theorem names for Stage-2 `CheckerSound` challenge files.
pub const CHECKER_THEOREM_NAMES: &[&str] = &[
    "checker_words_exact",
    "checker_cost_exact",
    "checker_sound",
];

static TEMP_COMP_SEQ: AtomicU64 = AtomicU64::new(0);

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

/// Emits a `Challenge.lean` file for Stage-2 verified checker admission (`wrela admit-checker`)
/// referencing `Wrela.Constitution.CheckerSound`.
pub fn emit_checker_challenge_lean(
    k1_words: &[u32],
    cost: &LinearCostBound,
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
    let words_list = k1_words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();
    Ok(format!(
        "import Wrela.Constitution.Bridge\n\n\
def checkerWords : List (BitVec 32) := sorry\n\n\
def checkerCostBound : Wrela.Constitution.LinearCostBound := sorry\n\n\
theorem checker_words_exact :\n\
    checkerWords = [{words_list}] := sorry\n\n\
theorem checker_cost_exact :\n\
    checkerCostBound = {cost_literal} := sorry\n\n\
theorem checker_sound :\n\
    Wrela.Constitution.CheckerSound checkerWords checkerCostBound := sorry\n"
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

/// Strictly parses a `lake comparator --paranoid --json` stdout payload into `ComparatorVerdict`.
///
/// Rejects unless `judgement == "accepted"`, `sandboxed == true`, `kernels_total >= 6`,
/// `kernels_ok == kernels_total`, and no pipeline stage failed.
pub fn parse_comparator_report(json_str: &str) -> Result<ComparatorVerdict, ComparatorError> {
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

    // Collect declared definitions & theorems from `report.config` if present.
    let mut decls = Vec::new();
    if let Some(cfg) = report.get("config") {
        for key in ["definition_names", "theorem_names"] {
            if let Some(arr) = cfg.get(key).and_then(JsonValue::as_array) {
                for item in arr {
                    if let Some(name) = item.as_str() {
                        decls.push(name.to_string());
                    }
                }
            }
        }
    }

    // Inspect ordered pipeline stages for the first failure.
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

    // Parse all kernel reports deterministically (sorted by kernel name).
    let mut kernel_details = Vec::new();
    if let Some(kr_val) = report.get("kernel_reports")
        && !matches!(kr_val, JsonValue::Null)
    {
        let entries = kr_val.as_object().ok_or_else(|| {
            ComparatorError::MalformedReport("report.kernel_reports must be an object".to_string())
        })?;
        let mut sorted: Vec<&(String, JsonValue)> = entries.iter().collect();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));

        for (name, detail) in sorted {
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

    let mut accepted = raw_judgement == "accepted"
        && sandboxed
        && failure_stage.is_none()
        && kernels_total >= MIN_PARANOID_KERNELS
        && kernels_ok == kernels_total;

    if !sandboxed {
        accepted = false;
        if failure_stage.is_none() {
            failure_stage = Some("sandbox".to_string());
            failure_reason = Some("comparator executed without bwrap sandbox".to_string());
        }
    } else if failure_stage.is_none() && (kernels_total < MIN_PARANOID_KERNELS || kernels_ok != kernels_total) {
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
        let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_{prefix}_{}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).map_err(|e| ComparatorError::Io {
            path: Some(dir.clone()),
            message: e.to_string(),
        })?;
        Ok(Self { dir })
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

/// Collects `.lean` stdlib source files from a file path or directory (sorted deterministically).
pub fn collect_stdlib_sources(path: &Path) -> Result<Vec<(String, Vec<u8>)>, ComparatorError> {
    if path.is_file() {
        let name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| {
                ComparatorError::InvalidInput(format!("invalid stdlib path {}", path.display()))
            })?
            .to_string();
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
                    .unwrap_or("Stdlib")
                    .to_string();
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

fn compile_lean_module(
    repo_root: &Path,
    work_dir: &Path,
    module_name: &str,
    lean_file: &Path,
) -> Result<PathBuf, ComparatorError> {
    let olean_path = work_dir.join(format!("{module_name}.olean"));
    let output = Command::new("lake")
        .args([
            "env",
            "sh",
            "-c",
            "LEAN_PATH=\"$1:$LEAN_PATH\" exec lean -o \"$2\" \"$3\"",
            "_",
        ])
        .arg(work_dir)
        .arg(&olean_path)
        .arg(lean_file)
        .current_dir(repo_root)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: Some(lean_file.to_path_buf()),
            message: format!("failed to invoke `lake env lean`: {e}"),
        })?;

    if !output.status.success() {
        let mut msg = String::from_utf8_lossy(&output.stderr).into_owned();
        let stdout = String::from_utf8_lossy(&output.stdout);
        if !stdout.trim().is_empty() {
            if !msg.is_empty() {
                msg.push('\n');
            }
            msg.push_str(&stdout);
        }
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("compile {module_name}"),
            stderr: msg,
        });
    }
    Ok(olean_path)
}

fn export_lean_module(
    repo_root: &Path,
    work_dir: &Path,
    module_name: &str,
    def_names: &[&str],
    theorem_names: &[&str],
) -> Result<Vec<u8>, ComparatorError> {
    let mut cmd = Command::new("lake");
    cmd.args([
        "env",
        "sh",
        "-c",
        "LEAN_PATH=\"$1:$LEAN_PATH\" shift; mod=\"$1\"; shift; exec leanexport \"$mod\" -- \"$@\"",
        "_",
    ]);
    cmd.arg(work_dir);
    cmd.arg(module_name);
    for &c in LEAN_SPECIAL_CONSTS {
        cmd.arg(c);
    }
    for &d in def_names {
        cmd.arg(d);
    }
    for &t in theorem_names {
        cmd.arg(t);
    }
    cmd.current_dir(repo_root);

    let output = cmd.output().map_err(|e| ComparatorError::Io {
        path: None,
        message: format!("failed to invoke `lake env leanexport`: {e}"),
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

/// Output of full 6-kernel paranoid verification (exports + strict verdict).
#[derive(Debug, Clone)]
pub struct VerificationArtifacts {
    pub challenge_export: Vec<u8>,
    pub solution_export: Vec<u8>,
    pub verdict: ComparatorVerdict,
}

/// Compiles `Challenge.lean` (and optional `Solution.lean` + stdlib modules) into cone-filtered
/// NDJSON exports inside an isolated temp workspace without mutating `<repo_root>/.lake`, then
/// runs `lake comparator --paranoid --json --from-export` in a clean sandboxed directory.
pub fn verify_challenge_and_solution(
    repo_root: &Path,
    challenge_lean: &str,
    solution_lean: Option<&str>,
    precomputed_solution_export: Option<&[u8]>,
    stdlib_modules: &[(String, Vec<u8>)],
    def_names: &[&str],
    theorem_names: &[&str],
) -> Result<VerificationArtifacts, ComparatorError> {
    let build_ws = TempWorkspace::create("export")?;

    // Compile any provided stdlib modules into the isolated temp workspace first.
    for (mod_name, src_bytes) in stdlib_modules {
        let p = build_ws.path().join(format!("{mod_name}.lean"));
        fs::write(&p, src_bytes).map_err(|e| ComparatorError::Io {
            path: Some(p.clone()),
            message: e.to_string(),
        })?;
        compile_lean_module(repo_root, build_ws.path(), mod_name, &p)?;
    }

    // Compile and export Challenge.lean
    let ch_lean_path = build_ws.path().join("Challenge.lean");
    fs::write(&ch_lean_path, challenge_lean).map_err(|e| ComparatorError::Io {
        path: Some(ch_lean_path.clone()),
        message: e.to_string(),
    })?;
    compile_lean_module(repo_root, build_ws.path(), "Challenge", &ch_lean_path)?;
    let challenge_export = export_lean_module(
        repo_root,
        build_ws.path(),
        "Challenge",
        def_names,
        theorem_names,
    )?;

    // Compile and export Solution.lean (or use pre-exported NDJSON)
    let solution_export = match (solution_lean, precomputed_solution_export) {
        (_, Some(exp)) => exp.to_vec(),
        (Some(sol_src), None) => {
            let sol_lean_path = build_ws.path().join("Solution.lean");
            fs::write(&sol_lean_path, sol_src).map_err(|e| ComparatorError::Io {
                path: Some(sol_lean_path.clone()),
                message: e.to_string(),
            })?;
            compile_lean_module(repo_root, build_ws.path(), "Solution", &sol_lean_path)?;
            export_lean_module(
                repo_root,
                build_ws.path(),
                "Solution",
                def_names,
                theorem_names,
            )?
        }
        (None, None) => {
            return Err(ComparatorError::InvalidInput(
                "must provide either --solution-lean or --solution-export".to_string(),
            ));
        }
    };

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

    let output = Command::new("lake")
        .args(["comparator", "--paranoid", "--json", "--config"])
        .arg(&cfg_path)
        .arg("--challenge-from-export")
        .arg(&ch_exp_path)
        .arg("--solution-from-export")
        .arg(&sol_exp_path)
        .current_dir(comp_dir)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: None,
            message: format!("failed to invoke `lake comparator`: {e}"),
        })?;

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    if output.status.code() == Some(2) && stdout.trim().is_empty() {
        return Err(ComparatorError::MalformedReport(format!(
            "lake comparator could not start (exit code 2): {stderr}"
        )));
    }
    parse_comparator_report(&stdout)
}

/// Fast single-kernel Lean elaboration feedback (`wrela try-proof`) without running all 6 kernels.
pub fn run_try_proof(
    repo_root: &Path,
    challenge_lean: &str,
    solution_lean: &str,
    stdlib_modules: &[(String, Vec<u8>)],
) -> Result<TryProofReport, ComparatorError> {
    let ws = TempWorkspace::create("tryproof")?;
    for (mod_name, src_bytes) in stdlib_modules {
        let p = ws.path().join(format!("{mod_name}.lean"));
        fs::write(&p, src_bytes).map_err(|e| ComparatorError::Io {
            path: Some(p.clone()),
            message: e.to_string(),
        })?;
        compile_lean_module(repo_root, ws.path(), mod_name, &p)?;
    }

    let ch_path = ws.path().join("Challenge.lean");
    let sol_path = ws.path().join("Solution.lean");
    fs::write(&ch_path, challenge_lean).map_err(|e| ComparatorError::Io {
        path: Some(ch_path.clone()),
        message: e.to_string(),
    })?;
    fs::write(&sol_path, solution_lean).map_err(|e| ComparatorError::Io {
        path: Some(sol_path.clone()),
        message: e.to_string(),
    })?;

    // Elaborate Solution.lean and verify it compiles cleanly against Wrela + stdlib.
    let output = Command::new("lake")
        .args([
            "env",
            "sh",
            "-c",
            "LEAN_PATH=\"$1:$LEAN_PATH\" exec lean \"$2\"",
            "_",
        ])
        .arg(ws.path())
        .arg(&sol_path)
        .current_dir(repo_root)
        .output()
        .map_err(|e| ComparatorError::Io {
            path: Some(sol_path),
            message: format!("failed to invoke `lake env lean`: {e}"),
        })?;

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
    use crate::policy::classify_rv64_niche;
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
    fn emits_stage2_checker_challenge_and_verifies_k1_slot() {
        let k1_words = [0x0000_0513u32, 0x0000_8067u32];
        let cost = LinearCostBound {
            alu_per_n: 2,
            alu_const: 10,
            ..LinearCostBound::default()
        };
        let lean = emit_checker_challenge_lean(&k1_words, &cost).unwrap();
        assert!(lean.contains("Wrela.Constitution.CheckerSound checkerWords checkerCostBound"));
        assert!(lean.contains("0x00000513#32, 0x00008067#32"));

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

        cas.ensure_verified_layout().unwrap();
        let stored_bin = cas.put_verified_object(&bin_bytes).unwrap();
        assert_eq!(stored_bin, bin_digest);
        let receipt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 1,
                kind: ReceiptKind::CheckerAdmission,
                behavior_id: None,
                deploy_id: None,
                kernel_id: kid,
                checker_mode: "root".to_string(),
                spec_digest: None,
                bin_digest,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: cost,
                representative_n: 1,
                representative_cost: CostVec {
                    alu: 12,
                    mem: 0,
                    branch: 0,
                    mul_div: 0,
                },
                code_bytes: bin_bytes.len() as u64,
                niche: classify_rv64_niche(&k1_words, false),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: ALL_SIX_OK.iter().map(|k| k.0.to_string()).collect(),
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_checker(&receipt).unwrap();

        assert!(verify_checker_mode(&CheckerMode::VerifiedK1(bin_digest), &cas, kid).is_ok());
        let other_kid = KernelId::new(sha256(b"k_v2"));
        assert!(verify_checker_mode(&CheckerMode::VerifiedK1(bin_digest), &cas, other_kid).is_err());

        let _ = fs::remove_dir_all(&cas_dir);
    }
}
