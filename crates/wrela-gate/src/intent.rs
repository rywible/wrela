//! Intent & Consistency Engine Rust bridge (`probe`, `imply`, `lint-spec`).
//!
//! Invokes `tools/wrela_intent_solver.py` inside an ephemeral `.scratch/` directory managed
//! by `scratch::TempDirGuard` (guaranteeing ZERO leftover files on exit and strictly blocking
//! any overlap with pure-verified `.cas/`), and parses its structured JSON output cleanly.
//!
//! Explicitly excluded from `kernel_id` (`kernel_id.rs`) alongside `policy.rs` and `procgen.rs`
//! so Intent Engine heuristics never enter the TCB or invalidate verified proofs.

use std::fmt;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use crate::json::{JsonValue, parse_json};
use crate::scratch::TempDirGuard;

/// Default wall-clock timeout for a single `wrela_intent_solver.py` invocation.
pub const DEFAULT_INTENT_TIMEOUT: Duration = Duration::from_secs(60);

/// Maximum stdout/stderr bytes captured from the solver subprocess (8 MiB).
pub const MAX_INTENT_OUTPUT_BYTES: u64 = 8 * 1024 * 1024;

/// Relative path to the Z3-backed Intent Engine script inside the repository.
pub const INTENT_SOLVER_REL_PATH: &str = "tools/wrela_intent_solver.py";

/// Execution options for `run_probe`, `run_imply`, and `run_lint_spec`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntentOptions {
    /// Explicit `python3` executable path (defaults to `"python3"` on `PATH`).
    pub python_bin: Option<PathBuf>,
    /// Explicit `z3` executable path (forwarded via `--z3` if set).
    pub z3_bin: Option<PathBuf>,
    /// Override `.scratch/` root directory (defaults to `<repo_root>/.scratch`).
    pub scratch_root: Option<PathBuf>,
    /// Override `.cas/` root directory for overlap protection (defaults to `<repo_root>/.cas`).
    pub cas_root: Option<PathBuf>,
    /// Bounded `init`-reachability depth `k` for `lint-spec` (default: `8`).
    pub max_steps: u32,
    /// Include Lean 4 witness / `SpecImpossible` refutation scaffolds (`--emit-lean`).
    pub emit_lean: bool,
    /// Wall-clock timeout enforced on the solver subprocess.
    pub timeout: Duration,
}

impl Default for IntentOptions {
    fn default() -> Self {
        Self {
            python_bin: None,
            z3_bin: None,
            scratch_root: None,
            cas_root: None,
            max_steps: 8,
            emit_lean: false,
            timeout: DEFAULT_INTENT_TIMEOUT,
        }
    }
}

/// Error returned when invoking or parsing `tools/wrela_intent_solver.py`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntentError {
    MissingSolverScript { path: PathBuf },
    MissingSpecFile { path: PathBuf },
    ScratchError(String),
    SpawnFailed { message: String },
    Timeout { timeout_ms: u64 },
    SolverFailed { exit_code: Option<i32>, message: String },
    ParseError(String),
}

impl fmt::Display for IntentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingSolverScript { path } => {
                write!(f, "intent solver script not found at {}", path.display())
            }
            Self::MissingSpecFile { path } => {
                write!(f, "spec file not found at {}", path.display())
            }
            Self::ScratchError(msg) => write!(f, "ephemeral .scratch/ error: {msg}"),
            Self::SpawnFailed { message } => write!(f, "failed to spawn intent solver: {message}"),
            Self::Timeout { timeout_ms } => {
                write!(f, "intent solver timed out after {timeout_ms} ms")
            }
            Self::SolverFailed { exit_code, message } => write!(
                f,
                "intent solver exited with error (code={exit_code:?}): {message}"
            ),
            Self::ParseError(msg) => write!(f, "failed to parse intent solver JSON: {msg}"),
        }
    }
}

impl std::error::Error for IntentError {}

/// Evidence badge counts emitted across all Intent Engine modes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct BadgeCounts {
    pub proved: u64,
    pub assumed: u64,
    pub critic: u64,
}

/// Common structured metadata emitted by every `wrela_intent_solver.py --json` invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntentMeta {
    pub tool: String,
    pub mode: String,
    pub spec_path: String,
    pub spec_name: String,
    pub spec_kind: String,
    pub z3_version: String,
    pub z3_queries: u64,
    /// Solver elapsed wall time in hundredths of a millisecond (`1210.06 ms` -> `121_006`).
    pub elapsed_ms_hundredths: u64,
    pub scratch_cleaned: bool,
    pub badges: BadgeCounts,
    pub parse_warnings: Vec<String>,
}

/// Summary of an `[ASSUMED]` external service port contract detected in the spec.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternAssumptionSummary {
    pub badge: String,
    pub vocab: String,
    pub port: String,
    pub kind: String,
    pub label: String,
    pub assumption_count: usize,
}

/// Summary of a `[CRITIC]` empirical optimization/gate entry detected in `deploy`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CriticObjectiveSummary {
    pub badge: String,
    pub deploy: String,
    pub raw: JsonValue,
}

/// One certified adversarial finding emitted by `wrela probe`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbeFinding {
    pub badge: String,
    pub category: String,
    pub severity: String,
    pub target: String,
    pub certified: bool,
    pub scenario: String,
    pub suggested_fix: Option<String>,
    pub lean_witness_stub: Option<String>,
    pub witness: Option<JsonValue>,
}

/// One proved hardening guarantee confirmed by `wrela probe`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedGuarantee {
    pub badge: String,
    pub target: String,
    pub property: String,
}

/// Structured output of `run_probe` (`--mode probe --json`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbeReport {
    pub meta: IntentMeta,
    pub findings: Vec<ProbeFinding>,
    pub verified_guarantees: Vec<VerifiedGuarantee>,
    pub boundary_witnesses: Vec<JsonValue>,
    pub extern_assumptions: Vec<ExternAssumptionSummary>,
    pub critic_objectives: Vec<CriticObjectiveSummary>,
    pub raw: JsonValue,
}

/// One proved logical consequence emitted by `wrela imply`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplicationEntry {
    pub badge: String,
    pub target: String,
    pub category: String,
    pub statement: String,
}

/// One distributed topology feasibility check emitted by `wrela imply`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TopologyCheckEntry {
    pub badge: String,
    pub status: String,
    pub message: String,
}

/// One physically impossible requirement conflict detected by `wrela imply` (Z3 UNSAT).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImpossibilityEntry {
    pub badge: String,
    pub target: String,
    pub check: String,
    pub message: String,
    pub suggested_fix: Option<String>,
}

/// One guarantee cost price-tag emitted by `wrela imply`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CostBreakdownEntry {
    pub badge: String,
    pub guarantee: String,
    pub memory_bytes: u64,
    /// Latency delta in microseconds (`0.025 ms` -> `25` us, float-free exact integer).
    pub latency_delta_micros: i64,
    pub notes: Option<String>,
    pub raw: JsonValue,
}

/// Structured output of `run_imply` (`--mode imply --json`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplyReport {
    pub meta: IntentMeta,
    pub ok: bool,
    pub implications: Vec<ImplicationEntry>,
    pub topology_checks: Vec<TopologyCheckEntry>,
    pub impossibilities: Vec<ImpossibilityEntry>,
    pub cost_breakdown: Vec<CostBreakdownEntry>,
    pub extern_assumptions: Vec<ExternAssumptionSummary>,
    pub critic_objectives: Vec<CriticObjectiveSummary>,
    pub raw: JsonValue,
}

/// One conflicting clause inside a minimal Z3 unsat core.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreClause {
    pub id: String,
    pub line: u64,
    pub raw: String,
}

/// One minimal Z3 unsat core (`SpecImpossible`) emitted by `wrela lint-spec`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsatCoreEntry {
    pub badge: String,
    pub target: String,
    pub kind: String,
    pub reason: String,
    pub core_clauses: Vec<CoreClause>,
    pub lean_refutation_scaffold: Option<String>,
}

/// One handler `init`-reachability status entry emitted by `wrela lint-spec`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReachabilityEntry {
    pub badge: String,
    pub machine: String,
    pub handler: String,
    pub cmd_id: u64,
    pub status: String,
    pub steps_from_init: Option<u64>,
    pub certified: bool,
    pub inductively_proved_unreachable: bool,
    pub lean_witness_stub: Option<String>,
}

/// One unreachable Garden-of-Eden handler entry emitted by `wrela lint-spec`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GardenOfEdenEntry {
    pub badge: String,
    pub machine: String,
    pub handler: String,
    pub cmd_id: u64,
    pub line: u64,
    pub bounded_depth_checked: u64,
    pub inductively_proved_unreachable: bool,
    pub inductive_invariant: Option<String>,
    pub reason: String,
    pub lean_refutation_scaffold: Option<String>,
}

/// One anti-vacuity issue emitted by `wrela lint-spec`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VacuityIssueEntry {
    pub badge: String,
    pub target: String,
    pub reason: String,
}

/// One Lean 4 witness or `SpecImpossible` refutation scaffold emitted with `--emit-lean`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanStubEntry {
    pub target: String,
    pub kind: String,
    pub lean: String,
}

/// Structured output of `run_lint_spec` (`--mode lint --json`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LintSpecReport {
    pub meta: IntentMeta,
    pub ok: bool,
    pub unsat_cores: Vec<UnsatCoreEntry>,
    pub reachability: Vec<ReachabilityEntry>,
    pub garden_of_eden: Vec<GardenOfEdenEntry>,
    pub vacuity_issues: Vec<VacuityIssueEntry>,
    pub lean_stubs: Vec<LeanStubEntry>,
    pub extern_assumptions: Vec<ExternAssumptionSummary>,
    pub critic_objectives: Vec<CriticObjectiveSummary>,
    pub raw: JsonValue,
}

/// Runs `tools/wrela_intent_solver.py --mode probe --json` inside an ephemeral `.scratch/`
/// directory (cleaned unconditionally via `TempDirGuard`) and returns the typed `ProbeReport`.
pub fn run_probe(
    repo_root: &Path,
    spec_path: &Path,
    opts: &IntentOptions,
) -> Result<ProbeReport, IntentError> {
    let raw = invoke_intent_solver(repo_root, "probe", spec_path, opts)?;
    parse_probe_report(raw)
}

/// Runs `tools/wrela_intent_solver.py --mode imply --json` inside an ephemeral `.scratch/`
/// directory (cleaned unconditionally via `TempDirGuard`) and returns the typed `ImplyReport`.
pub fn run_imply(
    repo_root: &Path,
    spec_path: &Path,
    opts: &IntentOptions,
) -> Result<ImplyReport, IntentError> {
    let raw = invoke_intent_solver(repo_root, "imply", spec_path, opts)?;
    parse_imply_report(raw)
}

/// Runs `tools/wrela_intent_solver.py --mode lint --json` inside an ephemeral `.scratch/`
/// directory (cleaned unconditionally via `TempDirGuard`) and returns the typed `LintSpecReport`.
pub fn run_lint_spec(
    repo_root: &Path,
    spec_path: &Path,
    opts: &IntentOptions,
) -> Result<LintSpecReport, IntentError> {
    let raw = invoke_intent_solver(repo_root, "lint", spec_path, opts)?;
    parse_lint_spec_report(raw)
}

/// Parses raw JSON emitted by `wrela_intent_solver.py --json` into a `JsonValue`, cleanly
/// preserving any decimal/scientific numbers (such as `elapsed_ms` or `latency_delta_ms`)
/// and arbitrary-precision Python integers outside `i64`/`u64` range as quoted strings so the
/// strict integer-only TCB `crate::json::parse_json` remains untouched.
pub fn parse_intent_json(raw: &str) -> Result<JsonValue, IntentError> {
    let normalized = normalize_non_integer_json_numbers(raw);
    parse_json(&normalized).map_err(|e| IntentError::ParseError(e.to_string()))
}

fn invoke_intent_solver(
    repo_root: &Path,
    mode: &str,
    spec_path: &Path,
    opts: &IntentOptions,
) -> Result<JsonValue, IntentError> {
    let solver_script = repo_root.join(INTENT_SOLVER_REL_PATH);
    if !solver_script.is_file() {
        return Err(IntentError::MissingSolverScript {
            path: solver_script,
        });
    }
    let resolved_spec = if spec_path.is_absolute() {
        spec_path.to_path_buf()
    } else {
        repo_root.join(spec_path)
    };
    if !resolved_spec.is_file() {
        return Err(IntentError::MissingSpecFile {
            path: resolved_spec,
        });
    }

    let scratch_root = opts
        .scratch_root
        .clone()
        .unwrap_or_else(|| repo_root.join(".scratch"));
    let cas_root = opts
        .cas_root
        .clone()
        .unwrap_or_else(|| repo_root.join(".cas"));

    // Ephemeral `.scratch/` staging directory guaranteed to be deleted on drop (and prunes
    // `.scratch/` itself if empty), rejecting any overlap with pure-verified `.cas/`.
    let scratch_guard = TempDirGuard::create_in_scratch(&scratch_root, "intent_bridge", &cas_root)
        .map_err(IntentError::ScratchError)?;

    let python_exe = opts
        .python_bin
        .as_deref()
        .unwrap_or_else(|| Path::new("python3"));
    let mut cmd = Command::new(python_exe);
    cmd.arg(&solver_script)
        .arg("--mode")
        .arg(mode)
        .arg(&resolved_spec)
        .arg("--json")
        .arg("--scratch-dir")
        .arg(scratch_guard.path())
        .arg("--max-steps")
        .arg(opts.max_steps.to_string());
    if opts.emit_lean {
        cmd.arg("--emit-lean");
    }
    if let Some(ref z3_bin) = opts.z3_bin {
        cmd.arg("--z3").arg(z3_bin);
    }

    let mut child = cmd
        .current_dir(repo_root)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| IntentError::SpawnFailed {
            message: format!("failed to spawn '{}': {e}", python_exe.display()),
        })?;

    let stdout_pipe = child.stdout.take().ok_or_else(|| IntentError::SpawnFailed {
        message: "missing stdout pipe".to_string(),
    })?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| IntentError::SpawnFailed {
        message: "missing stderr pipe".to_string(),
    })?;

    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe
            .take(MAX_INTENT_OUTPUT_BYTES)
            .read_to_end(&mut buf);
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe
            .take(MAX_INTENT_OUTPUT_BYTES)
            .read_to_end(&mut buf);
        buf
    });

    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if start.elapsed() >= opts.timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(IntentError::Timeout {
                        timeout_ms: opts.timeout.as_millis() as u64,
                    });
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(IntentError::SpawnFailed {
                    message: format!("error waiting on intent solver: {e}"),
                });
            }
        }
    };

    let stdout_bytes = out_handle.join().unwrap_or_default();
    let stderr_bytes = err_handle.join().unwrap_or_default();
    // Explicitly drop `scratch_guard` before returning so `.scratch/` is clean before caller resumes.
    drop(scratch_guard);

    let stdout = String::from_utf8_lossy(&stdout_bytes);
    let stderr = String::from_utf8_lossy(&stderr_bytes);
    let code = status.code();

    // `wrela_intent_solver.py` returns 0 when `ok == true` and 1 when `ok == false`
    // (e.g., unsat core, garden-of-eden, or impossible topology), while emitting full JSON.
    // Exit code 2 or non-JSON output indicates a real invocation/CLI failure.
    if !matches!(code, Some(0) | Some(1)) || stdout.trim().is_empty() {
        let detail = if !stderr.trim().is_empty() {
            stderr.trim().to_string()
        } else {
            stdout.trim().to_string()
        };
        return Err(IntentError::SolverFailed {
            exit_code: code,
            message: detail,
        });
    }

    let val = parse_intent_json(&stdout)?;
    if let Some(err_msg) = val.get("error").and_then(JsonValue::as_str) {
        return Err(IntentError::SolverFailed {
            exit_code: code,
            message: err_msg.to_string(),
        });
    }
    Ok(val)
}

/// String-aware JSON preprocessor that quotes only unquoted JSON numbers that contain a
/// decimal point / exponent (e.g. `1210.06`, `-0.015`, `1e-5`) OR overflow `i64`/`u64`.
/// String literals (`"..."`) are copied byte-for-byte verbatim.
fn normalize_non_integer_json_numbers(input: &str) -> String {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len + 64);
    let mut i = 0usize;

    while i < len {
        let b = bytes[i];
        if b == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&input[start..i]);
            continue;
        }

        if b == b'-' || b.is_ascii_digit() {
            let start = i;
            let negative = b == b'-';
            if negative {
                i += 1;
            }
            while i < len && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let mut has_frac_or_exp = false;
            if i < len && bytes[i] == b'.' {
                has_frac_or_exp = true;
                i += 1;
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            if i < len && matches!(bytes[i], b'e' | b'E') {
                has_frac_or_exp = true;
                i += 1;
                if i < len && matches!(bytes[i], b'+' | b'-') {
                    i += 1;
                }
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            let slice = &input[start..i];
            let needs_quote = if has_frac_or_exp {
                true
            } else if negative {
                slice.parse::<i64>().is_err()
            } else {
                slice.parse::<u64>().is_err()
            };
            if needs_quote {
                out.push('"');
                out.push_str(slice);
                out.push('"');
            } else {
                out.push_str(slice);
            }
            continue;
        }

        let ch = input[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Float-free decimal string/integer parser converting a JSON value into an exact integer
/// scaled by `10^frac_digits` (e.g., `frac_digits = 2` turns `"1210.06"` into `121_006`).
fn parse_scaled_decimal_i64(val: Option<&JsonValue>, frac_digits: u32) -> i64 {
    let Some(v) = val else {
        return 0;
    };
    let mult = 10i128.pow(frac_digits);
    match v {
        JsonValue::Uint(u) => i64::try_from((*u as i128).saturating_mul(mult)).unwrap_or(i64::MAX),
        JsonValue::Int(n) => i64::try_from((*n as i128).saturating_mul(mult)).unwrap_or(0),
        JsonValue::Str(s) => {
            let trimmed = s.trim();
            if trimmed.is_empty() {
                return 0;
            }
            let (neg, rest) = match trimmed.strip_prefix('-') {
                Some(r) => (true, r),
                None => (false, trimmed.strip_prefix('+').unwrap_or(trimmed)),
            };
            // Drop any scientific exponent if present by returning 0 safely (intent solver emits fixed decimals).
            if rest.contains('e') || rest.contains('E') {
                return 0;
            }
            let (int_part, frac_part) = match rest.split_once('.') {
                Some((a, b)) => (a, b),
                None => (rest, ""),
            };
            let whole = int_part.parse::<i128>().unwrap_or(0);
            let mut frac_acc: i128 = 0;
            let mut digits_taken = 0u32;
            for ch in frac_part.chars() {
                if digits_taken >= frac_digits {
                    break;
                }
                if let Some(d) = ch.to_digit(10) {
                    frac_acc = frac_acc * 10 + (d as i128);
                    digits_taken += 1;
                } else {
                    break;
                }
            }
            while digits_taken < frac_digits {
                frac_acc *= 10;
                digits_taken += 1;
            }
            let combined = whole.saturating_mul(mult).saturating_add(frac_acc);
            let signed = if neg { -combined } else { combined };
            i64::try_from(signed).unwrap_or(if neg { i64::MIN } else { i64::MAX })
        }
        _ => 0,
    }
}

fn opt_str(val: &JsonValue, key: &str) -> Option<String> {
    val.get(key).and_then(JsonValue::as_str).map(ToString::to_string)
}

fn str_or_empty(val: &JsonValue, key: &str) -> String {
    opt_str(val, key).unwrap_or_default()
}

fn parse_meta(root: &JsonValue) -> Result<IntentMeta, IntentError> {
    let tool = root
        .req_str("tool")
        .map_err(IntentError::ParseError)?
        .to_string();
    let mode = root
        .req_str("mode")
        .map_err(IntentError::ParseError)?
        .to_string();
    let spec_path = root
        .req_str("spec_path")
        .map_err(IntentError::ParseError)?
        .to_string();
    let spec_name = str_or_empty(root, "spec_name");
    let spec_kind = str_or_empty(root, "spec_kind");
    let z3_version = str_or_empty(root, "z3_version");
    let z3_queries = root.get("z3_queries").and_then(JsonValue::as_u64).unwrap_or(0);
    let elapsed_ms_hundredths =
        u64::try_from(parse_scaled_decimal_i64(root.get("elapsed_ms"), 2).max(0)).unwrap_or(0);
    let scratch_cleaned = root
        .get("scratch_cleaned")
        .and_then(JsonValue::as_bool)
        .unwrap_or(false);

    let badges = match root.get("badges") {
        Some(b) => BadgeCounts {
            proved: b.get("proved").and_then(JsonValue::as_u64).unwrap_or(0),
            assumed: b.get("assumed").and_then(JsonValue::as_u64).unwrap_or(0),
            critic: b.get("critic").and_then(JsonValue::as_u64).unwrap_or(0),
        },
        None => BadgeCounts::default(),
    };

    let parse_warnings = root
        .get("parse_warnings")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(JsonValue::as_str)
                .map(ToString::to_string)
                .collect()
        })
        .unwrap_or_default();

    Ok(IntentMeta {
        tool,
        mode,
        spec_path,
        spec_name,
        spec_kind,
        z3_version,
        z3_queries,
        elapsed_ms_hundredths,
        scratch_cleaned,
        badges,
        parse_warnings,
    })
}

fn parse_externs(root: &JsonValue) -> Vec<ExternAssumptionSummary> {
    root.get("extern_assumptions")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|item| ExternAssumptionSummary {
                    badge: str_or_empty(item, "badge"),
                    vocab: str_or_empty(item, "vocab"),
                    port: str_or_empty(item, "port"),
                    kind: str_or_empty(item, "kind"),
                    label: str_or_empty(item, "label"),
                    assumption_count: item
                        .get("assumptions")
                        .and_then(JsonValue::as_array)
                        .map(|a| a.len())
                        .unwrap_or(0),
                })
                .collect()
        })
        .unwrap_or_default()
}

fn parse_critics(root: &JsonValue) -> Vec<CriticObjectiveSummary> {
    root.get("critic_objectives")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|item| CriticObjectiveSummary {
                    badge: str_or_empty(item, "badge"),
                    deploy: str_or_empty(item, "deploy"),
                    raw: item.clone(),
                })
                .collect()
        })
        .unwrap_or_default()
}

fn parse_probe_report(raw: JsonValue) -> Result<ProbeReport, IntentError> {
    let meta = parse_meta(&raw)?;
    if meta.mode != "probe" {
        return Err(IntentError::ParseError(format!(
            "expected mode 'probe', got '{}'",
            meta.mode
        )));
    }
    let findings = raw
        .get("findings")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|f| ProbeFinding {
                    badge: str_or_empty(f, "badge"),
                    category: str_or_empty(f, "category"),
                    severity: str_or_empty(f, "severity"),
                    target: str_or_empty(f, "target"),
                    certified: f.get("certified").and_then(JsonValue::as_bool).unwrap_or(false),
                    scenario: str_or_empty(f, "scenario"),
                    suggested_fix: opt_str(f, "suggested_fix"),
                    lean_witness_stub: opt_str(f, "lean_witness_stub"),
                    witness: f.get("witness").cloned(),
                })
                .collect()
        })
        .unwrap_or_default();

    let verified_guarantees = raw
        .get("verified_guarantees")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|g| VerifiedGuarantee {
                    badge: str_or_empty(g, "badge"),
                    target: str_or_empty(g, "target"),
                    property: str_or_empty(g, "property"),
                })
                .collect()
        })
        .unwrap_or_default();

    let boundary_witnesses = raw
        .get("boundary_witnesses")
        .and_then(JsonValue::as_array)
        .map(|arr| arr.to_vec())
        .unwrap_or_default();

    let extern_assumptions = parse_externs(&raw);
    let critic_objectives = parse_critics(&raw);

    Ok(ProbeReport {
        meta,
        findings,
        verified_guarantees,
        boundary_witnesses,
        extern_assumptions,
        critic_objectives,
        raw,
    })
}

fn parse_imply_report(raw: JsonValue) -> Result<ImplyReport, IntentError> {
    let meta = parse_meta(&raw)?;
    if meta.mode != "imply" {
        return Err(IntentError::ParseError(format!(
            "expected mode 'imply', got '{}'",
            meta.mode
        )));
    }
    let ok = raw.get("ok").and_then(JsonValue::as_bool).unwrap_or(true);

    let implications = raw
        .get("implications")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|im| ImplicationEntry {
                    badge: str_or_empty(im, "badge"),
                    target: str_or_empty(im, "target"),
                    category: str_or_empty(im, "category"),
                    statement: str_or_empty(im, "statement"),
                })
                .collect()
        })
        .unwrap_or_default();

    let topology_checks = raw
        .get("topology_checks")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|tc| TopologyCheckEntry {
                    badge: str_or_empty(tc, "badge"),
                    status: str_or_empty(tc, "status"),
                    message: str_or_empty(tc, "message"),
                })
                .collect()
        })
        .unwrap_or_default();

    let impossibilities = raw
        .get("impossibilities")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|imp| ImpossibilityEntry {
                    badge: str_or_empty(imp, "badge"),
                    target: str_or_empty(imp, "target"),
                    check: str_or_empty(imp, "check"),
                    message: str_or_empty(imp, "message"),
                    suggested_fix: opt_str(imp, "suggested_fix"),
                })
                .collect()
        })
        .unwrap_or_default();

    let cost_breakdown = raw
        .get("cost_breakdown")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|cb| CostBreakdownEntry {
                    badge: str_or_empty(cb, "badge"),
                    guarantee: str_or_empty(cb, "guarantee"),
                    memory_bytes: cb
                        .get("memory_bytes")
                        .and_then(JsonValue::as_u64)
                        .unwrap_or(0),
                    latency_delta_micros: parse_scaled_decimal_i64(cb.get("latency_delta_ms"), 3),
                    notes: opt_str(cb, "notes"),
                    raw: cb.clone(),
                })
                .collect()
        })
        .unwrap_or_default();

    let extern_assumptions = parse_externs(&raw);
    let critic_objectives = parse_critics(&raw);

    Ok(ImplyReport {
        meta,
        ok,
        implications,
        topology_checks,
        impossibilities,
        cost_breakdown,
        extern_assumptions,
        critic_objectives,
        raw,
    })
}

fn parse_lint_spec_report(raw: JsonValue) -> Result<LintSpecReport, IntentError> {
    let meta = parse_meta(&raw)?;
    if meta.mode != "lint" {
        return Err(IntentError::ParseError(format!(
            "expected mode 'lint', got '{}'",
            meta.mode
        )));
    }
    let ok = raw.get("ok").and_then(JsonValue::as_bool).unwrap_or(true);

    let unsat_cores = raw
        .get("unsat_cores")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|uc| {
                    let core_clauses = uc
                        .get("core_clauses")
                        .and_then(JsonValue::as_array)
                        .map(|clauses| {
                            clauses
                                .iter()
                                .map(|cl| CoreClause {
                                    id: str_or_empty(cl, "id"),
                                    line: cl.get("line").and_then(JsonValue::as_u64).unwrap_or(0),
                                    raw: str_or_empty(cl, "raw"),
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    UnsatCoreEntry {
                        badge: str_or_empty(uc, "badge"),
                        target: str_or_empty(uc, "target"),
                        kind: str_or_empty(uc, "kind"),
                        reason: str_or_empty(uc, "reason"),
                        core_clauses,
                        lean_refutation_scaffold: opt_str(uc, "lean_refutation_scaffold"),
                    }
                })
                .collect()
        })
        .unwrap_or_default();

    let reachability = raw
        .get("reachability")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|rr| ReachabilityEntry {
                    badge: str_or_empty(rr, "badge"),
                    machine: str_or_empty(rr, "machine"),
                    handler: str_or_empty(rr, "handler"),
                    cmd_id: rr.get("cmd_id").and_then(JsonValue::as_u64).unwrap_or(0),
                    status: str_or_empty(rr, "status"),
                    steps_from_init: rr.get("steps_from_init").and_then(JsonValue::as_u64),
                    certified: rr
                        .get("certified")
                        .and_then(JsonValue::as_bool)
                        .unwrap_or(false),
                    inductively_proved_unreachable: rr
                        .get("inductively_proved_unreachable")
                        .and_then(JsonValue::as_bool)
                        .unwrap_or(false),
                    lean_witness_stub: opt_str(rr, "lean_witness_stub"),
                })
                .collect()
        })
        .unwrap_or_default();

    let garden_of_eden = raw
        .get("garden_of_eden")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|ge| GardenOfEdenEntry {
                    badge: str_or_empty(ge, "badge"),
                    machine: str_or_empty(ge, "machine"),
                    handler: str_or_empty(ge, "handler"),
                    cmd_id: ge.get("cmd_id").and_then(JsonValue::as_u64).unwrap_or(0),
                    line: ge.get("line").and_then(JsonValue::as_u64).unwrap_or(0),
                    bounded_depth_checked: ge
                        .get("bounded_depth_checked")
                        .and_then(JsonValue::as_u64)
                        .unwrap_or(0),
                    inductively_proved_unreachable: ge
                        .get("inductively_proved_unreachable")
                        .and_then(JsonValue::as_bool)
                        .unwrap_or(false),
                    inductive_invariant: opt_str(ge, "inductive_invariant"),
                    reason: str_or_empty(ge, "reason"),
                    lean_refutation_scaffold: opt_str(ge, "lean_refutation_scaffold"),
                })
                .collect()
        })
        .unwrap_or_default();

    let vacuity_issues = raw
        .get("vacuity_issues")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|vi| VacuityIssueEntry {
                    badge: str_or_empty(vi, "badge"),
                    target: str_or_empty(vi, "target"),
                    reason: str_or_empty(vi, "reason"),
                })
                .collect()
        })
        .unwrap_or_default();

    let lean_stubs = raw
        .get("lean_stubs")
        .and_then(JsonValue::as_array)
        .map(|arr| {
            arr.iter()
                .map(|st| LeanStubEntry {
                    target: str_or_empty(st, "target"),
                    kind: str_or_empty(st, "kind"),
                    lean: str_or_empty(st, "lean"),
                })
                .collect()
        })
        .unwrap_or_default();

    let extern_assumptions = parse_externs(&raw);
    let critic_objectives = parse_critics(&raw);

    Ok(LintSpecReport {
        meta,
        ok,
        unsat_cores,
        reachability,
        garden_of_eden,
        vacuity_issues,
        lean_stubs,
        extern_assumptions,
        critic_objectives,
        raw,
    })
}
