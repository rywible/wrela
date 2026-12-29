//! Private Tier 0A six-kernel Lean `--paranoid` comparator bouncer, HMAC-authenticated
//! cone-only `.olean` manager, `bwrap` sandboxed `leanexport` driver, and `try-proof` checker.

use crate::challenge::{LEAN_SPECIAL_CONSTS, PERMITTED_AXIOMS};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::{OsStr, OsString};
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};
use std::{fmt, thread};
use wrela_admit::canon_roundtrip::{CanonBehavior, CanonDeploy};
use wrela_admit::cas::{CostBound, MAX_ZSTD_OUTPUT_BYTES, MIN_PARANOID_KERNELS};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{
    TargetConeId, compute_target_cone_identity, core_kernel_identity_digest,
    parse_wrela_lean_imports_strict, reject_shadowing_configs, target_cone_identity_digest,
    validate_target_module_name,
};
use wrela_admit::sha256::{Digest, Hasher, ct_eq_digest, hmac_sha256, sha256};
pub mod inspect;
pub(crate) use self::inspect::AuthoredBinding;
pub use self::inspect::{
    check_challenge_source_forbidden_constructs, check_solution_source_forbidden_constructs,
    check_stdlib_source_forbidden_constructs, export_references_any_const_from_roots,
    extract_referenced_target_modules, inspect_stdlib_module_sandboxed,
    validate_admit_challenge_source, validate_authored_admit_challenge_source,
    validate_refute_challenge_source, validate_stdlib_module_name,
    validate_wasm_admit_challenge_source, validate_wasm_shared_regions_admit_challenge_source,
    validate_wasm_simd_admit_challenge_source, verify_export_axioms_permitted,
};
use self::inspect::{
    verify_adapter_challenge_export, verify_challenge_export, verify_refute_challenge_export,
    verify_wasm_challenge_export, verify_wasm_shared_regions_challenge_export,
    verify_wasm_simd_challenge_export,
};
#[derive(Clone, Copy)]
pub(crate) enum ChallengeCheck<'a> {
    None,
    App {
        beh: &'a CanonBehavior,
        dep: &'a CanonDeploy,
        words: &'a [u32],
        cost: &'a CostBound,
        min_n: u64,
        max_n: u64,
        authored: Option<&'a AuthoredBinding<'a>>,
    },
    WasmApp {
        beh: &'a CanonBehavior,
        dep: &'a CanonDeploy,
        raw_bytes: &'a [u8],
        artifact_sha256: &'a [u8; 32],
        cost: &'a CostBound,
        min_n: u64,
        max_n: u64,
    },
    WasmSimdApp {
        beh: &'a CanonBehavior,
        dep: &'a CanonDeploy,
        raw_bytes: &'a [u8],
        artifact_sha256: &'a [u8; 32],
        cost: &'a CostBound,
        min_n: u64,
        max_n: u64,
    },
    WasmSharedRegionsApp {
        beh: &'a CanonBehavior,
        dep: &'a CanonDeploy,
        raw_bytes: &'a [u8],
        artifact_sha256: &'a [u8; 32],
        cost: &'a CostBound,
        min_n: u64,
        max_n: u64,
        expected_pages: u32,
        expected_min_workers: u32,
        expected_max_workers: u32,
    },
    WasmAdapter {
        raw_bytes: &'a [u8],
        artifact_sha256: &'a [u8; 32],
    },
    Refute {
        beh: &'a CanonBehavior,
    },
}
pub const DEFAULT_SANDBOX_TIMEOUT: Duration = Duration::from_secs(120);
const DEFAULT_COMPARATOR_TIMEOUT: Duration = Duration::from_secs(300);
pub const MAX_CAPTURE_BYTES: usize = 32 * 1024 * 1024;
pub const MAX_LEANEXPORT_CAPTURE_BYTES: usize = MAX_ZSTD_OUTPUT_BYTES;
pub const BWRAP_TMPFS_SIZE_BYTES: &str = "67108864";
pub const TCB_OLEAN_CACHE_ENV: &str = "WRELA_TCB_OLEAN_CACHE_DIR";
const AUTH_SIDECARS: &[&str] = &[".olean.server", ".olean.private", ".ilean", ".hash"];
const PURGE_SIDECARS: &[&str] = &[
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ilean",
    ".trace",
    ".hash",
];
static TEMP_COMP_SEQ: AtomicU64 = AtomicU64::new(0);
static LAKE_BUILD_LOCK: Mutex<()> = Mutex::new(());
static TRUSTED_LEAN_ENV_CACHE: OnceLock<Mutex<BTreeMap<PathBuf, TrustedLeanEnv>>> = OnceLock::new();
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
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StdlibMount {
    pub module_name: String,
    pub olean_path: Option<PathBuf>,
    pub source_bytes: Option<Vec<u8>>,
}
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
                JsonValue::Array(
                    self.kernel_details
                        .iter()
                        .map(KernelDetail::to_json)
                        .collect(),
                ),
            ),
            (
                "decls",
                JsonValue::Array(self.decls.iter().cloned().map(JsonValue::Str).collect()),
            ),
            (
                "failure_stage",
                self.failure_stage
                    .as_ref()
                    .map_or(JsonValue::Null, |s| JsonValue::Str(s.clone())),
            ),
            (
                "failure_reason",
                self.failure_reason
                    .as_ref()
                    .map_or(JsonValue::Null, |s| JsonValue::Str(s.clone())),
            ),
        ])
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TryProofReport {
    pub ok: bool,
    pub stdout: String,
    pub stderr: String,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComparatorError {
    InvalidInput(String),
    Io {
        path: Option<PathBuf>,
        message: String,
    },
    LeanBuildFailed {
        stage: String,
        stderr: String,
    },
    ExportFailed {
        module: String,
        stderr: String,
    },
    MalformedReport(String),
    Rejected(ComparatorVerdict),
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
                v.failure_reason.as_deref().unwrap_or("unknown")
            ),
        }
    }
}
impl std::error::Error for ComparatorError {}
fn io_err(path: impl Into<Option<PathBuf>>, e: impl fmt::Display) -> ComparatorError {
    ComparatorError::Io {
        path: path.into(),
        message: e.to_string(),
    }
}
fn write_file(path: &Path, bytes: impl AsRef<[u8]>) -> Result<(), ComparatorError> {
    fs::write(path, bytes).map_err(|e| io_err(Some(path.to_path_buf()), e))
}
pub fn build_comparator_config_json(
    ch: &str,
    sol: &str,
    defs: &[&str],
    thms: &[&str],
) -> JsonValue {
    JsonValue::object(vec![
        ("challenge_module", JsonValue::from(ch)),
        ("solution_module", JsonValue::from(sol)),
        (
            "definition_names",
            JsonValue::Array(defs.iter().map(|&s| JsonValue::from(s)).collect()),
        ),
        (
            "theorem_names",
            JsonValue::Array(thms.iter().map(|&s| JsonValue::from(s)).collect()),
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
fn parse_str_arr(obj: &JsonValue, key: &str) -> Result<Vec<String>, ComparatorError> {
    obj.get(key)
        .and_then(JsonValue::as_array)
        .ok_or_else(|| {
            ComparatorError::MalformedReport(format!("report.config.{key} must be string array"))
        })?
        .iter()
        .map(|i| {
            i.as_str()
                .map(ToOwned::to_owned)
                .ok_or_else(|| ComparatorError::MalformedReport(format!("non-string in {key}")))
        })
        .collect()
}
fn exact_set_eq(actual: &[String], expected: &[&str]) -> bool {
    let (a, e): (BTreeSet<&str>, BTreeSet<&str>) = (
        actual.iter().map(String::as_str).collect(),
        expected.iter().copied().collect(),
    );
    actual.len() == a.len() && a == e
}
fn extract_stage_output_message(sv: &JsonValue) -> String {
    let Some(out) = sv.get("output") else {
        return String::new();
    };
    if let Some(s) = out.as_str() {
        return s.trim().into();
    }
    if let Some(s) = out
        .get("str")
        .and_then(|o| o.get("string"))
        .and_then(JsonValue::as_str)
    {
        return s.trim().into();
    }
    if let Some(p) = out.get("proc") {
        let (e, s) = (
            p.get("stderr")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .trim(),
            p.get("stdout")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .trim(),
        );
        return match (!e.is_empty(), !s.is_empty()) {
            (true, true) => format!("{e}\n{s}"),
            (true, false) => e.into(),
            _ => s.into(),
        };
    }
    String::new()
}
fn check_external_kernels_empty(cfg: &JsonValue) -> Result<Option<String>, ComparatorError> {
    for (keys, is_b) in [
        (&["external_kernels", "external_kernels?"][..], false),
        (&["enable_nanoda", "enable_nanoda?"][..], true),
    ] {
        for &k in keys {
            if let Some(v) = cfg.get(k) {
                match (is_b, v) {
                    (_, JsonValue::Null) | (true, JsonValue::Bool(false)) => {}
                    (false, JsonValue::Object(e)) if e.is_empty() => {}
                    (false, JsonValue::Object(e)) => {
                        return Ok(Some(format!(
                            "report.config.{k} must be empty/null, found {:?}",
                            e.iter().map(|(x, _)| x.as_str()).collect::<Vec<_>>()
                        )));
                    }
                    (true, JsonValue::Bool(true)) => {
                        return Ok(Some(format!(
                            "report.config.{k} must be false/null under --paranoid"
                        )));
                    }
                    _ => {
                        return Err(ComparatorError::MalformedReport(format!(
                            "report.config.{k} has invalid type"
                        )));
                    }
                }
            }
        }
    }
    Ok(None)
}
fn format_kernel_fail(details: &[KernelDetail], ok: usize, tot: usize, min_k: usize) -> String {
    let f: Vec<String> = details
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
    if !f.is_empty() {
        format!("kernel verification failed ({ok}/{tot}): {}", f.join("; "))
    } else {
        format!("insufficient paranoid kernels: {tot} < {min_k}")
    }
}
fn parse_lake_verdict_report(
    json_str: &str,
    label: &str,
    stages: &[&str],
    mandatory: &[&str],
    expected_cfg: Option<(&str, &str, &[&str], &[&str])>,
    fallback_decls: Vec<String>,
    min_k: usize,
) -> Result<ComparatorVerdict, ComparatorError> {
    let trimmed = json_str.trim();
    if trimmed.is_empty() {
        return Err(ComparatorError::MalformedReport(format!(
            "empty stdout from {label}"
        )));
    }
    let root = parse_json(trimmed)
        .map_err(|e| ComparatorError::MalformedReport(format!("JSON parse error: {e}")))?;
    let (raw_j, sandboxed, report) = (
        root.req_str("judgement")
            .map_err(ComparatorError::MalformedReport)?,
        root.req_bool("sandboxed")
            .map_err(ComparatorError::MalformedReport)?,
        root.req_object("report")
            .map_err(ComparatorError::MalformedReport)?,
    );
    let (decls, cfg_err) = if let Some((ech, esol, edefs, ethms)) = expected_cfg {
        let cfg = report
            .req_object("config")
            .map_err(|_| ComparatorError::MalformedReport("missing report.config".into()))?;
        let (ch_m, sol_m, defs, thms, axioms) = (
            cfg.req_str("challenge_module")
                .map_err(ComparatorError::MalformedReport)?,
            cfg.req_str("solution_module")
                .map_err(ComparatorError::MalformedReport)?,
            parse_str_arr(cfg, "definition_names")?,
            parse_str_arr(cfg, "theorem_names")?,
            parse_str_arr(cfg, "permitted_axioms")?,
        );
        let err = if ch_m != ech {
            Some(format!("challenge_module mismatch: {ch_m} != {ech}"))
        } else if sol_m != esol {
            Some(format!("solution_module mismatch: {sol_m} != {esol}"))
        } else if !exact_set_eq(&defs, edefs) {
            Some(format!("definition_names mismatch: {defs:?} != {edefs:?}"))
        } else if !exact_set_eq(&thms, ethms) {
            Some(format!("theorem_names mismatch: {thms:?} != {ethms:?}"))
        } else if !exact_set_eq(&axioms, PERMITTED_AXIOMS) {
            Some(format!("permitted_axioms mismatch: {axioms:?}"))
        } else {
            check_external_kernels_empty(cfg)?
        };
        (defs.iter().chain(thms.iter()).cloned().collect(), err)
    } else {
        (fallback_decls, None)
    };
    let (mut fs_stage, mut fs_reason) = (None, None);
    for &st in stages {
        if let Some(sv) = report.get(st)
            && !matches!(sv, JsonValue::Null)
            && let Some(j) = sv.get("judgement").and_then(JsonValue::as_str)
            && j != "success"
            && j != "skipped"
        {
            fs_stage = Some(st.to_string());
            let m = extract_stage_output_message(sv);
            fs_reason = Some(if m.is_empty() {
                format!("stage '{st}' returned '{j}'")
            } else {
                m
            });
            break;
        }
    }
    let (mut details, mut seen_k) = (Vec::new(), BTreeSet::new());
    if let Some(kr) = report.get("kernel_reports")
        && !matches!(kr, JsonValue::Null)
    {
        let mut sorted: Vec<_> = kr
            .as_object()
            .ok_or_else(|| ComparatorError::MalformedReport("kernel_reports not object".into()))?
            .iter()
            .collect();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, detail) in sorted {
            if !seen_k.insert(name.as_str()) {
                return Err(ComparatorError::MalformedReport(format!(
                    "duplicate kernel '{name}'"
                )));
            }
            let j = detail
                .get("judgement")
                .and_then(JsonValue::as_str)
                .unwrap_or("unknown");
            details.push(KernelDetail {
                name: name.clone(),
                passed: j == "success",
                judgement: j.into(),
                message: extract_stage_output_message(detail),
            });
        }
    }
    let (tot, ok) = (details.len(), details.iter().filter(|k| k.passed).count());
    let mand_fail = mandatory.iter().find_map(|&m| {
        let st = report
            .get(m)
            .filter(|v| !matches!(v, JsonValue::Null))
            .and_then(|v| v.get("judgement"))
            .and_then(JsonValue::as_str);
        (st != Some("success"))
            .then(|| (m.to_string(), format!("mandatory stage '{m}' was {st:?}")))
    });
    let mut accepted = raw_j == "accepted"
        && sandboxed
        && cfg_err.is_none()
        && fs_stage.is_none()
        && mand_fail.is_none()
        && tot >= min_k
        && ok == tot;
    if !sandboxed {
        accepted = false;
        if fs_stage.is_none() {
            fs_stage = Some("sandbox".into());
            fs_reason = Some(format!("{label} ran without bwrap"));
        }
    } else if let Some(err) = cfg_err {
        accepted = false;
        if fs_stage.is_none() {
            fs_stage = Some("config".into());
            fs_reason = Some(err);
        }
    } else if fs_stage.is_none() && (tot < min_k || ok != tot) {
        accepted = false;
        fs_stage = Some("kernel_reports".into());
        fs_reason = Some(format_kernel_fail(&details, ok, tot, min_k));
    } else if let Some((ms, mr)) = mand_fail {
        accepted = false;
        if fs_stage.is_none() {
            fs_stage = Some(ms);
            fs_reason = Some(mr);
        }
    } else if raw_j != "accepted" && fs_stage.is_none() {
        accepted = false;
        fs_stage = Some("judgement".into());
        fs_reason = Some(format!("judgement was '{raw_j}'"));
    }
    Ok(ComparatorVerdict {
        accepted,
        sandboxed,
        kernels_ok: ok,
        kernels_total: tot,
        kernel_details: details,
        decls,
        failure_stage: fs_stage,
        failure_reason: fs_reason,
    })
}
pub struct TempWorkspace {
    dir: PathBuf,
}
impl TempWorkspace {
    pub fn create(prefix: &str) -> Result<Self, ComparatorError> {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let dir = base.join(format!(
                "wrela_{prefix}_{}_{}",
                std::process::id(),
                TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self { dir }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(io_err(Some(dir), e)),
            }
        }
        Err(io_err(
            Some(base),
            format!("failed to allocate temp dir '{prefix}'"),
        ))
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
pub fn find_exe_on_path(bin: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|d| d.join(bin))
        .find(|p| p.is_file())
}
pub fn ensure_regular_non_symlink(path: &Path) -> Result<(), ComparatorError> {
    let m = fs::symlink_metadata(path).map_err(|e| io_err(Some(path.to_path_buf()), e))?;
    if m.file_type().is_symlink() {
        return Err(ComparatorError::InvalidInput(format!(
            "refusing symlink at {}",
            path.display()
        )));
    }
    if !m.file_type().is_file() {
        return Err(ComparatorError::InvalidInput(format!(
            "expected regular file at {}",
            path.display()
        )));
    }
    Ok(())
}
pub fn read_regular_non_symlink(path: &Path) -> Result<Vec<u8>, ComparatorError> {
    ensure_regular_non_symlink(path)?;
    fs::read(path).map_err(|e| io_err(Some(path.to_path_buf()), e))
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OleanTarget {
    Core,
    TargetCone(Vec<String>),
}
impl OleanTarget {
    pub fn target_cone(modules: &[String]) -> Result<Self, ComparatorError> {
        let mut s = modules.to_vec();
        s.sort();
        s.dedup();
        if s.is_empty() {
            return Err(ComparatorError::InvalidInput("empty TargetCone".into()));
        }
        for m in &s {
            validate_target_module_name(m)
                .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?;
        }
        Ok(Self::TargetCone(s))
    }
    pub fn slug(&self) -> String {
        match self {
            Self::Core => "core".into(),
            Self::TargetCone(mods) => {
                let mut s: Vec<&str> = mods.iter().map(String::as_str).collect();
                s.sort_unstable();
                s.dedup();
                format!(
                    "target_cone_{}",
                    &sha256(s.join("\n").as_bytes()).to_hex()[..24]
                )
            }
        }
    }
    pub fn root_modules(&self) -> Vec<String> {
        match self {
            Self::Core => vec!["WrelaCore".into()],
            Self::TargetCone(mods) => {
                let mut s = mods.clone();
                s.sort();
                s.dedup();
                s
            }
        }
    }
}
fn canon_repo(repo_root: &Path) -> PathBuf {
    fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf())
}
fn manifest_filename_for(
    repo_root: &Path,
    core_kid: &str,
    target_cone: &str,
    slug: &str,
) -> String {
    let rh = sha256(canon_repo(repo_root).as_os_str().as_encoded_bytes()).to_hex();
    let mut h = Hasher::new();
    h.update_domain("wrela.olean_manifest_key");
    h.update(core_kid.as_bytes());
    h.update(b":");
    h.update(target_cone.as_bytes());
    format!(
        "olean_manifest_{}_{}_{}.json",
        &rh[..24],
        &h.finalize().to_hex()[..24],
        slug
    )
}
fn path_is_inside_dot_lake(candidate: &Path, repo_root: &Path) -> bool {
    let (lake_dir, norm) = (
        canon_repo(repo_root).join(".lake"),
        fs::canonicalize(candidate).unwrap_or_else(|_| candidate.to_path_buf()),
    );
    norm.starts_with(&lake_dir)
        || candidate.starts_with(repo_root.join(".lake"))
        || candidate
            .components()
            .any(|c| matches!(c, std::path::Component::Normal(s) if s == OsStr::new(".lake")))
}
fn resolve_tcb_olean_cache_dir(repo_root: &Path) -> PathBuf {
    if let Some(c) = std::env::var_os(TCB_OLEAN_CACHE_ENV)
        && !c.is_empty()
    {
        return PathBuf::from(c);
    }
    if let Some(x) = std::env::var_os("XDG_CACHE_HOME")
        && !x.is_empty()
    {
        return PathBuf::from(x).join("wrela").join("tcb_olean_cache");
    }
    if let Some(h) = std::env::var_os("HOME")
        && !h.is_empty()
    {
        return PathBuf::from(h)
            .join(".cache")
            .join("wrela")
            .join("tcb_olean_cache");
    }
    canon_repo(repo_root)
        .join(".wrela-runtime")
        .join("tcb_olean_cache")
}
fn write_tmp_0600(dir: &Path, prefix: &str, bytes: &[u8]) -> Result<PathBuf, ComparatorError> {
    let tmp = dir.join(format!(
        "{prefix}.{}.{}.tmp",
        std::process::id(),
        TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut opts = OpenOptions::new();
    opts.create_new(true).write(true);
    #[cfg(unix)]
    opts.mode(0o600);
    if let Err(e) = opts.open(&tmp).and_then(|mut f| {
        f.write_all(bytes)?;
        f.sync_all()
    }) {
        let _ = fs::remove_file(&tmp);
        return Err(io_err(Some(tmp), e));
    }
    Ok(tmp)
}
fn ensure_private_tcb_cache_dir(
    repo_root: &Path,
    create: bool,
) -> Result<Option<PathBuf>, ComparatorError> {
    let dir = resolve_tcb_olean_cache_dir(repo_root);
    if path_is_inside_dot_lake(&dir, repo_root) {
        return Err(ComparatorError::InvalidInput(format!(
            "refusing TCB .olean cache inside .lake/: {}",
            dir.display()
        )));
    }
    match fs::symlink_metadata(&dir) {
        Ok(m) => {
            if m.file_type().is_symlink() || !m.file_type().is_dir() {
                return Err(ComparatorError::InvalidInput(format!(
                    "TCB cache {} must be a regular dir",
                    dir.display()
                )));
            }
            #[cfg(unix)]
            if (m.permissions().mode() & 0o077) != 0 {
                if create {
                    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))
                        .map_err(|e| io_err(Some(dir.clone()), e))?;
                } else {
                    return Ok(None);
                }
            }
            Ok(Some(dir))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if !create {
                return Ok(None);
            }
            if let Some(p) = dir.parent()
                && !p.as_os_str().is_empty()
            {
                fs::create_dir_all(p).map_err(|err| io_err(Some(p.to_path_buf()), err))?;
            }
            let mut b = DirBuilder::new();
            b.recursive(true);
            #[cfg(unix)]
            b.mode(0o700);
            b.create(&dir)
                .map_err(|err| io_err(Some(dir.clone()), err))?;
            #[cfg(unix)]
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))
                .map_err(|err| io_err(Some(dir.clone()), err))?;
            let m = fs::symlink_metadata(&dir).map_err(|err| io_err(Some(dir.clone()), err))?;
            if m.file_type().is_symlink() || !m.file_type().is_dir() {
                return Err(ComparatorError::InvalidInput(
                    "TCB cache is not a regular dir".into(),
                ));
            }
            Ok(Some(dir))
        }
        Err(e) => Err(io_err(Some(dir), e)),
    }
}
fn load_or_create_tcb_hmac_key(
    cache_dir: &Path,
    create: bool,
) -> Result<Option<[u8; 32]>, ComparatorError> {
    let kp = cache_dir.join("hmac_key.bin");
    if let Ok(m) = fs::symlink_metadata(&kp) {
        if m.file_type().is_symlink() || !m.file_type().is_file() {
            return Err(ComparatorError::InvalidInput(
                "TCB HMAC key must be a regular non-symlink file".into(),
            ));
        }
        #[cfg(unix)]
        if (m.permissions().mode() & 0o077) != 0 {
            return Err(ComparatorError::InvalidInput(
                "TCB HMAC key must be 0600".into(),
            ));
        }
        let bytes = fs::read(&kp).map_err(|e| io_err(Some(kp), e))?;
        if bytes.len() != 32 {
            return Err(ComparatorError::InvalidInput(
                "corrupt TCB HMAC key length".into(),
            ));
        }
        let mut key = [0u8; 32];
        key.copy_from_slice(&bytes);
        return Ok(Some(key));
    }
    if !create {
        return Ok(None);
    }
    let mut key = [0u8; 32];
    File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut key))
        .map_err(|e| io_err(Some(PathBuf::from("/dev/urandom")), e))?;
    let tmp = write_tmp_0600(cache_dir, "hmac_key", &key)?;
    match fs::hard_link(&tmp, &kp) {
        Ok(()) => {
            let _ = fs::remove_file(&tmp);
            Ok(Some(key))
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            let _ = fs::remove_file(&tmp);
            load_or_create_tcb_hmac_key(cache_dir, false)
        }
        Err(_) => {
            fs::rename(&tmp, &kp).map_err(|e| {
                let _ = fs::remove_file(&tmp);
                io_err(Some(kp), e)
            })?;
            Ok(Some(key))
        }
    }
}
fn push_lp(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&(b.len() as u64).to_le_bytes());
    out.extend_from_slice(b);
}
fn build_manifest_mac_input(
    canon_repo: &str,
    core_kid: &str,
    cone: &str,
    slug: &str,
    lean_h: &BTreeMap<String, Digest>,
    olean_h: &BTreeMap<String, Digest>,
    sidecar_h: &BTreeMap<String, Digest>,
) -> Vec<u8> {
    let mut msg = Vec::with_capacity(4096);
    for s in [
        b"wrela.tcb.olean_manifest.hmac".as_slice(),
        canon_repo.as_bytes(),
        core_kid.as_bytes(),
        cone.as_bytes(),
        slug.as_bytes(),
    ] {
        push_lp(&mut msg, s);
    }
    for map in [lean_h, olean_h, sidecar_h] {
        msg.extend_from_slice(&(map.len() as u64).to_le_bytes());
        for (k, d) in map {
            push_lp(&mut msg, k.as_bytes());
            push_lp(&mut msg, d.as_bytes());
        }
    }
    msg
}
fn atomic_write_0600(path: &Path, bytes: &[u8]) -> Result<(), ComparatorError> {
    let parent = path
        .parent()
        .ok_or_else(|| io_err(Some(path.to_path_buf()), "no parent"))?;
    let mut b = DirBuilder::new();
    b.recursive(true);
    #[cfg(unix)]
    b.mode(0o700);
    b.create(parent)
        .map_err(|e| io_err(Some(parent.to_path_buf()), e))?;
    #[cfg(unix)]
    let _ = fs::set_permissions(parent, fs::Permissions::from_mode(0o700));
    let fname = path
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "manifest.json".into());
    let tmp = write_tmp_0600(parent, &fname, bytes)?;
    fs::rename(&tmp, path).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        io_err(Some(path.to_path_buf()), e)
    })
}
fn lean_module_rel_source_path(mod_name: &str) -> Option<String> {
    if mod_name.is_empty()
        || !mod_name.split('.').all(|s| {
            !s.is_empty()
                && s.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
                && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    {
        return None;
    }
    let stem = mod_name.replace('.', "/");
    if mod_name == "WrelaCore" || mod_name.starts_with("WrelaCore.") {
        Some(format!("lean/core/{stem}.lean"))
    } else if mod_name.starts_with("WrelaTargets.") {
        Some(format!("lean/targets/{stem}.lean"))
    } else {
        None
    }
}
fn collect_and_validate_target_imports(sources: &[&str]) -> Result<Vec<String>, ComparatorError> {
    let mut targets = BTreeSet::new();
    for src in sources {
        for imp in parse_wrela_lean_imports_strict(src).map_err(|e| {
            ComparatorError::InvalidInput(format!("invalid Lean import header: {e}"))
        })? {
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
fn select_core_olean_target(_sources: &[&str]) -> OleanTarget {
    OleanTarget::Core
}
fn collect_target_olean_closure(
    repo_root: &Path,
    target: &OleanTarget,
) -> Result<(BTreeMap<String, Digest>, BTreeSet<String>), ComparatorError> {
    reject_shadowing_configs(repo_root)
        .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?;
    let (mut lean_h, mut expected) = (BTreeMap::new(), BTreeSet::new());
    for cfg in ["lakefile.toml", "lean-toolchain"] {
        lean_h.insert(
            cfg.into(),
            sha256(&read_regular_non_symlink(&repo_root.join(cfg))?),
        );
    }
    let mf = repo_root.join("lake-manifest.json");
    if mf.exists() || fs::symlink_metadata(&mf).is_ok() {
        lean_h.insert(
            "lake-manifest.json".into(),
            sha256(&read_regular_non_symlink(&mf)?),
        );
    }
    let (allow_t, mut vis, mut q) = (
        matches!(target, OleanTarget::TargetCone(_)),
        BTreeSet::new(),
        VecDeque::new(),
    );
    for m in target.root_modules() {
        if vis.insert(m.clone()) {
            q.push_back(m);
        }
    }
    while let Some(m) = q.pop_front() {
        if !allow_t && m.starts_with("WrelaTargets.") {
            return Err(ComparatorError::InvalidInput(format!(
                "Tier 0A closure cannot import Tier 0B '{m}'"
            )));
        }
        let rel = lean_module_rel_source_path(&m).ok_or_else(|| {
            ComparatorError::InvalidInput(format!("non-TCB Lean module '{m}' in .olean closure"))
        })?;
        let lp = repo_root.join(&rel);
        let bytes = read_regular_non_symlink(&lp)?;
        lean_h.insert(rel, sha256(&bytes));
        expected.insert(format!("{}.olean", m.replace('.', "/")));
        let src = std::str::from_utf8(&bytes).map_err(|e| io_err(Some(lp), e))?;
        for imp in parse_wrela_lean_imports_strict(src)
            .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?
        {
            if vis.insert(imp.clone()) {
                q.push_back(imp);
            }
        }
    }
    Ok((lean_h, expected))
}
fn compute_manifest_identity_hexes(
    repo_root: &Path,
    target: &OleanTarget,
    lean_h: &BTreeMap<String, Digest>,
) -> Result<(String, String), ComparatorError> {
    let ck = if repo_root.join("Cargo.toml").exists()
        || repo_root.join("crates").exists()
        || repo_root.join("tcb").exists()
    {
        core_kernel_identity_digest(repo_root)
            .map_err(|e| ComparatorError::InvalidInput(format!("core_kernel_id failed: {e}")))?
            .to_hex()
    } else {
        let mut pre = b"wrela-synthetic-olean-manifest\n".to_vec();
        for (rel, d) in lean_h {
            if !rel.starts_with("lean/targets/") {
                pre.extend_from_slice(rel.as_bytes());
                pre.push(b':');
                pre.extend_from_slice(d.to_hex().as_bytes());
                pre.push(b'\n');
            }
        }
        format!("synthetic:{}", sha256(&pre).to_hex())
    };
    let tc = match target {
        OleanTarget::TargetCone(mods) if !mods.is_empty() => {
            target_cone_identity_digest(repo_root, mods)
                .map_err(|e| ComparatorError::InvalidInput(format!("target_cone_id failed: {e}")))?
                .to_hex()
        }
        _ => TargetConeId::empty().to_hex(),
    };
    Ok((ck, tc))
}
pub fn record_trusted_olean_manifest(
    repo_root: &Path,
    target: &OleanTarget,
) -> Result<(), ComparatorError> {
    let cd = ensure_private_tcb_cache_dir(repo_root, true)?
        .ok_or_else(|| ComparatorError::InvalidInput("cannot init TCB cache".into()))?;
    let key = load_or_create_tcb_hmac_key(&cd, true)?
        .ok_or_else(|| ComparatorError::InvalidInput("cannot init TCB HMAC key".into()))?;
    let (slug, (lean_h, expected)) = (
        target.slug(),
        collect_target_olean_closure(repo_root, target)?,
    );
    let ((ck, tc), crepo, oroot) = (
        compute_manifest_identity_hexes(repo_root, target, &lean_h)?,
        canon_repo(repo_root).to_string_lossy().into_owned(),
        repo_root
            .join(".lake")
            .join("build")
            .join("lib")
            .join("lean"),
    );
    let (mut ol_h, mut sc_h) = (BTreeMap::new(), BTreeMap::new());
    for rel in &expected {
        ol_h.insert(
            rel.clone(),
            sha256(&read_regular_non_symlink(&oroot.join(rel))?),
        );
        let stem = rel.strip_suffix(".olean").unwrap_or(rel);
        for sfx in AUTH_SIDECARS {
            let rs = format!("{stem}{sfx}");
            let sp = oroot.join(&rs);
            match fs::symlink_metadata(&sp) {
                Ok(_) => {
                    sc_h.insert(rs, sha256(&read_regular_non_symlink(&sp)?));
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(io_err(Some(sp), e)),
            }
        }
    }
    let mac = hmac_sha256(
        &key,
        &build_manifest_mac_input(&crepo, &ck, &tc, &slug, &lean_h, &ol_h, &sc_h),
    );
    let to_obj = |m: BTreeMap<String, Digest>| {
        JsonValue::Object(
            m.into_iter()
                .map(|(k, d)| (k, JsonValue::Str(d.to_hex())))
                .collect(),
        )
    };
    let json = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("repo_root", JsonValue::Str(crepo)),
        ("target", JsonValue::Str(slug.clone())),
        ("core_kernel_id", JsonValue::Str(ck.clone())),
        ("target_cone_id", JsonValue::Str(tc.clone())),
        ("lean_hashes", to_obj(lean_h)),
        ("olean_hashes", to_obj(ol_h)),
        ("sidecar_hashes", to_obj(sc_h)),
        ("hmac_sha256", JsonValue::Str(mac.to_hex())),
    ]);
    atomic_write_0600(
        &cd.join("manifests")
            .join(manifest_filename_for(repo_root, &ck, &tc, &slug)),
        json.to_pretty_string().as_bytes(),
    )
}
fn verify_olean_manifest_closure(
    repo_root: &Path,
    target: &OleanTarget,
) -> Option<BTreeSet<String>> {
    let (Ok(Some(cd)), slug) = (
        ensure_private_tcb_cache_dir(repo_root, false),
        target.slug(),
    ) else {
        return None;
    };
    let Ok(Some(key)) = load_or_create_tcb_hmac_key(&cd, false) else {
        return None;
    };
    let Ok((live_lean, expected)) = collect_target_olean_closure(repo_root, target) else {
        return None;
    };
    let Ok((ck, tc)) = compute_manifest_identity_hexes(repo_root, target, &live_lean) else {
        return None;
    };
    let crepo = canon_repo(repo_root).to_string_lossy().into_owned();
    let Ok(bytes) = read_regular_non_symlink(
        &cd.join("manifests")
            .join(manifest_filename_for(repo_root, &ck, &tc, &slug)),
    ) else {
        return None;
    };
    let root = std::str::from_utf8(&bytes)
        .ok()
        .and_then(|s| parse_json(s).ok())?;
    if root.req_u64("schema_version").ok() != Some(1)
        || root.req_str("target").ok() != Some(slug.as_str())
        || root.req_str("repo_root").ok() != Some(crepo.as_str())
        || root.req_str("core_kernel_id").ok() != Some(ck.as_str())
        || root.req_str("target_cone_id").ok() != Some(tc.as_str())
    {
        return None;
    }
    let rec_mac = root
        .req_str("hmac_sha256")
        .ok()
        .and_then(|h| Digest::from_hex(h).ok())?;
    let rl = root.get("lean_hashes").and_then(JsonValue::as_object)?;
    if rl.len() != live_lean.len()
        || rl
            .iter()
            .any(|(k, v)| live_lean.get(k).map(Digest::to_hex).as_deref() != v.as_str())
    {
        return None;
    }
    let rol = root.get("olean_hashes").and_then(JsonValue::as_object)?;
    if rol.len() != expected.len() {
        return None;
    }
    let mut rec_ol = BTreeMap::new();
    for (k, v) in rol {
        if !expected.contains(k) {
            return None;
        }
        rec_ol.insert(
            k.clone(),
            v.as_str().and_then(|h| Digest::from_hex(h).ok())?,
        );
    }
    let rsc = root.get("sidecar_hashes").and_then(JsonValue::as_object)?;
    let mut rec_sc = BTreeMap::new();
    for (k, v) in rsc {
        if !AUTH_SIDECARS.iter().any(|sfx| {
            k.strip_suffix(sfx)
                .is_some_and(|st| expected.contains(&format!("{st}.olean")))
        }) {
            return None;
        }
        rec_sc.insert(
            k.clone(),
            v.as_str().and_then(|h| Digest::from_hex(h).ok())?,
        );
    }
    if !ct_eq_digest(
        rec_mac,
        hmac_sha256(
            &key,
            &build_manifest_mac_input(&crepo, &ck, &tc, &slug, &live_lean, &rec_ol, &rec_sc),
        ),
    ) {
        return None;
    }
    let (oroot, entries) = (
        repo_root
            .join(".lake")
            .join("build")
            .join("lib")
            .join("lean"),
        rec_ol.iter().collect::<Vec<_>>(),
    );
    let ok = thread::scope(|s| {
        let hs: Vec<_> = entries.chunks(entries.len().div_ceil(4).max(1)).map(|chunk| {
            let (oroot_r, sc_r) = (&oroot, &rec_sc); s.spawn(move || chunk.iter().all(|&(rel, exp_d)| { if read_regular_non_symlink(&oroot_r.join(rel)).map(|b| sha256(&b)).ok() != Some(*exp_d) { return false; }
                let stem = rel.strip_suffix(".olean").unwrap_or(rel);
                AUTH_SIDECARS.iter().all(|sfx| { let rs = format!("{stem}{sfx}"); let sp = oroot_r.join(&rs); if let Some(sd) = sc_r.get(&rs) { read_regular_non_symlink(&sp).map(|b| sha256(&b)).ok() == Some(*sd) } else { matches!(fs::symlink_metadata(&sp), Err(e) if e.kind() == std::io::ErrorKind::NotFound) } })
            }))
        }).collect();
        hs.into_iter().all(|h| h.join().unwrap_or(false))
    });
    ok.then_some(expected)
}
fn remove_unverified_file_if_exists(path: &Path) -> Result<(), ComparatorError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(io_err(
            Some(path.to_path_buf()),
            format!("cannot purge unverified olean artifact before rebuild: {e}"),
        )),
    }
}
pub fn purge_unverified_oleans_before_build(
    repo_root: &Path,
    target: &OleanTarget,
) -> Result<(), ComparatorError> {
    let (live_lean, expected) = collect_target_olean_closure(repo_root, target)?;
    let mut trusted_core = BTreeSet::new();
    let preserve: &[OleanTarget] = match target {
        OleanTarget::Core => &[],
        OleanTarget::TargetCone(_) => &[OleanTarget::Core],
    };
    for ct in preserve {
        if verify_olean_manifest_closure(repo_root, ct).is_some()
            && let Ok((_, ol)) = collect_target_olean_closure(repo_root, ct)
        {
            trusted_core.extend(ol);
        }
    }
    let oroot = repo_root
        .join(".lake")
        .join("build")
        .join("lib")
        .join("lean");
    for rel in &expected {
        if !rel.starts_with("WrelaTargets/") && trusted_core.contains(rel) {
            continue;
        }
        let stem = rel.strip_suffix(".olean").unwrap_or(rel);
        for sfx in PURGE_SIDECARS {
            remove_unverified_file_if_exists(&oroot.join(format!("{stem}{sfx}")))?;
        }
    }
    remove_unverified_file_if_exists(
        &repo_root
            .join(".lake")
            .join("build")
            .join(format!("wrela_olean_manifest_{}.json", target.slug())),
    )?;
    if let Ok((ck, tc)) = compute_manifest_identity_hexes(repo_root, target, &live_lean)
        && let Ok(Some(cd)) = ensure_private_tcb_cache_dir(repo_root, false)
    {
        remove_unverified_file_if_exists(&cd.join("manifests").join(manifest_filename_for(
            repo_root,
            &ck,
            &tc,
            &target.slug(),
        )))?;
    }
    Ok(())
}
fn trusted_lake_command(lake_bin: &Path, env: Option<&TrustedLeanEnv>) -> Command {
    let mut cmd = Command::new(lake_bin);
    cmd.env_clear();
    let mut parts = Vec::new();
    if let Some(e) = env {
        for p in e.sandbox_path_env().split(':') {
            if !p.is_empty() && !parts.iter().any(|x| x == p) {
                parts.push(p.into());
            }
        }
    }
    if let Some(hp) = std::env::var_os("PATH") {
        for d in std::env::split_paths(&hp) {
            let s = d.display().to_string();
            if !s.is_empty() && !parts.iter().any(|x| x == &s) {
                parts.push(s);
            }
        }
    }
    if parts.is_empty() {
        parts.extend(["/usr/local/bin".into(), "/usr/bin".into(), "/bin".into()]);
    }
    cmd.env("PATH", parts.join(":"));
    for k in [
        "HOME",
        "ELAN_HOME",
        "LEAN_NUM_THREADS",
        "TMPDIR",
        "USER",
        "LANG",
        "LC_ALL",
    ] {
        if let Some(v) = std::env::var_os(k) {
            cmd.env(k, v);
        }
    }
    if let Some(e) = env {
        if let Some(ref sr) = e.lean_sysroot {
            cmd.env("LEAN_SYSROOT", sr);
        }
        if let Some(ref ld) = e.ld_library_path {
            cmd.env("LD_LIBRARY_PATH", ld);
        }
    }
    cmd
}
struct LakeBuildLockGuard {
    file: Option<File>,
    _g: std::sync::MutexGuard<'static, ()>,
}
impl Drop for LakeBuildLockGuard {
    fn drop(&mut self) {
        if let Some(ref f) = self.file {
            let _ = f.unlock();
        }
    }
}
fn acquire_lake_build_lock(repo_root: &Path) -> Result<LakeBuildLockGuard, ComparatorError> {
    let g = LAKE_BUILD_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    let cd = ensure_private_tcb_cache_dir(repo_root, true)?
        .ok_or_else(|| ComparatorError::InvalidInput("cannot init TCB cache".into()))?;
    let lp = cd.join(format!(
        "lake_build_{}.lock",
        &sha256(canon_repo(repo_root).to_string_lossy().as_bytes()).to_hex()[..16]
    ));
    if let Ok(m) = fs::symlink_metadata(&lp)
        && m.file_type().is_symlink()
    {
        return Err(io_err(Some(lp), "refusing symlink at lake build lock"));
    }
    let mut opts = OpenOptions::new();
    opts.create(true).read(true).write(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let file = opts.open(&lp).map_err(|e| io_err(Some(lp.clone()), e))?;
    file.lock().map_err(|e| io_err(Some(lp), e))?;
    Ok(LakeBuildLockGuard {
        file: Some(file),
        _g: g,
    })
}
pub fn sync_trusted_oleans(repo_root: &Path, target: &OleanTarget) -> Result<(), ComparatorError> {
    let _g = acquire_lake_build_lock(repo_root)?;
    if verify_olean_manifest_closure(repo_root, target).is_some() {
        return Ok(());
    }
    purge_unverified_oleans_before_build(repo_root, target)?;
    let roots = target.root_modules();
    let out = trusted_lake_command(Path::new("lake"), None)
        .arg("build")
        .args(&roots)
        .current_dir(repo_root)
        .output()
        .map_err(|e| {
            io_err(
                Some(repo_root.to_path_buf()),
                format!("lake build {}: {e}", roots.join(" ")),
            )
        })?;
    if !out.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("lake build {}", roots.join(" ")),
            stderr: combine_process_output(&out),
        });
    }
    let to_rec: Vec<OleanTarget> = match target {
        OleanTarget::Core => vec![OleanTarget::Core],
        OleanTarget::TargetCone(_) => vec![target.clone()],
    };
    for t in &to_rec {
        record_trusted_olean_manifest(repo_root, t)?;
    }
    if let Some(c) = TRUSTED_LEAN_ENV_CACHE.get() {
        c.lock()
            .unwrap_or_else(|p| p.into_inner())
            .remove(&canon_repo(repo_root));
    }
    Ok(())
}
#[derive(Debug, Clone)]
pub struct TrustedLeanEnv {
    pub lean_bin: PathBuf,
    pub leanexport_bin: Option<PathBuf>,
    pub lean_path: String,
    pub lean_sysroot: Option<PathBuf>,
    pub ld_library_path: Option<String>,
    pub project_olean_dir: Option<PathBuf>,
    pub allowed_project_olean_files: Option<Vec<PathBuf>>,
}
impl TrustedLeanEnv {
    fn with_verified_olean_closure(
        &self,
        repo_root: &Path,
        expected: &BTreeSet<String>,
    ) -> Result<Self, ComparatorError> {
        let (oroot, mut allowed) = (
            canon_repo(repo_root)
                .join(".lake")
                .join("build")
                .join("lib")
                .join("lean"),
            Vec::new(),
        );
        for rel in expected {
            let op = oroot.join(rel);
            ensure_regular_non_symlink(&op)?;
            allowed.push(op);
            let stem = rel.strip_suffix(".olean").unwrap_or(rel);
            for sfx in [".olean.server", ".olean.private", ".ilean"] {
                let sp = oroot.join(format!("{stem}{sfx}"));
                match fs::symlink_metadata(&sp) {
                    Ok(m) if !m.file_type().is_symlink() && m.file_type().is_file() => {
                        allowed.push(sp)
                    }
                    Ok(_) => {
                        return Err(ComparatorError::InvalidInput(format!(
                            "refusing symlink/non-regular sidecar {}",
                            sp.display()
                        )));
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => return Err(io_err(Some(sp), e)),
                }
            }
        }
        let mut s = self.clone();
        s.project_olean_dir = Some(oroot);
        s.allowed_project_olean_files = Some(allowed);
        Ok(s)
    }
    fn sandbox_masked_tmpfs_dirs(&self) -> Vec<PathBuf> {
        let mut m = Vec::new();
        if let Some(ref d) = self.project_olean_dir {
            if let Ok(c) = fs::canonicalize(d)
                && c != *d
            {
                m.push(c);
            }
            m.push(d.clone());
        }
        m
    }
    pub fn lean_path_with_appended(&self, ro_stdlib: Option<&Path>, extra: &Path) -> String {
        let mut p = Vec::new();
        if !self.lean_path.is_empty() {
            p.push(self.lean_path.clone());
        }
        if let Some(ro) = ro_stdlib {
            p.push(ro.display().to_string());
        }
        p.push(extra.display().to_string());
        p.join(":")
    }
    fn sandbox_path_env(&self) -> String {
        let mut parts: Vec<String> = vec!["/usr/bin".into(), "/bin".into()];
        let mut add = |p: &Path| {
            if let Some(d) = p.parent() {
                let s = d.display().to_string();
                if !s.is_empty() && !parts.contains(&s) {
                    parts.push(s);
                }
            }
        };
        add(&self.lean_bin);
        if let Some(ref e) = self.leanexport_bin {
            add(e);
        }
        if let Some(ref sr) = self.lean_sysroot {
            let bd = sr.join("bin");
            if bd.is_dir() {
                let s = bd.display().to_string();
                if !parts.contains(&s) {
                    parts.push(s);
                }
            }
        }
        parts.join(":")
    }
    fn sandbox_readable_paths(&self, extra_ro: &[PathBuf]) -> Vec<PathBuf> {
        let mc = self
            .project_olean_dir
            .as_ref()
            .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()));
        let is_masked = |p: &Path| {
            self.project_olean_dir.as_ref().is_some_and(|od| {
                p == od
                    || od.starts_with(p)
                    || mc.as_ref().is_some_and(|m| {
                        let pc = fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
                        pc == *m || m.starts_with(&pc)
                    })
            })
        };
        let (mut out, mut seen) = (Vec::new(), BTreeSet::new());
        let mut add = |p: PathBuf| {
            if p.exists() && seen.insert(p.clone()) {
                if let Ok(c) = fs::canonicalize(&p)
                    && c != p
                    && seen.insert(c.clone())
                {
                    out.push(c);
                }
                out.push(p);
            }
        };
        if let Some(ref sr) = self.lean_sysroot {
            add(sr.clone());
        }
        if let Some(p) = self.lean_bin.parent() {
            add(p.to_path_buf());
        }
        if let Some(ref e) = self.leanexport_bin
            && let Some(p) = e.parent()
        {
            add(p.to_path_buf());
        }
        for e in std::env::split_paths(&self.lean_path) {
            if !e.as_os_str().is_empty() && !is_masked(&e) {
                add(e);
            }
        }
        if let Some(ref ld) = self.ld_library_path {
            for e in std::env::split_paths(ld) {
                if !e.as_os_str().is_empty() && !is_masked(&e) {
                    add(e);
                }
            }
        }
        for p in extra_ro {
            add(p.clone());
        }
        out
    }
    pub fn sandbox_env_vars(
        &self,
        ro_stdlib: Option<&Path>,
        appended_ws: &Path,
    ) -> Vec<(&'static str, String)> {
        let mut p = vec![
            ("PATH", self.sandbox_path_env()),
            (
                "LEAN_PATH",
                self.lean_path_with_appended(ro_stdlib, appended_ws),
            ),
        ];
        if let Some(ref sr) = self.lean_sysroot {
            p.push(("LEAN_SYSROOT", sr.display().to_string()));
        }
        if let Some(ref ld) = self.ld_library_path {
            p.push(("LD_LIBRARY_PATH", ld.clone()));
        }
        p
    }
}
fn try_resolve_trusted_lean_env_fast(repo_root: &Path) -> Option<TrustedLeanEnv> {
    let (tc, pkgs, olean_dir) = (
        fs::read_to_string(repo_root.join("lean-toolchain"))
            .ok()?
            .trim()
            .to_string(),
        repo_root.join(".lake").join("packages"),
        repo_root
            .join(".lake")
            .join("build")
            .join("lib")
            .join("lean"),
    );
    if tc.is_empty()
        || !olean_dir.is_dir()
        || (pkgs.is_dir() && fs::read_dir(&pkgs).ok()?.next().is_some())
    {
        return None;
    }
    let sr = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))?
        .join("toolchains")
        .join(tc.replace('/', "--").replace(':', "---"));
    let (lean_bin, std_lib) = (sr.join("bin").join("lean"), sr.join("lib").join("lean"));
    if !lean_bin.is_file() || !std_lib.is_dir() {
        return None;
    }
    let leanexport_bin = Some(sr.join("bin").join("leanexport")).filter(|p| p.is_file());
    let lean_path = std::env::join_paths([&std_lib, &olean_dir])
        .ok()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| format!("{}:{}", std_lib.display(), olean_dir.display()));
    let mut ld = vec![std_lib, sr.join("lib")];
    let plib = repo_root.join(".lake").join("build").join("lib");
    if plib.is_dir() {
        ld.push(plib);
    }
    Some(TrustedLeanEnv {
        lean_bin,
        leanexport_bin,
        lean_path,
        lean_sysroot: Some(sr),
        ld_library_path: std::env::join_paths(&ld)
            .ok()
            .map(|s| s.to_string_lossy().into_owned()),
        project_olean_dir: Some(olean_dir),
        allowed_project_olean_files: Some(Vec::new()),
    })
}
pub fn resolve_trusted_lean_env(repo_root: &Path) -> Result<TrustedLeanEnv, ComparatorError> {
    let (key, cache) = (
        canon_repo(repo_root),
        TRUSTED_LEAN_ENV_CACHE.get_or_init(|| Mutex::new(BTreeMap::new())),
    );
    if let Some(env) = cache
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .get(&key)
        .cloned()
    {
        return Ok(env);
    }
    let mut res = if let Some(fast) = try_resolve_trusted_lean_env_fast(&key) {
        fast
    } else {
        let probe = "lean_bin=\"$(command -v lean || true)\"\nleanexport_bin=\"$(command -v leanexport || true)\"\nsysroot=\"${LEAN_SYSROOT:-}\"\nif [ -z \"$sysroot\" ] && [ -n \"$lean_bin\" ]; then sysroot=\"$(\"$lean_bin\" --print-prefix 2>/dev/null || true)\"; fi\nprintf 'WRELA_ENV_LEAN=%s\\nWRELA_ENV_LEANEXPORT=%s\\nWRELA_ENV_SYSROOT=%s\\nWRELA_ENV_LEAN_PATH=%s\\nWRELA_ENV_LD_LIBRARY_PATH=%s\\n' \"$lean_bin\" \"$leanexport_bin\" \"$sysroot\" \"${LEAN_PATH:-}\" \"${LD_LIBRARY_PATH:-}\"\n";
        let out = trusted_lake_command(Path::new("lake"), None)
            .args(["env", "sh", "-c", probe])
            .current_dir(&key)
            .output()
            .map_err(|e| io_err(Some(key.clone()), e))?;
        if !out.status.success() {
            return Err(ComparatorError::LeanBuildFailed {
                stage: "resolve trusted lake env".into(),
                stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            });
        }
        let (mut ls, mut es, mut srs, mut lps, mut lds) = (None, None, None, None, None);
        for l in String::from_utf8_lossy(&out.stdout)
            .lines()
            .map(|s| s.trim_end_matches('\r'))
        {
            if let Some(v) = l.strip_prefix("WRELA_ENV_LEAN=") {
                ls = Some(v.trim().to_string());
            } else if let Some(v) = l.strip_prefix("WRELA_ENV_LEANEXPORT=") {
                es = Some(v.trim().to_string());
            } else if let Some(v) = l.strip_prefix("WRELA_ENV_SYSROOT=") {
                srs = Some(v.trim().to_string());
            } else if let Some(v) = l.strip_prefix("WRELA_ENV_LEAN_PATH=") {
                lps = Some(v.trim().to_string());
            } else if let Some(v) = l.strip_prefix("WRELA_ENV_LD_LIBRARY_PATH=") {
                lds = Some(v.trim().to_string());
            }
        }
        let lean_s = ls
            .filter(|s| !s.is_empty())
            .ok_or_else(|| io_err(None, "empty WRELA_ENV_LEAN"))?;
        let sr = srs.filter(|s| !s.is_empty()).map(PathBuf::from);
        let lean_bin = sr
            .as_ref()
            .map(|p| p.join("bin").join("lean"))
            .filter(|p| p.is_file())
            .unwrap_or_else(|| PathBuf::from(&lean_s));
        let leanexport_bin = sr
            .as_ref()
            .map(|p| p.join("bin").join("leanexport"))
            .filter(|p| p.is_file())
            .or_else(|| es.filter(|s| !s.is_empty()).map(PathBuf::from));
        let mut entries = Vec::new();
        if let Some(ref p) = sr {
            let sl = p.join("lib").join("lean");
            if sl.is_dir() {
                entries.push(sl);
            }
        }
        if let Some(lp) = lps {
            for e in std::env::split_paths(&lp) {
                if !e.as_os_str().is_empty() && !entries.contains(&e) {
                    entries.push(e);
                }
            }
        }
        let lean_path = std::env::join_paths(&entries)
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_else(|_| {
                entries
                    .iter()
                    .map(|p| p.display().to_string())
                    .collect::<Vec<_>>()
                    .join(":")
            });
        TrustedLeanEnv {
            lean_bin,
            leanexport_bin,
            lean_path,
            lean_sysroot: sr,
            ld_library_path: lds.filter(|s| !s.is_empty()),
            project_olean_dir: None,
            allowed_project_olean_files: None,
        }
    };
    res.project_olean_dir = Some(key.join(".lake").join("build").join("lib").join("lean"));
    res.allowed_project_olean_files = Some(Vec::new());
    cache
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .insert(key, res.clone());
    Ok(res)
}
#[allow(clippy::too_many_arguments)]
fn build_bwrap_args(
    work_dir: &Path,
    writable: bool,
    ro_paths: &[PathBuf],
    masks: &[PathBuf],
    ro_files: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
) -> Vec<OsString> {
    let mut b: Vec<OsString> = vec!["--ro-bind".into(), "/".into(), "/".into()];
    for m in ["/home", "/root", "/run", "/run/user", "/var", "/tmp"] {
        if Path::new(m).exists() {
            b.extend([
                "--size".into(),
                BWRAP_TMPFS_SIZE_BYTES.into(),
                "--tmpfs".into(),
                m.into(),
            ]);
        }
    }
    b.extend([
        "--dir".into(),
        "/tmp/home".into(),
        "--dev".into(),
        "/dev".into(),
        "--proc".into(),
        "/proc".into(),
        "--clearenv".into(),
    ]);
    let (mut bound, mut masked) = (BTreeSet::new(), BTreeSet::new());
    for p in ro_paths {
        if p.exists() && bound.insert(p.clone()) {
            b.extend(["--ro-bind".into(), p.into(), p.into()]);
        }
    }
    for d in masks {
        if d.exists() && masked.insert(d.clone()) {
            b.extend([
                "--size".into(),
                BWRAP_TMPFS_SIZE_BYTES.into(),
                "--tmpfs".into(),
                d.into(),
            ]);
        }
    }
    for f in ro_files {
        if f.is_file() && bound.insert(f.clone()) {
            b.extend(["--ro-bind".into(), f.into(), f.into()]);
        }
    }
    b.extend([
        (if writable { "--bind" } else { "--ro-bind" }).into(),
        work_dir.into(),
        work_dir.into(),
    ]);
    let mut has_path = false;
    for &(k, v) in envs {
        if k != "HOME" {
            has_path |= k == "PATH";
            b.extend(["--setenv".into(), k.into(), v.into()]);
        }
    }
    if !has_path {
        b.extend(["--setenv".into(), "PATH".into(), "/usr/bin:/bin".into()]);
    }
    b.extend([
        "--setenv".into(),
        "HOME".into(),
        "/tmp/home".into(),
        "--unshare-all".into(),
        "--hostname".into(),
        "wrela-sandbox".into(),
        "--new-session".into(),
        "--die-with-parent".into(),
        "--chdir".into(),
        work_dir.into(),
        "--".into(),
    ]);
    b.extend(args.iter().map(|a| a.to_os_string()));
    b
}
fn read_pipe_bounded<R: Read>(
    mut pipe: R,
    cap: usize,
    overflow: Arc<AtomicBool>,
) -> (Vec<u8>, bool) {
    let (mut buf, mut ch, mut trunc) = (Vec::new(), [0u8; 8192], false);
    loop {
        match pipe.read(&mut ch) {
            Ok(0) => break,
            Ok(n) if !trunc => {
                let rem = cap.saturating_sub(buf.len());
                if n <= rem {
                    buf.extend_from_slice(&ch[..n]);
                } else {
                    buf.extend_from_slice(&ch[..rem]);
                    trunc = true;
                    overflow.store(true, Ordering::Relaxed);
                }
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    (buf, trunc)
}
fn wait_with_timeout_bounded(
    mut child: std::process::Child,
    work_dir: &Path,
    timeout: Duration,
    cap: usize,
) -> Result<Output, ComparatorError> {
    let (op, ep) = (
        child
            .stdout
            .take()
            .ok_or_else(|| io_err(Some(work_dir.to_path_buf()), "missing stdout"))?,
        child
            .stderr
            .take()
            .ok_or_else(|| io_err(Some(work_dir.to_path_buf()), "missing stderr"))?,
    );
    let (oo, eo) = (
        Arc::new(AtomicBool::new(false)),
        Arc::new(AtomicBool::new(false)),
    );
    let (oh, eh) = (
        {
            let o = Arc::clone(&oo);
            thread::spawn(move || read_pipe_bounded(op, cap, o))
        },
        {
            let e = Arc::clone(&eo);
            thread::spawn(move || read_pipe_bounded(ep, cap, e))
        },
    );
    let start = Instant::now();
    let status = loop {
        if oo.load(Ordering::Relaxed) || eo.load(Ordering::Relaxed) {
            let _ = child.kill();
            let _ = child.wait();
            let _ = oh.join();
            let _ = eh.join();
            return Err(ComparatorError::LeanBuildFailed {
                stage: "bwrap output limit".into(),
                stderr: format!("exceeded {cap} byte cap"),
            });
        }
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if start.elapsed() >= timeout => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = oh.join();
                let _ = eh.join();
                return Err(ComparatorError::LeanBuildFailed {
                    stage: "bwrap timeout".into(),
                    stderr: format!("exceeded {}s", timeout.as_secs()),
                });
            }
            Ok(None) => thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = child.kill();
                let _ = oh.join();
                let _ = eh.join();
                return Err(io_err(Some(work_dir.to_path_buf()), e));
            }
        }
    };
    let ((stdout, ot), (stderr, et)) =
        (oh.join().unwrap_or_default(), eh.join().unwrap_or_default());
    if ot || et {
        return Err(ComparatorError::LeanBuildFailed {
            stage: "bwrap output limit".into(),
            stderr: format!("exceeded {cap} byte cap"),
        });
    }
    Ok(Output {
        status,
        stdout,
        stderr,
    })
}
#[allow(clippy::too_many_arguments)]
pub fn run_in_bwrap_sandbox_for_env(
    env: &TrustedLeanEnv,
    work_dir: &Path,
    writable: bool,
    extra_ro: &[PathBuf],
    args: &[&OsStr],
    envs: &[(&str, &str)],
    timeout: Duration,
    cap: usize,
) -> Result<Output, ComparatorError> {
    let bwrap = find_exe_on_path("bwrap")
        .ok_or_else(|| io_err(Some(work_dir.to_path_buf()), "`bwrap` not found on PATH"))?;
    let bargs = build_bwrap_args(
        work_dir,
        writable,
        &env.sandbox_readable_paths(extra_ro),
        &env.sandbox_masked_tmpfs_dirs(),
        env.allowed_project_olean_files.as_deref().unwrap_or(&[]),
        args,
        envs,
    );
    let child = Command::new(&bwrap)
        .env_clear()
        .args(&bargs)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| io_err(Some(work_dir.to_path_buf()), format!("spawn bwrap: {e}")))?;
    wait_with_timeout_bounded(child, work_dir, timeout, cap)
}
fn build_nanoda_config_json(export_path: &Path) -> JsonValue {
    let threads = std::env::var("LEAN_NUM_THREADS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .map(|n| n.clamp(1, 4))
        .unwrap_or(2);
    JsonValue::object(vec![
        ("use_stdin", JsonValue::Bool(false)),
        (
            "export_file_path",
            JsonValue::Str(export_path.display().to_string()),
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
        ("num_threads", JsonValue::Uint(threads)),
        ("nat_extension", JsonValue::Bool(true)),
        ("string_extension", JsonValue::Bool(true)),
    ])
}
fn run_bundled_kernel_sandboxed(
    env: &TrustedLeanEnv,
    ws: &Path,
    (name, exe, extra_args, is_nanoda): (&str, &str, &[&str], bool),
    exp: &Path,
    ncfg: &Path,
) -> Result<KernelDetail, ComparatorError> {
    let fail = |msg: String| {
        Ok(KernelDetail {
            name: name.into(),
            passed: false,
            judgement: "failure".into(),
            message: msg,
        })
    };
    let Some(ref sr) = env.lean_sysroot else {
        return fail("missing LEAN_SYSROOT".into());
    };
    let bin = sr.join("bin").join(exe);
    if !bin.is_file() {
        return fail(format!("missing {}", bin.display()));
    }
    let mut args: Vec<&OsStr> = std::iter::once(bin.as_os_str())
        .chain(extra_args.iter().map(|&a| OsStr::new(a)))
        .collect();
    args.push(if is_nanoda {
        ncfg.as_os_str()
    } else {
        exp.as_os_str()
    });
    let threads = std::env::var("LEAN_NUM_THREADS")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "2".into());
    let mut eo = vec![
        ("PATH", env.sandbox_path_env()),
        ("LEAN_ABORT_ON_PANIC", "1".into()),
        ("LEAN_NUM_THREADS", threads),
    ];
    if let Some(ref ld) = env.ld_library_path {
        eo.push(("LD_LIBRARY_PATH", ld.clone()));
    }
    let er: Vec<(&str, &str)> = eo.iter().map(|(k, v)| (*k, v.as_str())).collect();
    match run_in_bwrap_sandbox_for_env(
        env,
        ws,
        false,
        &[],
        &args,
        &er,
        DEFAULT_COMPARATOR_TIMEOUT,
        MAX_CAPTURE_BYTES,
    ) {
        Ok(out) if out.status.success() => Ok(KernelDetail {
            name: name.into(),
            passed: true,
            judgement: "success".into(),
            message: String::new(),
        }),
        Ok(out) => {
            let m = combine_process_output(&out);
            fail(if m.trim().is_empty() {
                format!("{name} exited {:?}", out.status.code())
            } else {
                m.trim().into()
            })
        }
        Err(ComparatorError::LeanBuildFailed { stage, stderr }) => {
            fail(format!("{stage}: {stderr}"))
        }
        Err(e) => Err(e),
    }
}
fn merge_parallel_kernel_verdicts(
    mut base: ComparatorVerdict,
    base_ok: bool,
    code: Option<i32>,
    stderr: &str,
    extra: Vec<KernelDetail>,
) -> Result<ComparatorVerdict, ComparatorError> {
    if !base_ok {
        base.accepted = false;
        if base.failure_stage.is_none() {
            base.failure_stage = Some("process_exit".into());
            base.failure_reason = Some(format!("lake exited {code:?}: {}", stderr.trim()));
        }
    }
    let mut all = base.kernel_details;
    let mut seen: BTreeSet<String> = all.iter().map(|k| k.name.clone()).collect();
    for kd in extra {
        if !seen.insert(kd.name.clone()) {
            return Err(ComparatorError::MalformedReport(format!(
                "duplicate kernel '{}'",
                kd.name
            )));
        }
        all.push(kd);
    }
    all.sort_by(|a, b| a.name.cmp(&b.name));
    let (tot, ok) = (all.len(), all.iter().filter(|k| k.passed).count());
    let mut accepted =
        base.accepted && base_ok && base.sandboxed && tot >= MIN_PARANOID_KERNELS && ok == tot;
    let (mut fs_s, mut fs_r) = (base.failure_stage, base.failure_reason);
    if !base.sandboxed {
        accepted = false;
        if fs_s.is_none() {
            fs_s = Some("sandbox".into());
            fs_r = Some("verifier ran without bwrap".into());
        }
    } else if fs_s.is_none() && (tot < MIN_PARANOID_KERNELS || ok != tot) {
        accepted = false;
        fs_s = Some("kernel_reports".into());
        fs_r = Some(format_kernel_fail(&all, ok, tot, MIN_PARANOID_KERNELS));
    }
    Ok(ComparatorVerdict {
        accepted,
        sandboxed: base.sandboxed,
        kernels_ok: ok,
        kernels_total: tot,
        kernel_details: all,
        decls: base.decls,
        failure_stage: fs_s,
        failure_reason: fs_r,
    })
}
fn run_lake_and_parallel_kernels(
    repo_root: &Path,
    env: &TrustedLeanEnv,
    ws: &Path,
    lake_args: &[OsString],
    exp: &Path,
) -> Result<(Output, Vec<KernelDetail>), ComparatorError> {
    for f in ["lean-toolchain", "lake-manifest.json"] {
        fs::copy(repo_root.join(f), ws.join(f)).map_err(|e| io_err(Some(repo_root.join(f)), e))?;
    }
    write_file(
        &ws.join("lakefile.toml"),
        "name = \"wrela_sandbox\"\nversion = \"0.1.0\"\n",
    )?;
    let np = ws.join("nanoda_config.json");
    write_file(&np, build_nanoda_config_json(exp).to_canonical_string())?;
    let lake = env
        .lean_sysroot
        .as_ref()
        .map(|sr| sr.join("bin").join("lake"))
        .filter(|p| p.is_file())
        .unwrap_or_else(|| PathBuf::from("lake"));
    let (br, kr) = thread::scope(|s| {
        let bh = s.spawn(|| {
            let child = trusted_lake_command(&lake, Some(env))
                .args(lake_args)
                .current_dir(ws)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .map_err(|e| io_err(None, format!("lake spawn: {e}")))?;
            wait_with_timeout_bounded(child, ws, DEFAULT_COMPARATOR_TIMEOUT, MAX_CAPTURE_BYTES)
        });
        let np_ref = &np;
        let khs: Vec<_> = BUNDLED_PARALLEL_KERNELS
            .iter()
            .map(|&spec| s.spawn(move || run_bundled_kernel_sandboxed(env, ws, spec, exp, np_ref)))
            .collect();
        (
            bh.join()
                .unwrap_or_else(|_| Err(io_err(None, "lake panicked"))),
            khs.into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err(io_err(None, "kernel panicked")))
                })
                .collect::<Vec<_>>(),
        )
    });
    let mut extra = Vec::with_capacity(kr.len());
    for r in kr {
        extra.push(r?);
    }
    Ok((br?, extra))
}
fn run_sandboxed_lean(
    env: &TrustedLeanEnv,
    ws: &Path,
    writable: bool,
    ro_stdlib: Option<&Path>,
    args: &[&OsStr],
    cap: usize,
) -> Result<Output, ComparatorError> {
    let extra_ro: Vec<PathBuf> = ro_stdlib.map(|p| vec![p.to_path_buf()]).unwrap_or_default();
    let eo = env.sandbox_env_vars(ro_stdlib, ws);
    let er: Vec<(&str, &str)> = eo.iter().map(|(k, v)| (*k, v.as_str())).collect();
    run_in_bwrap_sandbox_for_env(
        env,
        ws,
        writable,
        &extra_ro,
        args,
        &er,
        DEFAULT_SANDBOX_TIMEOUT,
        cap,
    )
}
fn compile_lean_sandboxed(
    env: &TrustedLeanEnv,
    ws: &Path,
    ro_stdlib: Option<&Path>,
    name: &str,
    file: &Path,
) -> Result<PathBuf, ComparatorError> {
    ensure_regular_non_symlink(file)?;
    let ol = ws.join(format!("{name}.olean"));
    let out = run_sandboxed_lean(
        env,
        ws,
        true,
        ro_stdlib,
        &[
            env.lean_bin.as_os_str(),
            OsStr::new("-Dlinter.all=false"),
            OsStr::new("-o"),
            ol.as_os_str(),
            file.as_os_str(),
        ],
        MAX_CAPTURE_BYTES,
    )?;
    if !out.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("compile {name} (sandboxed)"),
            stderr: combine_process_output(&out),
        });
    }
    ensure_regular_non_symlink(&ol)?;
    Ok(ol)
}
fn export_lean_sandboxed(
    env: &TrustedLeanEnv,
    ws: &Path,
    ro_stdlib: Option<&Path>,
    name: &str,
    roots: &[&str],
) -> Result<Vec<u8>, ComparatorError> {
    ensure_regular_non_symlink(&ws.join(format!("{name}.olean")))?;
    let bin = env
        .leanexport_bin
        .as_ref()
        .ok_or_else(|| ComparatorError::ExportFailed {
            module: name.into(),
            stderr: "leanexport not found".into(),
        })?;
    let (mut args, mut seen) = (
        vec![bin.as_os_str(), OsStr::new(name), OsStr::new("--")],
        BTreeSet::new(),
    );
    for &c in LEAN_SPECIAL_CONSTS.iter().chain(roots) {
        if seen.insert(c) {
            args.push(OsStr::new(c));
        }
    }
    let out = run_sandboxed_lean(
        env,
        ws,
        false,
        ro_stdlib,
        &args,
        MAX_LEANEXPORT_CAPTURE_BYTES,
    )?;
    if !out.status.success() || out.stdout.is_empty() {
        return Err(ComparatorError::ExportFailed {
            module: name.into(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        });
    }
    Ok(out.stdout)
}
fn stage_stdlib_mounts(
    env: &TrustedLeanEnv,
    mounts: &[StdlibMount],
) -> Result<Option<TempWorkspace>, ComparatorError> {
    if mounts.is_empty() {
        return Ok(None);
    }
    let (mut seen, ro_ws) = (BTreeSet::new(), TempWorkspace::create("stdlib_ro")?);
    for m in mounts {
        validate_stdlib_module_name(&m.module_name)?;
        if !seen.insert(m.module_name.as_str()) {
            return Err(ComparatorError::InvalidInput(format!(
                "duplicate stdlib mount '{}'",
                m.module_name
            )));
        }
        let bytes = if let Some(ref op) = m.olean_path {
            read_regular_non_symlink(op)?
        } else if let Some(ref src) = m.source_bytes {
            let ws = TempWorkspace::create("stdlib_src")?;
            let lp = ws.path().join(format!("{}.lean", m.module_name));
            write_file(&lp, src)?;
            read_regular_non_symlink(&compile_lean_sandboxed(
                env,
                ws.path(),
                Some(ro_ws.path()),
                &m.module_name,
                &lp,
            )?)?
        } else {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib mount '{}' missing olean/source",
                m.module_name
            )));
        };
        write_file(
            &ro_ws.path().join(format!("{}.olean", m.module_name)),
            &bytes,
        )?;
    }
    Ok(Some(ro_ws))
}
fn prepare_scoped_env(
    repo_root: &Path,
    scan: &[&str],
    _force_core_sync: bool,
) -> Result<(TrustedLeanEnv, TargetConeId, Vec<String>), ComparatorError> {
    let ensure_t = |t: &OleanTarget| -> Result<BTreeSet<String>, ComparatorError> {
        if let Some(c) = verify_olean_manifest_closure(repo_root, t) {
            return Ok(c);
        }
        sync_trusted_oleans(repo_root, t)?;
        verify_olean_manifest_closure(repo_root, t).ok_or_else(|| {
            ComparatorError::InvalidInput(format!(
                ".olean manifest '{}' failed verification after sync",
                t.slug()
            ))
        })
    };
    let mut expected = ensure_t(&select_core_olean_target(scan))?;
    let cone = compute_target_cone_identity(repo_root, &collect_and_validate_target_imports(scan)?)
        .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?;
    if !cone.modules.is_empty() {
        expected.extend(ensure_t(&OleanTarget::target_cone(&cone.modules)?)?);
    }
    Ok((
        resolve_trusted_lean_env(repo_root)?.with_verified_olean_closure(repo_root, &expected)?,
        cone.target_cone_id,
        cone.modules,
    ))
}
pub struct StdlibVerificationArtifacts {
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub verdict: ComparatorVerdict,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
}
pub fn verify_stdlib_module(
    repo_root: &Path,
    lib_name: &str,
    lib_src: &str,
    parents: &[StdlibMount],
) -> Result<StdlibVerificationArtifacts, ComparatorError> {
    validate_stdlib_module_name(lib_name)?;
    check_stdlib_source_forbidden_constructs(lib_name, lib_src)?;
    let mut scan = vec![lib_src];
    for pm in parents {
        validate_stdlib_module_name(&pm.module_name)?;
        if pm.module_name == lib_name {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib '{lib_name}' collides with parent"
            )));
        }
        if let Some(ref b) = pm.source_bytes
            && let Ok(s) = std::str::from_utf8(b)
        {
            scan.push(s);
        }
    }
    let (env, cone_id_before, cone_mods_before) = prepare_scoped_env(repo_root, &scan, true)?;
    let (ro_ws, lib_ws) = (
        stage_stdlib_mounts(&env, parents)?,
        TempWorkspace::create("stdlib")?,
    );
    let (ro_path, lp) = (
        ro_ws.as_ref().map(TempWorkspace::path),
        lib_ws.path().join(format!("{lib_name}.lean")),
    );
    write_file(&lp, lib_src)?;
    let olean_bytes = read_regular_non_symlink(&compile_lean_sandboxed(
        &env,
        lib_ws.path(),
        ro_path,
        lib_name,
        &lp,
    )?)?;
    let inspected = inspect_stdlib_module_sandboxed(&env, lib_ws.path(), ro_path, lib_name)?;
    let verified_set: BTreeSet<&str> = cone_mods_before.iter().map(String::as_str).collect();
    for imp in &inspected.imports {
        if imp == "WrelaCI" || imp.starts_with("WrelaCI.") {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib '{lib_name}' imports forbidden '{imp}'"
            )));
        }
        if imp == "WrelaTargets" {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib '{lib_name}' imports bare 'WrelaTargets'"
            )));
        }
        if imp.starts_with("WrelaTargets.") {
            validate_target_module_name(imp)
                .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?;
            if !verified_set.contains(imp.as_str()) {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib '{lib_name}' loaded unverified target import '{imp}'"
                )));
            }
        }
    }
    let cone_after = compute_target_cone_identity(repo_root, &cone_mods_before)
        .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?;
    if cone_after.target_cone_id != cone_id_before || cone_after.modules != cone_mods_before {
        return Err(ComparatorError::InvalidInput(
            "target_cone_id drifted during stdlib verification".into(),
        ));
    }
    let pnames: BTreeSet<&str> = parents.iter().map(|m| m.module_name.as_str()).collect();
    let deps: Vec<String> = inspected
        .imports
        .iter()
        .filter_map(|i| {
            let t = i.split('.').next().unwrap_or("");
            pnames.contains(t).then(|| t.to_string())
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let root_refs: Vec<&str> = inspected.const_names.iter().map(String::as_str).collect();
    let export_bytes = export_lean_sandboxed(&env, lib_ws.path(), ro_path, lib_name, &root_refs)?;
    verify_export_axioms_permitted(&export_bytes)?;
    let chk_ws = TempWorkspace::create("stdlib_check")?;
    let exp_p = chk_ws.path().join("stdlib.ndjson");
    write_file(&exp_p, &export_bytes)?;
    let lake_args = vec![
        OsString::from("check"),
        "--json".into(),
        "--from-export".into(),
        exp_p.as_os_str().to_os_string(),
    ];
    let (out, extra) =
        run_lake_and_parallel_kernels(repo_root, &env, chk_ws.path(), &lake_args, &exp_p)?;
    let base = parse_lake_verdict_report(
        &String::from_utf8_lossy(&out.stdout),
        "lake check",
        &["resolve_dependencies", "build_report", "check_axioms"],
        &["check_axioms"],
        None,
        inspected.const_names.clone(),
        1,
    )?;
    let verdict = merge_parallel_kernel_verdicts(
        base,
        out.status.success(),
        out.status.code(),
        &String::from_utf8_lossy(&out.stderr),
        extra,
    )?;
    if !verdict.accepted {
        return Err(ComparatorError::Rejected(verdict));
    }
    Ok(StdlibVerificationArtifacts {
        olean_bytes,
        export_bytes,
        const_names: inspected.const_names,
        deps,
        verdict,
        target_cone_id: cone_after.target_cone_id,
        target_modules: cone_after.modules,
    })
}
pub fn combine_process_output(output: &Output) -> String {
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
pub struct VerificationArtifacts {
    pub challenge_export: Vec<u8>,
    pub solution_export: Vec<u8>,
    pub verdict: ComparatorVerdict,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
}
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_challenge_and_solution_impl(
    repo_root: &Path,
    ch_lean: &str,
    sol_lean: Option<&str>,
    pre_exp: Option<&[u8]>,
    stdlib_mounts: &[StdlibMount],
    def_names: &[&str],
    thm_names: &[&str],
    do_sync: bool,
    req_consts: Option<&[&str]>,
    ch_check: ChallengeCheck<'_>,
) -> Result<VerificationArtifacts, ComparatorError> {
    if sol_lean.is_some() == pre_exp.is_some() {
        return Err(ComparatorError::InvalidInput(
            "specify exactly one of solution-lean or solution-export".into(),
        ));
    }
    check_challenge_source_forbidden_constructs(ch_lean)?;
    if let Some(s) = sol_lean {
        check_solution_source_forbidden_constructs(s)?;
    }
    for m in stdlib_mounts {
        validate_stdlib_module_name(&m.module_name)?;
        if m.source_bytes.is_none() {
            return Err(ComparatorError::InvalidInput(format!(
                "prooflib mount '{}' missing source_bytes; source is required so transitive WrelaTargets dependencies are audited",
                m.module_name
            )));
        }
    }
    if let Some(exp) = pre_exp {
        verify_export_axioms_permitted(exp)?;
    }
    let mut scan = vec![ch_lean];
    if let Some(s) = sol_lean {
        scan.push(s);
    }
    for m in stdlib_mounts {
        if let Some(ref b) = m.source_bytes {
            let s = std::str::from_utf8(b).map_err(|e| {
                ComparatorError::InvalidInput(format!(
                    "prooflib mount '{}' source is not valid UTF-8: {e}",
                    m.module_name
                ))
            })?;
            scan.push(s);
        }
    }
    let (env, cone_id_before, cone_mods_before) = prepare_scoped_env(repo_root, &scan, do_sync)?;
    let (ch_res, sol_res) = thread::scope(|s| {
        let ch = s.spawn(|| -> Result<Vec<u8>, ComparatorError> {
            let ws = TempWorkspace::create("challenge")?;
            let lp = ws.path().join("Challenge.lean");
            write_file(&lp, ch_lean)?;
            compile_lean_sandboxed(&env, ws.path(), None, "Challenge", &lp)?;
            let mut roots: Vec<&str> = def_names.to_vec();
            roots.extend_from_slice(thm_names);
            if matches!(
                ch_check,
                ChallengeCheck::WasmApp { .. }
                    | ChallengeCheck::WasmSimdApp { .. }
                    | ChallengeCheck::WasmSharedRegionsApp { .. }
            ) {
                roots.push("canonicalBehavior");
                roots.push("canonicalDeploy");
            }
            let exp = export_lean_sandboxed(&env, ws.path(), None, "Challenge", &roots)?;
            match ch_check {
                ChallengeCheck::None => {}
                ChallengeCheck::App {
                    beh,
                    dep,
                    words,
                    cost,
                    min_n,
                    max_n,
                    authored,
                } => verify_challenge_export(&exp, beh, dep, words, cost, min_n, max_n, authored)?,
                ChallengeCheck::WasmApp {
                    beh,
                    dep,
                    raw_bytes,
                    artifact_sha256,
                    cost,
                    min_n,
                    max_n,
                } => verify_wasm_challenge_export(
                    &exp,
                    beh,
                    dep,
                    raw_bytes,
                    artifact_sha256,
                    cost,
                    min_n,
                    max_n,
                )?,
                ChallengeCheck::WasmSimdApp {
                    beh,
                    dep,
                    raw_bytes,
                    artifact_sha256,
                    cost,
                    min_n,
                    max_n,
                } => verify_wasm_simd_challenge_export(
                    &exp,
                    beh,
                    dep,
                    raw_bytes,
                    artifact_sha256,
                    cost,
                    min_n,
                    max_n,
                )?,
                ChallengeCheck::WasmSharedRegionsApp {
                    beh,
                    dep,
                    raw_bytes,
                    artifact_sha256,
                    cost,
                    min_n,
                    max_n,
                    expected_pages,
                    expected_min_workers,
                    expected_max_workers,
                } => {
                    let _ = verify_wasm_shared_regions_challenge_export(
                        &exp,
                        beh,
                        dep,
                        raw_bytes,
                        artifact_sha256,
                        cost,
                        min_n,
                        max_n,
                        expected_pages,
                        expected_min_workers,
                        expected_max_workers,
                    )?;
                }
                ChallengeCheck::WasmAdapter {
                    raw_bytes,
                    artifact_sha256,
                } => verify_adapter_challenge_export(&exp, raw_bytes, artifact_sha256)?,
                ChallengeCheck::Refute { beh } => verify_refute_challenge_export(&exp, beh)?,
            }
            Ok(exp)
        });
        let sol = s.spawn(|| -> Result<Vec<u8>, ComparatorError> {
            if let Some(exp) = pre_exp {
                return Ok(exp.to_vec());
            }
            let ro_ws = stage_stdlib_mounts(&env, stdlib_mounts)?;
            let ro_p = ro_ws.as_ref().map(TempWorkspace::path);
            let ws = TempWorkspace::create("solution")?;
            let lp = ws.path().join("Solution.lean");
            write_file(&lp, sol_lean.unwrap())?;
            compile_lean_sandboxed(&env, ws.path(), ro_p, "Solution", &lp)?;
            let mut roots: Vec<&str> = def_names.to_vec();
            roots.extend_from_slice(thm_names);
            export_lean_sandboxed(&env, ws.path(), ro_p, "Solution", &roots)
        });
        (
            ch.join()
                .unwrap_or_else(|_| Err(io_err(None, "Challenge panicked"))),
            sol.join()
                .unwrap_or_else(|_| Err(io_err(None, "Solution panicked"))),
        )
    });
    let (challenge_export, solution_export) = (ch_res?, sol_res?);
    verify_export_axioms_permitted(&solution_export)?;
    // Verify that every WrelaTargets.* module referenced transitively in solution_export
    // (including indirect imports through --prooflib) was captured in cone_mods_before!
    let verified_target_set: BTreeSet<&str> = cone_mods_before.iter().map(String::as_str).collect();
    for referenced_target in extract_referenced_target_modules(repo_root, &solution_export)? {
        if !verified_target_set.contains(referenced_target.as_str()) {
            return Err(ComparatorError::InvalidInput(format!(
                "exported solution references unverified target module '{referenced_target}' outside target_cone_id"
            )));
        }
    }
    if let Some(req) = req_consts
        && !req.is_empty()
    {
        let owned: Vec<String> = req.iter().map(|s| (*s).into()).collect();
        if !export_references_any_const_from_roots(
            &solution_export,
            if thm_names.is_empty() {
                def_names
            } else {
                thm_names
            },
            &owned,
        ) {
            return Err(ComparatorError::InvalidInput(format!(
                "exported solution missing required symbol ({})",
                req.join(", ")
            )));
        }
    }
    let comp_ws = TempWorkspace::create("comp")?;
    let (cfg_p, ch_p, sol_p) = (
        comp_ws.path().join("comparator.json"),
        comp_ws.path().join("challenge.ndjson"),
        comp_ws.path().join("solution.ndjson"),
    );
    write_file(
        &cfg_p,
        build_comparator_config_json("Challenge", "Solution", def_names, thm_names)
            .to_pretty_string(),
    )?;
    write_file(&ch_p, &challenge_export)?;
    write_file(&sol_p, &solution_export)?;
    let lake_args = vec![
        OsString::from("comparator"),
        "--json".into(),
        "--config".into(),
        cfg_p.as_os_str().to_os_string(),
        "--challenge-from-export".into(),
        ch_p.as_os_str().to_os_string(),
        "--solution-from-export".into(),
        sol_p.as_os_str().to_os_string(),
    ];
    let (out, extra) =
        run_lake_and_parallel_kernels(repo_root, &env, comp_ws.path(), &lake_args, &sol_p)?;
    let base = parse_lake_verdict_report(
        &String::from_utf8_lossy(&out.stdout),
        "lake comparator",
        &[
            "resolve_dependencies",
            "build_challenge",
            "export_challenge",
            "build_solution",
            "export_solution",
            "compare_statements",
            "check_axioms",
        ],
        &["compare_statements", "check_axioms"],
        Some(("Challenge", "Solution", def_names, thm_names)),
        Vec::new(),
        1,
    )?;
    let verdict = merge_parallel_kernel_verdicts(
        base,
        out.status.success(),
        out.status.code(),
        &String::from_utf8_lossy(&out.stderr),
        extra,
    )?;
    if !verdict.accepted {
        return Err(ComparatorError::Rejected(verdict));
    }
    if !cone_mods_before.is_empty()
        && compute_target_cone_identity(repo_root, &cone_mods_before)
            .map_err(|e| ComparatorError::InvalidInput(e.to_string()))?
            .target_cone_id
            != cone_id_before
    {
        return Err(ComparatorError::InvalidInput(
            "target_cone_id drifted during verification".into(),
        ));
    }
    Ok(VerificationArtifacts {
        challenge_export,
        solution_export,
        verdict,
        target_cone_id: cone_id_before,
        target_modules: cone_mods_before,
    })
}
fn build_fast_try_proof_check_lean(challenge_lean: &str) -> Option<(String, Vec<String>)> {
    let (mut imps, mut blocks, mut cur, mut in_decl) =
        (Vec::new(), Vec::new(), String::new(), false);
    for line in challenge_lean.lines() {
        let t = line.trim();
        if !in_decl {
            if t.is_empty() || t.starts_with("--") {
                continue;
            }
            if t.starts_with("import ") {
                imps.push(t.to_string());
                continue;
            }
            if t.starts_with("def ") || t.starts_with("theorem ") {
                in_decl = true;
                cur.clear();
                cur.push_str(line);
                cur.push('\n');
                continue;
            }
            return None;
        }
        if t.starts_with("def ") || t.starts_with("theorem ") {
            blocks.push(std::mem::take(&mut cur));
        }
        cur.push_str(line);
        cur.push('\n');
    }
    if in_decl && !cur.trim().is_empty() {
        blocks.push(cur);
    }
    if blocks.is_empty() {
        return None;
    }
    let (mut script, mut syms) = (
        format!(
            "{}\nimport Solution\n\nnamespace _WrelaTryVerify\n",
            imps.join("\n")
        ),
        Vec::with_capacity(blocks.len()),
    );
    for b in &blocks {
        let t = b.trim();
        let (is_thm, rest) = if let Some(r) = t.strip_prefix("def ") {
            (false, r.trim_start())
        } else {
            (true, t.strip_prefix("theorem ")?.trim_start())
        };
        let ne = rest
            .find(|c: char| c.is_whitespace() || c == ':')
            .unwrap_or(rest.len());
        let name = &rest[..ne];
        if name.is_empty()
            || !name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        {
            return None;
        }
        let ty = rest[ne..]
            .trim_start()
            .strip_prefix(':')?
            .trim_start()
            .trim_end()
            .strip_suffix("sorry")?
            .trim_end()
            .strip_suffix(":=")?
            .trim();
        if ty.is_empty() {
            return None;
        }
        let (kw, pfx) = if is_thm {
            ("theorem", "_check_thm_")
        } else {
            ("def", "_check_def_")
        };
        script.push_str(&format!("{kw} {pfx}{name} : ({ty}) := @_root_.{name}\n"));
        syms.push(format!("_WrelaTryVerify.{pfx}{name}"));
    }
    script.push_str("end _WrelaTryVerify\n\n");
    for s in &syms {
        script.push_str(&format!("#print axioms {s}\n"));
    }
    Some((script, syms))
}
fn verify_print_axioms_stdout(stdout: &str, expected: &[String]) -> Result<(), String> {
    let permitted: BTreeSet<&str> = PERMITTED_AXIOMS.iter().copied().collect();
    let (mut seen, mut errs) = (BTreeSet::new(), Vec::new());
    for line in stdout.lines().map(str::trim) {
        let Some(rest) = line.strip_prefix('\'') else {
            continue;
        };
        let Some(eq) = rest.find('\'') else {
            continue;
        };
        let (sym, tail) = (&rest[..eq], rest[eq + 1..].trim());
        if tail == "does not depend on any axioms" {
            seen.insert(sym.to_string());
        } else if let Some(lp) = tail.strip_prefix("depends on axioms:") {
            let inner = lp
                .trim()
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| format!("malformed #print axioms: {line}"))?;
            seen.insert(sym.to_string());
            for ax in inner.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                if !permitted.contains(ax) {
                    errs.push(format!(
                        "try-proof error: '{sym}' depends on forbidden axiom '{ax}'"
                    ));
                }
            }
        }
    }
    for exp in expected {
        if !seen.contains(exp) {
            errs.push(format!(
                "try-proof error: missing #print axioms for '{exp}'"
            ));
        }
    }
    if errs.is_empty() {
        Ok(())
    } else {
        Err(errs.join("\n"))
    }
}
fn append_stream(dst: &mut String, extra: &str) {
    if !extra.is_empty() {
        if !dst.is_empty() && !dst.ends_with('\n') {
            dst.push('\n');
        }
        dst.push_str(extra);
    }
}
pub fn run_try_proof(
    repo_root: &Path,
    ch_lean: &str,
    sol_lean: &str,
    stdlib_mounts: &[StdlibMount],
) -> Result<TryProofReport, ComparatorError> {
    for m in stdlib_mounts {
        validate_stdlib_module_name(&m.module_name)?;
    }
    check_challenge_source_forbidden_constructs(ch_lean)?;
    if let Err(err) = check_solution_source_forbidden_constructs(sol_lean) {
        return Ok(TryProofReport {
            ok: false,
            stdout: String::new(),
            stderr: format!("try-proof rejected forbidden construct in Solution.lean: {err}"),
        });
    }
    let mut scan = vec![ch_lean, sol_lean];
    for m in stdlib_mounts {
        if let Some(ref b) = m.source_bytes
            && let Ok(s) = std::str::from_utf8(b)
        {
            scan.push(s);
        }
    }
    let (env, _, _) = prepare_scoped_env(repo_root, &scan, false)?;
    let (ro_ws, sol_ws) = (
        stage_stdlib_mounts(&env, stdlib_mounts)?,
        TempWorkspace::create("tryproof_sol")?,
    );
    let (ro_p, sol_p, sol_ol) = (
        ro_ws.as_ref().map(TempWorkspace::path),
        sol_ws.path().join("Solution.lean"),
        sol_ws.path().join("Solution.olean"),
    );
    write_file(&sol_p, sol_lean)?;
    let run_sol = || {
        run_sandboxed_lean(
            &env,
            sol_ws.path(),
            true,
            ro_p,
            &[
                env.lean_bin.as_os_str(),
                OsStr::new("-Dlinter.all=false"),
                OsStr::new("-o"),
                sol_ol.as_os_str(),
                sol_p.as_os_str(),
            ],
            MAX_CAPTURE_BYTES,
        )
    };
    if let Some((script, syms)) = build_fast_try_proof_check_lean(ch_lean) {
        let so = run_sol()?;
        let (mut stdout, mut stderr) = (
            String::from_utf8_lossy(&so.stdout).into_owned(),
            String::from_utf8_lossy(&so.stderr).into_owned(),
        );
        if !so.status.success() {
            return Ok(TryProofReport {
                ok: false,
                stdout,
                stderr,
            });
        }
        ensure_regular_non_symlink(&sol_ol)?;
        let chk_ws = TempWorkspace::create("tryproof_check")?;
        let cf = chk_ws.path().join("_WrelaCheck.lean");
        write_file(&cf, &script)?;
        let mut ro = vec![sol_ws.path().to_path_buf()];
        if let Some(p) = ro_p {
            ro.push(p.to_path_buf());
        }
        let eo = env.sandbox_env_vars(ro_p, sol_ws.path());
        let er: Vec<(&str, &str)> = eo.iter().map(|(k, v)| (*k, v.as_str())).collect();
        let co = run_in_bwrap_sandbox_for_env(
            &env,
            chk_ws.path(),
            false,
            &ro,
            &[
                env.lean_bin.as_os_str(),
                OsStr::new("-Dlinter.all=false"),
                cf.as_os_str(),
            ],
            &er,
            DEFAULT_SANDBOX_TIMEOUT,
            MAX_CAPTURE_BYTES,
        )?;
        let cs = String::from_utf8_lossy(&co.stdout);
        append_stream(&mut stdout, &cs);
        append_stream(&mut stderr, &String::from_utf8_lossy(&co.stderr));
        if !co.status.success() {
            return Ok(TryProofReport {
                ok: false,
                stdout,
                stderr,
            });
        }
        if let Err(ax) = verify_print_axioms_stdout(&cs, &syms) {
            append_stream(&mut stderr, &ax);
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
    let ch_ws = TempWorkspace::create("tryproof_ch")?;
    let ch_p = ch_ws.path().join("Challenge.lean");
    write_file(&ch_p, ch_lean)?;
    let _ = compile_lean_sandboxed(&env, ch_ws.path(), None, "Challenge", &ch_p)?;
    let so = run_sol()?;
    let (mut stdout, mut stderr) = (
        String::from_utf8_lossy(&so.stdout).into_owned(),
        String::from_utf8_lossy(&so.stderr).into_owned(),
    );
    if !so.status.success() {
        return Ok(TryProofReport {
            ok: false,
            stdout,
            stderr,
        });
    }
    ensure_regular_non_symlink(&sol_ol)?;
    let chk_ws = TempWorkspace::create("tryproof_check")?;
    let sp = chk_ws.path().join("TryCheck.lean");
    let script = concat!(
        "import Lean\nopen Lean Meta\nprivate def isPermittedAxiom (n : Name) : Bool := n == `propext || n == `Quot.sound || n == `Classical.choice\nprivate def isUserDecl (n : Name) : Bool := !n.isInternalDetail && !isPrivateName n\nprivate def replaceHoles (hm : Std.HashMap Name Expr) (e : Expr) : Expr := e.replace fun s => match s with | .const n _ => hm[n]? | _ => none\nprivate partial def withHoleLocals (holes : List (Name × Expr)) (hm : Std.HashMap Name Expr) (k : Std.HashMap Name Expr → MetaM Bool) : MetaM Bool := match holes with | [] => k hm | (nm, ty) :: rest => withLocalDeclD nm (replaceHoles hm ty) fun fv => withHoleLocals rest (hm.insert nm fv) k\n",
        "def main : IO Unit := do\n  initSearchPath (← findSysroot)\n  let envCh ← importModules #[{ module := `Challenge }] {}\n  let envSol ← importModules #[{ module := `Solution }] {}\n  let some chIdx := envCh.getModuleIdx? `Challenge | throw (IO.userError \"Challenge module not found\")\n  let mut reqDecls : Array (Name × ConstantInfo) := #[]\n  let mut holeDefs : List (Name × Expr) := []\n  for n in envCh.header.moduleData[chIdx]!.constNames do\n    if isUserDecl n then if let some ci := envCh.constants.find? n then match ci with\n      | .defnInfo v => do reqDecls := reqDecls.push (n, ci); if v.value.getUsedConstants.contains `sorryAx then holeDefs := holeDefs ++ [(n, v.type)]\n      | .thmInfo _ => reqDecls := reqDecls.push (n, ci)\n      | _ => pure ()\n  if reqDecls.isEmpty then throw (IO.userError \"try-proof: Challenge.lean declares zero user decls\")\n  let mut errors : Array String := #[]\n",
        "  if let some solIdx := envSol.getModuleIdx? `Solution then\n    if (Lean.Compiler.CSimp.ext.ext.getModuleEntries envSol solIdx).size > 0 then errors := errors.push \"Solution registers forbidden @[csimp]\"\n    if (Lean.Parser.parserExtension.ext.getModuleEntries envSol solIdx).size > 0 then errors := errors.push \"Solution registers forbidden syntax\"\n    if (Lean.Elab.macroAttribute.ext.ext.getModuleEntries envSol solIdx).size > 0 then errors := errors.push \"Solution registers forbidden macro\"\n    if (Lean.Elab.Command.commandElabAttribute.ext.ext.getModuleEntries envSol solIdx).size > 0 then errors := errors.push \"Solution registers forbidden command_elab\"\n    if (Lean.Elab.Term.termElabAttribute.ext.ext.getModuleEntries envSol solIdx).size > 0 then errors := errors.push \"Solution registers forbidden term_elab\"\n    if (Lean.Elab.Tactic.tacticElabAttribute.ext.ext.getModuleEntries envSol solIdx).size > 0 then errors := errors.push \"Solution registers forbidden tactic_elab\"\n    if (Lean.regularInitAttr.ext.getModuleEntries envSol solIdx).size > 0 then errors := errors.push \"Solution registers forbidden initialize\"\n    if (Lean.builtinInitAttr.ext.getModuleEntries envSol solIdx).size > 0 then errors := errors.push \"Solution registers forbidden builtin_initialize\"\n    for sn in envSol.header.moduleData[solIdx]!.constNames do\n      if let some sci := envSol.constants.find? sn then\n        if (Lean.Compiler.getImplementedBy? envSol sn).isSome then errors := errors.push s!\"Solution '{sn}' uses @[implemented_by]\"\n        if Lean.isExtern envSol sn then errors := errors.push s!\"Solution '{sn}' uses @[extern]\"\n        match sci with | .opaqueInfo _ => errors := errors.push s!\"Solution '{sn}' is opaque\" | .defnInfo v => if v.safety != DefinitionSafety.safe then errors := errors.push s!\"Solution '{sn}' unsafe def\" | .inductInfo v => if v.isUnsafe then errors := errors.push s!\"Solution '{sn}' unsafe induct\" | .ctorInfo v => if v.isUnsafe then errors := errors.push s!\"Solution '{sn}' unsafe ctor\" | .recInfo v => if v.isUnsafe then errors := errors.push s!\"Solution '{sn}' unsafe rec\" | _ => pure ()\n",
        "  let coreCtx : Core.Context := { fileName := \"TryCheck.lean\", fileMap := FileMap.ofString \"\" }\n  let coreState : Core.State := { env := envSol }\n  for (n, ciCh) in reqDecls do match envSol.constants.find? n with\n    | none => errors := errors.push s!\"missing required declaration '{n}'\"\n    | some ciSol =>\n      let kindOk := match ciCh, ciSol with | .defnInfo _, .defnInfo v => v.safety == DefinitionSafety.safe | .thmInfo _, .thmInfo _ => true | _, _ => false\n      if !kindOk then errors := errors.push s!\"incompatible kind for '{n}'\"\n      else if ciCh.levelParams.length != ciSol.levelParams.length then errors := errors.push s!\"universe mismatch for '{n}'\"\n      else\n        let chTy := if ciCh.levelParams == ciSol.levelParams then ciCh.type else ciCh.type.instantiateLevelParams ciCh.levelParams (ciSol.levelParams.map Level.param)\n        let isHole := match ciCh with | .defnInfo v => v.value.getUsedConstants.contains `sorryAx | _ => false\n        let chk : MetaM Bool := if isHole then Meta.isDefEq chTy ciSol.type else withHoleLocals holeDefs {} fun hm => Meta.isDefEq (replaceHoles hm chTy) (replaceHoles hm ciSol.type)\n        match ← (chk.run'.toIO coreCtx coreState).toBaseIO with | .error e => errors := errors.push s!\"type check failed for '{n}': {e}\" | .ok (false, _) => errors := errors.push s!\"statement type mismatch for '{n}'\" | .ok (true, _) => pure ()\n        match ← ((Lean.collectAxioms n : CoreM (Array Name)).toIO coreCtx coreState).toBaseIO with | .error e => errors := errors.push s!\"axiom inspection failed for '{n}': {e}\" | .ok (axs, _) => for ax in axs do if !isPermittedAxiom ax then errors := errors.push s!\"'{n}' depends on forbidden axiom '{ax}'\"\n  if !errors.isEmpty then for e in errors do IO.eprintln s!\"try-proof error: {e}\"; IO.Process.exit 1\n",
    );
    write_file(&sp, script)?;
    let mut lp = Vec::new();
    if !env.lean_path.is_empty() {
        lp.push(env.lean_path.clone());
    }
    if let Some(ro) = ro_p {
        lp.push(ro.display().to_string());
    }
    lp.push(ch_ws.path().display().to_string());
    lp.push(sol_ws.path().display().to_string());
    let mut eo = vec![
        ("PATH", env.sandbox_path_env()),
        ("LEAN_PATH", lp.join(":")),
    ];
    if let Some(ref sr) = env.lean_sysroot {
        eo.push(("LEAN_SYSROOT", sr.display().to_string()));
    }
    if let Some(ref ld) = env.ld_library_path {
        eo.push(("LD_LIBRARY_PATH", ld.clone()));
    }
    let er: Vec<(&str, &str)> = eo.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let mut ro = vec![ch_ws.path().to_path_buf(), sol_ws.path().to_path_buf()];
    if let Some(p) = ro_p {
        ro.push(p.to_path_buf());
    }
    let co = run_in_bwrap_sandbox_for_env(
        &env,
        chk_ws.path(),
        false,
        &ro,
        &[
            env.lean_bin.as_os_str(),
            OsStr::new("--run"),
            sp.as_os_str(),
        ],
        &er,
        DEFAULT_SANDBOX_TIMEOUT,
        MAX_CAPTURE_BYTES,
    )?;
    append_stream(&mut stdout, &String::from_utf8_lossy(&co.stdout));
    append_stream(&mut stderr, &String::from_utf8_lossy(&co.stderr));
    Ok(TryProofReport {
        ok: co.status.success(),
        stdout,
        stderr,
    })
}
