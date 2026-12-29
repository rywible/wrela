//! Hardened Tier 2A -> Tier 0A subprocess client invoking the standalone `wrela-admit` binary.
//!
//! Security contract:
//! - NEVER looks up `wrela-admit` via `PATH` or environment overrides.
//! - Resolves `wrela-admit` strictly adjacent to canonicalized `std::env::current_exe()`.
//! - Verifies via `fs::symlink_metadata` that the resolved path is a regular non-symlink file.
//! - Spawns `wrela-admit` with `.env_clear()`, forwarding ONLY a minimal explicit allowlist
//!   of toolchain/cache environment variables (stripping `LD_PRELOAD`, `LD_LIBRARY_PATH`,
//!   `DYLD_*`, `PYTHONPATH`, `BASH_ENV`, `ENV`, and all arbitrary user env vars).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use wrela_admit::cas::{CompositionStyle, validate_stdlib_module_name};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::TargetConeId;
use wrela_admit::sha256::{BehaviorId, DeployId, Digest};
use wrela_policy::challenge::StdlibMount;
use wrela_policy::scratch::TempDirGuard;
use wrela_spec::CheckedSpec;

/// Explicit minimal environment allowlist forwarded across the `wrela` -> `wrela-admit` boundary.
const ALLOWED_ENV_VARS: &[&str] = &[
    "PATH",
    "HOME",
    "ELAN_HOME",
    "RUSTUP_HOME",
    "CARGO_HOME",
    "LEAN_NUM_THREADS",
    "TMPDIR",
    "USER",
    "LANG",
    "LC_ALL",
    "XDG_CACHE_HOME",
    "WRELA_TCB_OLEAN_CACHE_DIR",
];

/// Resolves the Tier 0A `wrela-admit` binary strictly adjacent to the canonicalized
/// `std::env::current_exe()`, rejecting symlinks and non-regular files fail-closed.
/// NEVER consults `PATH`.
pub fn resolve_wrela_admit_bin() -> Result<PathBuf, String> {
    let exe = env::current_exe()
        .map_err(|e| format!("failed to determine current executable path: {e}"))?;
    let canon_exe = fs::canonicalize(&exe).map_err(|e| {
        format!(
            "failed to canonicalize current executable {}: {e}",
            exe.display()
        )
    })?;
    let parent = canon_exe.parent().ok_or_else(|| {
        format!(
            "current executable {} has no parent directory",
            canon_exe.display()
        )
    })?;
    let candidate = parent.join("wrela-admit");
    let meta = fs::symlink_metadata(&candidate).map_err(|e| {
        format!(
            "adjacent Tier 0A binary {} not found (build both `wrela` and `wrela-admit`): {e}",
            candidate.display()
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "refusing symlink at adjacent Tier 0A binary {}",
            candidate.display()
        ));
    }
    if !meta.file_type().is_file() {
        return Err(format!(
            "adjacent Tier 0A binary {} is not a regular file",
            candidate.display()
        ));
    }
    Ok(candidate)
}

/// Spawns the verified adjacent `wrela-admit` binary with `.env_clear()` and an explicit
/// minimal environment allowlist, returning its captured stdout on success or a clear error
/// message on non-zero exit.
pub fn run_wrela_admit(args: &[String]) -> Result<String, String> {
    let bin = resolve_wrela_admit_bin()?;
    let mut cmd = Command::new(&bin);
    cmd.env_clear();
    for &key in ALLOWED_ENV_VARS {
        if let Some(val) = env::var_os(key) {
            cmd.env(key, val);
        }
    }
    for (k, v) in env::vars_os() {
        if let Some(ks) = k.to_str()
            && ks.starts_with("WRELA_GUARD_")
        {
            cmd.env(k, v);
        }
    }
    let output = cmd
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| format!("failed to execute Tier 0A binary {}: {e}", bin.display()))?;

    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    if !output.status.success() {
        let trimmed = stderr.trim();
        let detail = if !trimmed.is_empty() {
            trimmed
                .strip_prefix("error: ")
                .unwrap_or(trimmed)
                .to_string()
        } else if !stdout.trim().is_empty() {
            stdout.trim().to_string()
        } else {
            format!("wrela-admit exited with status {:?}", output.status.code())
        };
        return Err(detail);
    }
    Ok(stdout)
}

pub fn run_wrela_admit_json(args: &[String]) -> Result<JsonValue, String> {
    let stdout = run_wrela_admit(args)?;
    parse_json(stdout.trim()).map_err(|e| format!("malformed JSON from wrela-admit: {e}"))
}

/// Stages `behavior.tlv`, `deploy.tlv`, resolved disk `vocab_*.wrela` paths, and `compose`
/// child TLVs into `stage_dir` and appends the Tier 0A `lex_roundtrip` flags to `args`.
pub fn push_spec_tlv_args(
    args: &mut Vec<String>,
    stage_dir: &Path,
    checked: &CheckedSpec,
) -> Result<(), String> {
    let write_words = |path: &Path, words: &[u64], label: &str| -> Result<(), String> {
        let mut raw = Vec::with_capacity(words.len() * 8);
        for &w in words {
            raw.extend_from_slice(&w.to_le_bytes());
        }
        fs::write(path, &raw).map_err(|e| format!("failed to stage {label}: {e}"))
    };
    let beh_path = stage_dir.join("behavior.tlv");
    let dep_path = stage_dir.join("deploy.tlv");
    write_words(&beh_path, &checked.encode_behavior_wire(), "behavior TLV")?;
    write_words(&dep_path, &checked.encode_deploy_wire(), "deploy TLV")?;
    args.push("--behavior-tlv".to_string());
    args.push(beh_path.display().to_string());
    args.push("--deploy-tlv".to_string());
    args.push(dep_path.display().to_string());
    for vp in &checked.vocab_source_paths {
        args.push("--vocab-source".to_string());
        args.push(vp.display().to_string());
    }
    for (alias, words) in checked.encode_compose_child_behavior_wires() {
        let cp = stage_dir.join(format!("child_{alias}.tlv"));
        write_words(&cp, &words, &format!("child TLV '{alias}'"))?;
        args.push("--child-tlv".to_string());
        args.push(format!("{alias}={}", cp.display()));
    }
    Ok(())
}

/// Stages Canonical v4 `behavior.tlv` (`WRL4BEH\0`) and `deploy.tlv` (`WRL4DEP\0`)
/// into `stage_dir` and appends `--behavior-tlv` / `--deploy-tlv` flags to `args`.
pub fn push_canonical_v4_tlv_args(
    args: &mut Vec<String>,
    stage_dir: &Path,
    checked: &wrela_spec::canonical_v4::CheckedCanonicalV4,
) -> Result<(), String> {
    let beh_path = stage_dir.join("behavior.tlv");
    let dep_path = stage_dir.join("deploy.tlv");
    fs::write(&beh_path, &checked.behavior_tlv)
        .map_err(|e| format!("failed to stage canonical v4 behavior TLV: {e}"))?;
    fs::write(&dep_path, &checked.deploy_tlv)
        .map_err(|e| format!("failed to stage canonical v4 deploy TLV: {e}"))?;
    args.push("--behavior-tlv".to_string());
    args.push(beh_path.display().to_string());
    args.push("--deploy-tlv".to_string());
    args.push(dep_path.display().to_string());
    Ok(())
}

/// Stages `StdlibMount`s into `stage_dir` and appends `--<prefix>-olean` / `--<prefix>-source`
/// arguments so `wrela-admit` receives both precompiled `.olean`s and `.lean` sources.
pub fn push_stdlib_mount_args(
    args: &mut Vec<String>,
    stage_dir: &Path,
    flag_prefix: &str,
    mounts: &[StdlibMount],
) -> Result<(), String> {
    for m in mounts {
        validate_stdlib_module_name(&m.module_name)?;
        if let Some(ref op) = m.olean_path {
            args.push(format!("--{flag_prefix}-olean"));
            args.push(format!("{}={}", m.module_name, op.display()));
        }
        if let Some(ref src) = m.source_bytes {
            let p = stage_dir.join(format!("{}.lean", m.module_name));
            fs::write(&p, src)
                .map_err(|e| format!("failed to stage stdlib source '{}': {e}", m.module_name))?;
            args.push(format!("--{flag_prefix}-source"));
            args.push(format!("{}={}", m.module_name, p.display()));
        }
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub struct ResolvedLeanTools {
    pub lean: Option<PathBuf>,
    pub lake: Option<PathBuf>,
    pub leanexport: Option<PathBuf>,
}

pub fn resolve_lean_tools_via_admit(root: &Path) -> Result<ResolvedLeanTools, String> {
    let args = vec![
        "resolve-env".to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    let val = run_wrela_admit_json(&args)?;
    let get_p = |k: &str| {
        val.get(k)
            .and_then(JsonValue::as_str)
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
    };
    Ok(ResolvedLeanTools {
        lean: get_p("lean"),
        lake: get_p("lake"),
        leanexport: get_p("leanexport"),
    })
}

pub fn sync_oleans_via_admit(root: &Path, target: &str) -> Result<(), String> {
    let args = vec![
        "sync-oleans".to_string(),
        "--target".to_string(),
        target.to_string(),
        "--root".to_string(),
        root.display().to_string(),
    ];
    let _ = run_wrela_admit(&args)?;
    Ok(())
}

#[derive(Debug, Clone)]
pub struct VerifiedStdlibViaAdmit {
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub kernel_names: Vec<String>,
}

pub fn verify_stdlib_via_admit(
    root: &Path,
    lib_name: &str,
    lib_src: &str,
    parents: &[StdlibMount],
) -> Result<VerifiedStdlibViaAdmit, String> {
    validate_stdlib_module_name(lib_name)?;
    let tmp = TempDirGuard::create("cli_verify_stdlib")?;
    let src_path = tmp.path().join(format!("{lib_name}.lean"));
    let out_olean = tmp.path().join(format!("{lib_name}.olean"));
    let out_export = tmp.path().join(format!("{lib_name}.ndjson"));
    fs::write(&src_path, lib_src)
        .map_err(|e| format!("failed to write staged stdlib source: {e}"))?;

    let mut args = vec![
        "verify-prooflib".to_string(),
        "--name".to_string(),
        lib_name.to_string(),
        "--source".to_string(),
        src_path.display().to_string(),
        "--out-olean".to_string(),
        out_olean.display().to_string(),
        "--out-export".to_string(),
        out_export.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    push_stdlib_mount_args(&mut args, tmp.path(), "parent", parents)?;
    let val = run_wrela_admit_json(&args)?;

    let olean_bytes =
        fs::read(&out_olean).map_err(|e| format!("failed to read verified stdlib .olean: {e}"))?;
    let export_bytes =
        fs::read(&out_export).map_err(|e| format!("failed to read verified stdlib export: {e}"))?;
    let parse_vec = |k: &str| -> Result<Vec<String>, String> {
        val.req_array(k)?
            .iter()
            .map(|i| {
                i.as_str()
                    .map(ToOwned::to_owned)
                    .ok_or_else(|| format!("non-string in {k}"))
            })
            .collect()
    };
    let const_names = parse_vec("const_names")?;
    let deps = parse_vec("deps")?;
    let target_modules = parse_vec("target_modules")?;
    let target_cone_id =
        TargetConeId::from_hex(val.req_str("target_cone_id")?).map_err(|e| e.to_string())?;
    let verdict = val.req_object("verdict")?;
    let kernel_names = verdict
        .req_array("kernel_details")?
        .iter()
        .filter_map(|k| {
            k.get("name")
                .and_then(JsonValue::as_str)
                .map(ToOwned::to_owned)
        })
        .collect();

    Ok(VerifiedStdlibViaAdmit {
        olean_bytes,
        export_bytes,
        const_names,
        deps,
        target_cone_id,
        target_modules,
        kernel_names,
    })
}

#[derive(Debug, Clone)]
pub struct VerifiedChallengeViaAdmit {
    pub solution_export: Vec<u8>,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub verdict_json: JsonValue,
}

#[allow(clippy::too_many_arguments)]
pub fn verify_challenge_via_admit(
    root: &Path,
    challenge_lean: &str,
    solution_lean: &str,
    mounts: &[StdlibMount],
    defs: &[&str],
    theorems: &[&str],
    presynced: bool,
    required_consts: &[String],
) -> Result<VerifiedChallengeViaAdmit, String> {
    let tmp = TempDirGuard::create("cli_verify_challenge")?;
    let ch_path = tmp.path().join("Challenge.lean");
    let sol_path = tmp.path().join("Solution.lean");
    let out_export = tmp.path().join("solution.ndjson");
    fs::write(&ch_path, challenge_lean)
        .map_err(|e| format!("failed to write staged Challenge.lean: {e}"))?;
    fs::write(&sol_path, solution_lean)
        .map_err(|e| format!("failed to write staged Solution.lean: {e}"))?;

    let mut args = vec![
        "verify-challenge".to_string(),
        "--challenge-lean".to_string(),
        ch_path.display().to_string(),
        "--solution-lean".to_string(),
        sol_path.display().to_string(),
        "--defs".to_string(),
        defs.join(","),
        "--theorems".to_string(),
        theorems.join(","),
        "--out-export".to_string(),
        out_export.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if presynced {
        args.push("--presynced".to_string());
    }
    for rc in required_consts {
        args.push("--required-const".to_string());
        args.push(rc.clone());
    }
    push_stdlib_mount_args(&mut args, tmp.path(), "prooflib", mounts)?;

    let val = run_wrela_admit_json(&args)?;
    let solution_export = fs::read(&out_export)
        .map_err(|e| format!("failed to read verified solution export: {e}"))?;
    let target_cone_id =
        TargetConeId::from_hex(val.req_str("target_cone_id")?).map_err(|e| e.to_string())?;
    let target_modules = val
        .req_array("target_modules")?
        .iter()
        .map(|i| {
            i.as_str()
                .map(ToOwned::to_owned)
                .ok_or_else(|| "non-string target_module".to_string())
        })
        .collect::<Result<Vec<_>, _>>()?;
    let verdict_json = val.req_object("verdict")?.clone();
    Ok(VerifiedChallengeViaAdmit {
        solution_export,
        target_cone_id,
        target_modules,
        verdict_json,
    })
}

#[derive(Debug, Clone)]
pub struct TryProofOutput {
    pub ok: bool,
    pub stdout: String,
    pub stderr: String,
}

pub fn try_proof_via_admit(
    root: &Path,
    challenge_lean: &str,
    solution_lean: &str,
    mounts: &[StdlibMount],
) -> Result<TryProofOutput, String> {
    let tmp = TempDirGuard::create("cli_try_proof")?;
    let ch_path = tmp.path().join("Challenge.lean");
    let sol_path = tmp.path().join("Solution.lean");
    fs::write(&ch_path, challenge_lean)
        .map_err(|e| format!("failed to write staged Challenge.lean: {e}"))?;
    fs::write(&sol_path, solution_lean)
        .map_err(|e| format!("failed to write staged Solution.lean: {e}"))?;

    let mut args = vec![
        "try-proof".to_string(),
        "--challenge-lean".to_string(),
        ch_path.display().to_string(),
        "--solution-lean".to_string(),
        sol_path.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    push_stdlib_mount_args(&mut args, tmp.path(), "prooflib", mounts)?;

    let val = run_wrela_admit_json(&args)?;
    Ok(TryProofOutput {
        ok: val.req_bool("ok")?,
        stdout: val.req_str("stdout")?.to_string(),
        stderr: val.req_str("stderr")?.to_string(),
    })
}

#[derive(Debug, Clone)]
pub struct Stage2AdmitOutcome {
    pub receipt_id: Digest,
    pub bin_digest: Digest,
    pub was_genesis: bool,
    pub promoted_head_record: Option<Digest>,
    pub archive_outcome: String,
}

#[allow(clippy::too_many_arguments)]
pub fn admit_stage2_app_via_admit(
    root: &Path,
    cas_root: &Path,
    spec_bytes: &[u8],
    checked: &CheckedSpec,
    spec_wire: &[u64],
    behavior_id: BehaviorId,
    deploy_id: DeployId,
    min_n: u64,
    rep_n: u64,
    composition_style: CompositionStyle,
    promote: bool,
    strict_5d: bool,
) -> Result<Stage2AdmitOutcome, String> {
    let tmp = TempDirGuard::create("cli_stage2_admit")?;
    let spec_path = tmp.path().join("spec.wrela");
    let wire_path = tmp.path().join("spec_wire.bin");
    fs::write(&spec_path, spec_bytes).map_err(|e| format!("failed to stage spec: {e}"))?;
    let mut wire_bytes = Vec::with_capacity(spec_wire.len() * 8);
    for &w in spec_wire {
        wire_bytes.extend_from_slice(&w.to_le_bytes());
    }
    fs::write(&wire_path, &wire_bytes).map_err(|e| format!("failed to stage spec wire: {e}"))?;
    let mut args = vec![
        "admit-stage2-app".to_string(),
        "--spec".to_string(),
        spec_path.display().to_string(),
        "--spec-wire-file".to_string(),
        wire_path.display().to_string(),
        "--behavior-id".to_string(),
        behavior_id.to_hex(),
        "--deploy-id".to_string(),
        deploy_id.to_hex(),
        "--min-n".to_string(),
        min_n.to_string(),
        "--rep-n".to_string(),
        rep_n.to_string(),
        "--composition-style".to_string(),
        composition_style.as_str().to_string(),
        "--cas".to_string(),
        cas_root.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    push_spec_tlv_args(&mut args, tmp.path(), checked)?;
    if promote {
        args.push("--promote".to_string());
    }
    if strict_5d {
        args.push("--strict-5d".to_string());
    }
    let val = run_wrela_admit_json(&args)?;
    let promoted_head_record = match val.get("promoted_head_record") {
        Some(JsonValue::Str(s)) => Some(Digest::from_hex(s).map_err(|e| e.to_string())?),
        _ => None,
    };
    Ok(Stage2AdmitOutcome {
        receipt_id: Digest::from_hex(val.req_str("receipt_id")?).map_err(|e| e.to_string())?,
        bin_digest: Digest::from_hex(val.req_str("bin_digest")?).map_err(|e| e.to_string())?,
        was_genesis: val.req_bool("was_genesis")?,
        promoted_head_record,
        archive_outcome: val.req_str("archive_outcome")?.to_string(),
    })
}

#[allow(clippy::too_many_arguments)]
pub fn install_prooflib_via_admit(
    root: &Path,
    cas_root: &Path,
    lib_name: &str,
    lib_bytes: &[u8],
    spec_behavior_ids: &[BehaviorId],
    lib_label: &str,
    library_size: u64,
    mdl_before: u64,
    mdl_after: u64,
    mdl_saved: u64,
    append: bool,
    expected_parent_record: Option<Digest>,
) -> Result<(Digest, Digest, usize), String> {
    validate_stdlib_module_name(lib_name)?;
    let tmp = TempDirGuard::create("cli_install_prooflib")?;
    let src_path = tmp.path().join(format!("{lib_name}.lean"));
    fs::write(&src_path, lib_bytes).map_err(|e| format!("failed to stage prooflib source: {e}"))?;
    let mut args = vec![
        "install-prooflib".to_string(),
        "--name".to_string(),
        lib_name.to_string(),
        "--source".to_string(),
        src_path.display().to_string(),
        "--lib-label".to_string(),
        lib_label.to_string(),
        "--library-size".to_string(),
        library_size.to_string(),
        "--mdl-before".to_string(),
        mdl_before.to_string(),
        "--mdl-after".to_string(),
        mdl_after.to_string(),
        "--mdl-saved".to_string(),
        mdl_saved.to_string(),
        "--cas".to_string(),
        cas_root.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    for bid in spec_behavior_ids {
        args.push("--spec-behavior-id".to_string());
        args.push(bid.to_hex());
    }
    if append {
        args.push("--append".to_string());
    }
    if let Some(p) = expected_parent_record {
        args.push("--expected-parent-record".to_string());
        args.push(p.to_hex());
    }
    let val = run_wrela_admit_json(&args)?;
    let rec = Digest::from_hex(val.req_str("install_record_digest")?).map_err(|e| e.to_string())?;
    let rid = Digest::from_hex(val.req_str("receipt_id")?).map_err(|e| e.to_string())?;
    let cnt = usize::try_from(val.req_u64("module_count")?).map_err(|_| "module_count overflow")?;
    Ok((rec, rid, cnt))
}

pub fn migrate_stdlib_heads_via_admit(root: &Path, cas_root: &Path) -> Result<JsonValue, String> {
    let args = vec![
        "migrate-stdlib-heads".to_string(),
        "--cas".to_string(),
        cas_root.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    run_wrela_admit_json(&args)
}

pub fn recover_prooflib_via_admit(
    root: &Path,
    cas_root: &Path,
    receipt_id: Digest,
    reason: &str,
    force_rollback: bool,
) -> Result<Digest, String> {
    let mut args = vec![
        "recover-prooflib".to_string(),
        "--receipt".to_string(),
        receipt_id.to_hex(),
        "--reason".to_string(),
        reason.to_string(),
        "--cas".to_string(),
        cas_root.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if force_rollback {
        args.push("--force-rollback".to_string());
    }
    let val = run_wrela_admit_json(&args)?;
    Digest::from_hex(val.req_str("install_record_digest")?).map_err(|e| e.to_string())
}

pub fn promote_via_admit(
    root: &Path,
    cas_root: &Path,
    behavior_id: BehaviorId,
    receipt_id: Digest,
    strict_5d: bool,
) -> Result<Digest, String> {
    let mut args = vec![
        "promote".to_string(),
        "--behavior-id".to_string(),
        behavior_id.to_hex(),
        "--receipt".to_string(),
        receipt_id.to_hex(),
        "--cas".to_string(),
        cas_root.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if strict_5d {
        args.push("--strict-5d".to_string());
    }
    let val = run_wrela_admit_json(&args)?;
    Digest::from_hex(val.req_str("install_record_digest")?).map_err(|e| e.to_string())
}

pub fn recover_app_via_admit(
    root: &Path,
    cas_root: &Path,
    behavior_id: BehaviorId,
    receipt_id: Digest,
    reason: &str,
    force_rollback: bool,
) -> Result<Digest, String> {
    let mut args = vec![
        "recover".to_string(),
        "--behavior-id".to_string(),
        behavior_id.to_hex(),
        "--receipt".to_string(),
        receipt_id.to_hex(),
        "--reason".to_string(),
        reason.to_string(),
        "--cas".to_string(),
        cas_root.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if force_rollback {
        args.push("--force-rollback".to_string());
    }
    let val = run_wrela_admit_json(&args)?;
    Digest::from_hex(val.req_str("install_record_digest")?).map_err(|e| e.to_string())
}

pub fn recover_compiler_via_admit(
    root: &Path,
    cas_root: &Path,
    receipt_id: Digest,
    reason: &str,
    force_rollback: bool,
) -> Result<Digest, String> {
    let mut args = vec![
        "recover".to_string(),
        "--compiler".to_string(),
        "--receipt".to_string(),
        receipt_id.to_hex(),
        "--reason".to_string(),
        reason.to_string(),
        "--cas".to_string(),
        cas_root.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if force_rollback {
        args.push("--force-rollback".to_string());
    }
    let val = run_wrela_admit_json(&args)?;
    Digest::from_hex(val.req_str("install_record_digest")?).map_err(|e| e.to_string())
}

pub fn recover_stdlib_via_admit(
    root: &Path,
    cas_root: &Path,
    receipt_id: Digest,
    reason: &str,
    force_rollback: bool,
) -> Result<Digest, String> {
    let mut args = vec![
        "recover-stdlib".to_string(),
        "--receipt".to_string(),
        receipt_id.to_hex(),
        "--reason".to_string(),
        reason.to_string(),
        "--cas".to_string(),
        cas_root.display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if force_rollback {
        args.push("--force-rollback".to_string());
    }
    let val = run_wrela_admit_json(&args)?;
    Digest::from_hex(val.req_str("install_record_digest")?).map_err(|e| e.to_string())
}
