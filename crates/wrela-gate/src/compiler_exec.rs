//! Stage-1/Stage-2 compiler installation, `bwrap`-sandboxed invocation, compilation,
//! and held-out procedural compiler evaluation (`eval-compiler`).

use std::env;
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use wrela_spec::sha256;

use crate::admit_internal;
use crate::cas::{ActiveCompiler, CasStore};
use crate::cli::{
    ParsedFlags, find_on_path, load_and_check_spec, next_tmp_seq, parse_u64_token,
    resolve_cas_store, resolve_repo_root,
};
use crate::comparator::wait_with_timeout;
use crate::elf::{read_program_file, run_pure_qemu};
use crate::json::JsonValue;
use crate::kernel_id::kernel_identity_digest;
use crate::procgen::{
    check_generated_spec, generate_pure_test_inputs, generate_specs, verify_pure_output,
};

const COMPILER_SANDBOX_TIMEOUT: Duration = Duration::from_secs(60);

pub(crate) fn cmd_install_compiler(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--name", "--cas", "--root"], &["--json"])?;
    let exe = f.positionals.first().ok_or_else(|| {
        "usage: wrela install-compiler <executable_path> [--name <name>] [--cas <dir>] [--root <dir>]"
            .to_string()
    })?;
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let rec = cas
        .install_unverified_compiler(Path::new(exe), f.flag_str("--name"))
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("tier", JsonValue::from("unverified_stage1")),
            ("compiler", rec.to_json()),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Installed Stage-1 untrusted compiler '{}' ({}) under .cas/unverified/compilers/",
            rec.name, rec.sha256
        );
    }
    Ok(())
}

pub(crate) struct MaterializedCompiler {
    pub(crate) path: PathBuf,
    temp_file: Option<PathBuf>,
    pub(crate) tier: &'static str,
    name: String,
}

impl Drop for MaterializedCompiler {
    fn drop(&mut self) {
        if let Some(ref p) = self.temp_file {
            let _ = fs::remove_file(p);
        }
    }
}

pub(crate) fn materialize_compiler(
    explicit_compiler: Option<&str>,
    cas: &CasStore,
    root: &Path,
) -> Result<MaterializedCompiler, String> {
    if let Some(p) = explicit_compiler {
        let pb = PathBuf::from(p);
        if !pb.is_file() {
            return Err(format!("compiler path does not exist: {}", pb.display()));
        }
        let name = pb
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| "explicit".to_string());
        return Ok(MaterializedCompiler {
            path: pb,
            temp_file: None,
            tier: "explicit_unverified",
            name,
        });
    }

    let expected_kid = kernel_identity_digest(root).map_err(|e| e.to_string())?;
    match cas
        .resolve_active_compiler(Some(expected_kid))
        .map_err(|e| e.to_string())?
    {
        ActiveCompiler::VerifiedStage2 {
            manifest,
            binary_bytes,
            ..
        } => {
            let tmp_dir = env::temp_dir();
            let mut tmp_path = None;
            let mut file = None;
            for _ in 0..64 {
                let seq = next_tmp_seq();
                let candidate = tmp_dir.join(format!(
                    "wrela_stage2_compiler_{}_{seq}",
                    std::process::id()
                ));
                match OpenOptions::new()
                    .create_new(true)
                    .write(true)
                    .mode(0o700)
                    .open(&candidate)
                {
                    Ok(f) => {
                        tmp_path = Some(candidate);
                        file = Some(f);
                        break;
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        return Err(format!("failed to materialize Stage-2 compiler: {e}"));
                    }
                }
            }
            let tmp = tmp_path.ok_or_else(|| {
                "failed to allocate unique temp file for Stage-2 compiler".to_string()
            })?;
            let mut f = file.unwrap();
            if let Err(e) = f.write_all(&binary_bytes) {
                drop(f);
                let _ = fs::remove_file(&tmp);
                return Err(format!("failed to write Stage-2 compiler: {e}"));
            }
            drop(f);
            Ok(MaterializedCompiler {
                path: tmp.clone(),
                temp_file: Some(tmp),
                tier: "verified_stage2",
                name: manifest.name,
            })
        }
        ActiveCompiler::UnverifiedStage1 {
            record,
            binary_path,
        } => Ok(MaterializedCompiler {
            path: binary_path,
            temp_file: None,
            tier: "unverified_stage1",
            name: record.name,
        }),
    }
}

pub(crate) fn canonicalize_or_abs(path: &Path) -> Result<PathBuf, String> {
    if path.exists() {
        return fs::canonicalize(path)
            .map_err(|e| format!("failed to canonicalize {}: {e}", path.display()));
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        let cwd = env::current_dir().map_err(|e| format!("failed to get cwd: {e}"))?;
        cwd.join(path)
    };
    let mut existing = abs.as_path();
    let mut tail: Vec<std::path::Component<'_>> = Vec::new();
    while !existing.exists() {
        let Some(parent) = existing.parent() else {
            break;
        };
        if let Some(comp) = existing.components().next_back() {
            tail.push(comp);
        }
        existing = parent;
    }
    let mut resolved = if existing.exists() {
        fs::canonicalize(existing)
            .map_err(|e| format!("failed to canonicalize {}: {e}", existing.display()))?
    } else {
        existing.to_path_buf()
    };
    for comp in tail.into_iter().rev() {
        match comp {
            std::path::Component::Normal(s) => resolved.push(s),
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                resolved.pop();
            }
            std::path::Component::RootDir | std::path::Component::Prefix(_) => {}
        }
    }
    Ok(resolved)
}

pub(crate) fn ensure_regular_file(path: &Path) -> Result<(), String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("expected regular file '{}': {e}", path.display()))?;
    let ft = meta.file_type();
    if ft.is_symlink() {
        return Err(format!(
            "refusing symlink at '{}' (expected regular file)",
            path.display()
        ));
    }
    if !ft.is_file() {
        return Err(format!(
            "refusing non-regular file at '{}' (expected regular file)",
            path.display()
        ));
    }
    Ok(())
}

fn optional_regular_file(path: &Path) -> Result<Option<PathBuf>, String> {
    match fs::symlink_metadata(path) {
        Ok(_) => {
            ensure_regular_file(path)?;
            Ok(Some(path.to_path_buf()))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("failed to inspect '{}': {e}", path.display())),
    }
}

fn validate_compiler_out_dir(
    abs_out: &Path,
    abs_repo: &Path,
    abs_cas: &Path,
    abs_spec: &Path,
    abs_compiler: &Path,
) -> Result<(), String> {
    let abs_verified = abs_cas.join("verified");
    if abs_out == abs_cas
        || abs_out.starts_with(&abs_verified)
        || abs_verified.starts_with(abs_out)
    {
        return Err(format!(
            "refusing to invoke compiler with --out '{}' overlapping CAS verified tree '{}'",
            abs_out.display(),
            abs_verified.display()
        ));
    }
    if abs_spec.starts_with(abs_out) {
        return Err(format!(
            "refusing to invoke compiler with spec file '{}' inside writable --out '{}'",
            abs_spec.display(),
            abs_out.display()
        ));
    }
    if abs_compiler.starts_with(abs_out) {
        return Err(format!(
            "refusing to invoke compiler with compiler binary '{}' inside writable --out '{}'",
            abs_compiler.display(),
            abs_out.display()
        ));
    }
    if abs_repo.starts_with(abs_out) {
        return Err(format!(
            "refusing to invoke compiler with --out '{}' overlapping repository root '{}'",
            abs_out.display(),
            abs_repo.display()
        ));
    }
    for subtree in ["Wrela", "crates", "wrela", "target"] {
        let protected = abs_repo.join(subtree);
        if abs_out.starts_with(&protected) || protected.starts_with(abs_out) {
            return Err(format!(
                "refusing to invoke compiler with --out '{}' overlapping protected repository subtree '{}'",
                abs_out.display(),
                protected.display()
            ));
        }
    }
    Ok(())
}

pub(crate) fn invoke_compiler(
    compiler: &MaterializedCompiler,
    spec_path: &Path,
    out_dir: &Path,
    root: &Path,
    cas: &CasStore,
) -> Result<(), String> {
    let bwrap_bin = find_on_path("bwrap").ok_or_else(|| {
        "`bwrap` not found on PATH; refusing to execute untrusted compiler unsandboxed".to_string()
    })?;

    let abs_repo = canonicalize_or_abs(root)?;
    let abs_cas = canonicalize_or_abs(cas.root())?;
    let abs_spec = canonicalize_or_abs(spec_path)?;
    let abs_compiler = canonicalize_or_abs(&compiler.path)?;
    let pre_abs_out = canonicalize_or_abs(out_dir)?;
    validate_compiler_out_dir(&pre_abs_out, &abs_repo, &abs_cas, &abs_spec, &abs_compiler)?;

    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create compiler output dir {}: {e}", out_dir.display()))?;
    let abs_out = canonicalize_or_abs(out_dir)?;
    validate_compiler_out_dir(&abs_out, &abs_repo, &abs_cas, &abs_spec, &abs_compiler)?;

    let mut bwrap_args: Vec<OsString> = vec![
        "--ro-bind".into(),
        "/".into(),
        "/".into(),
    ];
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
        "--ro-bind".into(),
        abs_repo.as_os_str().to_os_string(),
        abs_repo.as_os_str().to_os_string(),
    ]);
    // Mask `.cas/` whenever it exists so untrusted compilers have ZERO access to `.cas/verified/`.
    if abs_cas.exists() {
        bwrap_args.push("--tmpfs".into());
        bwrap_args.push(abs_cas.as_os_str().to_os_string());
    }
    // Mount ONLY `out_dir` writable, and bind `spec_path` & `compiler_path` strictly read-only.
    bwrap_args.extend([
        OsString::from("--bind"),
        abs_out.as_os_str().to_os_string(),
        abs_out.as_os_str().to_os_string(),
        "--ro-bind".into(),
        abs_spec.as_os_str().to_os_string(),
        abs_spec.as_os_str().to_os_string(),
        "--ro-bind".into(),
        abs_compiler.as_os_str().to_os_string(),
        abs_compiler.as_os_str().to_os_string(),
        "--unshare-all".into(),
        "--hostname".into(),
        "wrela-sandbox".into(),
        "--new-session".into(),
        "--die-with-parent".into(),
        "--setenv".into(),
        "PATH".into(),
        "/usr/bin:/bin".into(),
        "--setenv".into(),
        "HOME".into(),
        "/tmp/home".into(),
        "--setenv".into(),
        "WRELA_SPEC_PATH".into(),
        abs_spec.as_os_str().to_os_string(),
        "--setenv".into(),
        "WRELA_OUT_DIR".into(),
        abs_out.as_os_str().to_os_string(),
        "--setenv".into(),
        "WRELA_ROOT".into(),
        abs_repo.as_os_str().to_os_string(),
        "--chdir".into(),
        abs_out.as_os_str().to_os_string(),
        "--".into(),
        abs_compiler.as_os_str().to_os_string(),
        abs_spec.as_os_str().to_os_string(),
        "--out".into(),
        abs_out.as_os_str().to_os_string(),
    ]);

    let child = Command::new(&bwrap_bin)
        .env_clear()
        .args(&bwrap_args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| {
            format!(
                "failed to spawn sandboxed compiler '{}': {e}",
                abs_compiler.display()
            )
        })?;
    let output = wait_with_timeout(child, &abs_out, COMPILER_SANDBOX_TIMEOUT)
        .map_err(|e| format!("sandboxed compiler '{}' failed: {e}", compiler.name))?;
    if !output.status.success() {
        return Err(format!(
            "compiler '{}' exited with {:?}:\n{}",
            compiler.name,
            output.status.code(),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(())
}

pub(crate) fn cmd_compile(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--out", "--cas", "--compiler", "--root"],
        &["--json"],
    )?;
    let spec_arg = f.positionals.first().ok_or_else(|| {
        "usage: wrela compile <spec.wrela> [--out <dir>] [--cas <dir>] [--compiler <path>] [--root <dir>]"
            .to_string()
    })?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let spec_path = Path::new(spec_arg);
    let (_, checked) = load_and_check_spec(spec_path, &root)?;

    let compiler = materialize_compiler(f.flag_str("--compiler"), &cas, &root)?;
    let out_dir = match f.flag_str("--out") {
        Some(p) => PathBuf::from(p),
        None => {
            cas.ensure_unverified_layout().map_err(|e| e.to_string())?;
            let short = &checked.behavior_id.to_hex()[..12];
            cas.unverified_staging_dir()
                .join(format!("{}_{}", checked.name(), short))
        }
    };

    invoke_compiler(&compiler, spec_path, &out_dir, &root, &cas)?;

    let bin_path = out_dir.join("prog.bin");
    ensure_regular_file(&bin_path)?;
    let (_, words) = read_program_file(&bin_path).map_err(|e| e.to_string())?;
    let sol_lean = optional_regular_file(&out_dir.join("Solution.lean"))?;
    let sol_export = optional_regular_file(&out_dir.join("solution.ndjson"))?;
    let cost_csv = optional_regular_file(&out_dir.join("cost.csv"))?;
    let cost_txt = optional_regular_file(&out_dir.join("cost.txt"))?;
    let cost_path = cost_csv.or(cost_txt);

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("compiler_name", JsonValue::from(compiler.name.as_str())),
            ("compiler_tier", JsonValue::from(compiler.tier)),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("out_dir", JsonValue::Str(out_dir.display().to_string())),
            ("bin_path", JsonValue::Str(bin_path.display().to_string())),
            ("word_count", JsonValue::from(words.len())),
            (
                "cost_path",
                match &cost_path {
                    Some(p) => JsonValue::Str(p.display().to_string()),
                    None => JsonValue::Null,
                },
            ),
            (
                "solution_lean",
                match &sol_lean {
                    Some(p) => JsonValue::Str(p.display().to_string()),
                    None => JsonValue::Null,
                },
            ),
            (
                "solution_export",
                match &sol_export {
                    Some(p) => JsonValue::Str(p.display().to_string()),
                    None => JsonValue::Null,
                },
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Compiled '{}' ({}) via {} compiler '{}' -> {} ({} words)",
            checked.name(),
            checked.behavior_id,
            compiler.tier,
            compiler.name,
            out_dir.display(),
            words.len()
        );
    }
    Ok(())
}

pub(crate) fn cmd_eval_compiler(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--compiler", "--seed", "--count", "--cas", "--root"],
        &["--admit", "--deterministic-tests", "--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let seed = match f.flag_str("--seed") {
        Some(s) => parse_u64_token(s)?,
        None => 2026,
    };
    let count = match f.flag_str("--count") {
        Some(s) => parse_u64_token(s)? as usize,
        None => 12,
    };
    if count == 0 {
        return Err("--count must be >= 1".to_string());
    }
    let do_admit = f.flag_bool("--admit");
    let runtime_salt = if f.flag_bool("--deterministic-tests") {
        0u64
    } else {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(0);
        let salt_seq = next_tmp_seq();
        nanos
            ^ (std::process::id() as u64).rotate_left(17)
            ^ salt_seq.wrapping_mul(0x9e37_79b9_7f4a_7c15)
    };
    let defaults_bytes = fs::read(root.join("wrela").join("defaults.wrela"))
        .map_err(|e| format!("failed to read wrela/defaults.wrela: {e}"))?;

    let compiler = materialize_compiler(f.flag_str("--compiler"), &cas, &root)?;
    cas.ensure_unverified_layout().map_err(|e| e.to_string())?;
    let seq = next_tmp_seq();
    let eval_dir = cas.unverified_staging_dir().join(format!(
        "eval_{seed}_{}_{seq}",
        std::process::id()
    ));
    let specs_dir = eval_dir.join("specs");
    let admit_specs_dir = eval_dir.join("admit_specs");
    fs::create_dir_all(&specs_dir)
        .map_err(|e| format!("failed to create staging specs dir {}: {e}", specs_dir.display()))?;
    if do_admit {
        fs::create_dir_all(&admit_specs_dir).map_err(|e| {
            format!(
                "failed to create staging admit specs dir {}: {e}",
                admit_specs_dir.display()
            )
        })?;
    }

    let specs = generate_specs(seed, count);
    let mut passed = 0usize;
    let mut results_json = Vec::with_capacity(specs.len());

    for (idx, generated) in specs.iter().enumerate() {
        let started = Instant::now();
        let checked = check_generated_spec(generated, &defaults_bytes)?;
        let orig_spec_sha = sha256(generated.source.as_bytes());
        let orig_bid = checked.behavior_id;
        let orig_did = checked.deploy_id;

        // Write `spec_file` strictly outside `out_dir`.
        let spec_file = specs_dir.join(format!("{}.wrela", generated.name));
        fs::write(&spec_file, &generated.source)
            .map_err(|e| format!("failed to write generated spec: {e}"))?;
        let out_dir = eval_dir.join(format!("out_{idx}"));

        let eval_res: Result<usize, String> = (|| {
            invoke_compiler(&compiler, &spec_file, &out_dir, &root, &cas)?;

            // Detect any spec_file TOCTOU tampering (defense-in-depth over read-only bwrap mount).
            let post_bytes = fs::read(&spec_file)
                .map_err(|e| format!("failed to re-read spec_file after compiler run: {e}"))?;
            let post_sha = sha256(&post_bytes);
            if post_sha != orig_spec_sha {
                return Err(format!(
                    "spec_file TOCTOU tampering detected: expected SHA-256 {orig_spec_sha}, found {post_sha}"
                ));
            }

            let bin_path = out_dir.join("prog.bin");
            ensure_regular_file(&bin_path)?;
            let cost_csv_opt = optional_regular_file(&out_dir.join("cost.csv"))?;
            let cost_txt_opt = optional_regular_file(&out_dir.join("cost.txt"))?;
            let sol_lean_opt = optional_regular_file(&out_dir.join("Solution.lean"))?;
            let (_, words) = read_program_file(&bin_path).map_err(|e| e.to_string())?;
            let test_seed = seed
                ^ runtime_salt
                ^ (idx as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
            let test_inputs = generate_pure_test_inputs(
                generated.min_len as usize,
                generated.max_len as usize,
                test_seed,
            );
            for tc in &test_inputs {
                let actual = run_pure_qemu(&words, &tc.xs, tc.arg)
                    .map_err(|e| format!("qemu failure on '{}': {e}", tc.label))?;
                let ok = verify_pure_output(generated, &tc.xs, tc.arg, actual)?;
                if !ok {
                    return Err(format!(
                        "wrong output on '{}' (len={}, arg={}): got {actual}",
                        tc.label,
                        tc.xs.len(),
                        tc.arg
                    ));
                }
            }
            if do_admit {
                let cost_path = cost_csv_opt.or(cost_txt_opt).ok_or_else(|| {
                    format!(
                        "--admit requires regular file cost.csv or cost.txt in '{}'",
                        out_dir.display()
                    )
                })?;
                ensure_regular_file(&cost_path)?;
                let cost_csv = fs::read_to_string(&cost_path)
                    .map_err(|e| format!("--admit requires cost.csv/cost.txt: {e}"))?;
                let sol_lean = sol_lean_opt.ok_or_else(|| {
                    format!(
                        "--admit requires regular file Solution.lean in '{}'",
                        out_dir.display()
                    )
                })?;
                ensure_regular_file(&sol_lean)?;

                // Write a fresh immutable spec copy that the compiler never had mounted.
                let immutable_spec = admit_specs_dir.join(format!("{}.wrela", generated.name));
                fs::write(&immutable_spec, &generated.source)
                    .map_err(|e| format!("failed to write immutable admit spec copy: {e}"))?;

                let admit_args = vec![
                    "--spec".to_string(),
                    immutable_spec.display().to_string(),
                    "--bin".to_string(),
                    bin_path.display().to_string(),
                    "--cost".to_string(),
                    cost_csv.trim().to_string(),
                    "--solution-lean".to_string(),
                    sol_lean.display().to_string(),
                    "--cas".to_string(),
                    cas.root().display().to_string(),
                    "--root".to_string(),
                    root.display().to_string(),
                ];
                let admit_res = admit_internal(&admit_args, true)?;
                if admit_res.behavior_id != orig_bid || admit_res.deploy_id != orig_did {
                    return Err(format!(
                        "admitted receipt identity mismatch: expected ({orig_bid}, {orig_did}), got ({}, {})",
                        admit_res.behavior_id, admit_res.deploy_id
                    ));
                }
            }
            Ok(test_inputs.len())
        })();

        let elapsed_ms = started.elapsed().as_millis() as u64;
        match eval_res {
            Ok(cases_ok) => {
                passed += 1;
                results_json.push(JsonValue::object(vec![
                    ("spec", JsonValue::from(generated.name.as_str())),
                    ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
                    ("passed", JsonValue::Bool(true)),
                    ("test_cases", JsonValue::from(cases_ok)),
                    ("wall_time_ms", JsonValue::Uint(elapsed_ms)),
                ]));
            }
            Err(err) => {
                results_json.push(JsonValue::object(vec![
                    ("spec", JsonValue::from(generated.name.as_str())),
                    ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
                    ("passed", JsonValue::Bool(false)),
                    ("error", JsonValue::Str(err)),
                    ("wall_time_ms", JsonValue::Uint(elapsed_ms)),
                ]));
            }
        }
    }

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("compiler", JsonValue::from(compiler.name.as_str())),
            ("compiler_tier", JsonValue::from(compiler.tier)),
            ("seed", JsonValue::Uint(seed)),
            ("passed", JsonValue::from(passed)),
            ("total", JsonValue::from(specs.len())),
            ("admit_checked", JsonValue::Bool(do_admit)),
            ("results", JsonValue::Array(results_json)),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "eval-compiler '{}' (seed={seed}): {passed}/{} held-out specs passed",
            compiler.name,
            specs.len()
        );
    }

    if passed == specs.len() {
        Ok(())
    } else {
        Err(format!(
            "eval-compiler failed: only {passed}/{} held-out specs passed",
            specs.len()
        ))
    }
}
