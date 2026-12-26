//! External Stage-1 / verified Stage-2 compiler dispatch, `bwrap`-sandboxed invocation,
//! ephemeral `.scratch/` compilation, and held-out procedural compiler evaluation (`eval-compiler`).

use std::env;
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, ReceiptBody, ReceiptKind, ReceiptTelemetry, classify_rv64_niche,
};
use wrela_admit::elf::{
    MAX_INPUT_WORDS, decode_program_bytes, encode_program_bytes, read_program_file,
    run_compiler_qemu, run_machine_qemu, run_pure_qemu, run_pure_qemu_v2,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_policy::bridge::{
    to_admit_behavior_id, to_admit_cost_bound, to_admit_cost_vec, to_admit_deploy_id,
    to_admit_digest,
};
use wrela_policy::cas_admin::{ActiveCompiler, CasAdminExt, VerifiedCompilerRecord};
use wrela_policy::challenge::{BWRAP_TMPFS_SIZE_BYTES, wait_with_timeout};
use wrela_policy::procgen::{
    EvalSuite, GeneratedSpec, ProcgenFamily, PureTestInput, check_generated_spec,
    eval_bounded_counter_trace, eval_dot_product_reference, generate_pure_test_inputs,
    generate_suite_specs, verify_pure_output,
};
use wrela_policy::scratch::{
    TempDirGuard, canonicalize_with_existing_ancestor, reject_path_overlapping_cas,
};
use wrela_spec::{
    AxisBound, CheckedSpec, CostBound, MAX_PROGRAM_WORDS, encode_spec_wire, sha256,
};

use crate::{admit_internal, resolve_composition_style};
use crate::cli::{
    ParsedFlags, find_on_path, load_and_check_spec, min_n_for_spec, next_tmp_seq, parse_u64_token,
    reject_path_overlapping_any_cas, reject_v3_behavior_for_v2_only_path,
    representative_n_for_spec, resolve_cas_store, resolve_repo_root, verify_kernel_id_unchanged,
};

const COMPILER_SANDBOX_TIMEOUT: Duration = Duration::from_secs(60);
const MAX_EVAL_COMPILER_COUNT: u64 = 10_000;

pub struct MaterializedCompiler {
    pub path: PathBuf,
    temp_file: Option<PathBuf>,
    pub tier: &'static str,
    pub name: String,
}

impl Drop for MaterializedCompiler {
    fn drop(&mut self) {
        if let Some(ref p) = self.temp_file {
            let _ = fs::remove_file(p);
        }
    }
}

/// Resolves either an external Stage-1 compiler (`--compiler <cmd>`) OR a formally verified
/// Stage-2 compiler from `.cas/heads/compiler`. Unverified Stage-1 compilers NEVER live in `.cas/`.
pub fn materialize_compiler(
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
            tier: "external_stage1",
            name,
        });
    }

    let expected_kid = core_kernel_identity_digest(root).map_err(|e| e.to_string())?;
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
            let mut created: Option<(PathBuf, fs::File)> = None;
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
                        created = Some((candidate, f));
                        break;
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        return Err(format!("failed to materialize Stage-2 compiler: {e}"));
                    }
                }
            }
            let (tmp, mut f) = created.ok_or_else(|| {
                "failed to allocate unique temp file for Stage-2 compiler".to_string()
            })?;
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
    }
}

pub fn canonicalize_or_abs(path: &Path) -> Result<PathBuf, String> {
    canonicalize_with_existing_ancestor(path)
}

pub fn ensure_regular_file(path: &Path) -> Result<(), String> {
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
    // Reject ANY path overlapping the pure-verified `.cas/` directory (or default `<repo>/.cas`).
    let _ = reject_path_overlapping_cas(abs_out, "--out", abs_cas, true)?;
    let default_repo_cas = abs_repo.join(".cas");
    if default_repo_cas != abs_cas {
        let _ = reject_path_overlapping_cas(abs_out, "--out", &default_repo_cas, true)?;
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
    for subtree in ["lean", "tcb", "runtime", "tooling", "crates", "wrela", "target"] {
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

pub fn invoke_compiler(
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
        "--ro-bind".into(),
        abs_repo.as_os_str().to_os_string(),
        abs_repo.as_os_str().to_os_string(),
    ]);
    // Mask `.cas/` with an empty read-only directory whenever it exists so untrusted compilers
    // can neither read nor write anything inside pure-verified `.cas/`.
    let _empty_cas_mask = TempDirGuard::create("cas_mask")?;
    let mask_path = _empty_cas_mask.path().as_os_str().to_os_string();
    if abs_cas.exists() {
        bwrap_args.push("--ro-bind".into());
        bwrap_args.push(mask_path.clone());
        bwrap_args.push(abs_cas.as_os_str().to_os_string());
    }
    let default_repo_cas = abs_repo.join(".cas");
    if default_repo_cas != abs_cas && default_repo_cas.exists() {
        bwrap_args.push("--ro-bind".into());
        bwrap_args.push(mask_path);
        bwrap_args.push(default_repo_cas.as_os_str().to_os_string());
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

/// Decodes a Stage-2 verified compiler `OUT_BASE[0..x11]` buffer matching
/// `WrelaCore.Constitution.Bridge.decodeCompilerOutWire` bit-for-bit:
/// `outBound (20 words) ++ [outWordCount] ++ packedOutWords` (exact length match).
pub fn decode_compiler_out_wire(out_wire: &[u64]) -> Result<(Vec<u32>, CostBound), String> {
    if out_wire.len() < 21 {
        return Err(format!(
            "Stage-2 compiler output wire too short: got {} words, expected at least 21",
            out_wire.len()
        ));
    }
    let parse_axis = |slice: &[u64], axis: &str| -> Result<AxisBound, String> {
        let lin_den = slice[1];
        if lin_den == 0 {
            return Err(format!(
                "Stage-2 compiler emitted invalid CostBound ({axis}.lin_den == 0)"
            ));
        }
        Ok(AxisBound {
            lin_num: slice[0],
            lin_den,
            log_mul: slice[2],
            quad_mul: slice[3],
            const_val: slice[4],
        })
    };
    let cost_bound = CostBound {
        alu: parse_axis(&out_wire[0..5], "alu")?,
        mem: parse_axis(&out_wire[5..10], "mem")?,
        branch: parse_axis(&out_wire[10..15], "branch")?,
        mul_div: parse_axis(&out_wire[15..20], "mul_div")?,
    };
    let word_count_u64 = out_wire[20];
    if word_count_u64 == 0 || word_count_u64 > MAX_PROGRAM_WORDS as u64 {
        return Err(format!(
            "Stage-2 compiler emitted invalid instruction word count {word_count_u64} (must be in 1..={MAX_PROGRAM_WORDS})"
        ));
    }
    let word_count = usize::try_from(word_count_u64).map_err(|_| {
        format!(
            "Stage-2 compiler emitted word count {word_count_u64} exceeding platform usize"
        )
    })?;
    let packed = &out_wire[21..];
    let expected_packed = word_count.div_ceil(2);
    if packed.len() != expected_packed {
        return Err(format!(
            "Stage-2 compiler output wire length mismatch: word_count={word_count} requires {expected_packed} packed words, got {}",
            packed.len()
        ));
    }

    let mut words = Vec::with_capacity(word_count);
    let pairs = word_count / 2;
    for &pw in &packed[..pairs] {
        words.push((pw & 0xffff_ffff) as u32);
        words.push((pw >> 32) as u32);
    }
    if word_count % 2 == 1 {
        let last = packed[pairs];
        if (last >> 32) != 0 {
            return Err(format!(
                "Stage-2 compiler odd final packed word 0x{last:016x} has non-zero upper 32 bits"
            ));
        }
        words.push((last & 0xffff_ffff) as u32);
    }

    let raw_bytes = encode_program_bytes(&words);
    let validated_words = decode_program_bytes(&raw_bytes)
        .map_err(|e| format!("Stage-2 compiler emitted invalid RV64 binary: {e}"))?;
    Ok((validated_words, cost_bound))
}

fn reject_writable_output_target(
    path: &Path,
    label: &str,
    cas_root: &Path,
    repo_root: &Path,
) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink for {label} at '{}'",
                    path.display()
                ));
            }
            if !meta.file_type().is_file() {
                return Err(format!(
                    "refusing non-regular file for {label} at '{}'",
                    path.display()
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!("failed to inspect {label} '{}': {e}", path.display()));
        }
    }
    let _ = reject_path_overlapping_any_cas(path, label, cas_root, repo_root, false)?;
    Ok(())
}

fn compile_spec_via_verified_stage2_qemu(
    comp: &VerifiedCompilerRecord,
    checked: &CheckedSpec,
) -> Result<(Vec<u32>, CostBound, u64), String> {
    let spec_wire = encode_spec_wire(&checked.lowered);
    if spec_wire.is_empty() || spec_wire.len() > MAX_INPUT_WORDS {
        return Err(format!(
            "encoded spec wire for '{}' has {} words (must be in 1..={MAX_INPUT_WORDS})",
            checked.name(),
            spec_wire.len()
        ));
    }

    let started = Instant::now();
    let run_out = run_compiler_qemu(&comp.words, &spec_wire).map_err(|e| {
        format!(
            "verified Stage-2 compiler '{}' failed during sandboxed QEMU execution: {e}",
            comp.name
        )
    })?;
    let wall_ms = started.elapsed().as_millis() as u64;

    if run_out.status != 0 {
        return Err(format!(
            "verified Stage-2 compiler '{}' rejected/does not support spec '{}' (returned x10={}, expected 0)",
            comp.name,
            checked.name(),
            run_out.status
        ));
    }
    let out_len = usize::try_from(run_out.out_len).map_err(|_| {
        format!(
            "verified Stage-2 compiler '{}' returned invalid output length x11={}",
            comp.name, run_out.out_len
        )
    })?;
    if out_len > run_out.out_words.len() {
        return Err(format!(
            "verified Stage-2 compiler '{}' returned x11={out_len} exceeding OUT_BASE buffer ({})",
            comp.name,
            run_out.out_words.len()
        ));
    }

    let (out_words, out_bound) = decode_compiler_out_wire(&run_out.out_words[..out_len])?;
    if !out_bound.within_budget(&checked.lowered) {
        return Err(format!(
            "verified Stage-2 compiler '{}' emitted CostBound '{}' exceeding spec '{}' budget",
            comp.name,
            out_bound.to_csv(),
            checked.name()
        ));
    }
    Ok((out_words, out_bound, wall_ms))
}

fn build_stage2_app_receipt(
    comp: &VerifiedCompilerRecord,
    spec_bytes: &[u8],
    checked: &CheckedSpec,
    out_words: &[u32],
    out_bin_bytes: &[u8],
    out_bound: CostBound,
    wall_ms: u64,
) -> Result<AdmissionReceipt, String> {
    let spec_digest = to_admit_digest(sha256(spec_bytes));
    let bin_digest = to_admit_digest(sha256(out_bin_bytes));
    let min_n = min_n_for_spec(checked);
    let rep_n = representative_n_for_spec(checked);
    let rep_cost = to_admit_cost_vec(out_bound.eval(rep_n));
    let composition_style = resolve_composition_style(&checked.lowered, None)?;
    let niche = classify_rv64_niche(out_words, false, composition_style);

    // Chain the admitted application receipt cryptographically to the verified Stage-2 compiler
    // via `checker_mode: "compiler:<compiler_bin_digest>"` (copying exact kernel quorum metadata
    // from the verified `CompilerAdmission` receipt; never forging `"root"` or overloading exports).
    Ok(AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(to_admit_behavior_id(checked.behavior_id)),
            deploy_id: Some(to_admit_deploy_id(checked.deploy_id)),
            core_kernel_id: comp.receipt.body.core_kernel_id,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: format!("compiler:{}", comp.receipt.body.bin_digest),
            sandboxed: true,
            spec_digest: Some(spec_digest),
            bin_digest,
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: to_admit_cost_bound(out_bound),
            min_n,
            representative_n: rep_n,
            representative_cost: rep_cost,
            code_bytes: out_bin_bytes.len() as u64,
            composition_style,
            niche,
            kernels_ok: comp.receipt.body.kernels_ok,
            kernels_total: comp.receipt.body.kernels_total,
            kernel_names: comp.receipt.body.kernel_names.clone(),
        },
        ReceiptTelemetry::now(wall_ms),
    ))
}

fn compile_with_verified_stage2(
    f: &ParsedFlags,
    spec_bytes: &[u8],
    checked: &CheckedSpec,
    cas: &CasStore,
    root: &Path,
) -> Result<(), String> {
    reject_v3_behavior_for_v2_only_path(checked, "compile")?;

    let kernel_id = core_kernel_identity_digest(root).map_err(|e| e.to_string())?;
    let comp = cas
        .verify_compiler_head(kernel_id)
        .map_err(|e| e.to_string())?;

    let (out_words, out_bound, wall_ms) = compile_spec_via_verified_stage2_qemu(&comp, checked)?;
    let out_bin_bytes = encode_program_bytes(&out_words);
    let bin_digest = sha256(&out_bin_bytes);

    // Check TOCTOU TCB kernel_id drift STRICTLY BEFORE writing to `--out` OR mutating `.cas/`!
    verify_kernel_id_unchanged(root, kernel_id)?;

    let mut written_out_dir: Option<PathBuf> = None;
    let mut written_bin_path: Option<PathBuf> = None;
    if let Some(p) = f.flag_str("--out") {
        let out_dir = PathBuf::from(p);
        match fs::symlink_metadata(&out_dir) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "refusing symlink for --out directory '{}'",
                        out_dir.display()
                    ));
                }
                if !meta.file_type().is_dir() {
                    return Err(format!(
                        "refusing non-directory path for --out '{}'",
                        out_dir.display()
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(format!(
                    "failed to inspect --out '{}': {e}",
                    out_dir.display()
                ));
            }
        }
        let _ = reject_path_overlapping_any_cas(&out_dir, "--out", cas.root(), root, true)?;
        fs::create_dir_all(&out_dir)
            .map_err(|e| format!("failed to create --out {}: {e}", out_dir.display()))?;
        let _ = reject_path_overlapping_any_cas(&out_dir, "--out", cas.root(), root, true)?;

        let bin_path = out_dir.join("prog.bin");
        let cost_path = out_dir.join("cost.csv");
        reject_writable_output_target(&bin_path, "<out>/prog.bin", cas.root(), root)?;
        reject_writable_output_target(&cost_path, "<out>/cost.csv", cas.root(), root)?;

        fs::write(&bin_path, &out_bin_bytes)
            .map_err(|e| format!("failed to write {}: {e}", bin_path.display()))?;
        fs::write(&cost_path, format!("{}\n", out_bound.to_csv()))
            .map_err(|e| format!("failed to write {}: {e}", cost_path.display()))?;
        written_out_dir = Some(out_dir);
        written_bin_path = Some(bin_path);
    }

    let should_admit = f.flag_bool("--admit") || f.flag_bool("--promote");
    let composition_style = resolve_composition_style(&checked.lowered, None)?;
    let niche = classify_rv64_niche(&out_words, false, composition_style);
    let checker_mode = format!("compiler:{}", comp.receipt.body.bin_digest);

    let outcome = if should_admit {
        let receipt = build_stage2_app_receipt(
            &comp,
            spec_bytes,
            checked,
            &out_words,
            &out_bin_bytes,
            out_bound,
            wall_ms,
        )?;
        let blobs: [&[u8]; 2] = [spec_bytes, out_bin_bytes.as_slice()];
        Some(
            cas.admit_verified_app_with_repo_root(
                &receipt,
                &blobs,
                f.flag_bool("--promote"),
                f.flag_bool("--strict-5d"),
                Some(root),
            )
            .map_err(|e| e.to_string())?,
        )
    } else {
        None
    };

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("compiler_name", JsonValue::from(comp.name.as_str())),
            ("compiler_tier", JsonValue::from("verified_stage2")),
            (
                "compiler_record_digest",
                JsonValue::Str(comp.record_digest.to_hex()),
            ),
            (
                "compiler_receipt_id",
                JsonValue::Str(comp.receipt.receipt_id.to_hex()),
            ),
            (
                "compiler_bin_digest",
                JsonValue::Str(comp.receipt.body.bin_digest.to_hex()),
            ),
            (
                "compiler_proof_export_digest",
                match comp.receipt.body.proof_export_digest {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            ("checker_mode", JsonValue::Str(checker_mode)),
            ("per_program_lean_invoked", JsonValue::Bool(false)),
            ("admitted", JsonValue::Bool(outcome.is_some())),
            (
                "receipt_id",
                match &outcome {
                    Some(o) => JsonValue::Str(o.receipt_id.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
            ("bin_digest", JsonValue::Str(bin_digest.to_hex())),
            ("word_count", JsonValue::from(out_words.len())),
            ("cost_bound", JsonValue::Str(out_bound.to_csv())),
            ("wall_time_ms", JsonValue::Uint(wall_ms)),
            (
                "was_genesis",
                JsonValue::Bool(outcome.as_ref().is_some_and(|o| o.was_genesis)),
            ),
            (
                "promoted_head_record",
                match outcome.as_ref().and_then(|o| o.promoted_head_record) {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "archive_outcome",
                match &outcome {
                    Some(o) => JsonValue::from(format!("{:?}", o.archive_outcome)),
                    None => JsonValue::Null,
                },
            ),
            ("niche", niche.to_json()),
            (
                "out_dir",
                match &written_out_dir {
                    Some(p) => JsonValue::Str(p.display().to_string()),
                    None => JsonValue::Null,
                },
            ),
            (
                "bin_path",
                match &written_bin_path {
                    Some(p) => JsonValue::Str(p.display().to_string()),
                    None => JsonValue::Null,
                },
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else if let Some(ref o) = outcome {
        println!(
            "Stage-2 compiled & admitted '{}' ({}) via verified compiler '{}' -> receipt {} ({} words, cost={}, {}ms, zero per-program Lean)",
            checked.name(),
            checked.behavior_id,
            comp.name,
            o.receipt_id,
            out_words.len(),
            out_bound.to_csv(),
            wall_ms
        );
        if let Some(rec) = o.promoted_head_record {
            println!("Active verified head updated: {rec}");
        }
    } else {
        println!(
            "Stage-2 compiled '{}' ({}) via verified compiler '{}' ({} words, cost={}, {}ms, not admitted; pass --admit or --promote to write to .cas/)",
            checked.name(),
            checked.behavior_id,
            comp.name,
            out_words.len(),
            out_bound.to_csv(),
            wall_ms
        );
    }
    Ok(())
}

pub fn cmd_compile(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--out",
            "--scratch-dir",
            "--cas",
            "--compiler",
            "--root",
        ],
        &["--admit", "--promote", "--strict-5d", "--json"],
    )?;
    f.ensure_max_positionals(1, "compile")?;
    let spec_arg = match (f.flag_str("--spec"), f.positionals.first()) {
        (Some(_), Some(_)) => {
            return Err(
                "specify either positional <spec.wrela> or --spec <spec.wrela>, not both"
                    .to_string(),
            );
        }
        (Some(s), None) => s,
        (None, Some(s)) => s.as_str(),
        (None, None) => {
            return Err(
                "usage: wrela compile (<spec.wrela> | --spec <spec.wrela>) [--compiler <cmd>] [--admit] [--promote] [--out <dir>] [--scratch-dir <dir>] [--cas <dir>] [--root <dir>] [--json]"
                    .to_string(),
            );
        }
    };
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let spec_path = Path::new(spec_arg);
    let (spec_bytes, checked) = load_and_check_spec(spec_path, &root)?;

    // When no external Stage-1 `--compiler` is passed, execute the formally verified Stage-2
    // RV64IM compiler (`C.bin`) from `.cas/heads/compiler` directly on `encode_spec_wire` via
    // sandboxed QEMU (admitting into `.cas/` iff `--admit` or `--promote` is requested).
    if f.flag_str("--compiler").is_none() {
        return compile_with_verified_stage2(&f, &spec_bytes, &checked, &cas, &root);
    }

    if f.flag_bool("--admit") || f.flag_bool("--promote") || f.flag_bool("--strict-5d") {
        return Err(
            "external Stage-1 `--compiler` output is unverified and cannot use `--admit`/`--promote`/`--strict-5d`; run `wrela admit` for 6-kernel verification"
                .to_string(),
        );
    }

    let compiler = materialize_compiler(f.flag_str("--compiler"), &cas, &root)?;
    let (out_dir, _scratch_guard, ephemeral_scratch) = match f.flag_str("--out") {
        Some(p) => {
            let pb = PathBuf::from(p);
            let _ = reject_path_overlapping_any_cas(&pb, "--out", cas.root(), &root, true)?;
            (pb, None, false)
        }
        None => {
            let scratch_root = f
                .flag_str("--scratch-dir")
                .map(PathBuf::from)
                .unwrap_or_else(|| root.join(".scratch"));
            let _ = reject_path_overlapping_any_cas(
                &scratch_root,
                "--scratch-dir",
                cas.root(),
                &root,
                true,
            )?;
            let short = &checked.behavior_id.to_hex()[..12];
            let prefix = format!("compile_{}_{}", checked.name(), short);
            let guard = TempDirGuard::create_in_scratch(&scratch_root, &prefix, cas.root())?;
            let path = guard.path().to_path_buf();
            (path, Some(guard), true)
        }
    };

    invoke_compiler(&compiler, spec_path, &out_dir, &root, &cas)?;

    let bin_path = out_dir.join("prog.bin");
    ensure_regular_file(&bin_path)?;
    let (bin_bytes, words) = read_program_file(&bin_path).map_err(|e| e.to_string())?;
    let bin_digest = sha256(&bin_bytes);
    let sol_lean = optional_regular_file(&out_dir.join("Solution.lean"))?;
    let sol_export = optional_regular_file(&out_dir.join("solution.ndjson"))?;
    let cost_csv = optional_regular_file(&out_dir.join("cost.csv"))?;
    let cost_txt = optional_regular_file(&out_dir.join("cost.txt"))?;
    let cost_path = cost_csv.or(cost_txt);

    let sol_lean_digest = match &sol_lean {
        Some(p) => Some(sha256(
            &fs::read(p).map_err(|e| format!("failed to read {}: {e}", p.display()))?,
        )),
        None => None,
    };
    let cost_summary = match &cost_path {
        Some(p) => Some(
            fs::read_to_string(p)
                .map_err(|e| format!("failed to read {}: {e}", p.display()))?
                .trim()
                .to_string(),
        ),
        None => None,
    };

    if f.flag_bool("--json") {
        // When compiled in ephemeral `.scratch/` (deleted on exit), NEVER report dangling paths
        // to deleted files; emit null paths plus cryptographic summary digests instead.
        let persisted_path = |p: &Path| {
            if ephemeral_scratch {
                JsonValue::Null
            } else {
                JsonValue::Str(p.display().to_string())
            }
        };
        let persisted_opt = |opt: &Option<PathBuf>| match opt {
            Some(p) if !ephemeral_scratch => JsonValue::Str(p.display().to_string()),
            _ => JsonValue::Null,
        };
        let out = JsonValue::object(vec![
            ("compiler_name", JsonValue::from(compiler.name.as_str())),
            ("compiler_tier", JsonValue::from(compiler.tier)),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("ephemeral_scratch", JsonValue::Bool(ephemeral_scratch)),
            ("bin_digest", JsonValue::Str(bin_digest.to_hex())),
            ("word_count", JsonValue::from(words.len())),
            ("has_solution_lean", JsonValue::Bool(sol_lean.is_some())),
            (
                "solution_lean_digest",
                match sol_lean_digest {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            ("has_solution_export", JsonValue::Bool(sol_export.is_some())),
            (
                "cost_bound",
                match &cost_summary {
                    Some(c) => JsonValue::Str(c.clone()),
                    None => JsonValue::Null,
                },
            ),
            ("out_dir", persisted_path(&out_dir)),
            ("bin_path", persisted_path(&bin_path)),
            ("cost_path", persisted_opt(&cost_path)),
            ("solution_lean", persisted_opt(&sol_lean)),
            ("solution_export", persisted_opt(&sol_export)),
        ]);
        println!("{}", out.to_pretty_string());
    } else if ephemeral_scratch {
        println!(
            "Compiled '{}' ({}) via {} compiler '{}' (bin_digest={}, {} words; ephemeral .scratch cleaned on exit, pass --out <dir> to persist artifacts)",
            checked.name(),
            checked.behavior_id,
            compiler.tier,
            compiler.name,
            bin_digest,
            words.len()
        );
    } else {
        println!(
            "Compiled '{}' ({}) via {} compiler '{}' -> {} (bin_digest={}, {} words)",
            checked.name(),
            checked.behavior_id,
            compiler.tier,
            compiler.name,
            out_dir.display(),
            bin_digest,
            words.len()
        );
    }
    Ok(())
}

pub fn cmd_eval_compiler(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--compiler",
            "--seed",
            "--count",
            "--suite",
            "--jobs",
            "--scratch-dir",
            "--cas",
            "--root",
        ],
        &["--admit", "--deterministic-tests", "--json"],
    )?;
    f.ensure_no_positionals("eval-compiler")?;
    let suite = match f.flag_str("--suite") {
        None => EvalSuite::Core,
        Some(raw) => EvalSuite::parse(raw)?,
    };
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let seed = match f.flag_str("--seed") {
        Some(s) => parse_u64_token(s)?,
        None => 2026,
    };
    let count = match f.flag_str("--count") {
        Some(s) => {
            let raw = parse_u64_token(s)?;
            if raw == 0 || raw > MAX_EVAL_COMPILER_COUNT {
                return Err(format!(
                    "--count must be in 1..={MAX_EVAL_COMPILER_COUNT}, got {raw}"
                ));
            }
            usize::try_from(raw)
                .map_err(|_| format!("--count ({raw}) exceeds platform usize"))?
        }
        None => 12,
    };
    let jobs = match f.flag_str("--jobs") {
        Some(s) => {
            let raw = parse_u64_token(s)?;
            let n = usize::try_from(raw)
                .map_err(|_| format!("--jobs ({raw}) exceeds platform usize"))?;
            if n == 0 {
                return Err("--jobs must be >= 1".to_string());
            }
            n
        }
        None => 1,
    };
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

    enum EvalCompilerTarget {
        ExternalStage1(MaterializedCompiler),
        VerifiedStage2 {
            comp: Box<VerifiedCompilerRecord>,
            kernel_id: CoreKernelId,
        },
    }

    let target = match f.flag_str("--compiler") {
        Some(explicit) => {
            EvalCompilerTarget::ExternalStage1(materialize_compiler(Some(explicit), &cas, &root)?)
        }
        None => {
            let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
            let comp = cas
                .verify_compiler_head(kernel_id)
                .map_err(|e| e.to_string())?;
            EvalCompilerTarget::VerifiedStage2 {
                comp: Box::new(comp),
                kernel_id,
            }
        }
    };
    let (compiler_name, compiler_tier) = match &target {
        EvalCompilerTarget::ExternalStage1(c) => (c.name.clone(), c.tier),
        EvalCompilerTarget::VerifiedStage2 { comp, .. } => (comp.name.clone(), "verified_stage2"),
    };

    // Stage strictly inside ephemeral `.scratch/` (cleaned automatically by RAII TempDirGuard,
    // removing `.scratch/` itself if empty). Reject overlap with BOTH `cas.root()` and `root/.cas`.
    let scratch_root = f
        .flag_str("--scratch-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".scratch"));
    let _ = reject_path_overlapping_any_cas(
        &scratch_root,
        "--scratch-dir",
        cas.root(),
        &root,
        true,
    )?;
    let eval_guard =
        TempDirGuard::create_in_scratch(&scratch_root, &format!("eval_{seed}"), cas.root())?;
    let eval_dir = eval_guard.path();

    let specs_dir = eval_dir.join("specs");
    let admit_specs_dir = eval_dir.join("admit_specs");
    fs::create_dir_all(&specs_dir)
        .map_err(|e| format!("failed to create scratch specs dir {}: {e}", specs_dir.display()))?;
    if do_admit {
        fs::create_dir_all(&admit_specs_dir).map_err(|e| {
            format!(
                "failed to create scratch admit specs dir {}: {e}",
                admit_specs_dir.display()
            )
        })?;
    }

    type EvalSlot = std::sync::Mutex<Option<Result<(bool, JsonValue), String>>>;
    let specs = generate_suite_specs(suite, seed, count);
    let worker_count = jobs.min(specs.len()).max(1);
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let slots: Vec<EvalSlot> = (0..specs.len())
        .map(|_| std::sync::Mutex::new(None))
        .collect();

    let eval_words_against_generated = |generated: &GeneratedSpec,
                                        words: &[u32],
                                        test_inputs: &[PureTestInput]|
     -> Result<usize, String> {
        match generated.family {
            ProcgenFamily::DotProduct => {
                for tc in test_inputs {
                    let mut b: Vec<u64> = tc
                        .xs
                        .iter()
                        .enumerate()
                        .map(|(k, &v)| v.wrapping_add((k as u64).wrapping_mul(7) ^ tc.arg))
                        .collect();
                    if b.len() != tc.xs.len() {
                        b.resize(tc.xs.len(), 1);
                    }
                    let mut flat = Vec::with_capacity(tc.xs.len() + b.len());
                    flat.extend_from_slice(&tc.xs);
                    flat.extend_from_slice(&b);
                    let meta = [tc.xs.len() as u64, b.len() as u64, 0, 0, 0];
                    let out = run_pure_qemu_v2(words, &flat, meta, 1, false)
                        .map_err(|e| format!("qemu failure on '{}': {e}", tc.label))?;
                    let expected = eval_dot_product_reference(&tc.xs, &b)?;
                    if out.scalar != expected {
                        return Err(format!(
                            "wrong DotProduct output on '{}': expected {expected}, got {}",
                            tc.label, out.scalar
                        ));
                    }
                }
                Ok(test_inputs.len())
            }
            ProcgenFamily::BinarySearch => {
                for tc in test_inputs {
                    let mut sorted = tc.xs.clone();
                    sorted.sort_unstable();
                    let actual = run_pure_qemu(words, &sorted, tc.arg)
                        .map_err(|e| format!("qemu failure on '{}': {e}", tc.label))?;
                    let ok = verify_pure_output(generated, &sorted, tc.arg, actual)?;
                    if !ok {
                        return Err(format!(
                            "wrong BinarySearch output on '{}' (len={}, arg={}): got {actual}",
                            tc.label,
                            sorted.len(),
                            tc.arg
                        ));
                    }
                }
                Ok(test_inputs.len())
            }
            ProcgenFamily::BoundedCounterMachine { capacity } => {
                let ops: Vec<(u8, u64)> = vec![
                    (0, 1),
                    (0, capacity / 2),
                    (0, capacity),
                    (1, 1),
                    (1, capacity),
                    (0, capacity.saturating_sub(1)),
                ];
                let expected = eval_bounded_counter_trace(capacity, &ops);
                let mut state = vec![0u64];
                for ((op, delta), (exp_post, exp_res)) in ops.iter().zip(expected.iter()) {
                    let out = run_machine_qemu(words, &state, u64::from(*op), [*delta, 0, 0], 1, 0)
                        .map_err(|e| format!("qemu machine failure on op={op}: {e}"))?;
                    let exp_status = if exp_res.is_ok() { 0u64 } else { 1u64 };
                    if out.status != exp_status || out.post_state != vec![*exp_post] {
                        return Err(format!(
                            "wrong BoundedCounterMachine step (op={op}, delta={delta}): expected status={exp_status} post=[{exp_post}], got status={} post={:?}",
                            out.status, out.post_state
                        ));
                    }
                    state = out.post_state;
                }
                Ok(ops.len())
            }
            _ => {
                for tc in test_inputs {
                    let actual = run_pure_qemu(words, &tc.xs, tc.arg)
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
                Ok(test_inputs.len())
            }
        }
    };

    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            let specs_ref = &specs;
            let defaults_ref = &defaults_bytes;
            let target_ref = &target;
            let root_ref = &root;
            let cas_ref = &cas;
            let specs_dir_ref = &specs_dir;
            let admit_specs_dir_ref = &admit_specs_dir;
            let next_idx_ref = &next_idx;
            let slots_ref = &slots;
            let eval_fn_ref = &eval_words_against_generated;
            scope.spawn(move || loop {
                let idx = next_idx_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= specs_ref.len() {
                    break;
                }
                let generated = &specs_ref[idx];
                let item_res: Result<(bool, JsonValue), String> = (|| {
                    let started = Instant::now();
                    let checked = check_generated_spec(generated, defaults_ref)?;
                    let orig_spec_sha = sha256(generated.source.as_bytes());
                    let orig_bid = checked.behavior_id;
                    let orig_did = checked.deploy_id;

                    let eval_res: Result<usize, String> = (|| {
                        let min_len = usize::try_from(generated.min_len).map_err(|_| {
                            format!("generated min_len ({}) exceeds platform usize", generated.min_len)
                        })?;
                        let max_len = usize::try_from(generated.max_len).map_err(|_| {
                            format!("generated max_len ({}) exceeds platform usize", generated.max_len)
                        })?;
                        let test_seed = seed
                            ^ runtime_salt
                            ^ (idx as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
                        let test_inputs = generate_pure_test_inputs(min_len, max_len, test_seed);

                        let cases_checked = match target_ref {
                            EvalCompilerTarget::VerifiedStage2 { comp, kernel_id } => {
                                let (words, out_bound, comp_wall_ms) =
                                    compile_spec_via_verified_stage2_qemu(comp, &checked)?;
                                let n_cases = eval_fn_ref(generated, &words, &test_inputs)?;
                                if do_admit {
                                    verify_kernel_id_unchanged(root_ref, *kernel_id)?;
                                    let out_bin_bytes = encode_program_bytes(&words);
                                    let receipt = build_stage2_app_receipt(
                                        comp,
                                        generated.source.as_bytes(),
                                        &checked,
                                        &words,
                                        &out_bin_bytes,
                                        out_bound,
                                        comp_wall_ms,
                                    )?;
                                    let blobs: [&[u8]; 2] =
                                        [generated.source.as_bytes(), out_bin_bytes.as_slice()];
                                    let _ = cas_ref
                                        .admit_verified_app(&receipt, &blobs, false, false)
                                        .map_err(|e| e.to_string())?;
                                }
                                n_cases
                            }
                            EvalCompilerTarget::ExternalStage1(compiler_ref) => {
                                let spec_file =
                                    specs_dir_ref.join(format!("{}.wrela", generated.name));
                                fs::write(&spec_file, &generated.source)
                                    .map_err(|e| format!("failed to write generated spec: {e}"))?;
                                let out_dir = eval_dir.join(format!("out_{idx}"));

                                invoke_compiler(
                                    compiler_ref,
                                    &spec_file,
                                    &out_dir,
                                    root_ref,
                                    cas_ref,
                                )?;

                                let post_bytes = fs::read(&spec_file).map_err(|e| {
                                    format!("failed to re-read spec_file after compiler run: {e}")
                                })?;
                                let post_sha = sha256(&post_bytes);
                                if post_sha != orig_spec_sha {
                                    return Err(format!(
                                        "spec_file TOCTOU tampering detected: expected SHA-256 {orig_spec_sha}, found {post_sha}"
                                    ));
                                }

                                let bin_path = out_dir.join("prog.bin");
                                ensure_regular_file(&bin_path)?;
                                let cost_csv_opt =
                                    optional_regular_file(&out_dir.join("cost.csv"))?;
                                let cost_txt_opt =
                                    optional_regular_file(&out_dir.join("cost.txt"))?;
                                let sol_lean_opt =
                                    optional_regular_file(&out_dir.join("Solution.lean"))?;
                                let (_, words) =
                                    read_program_file(&bin_path).map_err(|e| e.to_string())?;
                                let n_cases = eval_fn_ref(generated, &words, &test_inputs)?;
                                if do_admit {
                                    let cost_path =
                                        cost_csv_opt.or(cost_txt_opt).ok_or_else(|| {
                                            format!(
                                                "--admit requires regular file cost.csv or cost.txt in '{}'",
                                                out_dir.display()
                                            )
                                        })?;
                                    ensure_regular_file(&cost_path)?;
                                    let cost_csv = fs::read_to_string(&cost_path).map_err(|e| {
                                        format!("--admit requires cost.csv/cost.txt: {e}")
                                    })?;
                                    let sol_lean = sol_lean_opt.ok_or_else(|| {
                                        format!(
                                            "--admit requires regular file Solution.lean in '{}'",
                                            out_dir.display()
                                        )
                                    })?;
                                    ensure_regular_file(&sol_lean)?;

                                    let immutable_spec = admit_specs_dir_ref
                                        .join(format!("{}.wrela", generated.name));
                                    fs::write(&immutable_spec, &generated.source).map_err(|e| {
                                        format!("failed to write immutable admit spec copy: {e}")
                                    })?;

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
                                        cas_ref.root().display().to_string(),
                                        "--root".to_string(),
                                        root_ref.display().to_string(),
                                    ];
                                    let admit_res = admit_internal(&admit_args, true)?;
                                    if admit_res.behavior_id != orig_bid
                                        || admit_res.deploy_id != orig_did
                                    {
                                        return Err(format!(
                                            "admitted receipt identity mismatch: expected ({orig_bid}, {orig_did}), got ({}, {})",
                                            admit_res.behavior_id, admit_res.deploy_id
                                        ));
                                    }
                                }
                                n_cases
                            }
                        };
                        Ok(cases_checked)
                    })();

                    let elapsed_ms = started.elapsed().as_millis() as u64;
                    match eval_res {
                        Ok(cases_ok) => Ok((
                            true,
                            JsonValue::object(vec![
                                ("spec", JsonValue::from(generated.name.as_str())),
                                ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
                                ("passed", JsonValue::Bool(true)),
                                ("test_cases", JsonValue::from(cases_ok)),
                                ("wall_time_ms", JsonValue::Uint(elapsed_ms)),
                            ]),
                        )),
                        Err(err) => Ok((
                            false,
                            JsonValue::object(vec![
                                ("spec", JsonValue::from(generated.name.as_str())),
                                ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
                                ("passed", JsonValue::Bool(false)),
                                ("error", JsonValue::Str(err)),
                                ("wall_time_ms", JsonValue::Uint(elapsed_ms)),
                            ]),
                        )),
                    }
                })();
                *slots_ref[idx].lock().unwrap_or_else(|p| p.into_inner()) = Some(item_res);
            });
        }
    });

    let mut passed = 0usize;
    let mut results_json = Vec::with_capacity(specs.len());
    for (idx, slot) in slots.into_iter().enumerate() {
        let entry = slot
            .into_inner()
            .unwrap_or_else(|p| p.into_inner())
            .ok_or_else(|| format!("eval-compiler worker did not populate slot {idx}"))??;
        if entry.0 {
            passed += 1;
        }
        results_json.push(entry.1);
    }

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("compiler", JsonValue::from(compiler_name.as_str())),
            ("compiler_tier", JsonValue::from(compiler_tier)),
            ("suite", JsonValue::from(suite.as_str())),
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
            compiler_name,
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
