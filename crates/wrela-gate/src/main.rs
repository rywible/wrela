#![forbid(unsafe_code)]

mod cas;
mod comparator;
mod elf;
mod json;
mod kernel_id;
mod policy;
mod procgen;

use std::collections::BTreeMap;
use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use wrela_spec::{
    BehaviorId, CheckedSpec, Digest, LinearCostBound, LoweredSpec, MachineTask, check_bytes,
    sha256,
};

use crate::cas::{
    ActiveCompiler, AdmissionReceipt, CasStore, HeadSlot, InstallRecord, ReceiptBody, ReceiptKind,
    ReceiptTelemetry, StdlibManifest, VerifiedCompilerManifest,
};
use crate::comparator::{
    CHECKER_DEF_NAMES, CHECKER_THEOREM_NAMES, CheckerMode, app_challenge_names,
    collect_stdlib_sources, emit_checker_challenge_lean, export_references_any_const,
    run_try_proof, validate_stdlib_module_name, verify_challenge_and_solution, verify_checker_mode,
    verify_stdlib_module,
};
use crate::elf::{
    decode_program_bytes, read_program_file, run_machine_qemu, run_pure_qemu,
};
use crate::json::JsonValue;
use crate::kernel_id::{
    EXCLUDED_NON_TCB_PATHS, EXCLUDED_POLICY_PATH, KernelId, compute_kernel_identity,
    kernel_identity_digest,
};
use crate::policy::{
    DistillPair, check_mdl_distill, classify_rv64_niche, proof_uses_library,
};
use crate::procgen::{
    check_generated_spec, generate_pure_test_inputs, generate_specs, verify_pure_output,
};

static CLI_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run_cli(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}

fn run_cli(args: &[String]) -> Result<(), String> {
    let Some(first) = args.first().map(String::as_str) else {
        print_help();
        return Ok(());
    };
    if matches!(first, "-h" | "--help" | "help") {
        print_help();
        return Ok(());
    }
    let rest = &args[1..];
    match first {
        "check-spec" => cmd_check_spec(rest),
        "kernel-id" => cmd_kernel_id(rest),
        "capabilities" => cmd_capabilities(rest),
        "install-compiler" => cmd_install_compiler(rest),
        "compile" => cmd_compile(rest),
        "admit" => cmd_admit(rest),
        "admit-checker" => cmd_admit_checker(rest),
        "promote" => cmd_promote(rest),
        "run" => cmd_run(rest),
        "eval-bin" => cmd_eval_bin(rest),
        "try-proof" => cmd_try_proof(rest),
        "ls" => cmd_ls(rest),
        "inspect" => cmd_inspect(rest),
        "distill" => cmd_distill(rest),
        "stdlib" => cmd_stdlib(rest),
        "eval-compiler" => cmd_eval_compiler(rest),
        "gc" => cmd_gc(rest),
        "recover" => cmd_recover(rest),
        other => Err(format!(
            "unknown subcommand '{other}' (run `wrela --help` for usage)"
        )),
    }
}

fn print_help() {
    println!(
        "\
wrela — Verified RV64IM gatekeeper and CLI

USAGE:
  wrela <SUBCOMMAND> [OPTIONS]

SUBCOMMANDS:
  check-spec <spec.wrela> [--json] [--root <dir>]
      Parse, typecheck, and audit a Wrela specification.
  kernel-id [--root <dir>] [--json]
      Compute domain-separated SHA-256 kernel_identity_digest over the Git TCB.
  capabilities [--cas <dir>] [--root <dir>] [--json]
      Report toolchain availability, kernel_id, active compilers, stdlib, and checkers.
  install-compiler <executable> [--name <name>] [--cas <dir>] [--root <dir>] [--json]
      Install a Stage-1 untrusted compiler under .cas/unverified/compilers/.
  compile <spec.wrela> [--out <dir>] [--cas <dir>] [--compiler <path>] [--root <dir>] [--json]
      Invoke active compiler (Stage-2 verified if present, else Stage-1 unverified) into staging.
  admit --spec <spec.wrela> --bin <prog.bin> --cost <csv>
        (--solution-lean <file> | --solution-export <file>)
        [--checker root|<k1_hash>] [--promote] [--strict-5d]
        [--stdlib <file_or_dir>] [--cas <dir>] [--root <dir>] [--json]
      Verify candidate via 6-kernel --paranoid comparator and admit into .cas/verified/.
  admit-checker --bin <k1.bin> --cost <csv> --solution-lean <file>
        [--cas <dir>] [--root <dir>] [--json]
      Verify a Stage-2 fast checker (CheckerSound) and admit into .cas/verified/heads/checker/.
  promote --spec <spec.wrela> --receipt <digest> [--strict-5d] [--cas <dir>] [--root <dir>] [--json]
      Promote a verified receipt to .cas/verified/heads/app/<behavior_id> under monotone dominance.
  run --spec <spec.wrela> [--receipt <digest>] --input <csv>
      [--arg <u64>] [--cmd <u64> --args <a0,a1,a2>] [--out-words <n>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Execute ONLY verified binaries from .cas/verified/ on qemu-riscv64.
  eval-bin --bin <prog.bin> --mode <pure|machine> --input <csv>
      [--arg <u64>] [--cmd <u64> --args <a0,a1,a2>] [--out-words <n>] [--json]
      Execute an untrusted local RV64IM binary on qemu-riscv64.
  try-proof --spec <spec.wrela> --bin <prog.bin> --cost <csv> --solution-lean <file>
      [--stdlib <file_or_dir>] [--root <dir>] [--json]
      Run fast single-kernel Lean elaboration feedback on a candidate proof.
  ls [--cas <dir>] [--spec <spec.wrela>] [--root <dir>] [--json]
      List verified heads, MAP-Elites archives, Pareto frontiers, and Stage-1 compiler.
  inspect <digest_or_slot> [--cas <dir>] [--json]
      Verify and display a head slot (app/<id>, archive/<id>, checker/<id>, compiler, stdlib) or digest.
  distill --lib <Lib.lean> --baseline <s1:p1,s2:p2,...>
      --refactored <s1:p1[,s2:p2] | s1:b1:cost1:p1,...>
      [--dry-run] [--cas <dir>] [--root <dir>] [--json]
      Verify refactored proofs via 6-kernel --paranoid comparator, check MDL compression, and admit stdlib.
  stdlib [--cas <dir>] [--json]
      Display active verified distilled stdlib metadata.
  eval-compiler [--compiler <path>] [--seed <u64>] [--count <n>] [--admit]
      [--cas <dir>] [--root <dir>] [--json]
      Evaluate a compiler on fresh held-out procedurally generated .wrela specs.
  gc [--cas <dir>] [--dry-run] [--prune-unverified] [--json]
      Run canonical blob-traced GC on .cas/verified/objects/ (with RecoveryRequired guard).
  recover --spec <spec.wrela> --receipt <digest> [--reason <text>]
      [--force-rollback] [--cas <dir>] [--root <dir>] [--json]
      Explicitly restore a missing verified app head from an existing verified receipt."
    );
}

// ---------------------------------------------------------------------------
// Boundary parsing helpers
// ---------------------------------------------------------------------------

struct ParsedFlags {
    positionals: Vec<String>,
    values: BTreeMap<String, String>,
    bools: BTreeMap<String, bool>,
}

impl ParsedFlags {
    fn parse(args: &[String], value_flags: &[&str], bool_flags: &[&str]) -> Result<Self, String> {
        let mut positionals = Vec::new();
        let mut values = BTreeMap::new();
        let mut bools = BTreeMap::new();
        let mut i = 0usize;
        while i < args.len() {
            let arg = &args[i];
            if let Some(eq_idx) = arg.find('=')
                && arg.starts_with("--")
            {
                let flag = &arg[..eq_idx];
                let val = &arg[eq_idx + 1..];
                if value_flags.contains(&flag) {
                    values.insert(flag.to_string(), val.to_string());
                    i += 1;
                    continue;
                }
                return Err(format!("unknown flag '{flag}'"));
            }
            if bool_flags.contains(&arg.as_str()) {
                bools.insert(arg.clone(), true);
                i += 1;
                continue;
            }
            if value_flags.contains(&arg.as_str()) {
                let Some(val) = args.get(i + 1) else {
                    return Err(format!("flag '{arg}' requires a value"));
                };
                values.insert(arg.clone(), val.clone());
                i += 2;
                continue;
            }
            if arg.starts_with("--") {
                return Err(format!("unknown flag '{arg}'"));
            }
            positionals.push(arg.clone());
            i += 1;
        }
        Ok(Self {
            positionals,
            values,
            bools,
        })
    }

    fn flag_bool(&self, flag: &str) -> bool {
        self.bools.get(flag).copied().unwrap_or(false)
    }

    fn flag_str(&self, flag: &str) -> Option<&str> {
        self.values.get(flag).map(String::as_str)
    }

    fn req_str(&self, flag: &str) -> Result<&str, String> {
        self.flag_str(flag)
            .ok_or_else(|| format!("missing required option '{flag}'"))
    }
}

fn resolve_repo_root(flag: Option<&str>) -> PathBuf {
    if let Some(r) = flag {
        return PathBuf::from(r);
    }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut cur = Some(cwd.as_path());
    while let Some(dir) = cur {
        if dir.join("wrela").join("defaults.wrela").is_file() {
            return dir.to_path_buf();
        }
        cur = dir.parent();
    }
    cwd
}

fn resolve_cas_store(cas_flag: Option<&str>, root_flag: Option<&str>) -> CasStore {
    if let Some(c) = cas_flag {
        return CasStore::new(c);
    }
    if let Some(r) = root_flag {
        return CasStore::new(PathBuf::from(r).join(".cas"));
    }
    CasStore::new(PathBuf::from(".cas"))
}

fn load_and_check_spec(spec_path: &Path, root: &Path) -> Result<(Vec<u8>, CheckedSpec), String> {
    let defaults_path = root.join("wrela").join("defaults.wrela");
    let defaults_bytes = fs::read(&defaults_path).map_err(|e| {
        format!(
            "failed to read ambient defaults at {}: {e}",
            defaults_path.display()
        )
    })?;
    let spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    let checked = check_bytes(&spec_bytes, &defaults_bytes)
        .map_err(|e| format!("spec check failed for {}: {e}", spec_path.display()))?;
    Ok((spec_bytes, checked))
}

fn parse_u64_token(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map_err(|e| format!("invalid hex U64 '{s}': {e}"))
    } else {
        s.parse::<u64>()
            .map_err(|e| format!("invalid decimal U64 '{s}': {e}"))
    }
}

fn parse_u64_csv(raw: &str) -> Result<Vec<u64>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    trimmed.split(',').map(parse_u64_token).collect()
}

fn parse_three_args(raw: Option<&str>) -> Result<[u64; 3], String> {
    let Some(s) = raw else {
        return Ok([0, 0, 0]);
    };
    let vals = parse_u64_csv(s)?;
    if vals.len() > 3 {
        return Err(format!("--args accepts at most 3 U64 values, got {}", vals.len()));
    }
    let mut out = [0u64; 3];
    for (i, v) in vals.into_iter().enumerate() {
        out[i] = v;
    }
    Ok(out)
}

fn find_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn representative_n_for_spec(spec: &CheckedSpec) -> u64 {
    match &spec.lowered {
        Some(LoweredSpec::Pure { max_len, .. }) => *max_len,
        Some(LoweredSpec::Machine { .. }) | None => 1,
    }
}

// ---------------------------------------------------------------------------
// Subcommand implementations
// ---------------------------------------------------------------------------

fn cmd_check_spec(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--root"], &["--json"])?;
    let spec_arg = f
        .positionals
        .first()
        .ok_or_else(|| "usage: wrela check-spec <spec.wrela> [--json] [--root <dir>]".to_string())?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let (_, checked) = load_and_check_spec(Path::new(spec_arg), &root)?;

    let lowered_lean = checked.emit_wrela_spec_lean().ok();
    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("name", JsonValue::from(checked.name())),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
            (
                "lowered_lean",
                match lowered_lean {
                    Some(s) => JsonValue::Str(s),
                    None => JsonValue::Null,
                },
            ),
            ("english_audit", JsonValue::Str(checked.english_audit)),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!("Spec:        {}", checked.name());
        println!("BehaviorId:  {}", checked.behavior_id);
        println!("DeployId:    {}", checked.deploy_id);
        if let Some(lean) = lowered_lean {
            println!("WrelaSpec:   {lean}");
        }
        println!("Audit:\n{}", checked.english_audit);
    }
    Ok(())
}

fn cmd_kernel_id(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--root"], &["--json"])?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let identity = compute_kernel_identity(&root).map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let files_arr = identity
            .files
            .iter()
            .map(|e| {
                JsonValue::object(vec![
                    ("path", JsonValue::from(e.rel_path.as_str())),
                    ("sha256", JsonValue::Str(e.sha256.to_hex())),
                    ("bytes", JsonValue::from(e.bytes)),
                ])
            })
            .collect();
        let out = JsonValue::object(vec![
            ("kernel_id", JsonValue::Str(identity.kernel_id.to_hex())),
            ("excluded_policy_path", JsonValue::from(EXCLUDED_POLICY_PATH)),
            (
                "excluded_non_tcb_paths",
                JsonValue::Array(
                    EXCLUDED_NON_TCB_PATHS
                        .iter()
                        .map(|&p| JsonValue::from(p))
                        .collect(),
                ),
            ),
            ("file_count", JsonValue::from(identity.files.len())),
            ("files", JsonValue::Array(files_arr)),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!("{}", identity.kernel_id);
    }
    Ok(())
}

fn cmd_capabilities(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas", "--root"], &["--json"])?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));

    let tools = ["qemu-riscv64", "bwrap", "lake", "lean", "leanexport"];
    let tool_entries: Vec<(String, JsonValue)> = tools
        .iter()
        .map(|&t| {
            let p = find_on_path(t)
                .or_else(|| {
                    if t == "leanexport" {
                        crate::comparator::find_leanexport(&root)
                    } else {
                        None
                    }
                })
                .map(|p| p.display().to_string());
            (
                t.to_string(),
                match p {
                    Some(s) => JsonValue::Str(s),
                    None => JsonValue::Null,
                },
            )
        })
        .collect();

    let kid_res = kernel_identity_digest(&root);
    let stage1_compiler = cas.read_active_unverified_compiler().ok().flatten();
    let stage2_compiler = cas.read_head(&HeadSlot::Compiler).ok().flatten();
    let stdlib_head = cas.read_verified_stdlib().ok().flatten();
    let verified_heads = cas.list_verified_heads().unwrap_or_default();
    let checkers: Vec<String> = verified_heads
        .iter()
        .filter_map(|(slot, _)| match slot {
            HeadSlot::Checker(d) => Some(d.to_hex()),
            _ => None,
        })
        .collect();

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("root", JsonValue::Str(root.display().to_string())),
            ("cas_root", JsonValue::Str(cas.root().display().to_string())),
            (
                "kernel_id",
                match &kid_res {
                    Ok(k) => JsonValue::Str(k.to_hex()),
                    Err(e) => JsonValue::Str(format!("unavailable: {e}")),
                },
            ),
            ("tools", JsonValue::Object(tool_entries)),
            (
                "stage1_unverified_compiler",
                match &stage1_compiler {
                    Some((rec, _)) => rec.to_json(),
                    None => JsonValue::Null,
                },
            ),
            (
                "stage2_verified_compiler_record",
                match &stage2_compiler {
                    Some(h) => JsonValue::Str(h.record_digest.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "verified_stdlib",
                match &stdlib_head {
                    Some((_, man, _)) => man.to_json(),
                    None => JsonValue::Null,
                },
            ),
            (
                "verified_checkers",
                JsonValue::Array(checkers.into_iter().map(JsonValue::Str).collect()),
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!("Root:     {}", root.display());
        println!("CAS:      {}", cas.root().display());
        match &kid_res {
            Ok(k) => println!("KernelId: {k}"),
            Err(e) => println!("KernelId: unavailable ({e})"),
        }
        println!("Tools:");
        for (name, val) in &tool_entries {
            let status = val.as_str().unwrap_or("MISSING");
            println!("  {name:<14} {status}");
        }
        println!(
            "Stage-2 verified compiler:   {}",
            stage2_compiler
                .map(|h| h.record_digest.to_hex())
                .unwrap_or_else(|| "none".to_string())
        );
        println!(
            "Stage-1 unverified compiler: {}",
            stage1_compiler
                .map(|(r, _)| format!("{} ({})", r.name, r.sha256))
                .unwrap_or_else(|| "none".to_string())
        );
        println!(
            "Verified stdlib:             {}",
            stdlib_head
                .map(|(_, m, _)| m.lib_name)
                .unwrap_or_else(|| "none".to_string())
        );
        println!("Verified K1 checkers:        {}", checkers.len());
    }
    Ok(())
}

fn cmd_install_compiler(args: &[String]) -> Result<(), String> {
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

struct MaterializedCompiler {
    path: PathBuf,
    temp_file: Option<PathBuf>,
    tier: &'static str,
    name: String,
}

impl Drop for MaterializedCompiler {
    fn drop(&mut self) {
        if let Some(ref p) = self.temp_file {
            let _ = fs::remove_file(p);
        }
    }
}

fn materialize_compiler(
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
                let seq = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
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

fn invoke_compiler(
    compiler: &MaterializedCompiler,
    spec_path: &Path,
    out_dir: &Path,
    root: &Path,
    cas: &CasStore,
) -> Result<(), String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create compiler output dir {}: {e}", out_dir.display()))?;

    let mut cmd = Command::new(&compiler.path);
    cmd.arg(spec_path)
        .arg("--out")
        .arg(out_dir)
        .env("WRELA_SPEC_PATH", spec_path)
        .env("WRELA_OUT_DIR", out_dir)
        .env("WRELA_ROOT", root)
        .env("WRELA_CAS_DIR", cas.root());

    let output = cmd.output().map_err(|e| {
        format!(
            "failed to invoke compiler '{}': {e}",
            compiler.path.display()
        )
    })?;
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

fn cmd_compile(args: &[String]) -> Result<(), String> {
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
    if !bin_path.is_file() {
        return Err(format!(
            "compiler did not produce expected draft binary at {}",
            bin_path.display()
        ));
    }
    let (_, words) = read_program_file(&bin_path).map_err(|e| e.to_string())?;
    let sol_lean = out_dir.join("Solution.lean");
    let sol_export = out_dir.join("solution.ndjson");
    let cost_csv = out_dir.join("cost.csv");
    let cost_txt = out_dir.join("cost.txt");
    let cost_path = if cost_csv.is_file() {
        Some(cost_csv)
    } else if cost_txt.is_file() {
        Some(cost_txt)
    } else {
        None
    };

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
                if sol_lean.is_file() {
                    JsonValue::Str(sol_lean.display().to_string())
                } else {
                    JsonValue::Null
                },
            ),
            (
                "solution_export",
                if sol_export.is_file() {
                    JsonValue::Str(sol_export.display().to_string())
                } else {
                    JsonValue::Null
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

struct LoadedStdlib {
    modules: Vec<(String, Vec<u8>)>,
    digest: Option<Digest>,
}

fn load_stdlib_modules_for_proof(
    stdlib_flag: Option<&str>,
    cas: &CasStore,
) -> Result<LoadedStdlib, String> {
    if let Some(p) = stdlib_flag {
        let modules = collect_stdlib_sources(Path::new(p)).map_err(|e| e.to_string())?;
        let mut combined = Vec::new();
        for (name, bytes) in &modules {
            combined.extend_from_slice(name.as_bytes());
            combined.push(0);
            combined.extend_from_slice(bytes);
        }
        return Ok(LoadedStdlib {
            modules,
            digest: Some(sha256(&combined)),
        });
    }
    if let Some((_, manifest, bytes)) = cas.read_verified_stdlib().map_err(|e| e.to_string())? {
        return Ok(LoadedStdlib {
            modules: vec![(manifest.lib_name, bytes)],
            digest: Some(manifest.lib_source_digest),
        });
    }
    Ok(LoadedStdlib {
        modules: Vec::new(),
        digest: None,
    })
}

fn verify_kernel_id_unchanged(root: &Path, expected: KernelId) -> Result<(), String> {
    let actual = kernel_identity_digest(root).map_err(|e| e.to_string())?;
    if actual != expected {
        return Err(format!(
            "TCB kernel_id drifted during verification (before={expected}, after={actual}); aborting admission"
        ));
    }
    Ok(())
}

fn cmd_admit(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--bin",
            "--cost",
            "--solution-lean",
            "--solution-export",
            "--checker",
            "--stdlib",
            "--cas",
            "--root",
        ],
        &["--promote", "--strict-5d", "--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;

    let checker_mode = match f.flag_str("--checker") {
        Some(raw) => CheckerMode::parse(raw).map_err(|e| e.to_string())?,
        None => CheckerMode::Root,
    };
    verify_checker_mode(&checker_mode, &cas, kernel_id).map_err(|e| e.to_string())?;

    let spec_path = Path::new(f.req_str("--spec")?);
    let (spec_bytes, checked) = load_and_check_spec(spec_path, &root)?;

    let bin_path = Path::new(f.req_str("--bin")?);
    let (bin_bytes, words) = read_program_file(bin_path).map_err(|e| e.to_string())?;

    let cost_bound = LinearCostBound::parse_csv(f.req_str("--cost")?)
        .map_err(|e| format!("invalid --cost: {e}"))?;

    let challenge_lean = checked
        .emit_challenge_lean(&words, &cost_bound)
        .map_err(|e| format!("failed to emit Challenge.lean: {e}"))?;

    if f.flag_str("--solution-lean").is_some() && f.flag_str("--solution-export").is_some() {
        return Err(
            "specify exactly one of --solution-lean or --solution-export, not both".to_string(),
        );
    }
    let sol_lean_src = match f.flag_str("--solution-lean") {
        Some(p) => Some(
            fs::read_to_string(p)
                .map_err(|e| format!("failed to read --solution-lean {p}: {e}"))?,
        ),
        None => None,
    };
    let sol_export_bytes = match f.flag_str("--solution-export") {
        Some(p) => Some(
            fs::read(p)
                .map_err(|e| format!("failed to read --solution-export {p}: {e}"))?,
        ),
        None => None,
    };
    if sol_lean_src.is_none() && sol_export_bytes.is_none() {
        return Err("must specify either --solution-lean <file> or --solution-export <file>".to_string());
    }

    let loaded_stdlib = load_stdlib_modules_for_proof(f.flag_str("--stdlib"), &cas)?;
    let stdlib_mods = loaded_stdlib.modules;
    let stdlib_digest_opt = loaded_stdlib.digest;
    let (def_names, thm_names) = app_challenge_names();

    let started = Instant::now();
    let artifacts = verify_challenge_and_solution(
        &root,
        &challenge_lean,
        sol_lean_src.as_deref(),
        sol_export_bytes.as_deref(),
        &stdlib_mods,
        def_names,
        thm_names,
    )
    .map_err(|e| e.to_string())?;
    let wall_ms = started.elapsed().as_millis() as u64;

    // Ensure TCB sources did not drift while Lean compilation/comparator ran!
    verify_kernel_id_unchanged(&root, kernel_id)?;

    // Compute content digests in memory; all verified object writes happen inside
    // `cas.admit_verified_app` under `lock_exclusive()` (eliminates GC race).
    let spec_digest = sha256(&spec_bytes);
    let bin_digest = sha256(&bin_bytes);
    let ch_exp_digest = sha256(&artifacts.challenge_export);
    let sol_exp_digest = sha256(&artifacts.solution_export);
    let sol_src_digest = sol_lean_src.as_ref().map(|s| sha256(s.as_bytes()));

    let mut out_of_band_stdlib_blob: Option<Vec<u8>> = None;
    let stored_stdlib_digest = if f.flag_str("--stdlib").is_some() {
        let mut combined = Vec::new();
        for (name, bytes) in &stdlib_mods {
            combined.extend_from_slice(name.as_bytes());
            combined.push(0);
            combined.extend_from_slice(bytes);
        }
        let d = sha256(&combined);
        out_of_band_stdlib_blob = Some(combined);
        Some(d)
    } else {
        stdlib_digest_opt
    };

    let rep_n = representative_n_for_spec(&checked);
    let rep_cost = cost_bound.eval(rep_n);
    let uses_stdlib = !stdlib_mods.is_empty()
        && sol_lean_src.as_deref().is_some_and(|src| {
            stdlib_mods.iter().any(|(m, bytes)| {
                std::str::from_utf8(bytes)
                    .is_ok_and(|lib_src| proof_uses_library(src, m, lib_src))
            })
        });
    let niche = classify_rv64_niche(&words, uses_stdlib);

    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(checked.behavior_id),
            deploy_id: Some(checked.deploy_id),
            kernel_id,
            checker_mode: checker_mode.label(),
            spec_digest: Some(spec_digest),
            bin_digest,
            challenge_export_digest: Some(ch_exp_digest),
            proof_export_digest: Some(sol_exp_digest),
            solution_source_digest: sol_src_digest,
            stdlib_digest: stored_stdlib_digest,
            cost_bound,
            representative_n: rep_n,
            representative_cost: rep_cost,
            code_bytes: bin_bytes.len() as u64,
            niche,
            kernels_ok: artifacts.verdict.kernels_ok as u64,
            kernels_total: artifacts.verdict.kernels_total as u64,
            kernel_names: artifacts
                .verdict
                .kernel_details
                .iter()
                .map(|k| k.name.clone())
                .collect(),
        },
        ReceiptTelemetry::now(wall_ms),
    );

    let mut blobs: Vec<&[u8]> = vec![
        spec_bytes.as_slice(),
        bin_bytes.as_slice(),
        artifacts.challenge_export.as_slice(),
        artifacts.solution_export.as_slice(),
    ];
    if let Some(ref s) = sol_lean_src {
        blobs.push(s.as_bytes());
    }
    if let Some(ref b) = out_of_band_stdlib_blob {
        blobs.push(b.as_slice());
    }

    let outcome = cas
        .admit_verified_app(
            &receipt,
            &blobs,
            f.flag_bool("--promote"),
            f.flag_bool("--strict-5d"),
        )
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(outcome.receipt_id.to_hex())),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("bin_digest", JsonValue::Str(bin_digest.to_hex())),
            ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
            ("was_genesis", JsonValue::Bool(outcome.was_genesis)),
            (
                "promoted_head_record",
                match outcome.promoted_head_record {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            ("archive_outcome", JsonValue::from(format!("{:?}", outcome.archive_outcome))),
            ("niche", niche.to_json()),
            ("verdict", artifacts.verdict.to_json()),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Admitted receipt {} for {} ({}/{} kernels, niche={})",
            outcome.receipt_id,
            checked.name(),
            artifacts.verdict.kernels_ok,
            artifacts.verdict.kernels_total,
            niche
        );
        if let Some(rec) = outcome.promoted_head_record {
            println!("Active verified head updated: {rec}");
        }
    }
    Ok(())
}

fn cmd_admit_checker(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--bin", "--cost", "--solution-lean", "--cas", "--root"],
        &["--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;

    let bin_path = Path::new(f.req_str("--bin")?);
    let (bin_bytes, words) = read_program_file(bin_path).map_err(|e| e.to_string())?;
    let cost_bound = LinearCostBound::parse_csv(f.req_str("--cost")?)
        .map_err(|e| format!("invalid --cost: {e}"))?;
    let sol_src = fs::read_to_string(f.req_str("--solution-lean")?)
        .map_err(|e| format!("failed to read --solution-lean: {e}"))?;

    let challenge_lean =
        emit_checker_challenge_lean(&words, &cost_bound).map_err(|e| e.to_string())?;

    let started = Instant::now();
    let artifacts = verify_challenge_and_solution(
        &root,
        &challenge_lean,
        Some(&sol_src),
        None,
        &[],
        CHECKER_DEF_NAMES,
        CHECKER_THEOREM_NAMES,
    )
    .map_err(|e| e.to_string())?;
    let wall_ms = started.elapsed().as_millis() as u64;

    // Ensure TCB sources did not drift during Stage-2 checker verification!
    verify_kernel_id_unchanged(&root, kernel_id)?;

    let bin_digest = sha256(&bin_bytes);
    let ch_exp_digest = sha256(&artifacts.challenge_export);
    let sol_exp_digest = sha256(&artifacts.solution_export);
    let sol_src_digest = sha256(sol_src.as_bytes());

    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::CheckerAdmission,
            behavior_id: None,
            deploy_id: None,
            kernel_id,
            checker_mode: "root".to_string(),
            spec_digest: None,
            bin_digest,
            challenge_export_digest: Some(ch_exp_digest),
            proof_export_digest: Some(sol_exp_digest),
            solution_source_digest: Some(sol_src_digest),
            stdlib_digest: None,
            cost_bound,
            representative_n: 1,
            representative_cost: cost_bound.eval(1),
            code_bytes: bin_bytes.len() as u64,
            niche: classify_rv64_niche(&words, false),
            kernels_ok: artifacts.verdict.kernels_ok as u64,
            kernels_total: artifacts.verdict.kernels_total as u64,
            kernel_names: artifacts
                .verdict
                .kernel_details
                .iter()
                .map(|k| k.name.clone())
                .collect(),
        },
        ReceiptTelemetry::now(wall_ms),
    );

    let blobs: [&[u8]; 4] = [
        bin_bytes.as_slice(),
        artifacts.challenge_export.as_slice(),
        artifacts.solution_export.as_slice(),
        sol_src.as_bytes(),
    ];
    let rec_digest = cas
        .admit_verified_checker(&receipt, &blobs)
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("checker_bin_digest", JsonValue::Str(bin_digest.to_hex())),
            ("receipt_id", JsonValue::Str(receipt.receipt_id.to_hex())),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
            ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
            ("verdict", artifacts.verdict.to_json()),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Admitted verified Stage-2 checker {} (receipt {}, record {})",
            bin_digest, receipt.receipt_id, rec_digest
        );
    }
    Ok(())
}

fn cmd_promote(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--spec", "--receipt", "--cas", "--root"],
        &["--strict-5d", "--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = load_and_check_spec(Path::new(f.req_str("--spec")?), &root)?;
    let receipt_id = Digest::from_hex(f.req_str("--receipt")?)
        .map_err(|e| format!("invalid --receipt digest: {e}"))?;

    let rec_digest = cas
        .promote_verified_app(
            checked.behavior_id,
            receipt_id,
            kernel_id,
            f.flag_bool("--strict-5d"),
        )
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Promoted receipt {} to active verified head app/{} (record {})",
            receipt_id, checked.behavior_id, rec_digest
        );
    }
    Ok(())
}

/// Strictly executes ONLY verified binaries from `.cas/verified/` (resolved via
/// `.cas/verified/heads/app/<behavior_id>` or `--receipt <digest>`), checking SHA-256,
/// full `InstallRecord` lineage, and `kernel_identity_digest()`.
fn cmd_run(args: &[String]) -> Result<(), String> {
    // Reject any attempt to pass `--bin` to `wrela run` explicitly.
    if args.iter().any(|a| a == "--bin" || a.starts_with("--bin=")) {
        return Err(
            "`wrela run` executes ONLY verified binaries from .cas/verified/ (no `--bin` bypass); use `wrela eval-bin` for untrusted local binaries"
                .to_string(),
        );
    }

    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--receipt",
            "--input",
            "--arg",
            "--cmd",
            "--args",
            "--out-words",
            "--cas",
            "--root",
        ],
        &["--allow-budget-mismatch", "--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = load_and_check_spec(Path::new(f.req_str("--spec")?), &root)?;

    let specific_receipt = match f.flag_str("--receipt") {
        Some(hex) => Some(
            Digest::from_hex(hex).map_err(|e| format!("invalid --receipt digest: {e}"))?,
        ),
        None => None,
    };

    let verified = cas
        .resolve_verified_app_binary(checked.behavior_id, specific_receipt, kernel_id)
        .map_err(|e| e.to_string())?;

    // Enforce deploy_id (budget) match unless caller explicitly opts in to --allow-budget-mismatch.
    if !f.flag_bool("--allow-budget-mismatch")
        && verified.receipt.body.deploy_id != Some(checked.deploy_id)
    {
        return Err(format!(
            "verified receipt {} deploy_id ({:?}) does not match spec deploy_id ({}); re-admit for this budget or pass --allow-budget-mismatch",
            verified.receipt.receipt_id,
            verified.receipt.body.deploy_id.map(|d| d.to_hex()),
            checked.deploy_id
        ));
    }

    let inputs = parse_u64_csv(f.req_str("--input")?)?;
    let is_machine = match &checked.lowered {
        Some(LoweredSpec::Machine { .. }) => true,
        Some(LoweredSpec::Pure { .. }) => false,
        None => f.flag_str("--cmd").is_some(),
    };

    if is_machine {
        let cmd = match f.flag_str("--cmd") {
            Some(s) => parse_u64_token(s)?,
            None => 0,
        };
        let cmd_args = parse_three_args(f.flag_str("--args"))?;
        let default_out_words = match checked.lowered {
            Some(LoweredSpec::Machine {
                task: MachineTask::Seats { .. },
                ..
            }) => 1,
            Some(LoweredSpec::Machine {
                task: MachineTask::Ledger { accounts },
                ..
            }) => accounts as usize,
            _ => inputs.len(),
        };
        let out_words = match f.flag_str("--out-words") {
            Some(s) => parse_u64_token(s)? as usize,
            None => default_out_words,
        };

        // Validate `--input` and `--out-words` against `machineDomain` BEFORE invoking QEMU.
        if let Some(LoweredSpec::Machine { task, .. }) = checked.lowered {
            match task {
                MachineTask::Seats { cap } => {
                    if inputs.len() != 1 {
                        return Err(format!(
                            "input violates seats machineDomain: expected exactly 1 state word, got {}",
                            inputs.len()
                        ));
                    }
                    if cap < 64 && (inputs[0] >> cap) != 0 {
                        return Err(format!(
                            "input 0x{:x} violates seats machineDomain: bit >= cap ({cap}) is set",
                            inputs[0]
                        ));
                    }
                    if out_words != 1 {
                        return Err(format!(
                            "--out-words ({out_words}) violates seats machineDomain: expected 1"
                        ));
                    }
                }
                MachineTask::Ledger { accounts } => {
                    let expected = accounts as usize;
                    if inputs.len() != expected {
                        return Err(format!(
                            "input violates ledger machineDomain: expected exactly {expected} account words, got {}",
                            inputs.len()
                        ));
                    }
                    if out_words != expected {
                        return Err(format!(
                            "--out-words ({out_words}) violates ledger machineDomain: expected {expected}"
                        ));
                    }
                }
            }
        }

        let out = run_machine_qemu(&verified.words, &inputs, cmd, cmd_args, out_words)
            .map_err(|e| e.to_string())?;

        if f.flag_bool("--json") {
            let val = JsonValue::object(vec![
                ("mode", JsonValue::from("machine")),
                ("verified", JsonValue::Bool(true)),
                ("receipt_id", JsonValue::Str(verified.receipt.receipt_id.to_hex())),
                ("bin_digest", JsonValue::Str(verified.receipt.body.bin_digest.to_hex())),
                ("record_digest", JsonValue::Str(verified.record_digest.to_hex())),
                ("lineage_len", JsonValue::from(verified.lineage_len)),
                ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
                ("status", JsonValue::Uint(out.status)),
                ("reply", JsonValue::Uint(out.reply)),
                (
                    "post_state",
                    JsonValue::Array(out.post_state.into_iter().map(JsonValue::Uint).collect()),
                ),
            ]);
            println!("{}", val.to_pretty_string());
        } else {
            let state_str = out
                .post_state
                .iter()
                .map(u64::to_string)
                .collect::<Vec<_>>()
                .join(",");
            println!(
                "status={} reply={} post_state=[{}] (verified receipt={})",
                out.status, out.reply, state_str, verified.receipt.receipt_id
            );
        }
    } else {
        if f.flag_str("--cmd").is_some() || f.flag_str("--out-words").is_some() {
            return Err("--cmd and --out-words are only valid for machine specifications".to_string());
        }
        // Validate `--input` against `pureDomain` BEFORE invoking QEMU.
        if let Some(LoweredSpec::Pure {
            min_len, max_len, ..
        }) = checked.lowered
        {
            let n = inputs.len() as u64;
            if n < min_len || n > max_len {
                return Err(format!(
                    "input length ({n}) violates pureDomain [{min_len}..{max_len}]"
                ));
            }
        }
        let extra_arg = match f.flag_str("--arg") {
            Some(s) => parse_u64_token(s)?,
            None => 0,
        };
        let result =
            run_pure_qemu(&verified.words, &inputs, extra_arg).map_err(|e| e.to_string())?;

        if f.flag_bool("--json") {
            let val = JsonValue::object(vec![
                ("mode", JsonValue::from("pure")),
                ("verified", JsonValue::Bool(true)),
                ("receipt_id", JsonValue::Str(verified.receipt.receipt_id.to_hex())),
                ("bin_digest", JsonValue::Str(verified.receipt.body.bin_digest.to_hex())),
                ("record_digest", JsonValue::Str(verified.record_digest.to_hex())),
                ("lineage_len", JsonValue::from(verified.lineage_len)),
                ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
                ("result", JsonValue::Uint(result)),
            ]);
            println!("{}", val.to_pretty_string());
        } else {
            println!("{result}");
        }
    }
    Ok(())
}

fn cmd_eval_bin(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--bin",
            "--mode",
            "--input",
            "--arg",
            "--cmd",
            "--args",
            "--out-words",
        ],
        &["--json"],
    )?;
    let (_, words) = read_program_file(Path::new(f.req_str("--bin")?))
        .map_err(|e| e.to_string())?;
    let mode = f.req_str("--mode")?;
    let inputs = parse_u64_csv(f.req_str("--input")?)?;

    match mode {
        "pure" => {
            let arg = match f.flag_str("--arg") {
                Some(s) => parse_u64_token(s)?,
                None => 0,
            };
            let result = run_pure_qemu(&words, &inputs, arg).map_err(|e| e.to_string())?;
            if f.flag_bool("--json") {
                let val = JsonValue::object(vec![
                    ("mode", JsonValue::from("pure")),
                    ("verified", JsonValue::Bool(false)),
                    ("result", JsonValue::Uint(result)),
                ]);
                println!("{}", val.to_pretty_string());
            } else {
                println!("{result}");
            }
            Ok(())
        }
        "machine" => {
            let cmd = match f.flag_str("--cmd") {
                Some(s) => parse_u64_token(s)?,
                None => 0,
            };
            let cmd_args = parse_three_args(f.flag_str("--args"))?;
            let out_words = match f.flag_str("--out-words") {
                Some(s) => parse_u64_token(s)? as usize,
                None => inputs.len(),
            };
            let out = run_machine_qemu(&words, &inputs, cmd, cmd_args, out_words)
                .map_err(|e| e.to_string())?;
            if f.flag_bool("--json") {
                let val = JsonValue::object(vec![
                    ("mode", JsonValue::from("machine")),
                    ("verified", JsonValue::Bool(false)),
                    ("status", JsonValue::Uint(out.status)),
                    ("reply", JsonValue::Uint(out.reply)),
                    (
                        "post_state",
                        JsonValue::Array(
                            out.post_state.into_iter().map(JsonValue::Uint).collect(),
                        ),
                    ),
                ]);
                println!("{}", val.to_pretty_string());
            } else {
                let state_str = out
                    .post_state
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                println!("status={} reply={} post_state=[{}]", out.status, out.reply, state_str);
            }
            Ok(())
        }
        other => Err(format!(
            "invalid --mode '{other}' (expected 'pure' or 'machine')"
        )),
    }
}

fn cmd_try_proof(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--bin",
            "--cost",
            "--solution-lean",
            "--stdlib",
            "--root",
        ],
        &["--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let (_, checked) = load_and_check_spec(Path::new(f.req_str("--spec")?), &root)?;
    let (_, words) = read_program_file(Path::new(f.req_str("--bin")?))
        .map_err(|e| e.to_string())?;
    let cost = LinearCostBound::parse_csv(f.req_str("--cost")?)
        .map_err(|e| format!("invalid --cost: {e}"))?;
    let challenge = checked
        .emit_challenge_lean(&words, &cost)
        .map_err(|e| format!("failed to emit Challenge.lean: {e}"))?;
    let solution = fs::read_to_string(f.req_str("--solution-lean")?)
        .map_err(|e| format!("failed to read --solution-lean: {e}"))?;
    let stdlib_mods = match f.flag_str("--stdlib") {
        Some(p) => collect_stdlib_sources(Path::new(p)).map_err(|e| e.to_string())?,
        None => Vec::new(),
    };

    let rep = run_try_proof(&root, &challenge, &solution, &stdlib_mods)
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("ok", JsonValue::Bool(rep.ok)),
            ("stdout", JsonValue::Str(rep.stdout.clone())),
            ("stderr", JsonValue::Str(rep.stderr.clone())),
        ]);
        println!("{}", out.to_pretty_string());
    } else if rep.ok {
        println!("try-proof OK (single-kernel feedback only; run `wrela admit` for 6-kernel admission)");
    } else {
        eprintln!("try-proof FAILED:\n{}{}", rep.stderr, rep.stdout);
    }

    if rep.ok {
        Ok(())
    } else {
        Err("try-proof failed".to_string())
    }
}

fn cmd_ls(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas", "--spec", "--root"], &["--json"])?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));

    let filter_bid: Option<BehaviorId> = match f.flag_str("--spec") {
        Some(sp) => Some(load_and_check_spec(Path::new(sp), &root)?.1.behavior_id),
        None => None,
    };

    let heads = cas.list_verified_heads().map_err(|e| e.to_string())?;
    let stage1 = cas.read_active_unverified_compiler().ok().flatten();

    let mut head_items = Vec::new();
    for (slot, head) in &heads {
        if let Some(bid) = filter_bid {
            let matches = match slot {
                HeadSlot::App(b) | HeadSlot::Archive(b) => *b == bid,
                _ => false,
            };
            if !matches {
                continue;
            }
        }
        let chain = cas
            .verify_install_chain(slot, head.record_digest)
            .map_err(|e| e.to_string())?;
        let top = &chain[0].1;
        head_items.push(JsonValue::object(vec![
            ("slot", JsonValue::Str(slot.canonical_slot_key())),
            ("record_digest", JsonValue::Str(head.record_digest.to_hex())),
            ("target_digest", JsonValue::Str(top.target_digest.to_hex())),
            ("kernel_id", JsonValue::Str(top.kernel_id.to_hex())),
            ("lineage_len", JsonValue::from(chain.len())),
            ("reason", JsonValue::Str(top.reason.clone())),
        ]));
    }

    let archive_json = match filter_bid {
        Some(bid) => cas
            .read_archive(bid)
            .map_err(|e| e.to_string())?
            .map(|(_, a)| a.to_json()),
        None => None,
    };

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("verified_heads", JsonValue::Array(head_items)),
            (
                "archive",
                archive_json.unwrap_or(JsonValue::Null),
            ),
            (
                "unverified_stage1_compiler",
                match &stage1 {
                    Some((r, _)) => r.to_json(),
                    None => JsonValue::Null,
                },
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!("Verified heads ({}):", head_items.len());
        for item in &head_items {
            println!(
                "  {} -> target={} (lineage={}, kernel={})",
                item.req_str("slot").unwrap_or(""),
                &item.req_str("target_digest").unwrap_or("")[..12.min(item.req_str("target_digest").unwrap_or("").len())],
                item.req_u64("lineage_len").unwrap_or(0),
                &item.req_str("kernel_id").unwrap_or("")[..12.min(item.req_str("kernel_id").unwrap_or("").len())],
            );
        }
        if let Some((r, _)) = &stage1 {
            println!(
                "Unverified Stage-1 compiler: {} ({})",
                r.name, r.sha256
            );
        }
    }
    Ok(())
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas"], &["--json"])?;
    let target = f.positionals.first().ok_or_else(|| {
        "usage: wrela inspect <digest_or_slot> [--cas <dir>] [--json]".to_string()
    })?;
    let cas = resolve_cas_store(f.flag_str("--cas"), None);

    let out = if let Ok(slot) = HeadSlot::parse_slot_key(target) {
        let head = cas
            .read_head(&slot)
            .map_err(|e| e.to_string())?
            .ok_or_else(|| format!("verified head '{}' not found", slot.canonical_slot_key()))?;
        let chain = cas
            .verify_install_chain(&slot, head.record_digest)
            .map_err(|e| e.to_string())?;
        let lineage: Vec<JsonValue> = chain
            .iter()
            .map(|(dig, rec)| {
                JsonValue::object(vec![
                    ("record_digest", JsonValue::Str(dig.to_hex())),
                    ("record", rec.to_json()),
                ])
            })
            .collect();
        let target_dig = chain[0].1.target_digest;
        let target_json = cas
            .get_verified_json_object(target_dig)
            .unwrap_or_else(|_| JsonValue::Str(format!("binary object {target_dig}")));
        JsonValue::object(vec![
            ("kind", JsonValue::from("verified_head")),
            ("slot", JsonValue::Str(slot.canonical_slot_key())),
            ("head", head.to_json()),
            ("lineage", JsonValue::Array(lineage)),
            ("target", target_json),
        ])
    } else if let Ok(dig) = Digest::from_hex(target) {
        if cas.receipt_path(dig).is_file() {
            let receipt = cas.get_verified_receipt(dig).map_err(|e| e.to_string())?;
            JsonValue::object(vec![
                ("kind", JsonValue::from("verified_receipt")),
                ("receipt", receipt.to_json()),
            ])
        } else {
            let bytes = cas.get_verified_object(dig).map_err(|e| e.to_string())?;
            if let Ok(text) = std::str::from_utf8(&bytes)
                && let Ok(parsed) = crate::json::parse_json(text)
            {
                let obj_kind = if InstallRecord::from_json(&parsed).is_ok() {
                    "install_record"
                } else if StdlibManifest::from_json(&parsed).is_ok() {
                    "stdlib_manifest"
                } else if VerifiedCompilerManifest::from_json(&parsed).is_ok() {
                    "verified_compiler_manifest"
                } else {
                    "verified_json_object"
                };
                JsonValue::object(vec![
                    ("kind", JsonValue::from(obj_kind)),
                    ("digest", JsonValue::Str(dig.to_hex())),
                    ("bytes", JsonValue::from(bytes.len())),
                    ("payload", parsed),
                ])
            } else {
                JsonValue::object(vec![
                    ("kind", JsonValue::from("verified_binary_object")),
                    ("digest", JsonValue::Str(dig.to_hex())),
                    ("bytes", JsonValue::from(bytes.len())),
                    (
                        "rv64_words",
                        match decode_program_bytes(&bytes) {
                            Ok(w) => JsonValue::from(w.len()),
                            Err(_) => JsonValue::Null,
                        },
                    ),
                ])
            }
        }
    } else {
        return Err(format!(
            "'{target}' is neither a valid verified head slot nor a 64-hex SHA-256 digest"
        ));
    };

    let _ = f.flag_bool("--json");
    println!("{}", out.to_pretty_string());
    Ok(())
}

fn parse_spec_proof_pairs(raw: &str) -> Result<Vec<(PathBuf, PathBuf)>, String> {
    let mut out = Vec::new();
    for item in raw.split(',') {
        let trimmed = item.trim();
        if trimmed.is_empty() {
            continue;
        }
        let (spec_s, proof_s) = trimmed.split_once(':').ok_or_else(|| {
            format!("expected <spec.wrela>:<proof.lean> pair, got '{trimmed}'")
        })?;
        out.push((PathBuf::from(spec_s.trim()), PathBuf::from(proof_s.trim())));
    }
    Ok(out)
}

struct RefactoredDistillEntry {
    spec_path: PathBuf,
    bin_path: Option<PathBuf>,
    cost_spec: Option<String>,
    proof_path: PathBuf,
}

/// Parses `--refactored` entries supporting BOTH:
/// - `<spec.wrela>:<sol_new.lean>` (loads verified `bin` & `cost` from `.cas/verified/heads/app/<behavior_id>`)
/// - `<spec.wrela>:<prog.bin>:<cost_csv_or_file>:<sol_new.lean>` (preserves commas inside 8-tuple `<cost_csv>`)
///
/// Entries may be separated by `,` or `;`.
fn parse_refactored_entries(raw: &str) -> Result<Vec<RefactoredDistillEntry>, String> {
    let bytes = raw.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut out = Vec::new();

    let skip_sep_ws = |idx: &mut usize| {
        while *idx < len && matches!(bytes[*idx], b' ' | b'\t' | b'\r' | b'\n' | b',' | b';') {
            *idx += 1;
        }
    };

    loop {
        skip_sep_ws(&mut i);
        if i >= len {
            break;
        }

        // Field 1: spec path up to ':'
        let f1_start = i;
        while i < len && !matches!(bytes[i], b':' | b',' | b';') {
            i += 1;
        }
        if i >= len || bytes[i] != b':' {
            return Err(format!(
                "expected <spec>:<proof> or <spec>:<bin>:<cost>:<proof> in --refactored near '{}'",
                raw[f1_start..i].trim()
            ));
        }
        let spec_s = raw[f1_start..i].trim();
        i += 1; // consume ':'

        // Field 2: either proof_path (terminated by ','/';'/EOF) OR bin_path (terminated by ':')
        let f2_start = i;
        while i < len && !matches!(bytes[i], b':' | b',' | b';') {
            i += 1;
        }
        let f2_s = raw[f2_start..i].trim();
        if spec_s.is_empty() || f2_s.is_empty() {
            return Err("empty field in --refactored entry".to_string());
        }

        if i < len && bytes[i] == b':' {
            // 4-field entry: spec:bin:cost:proof
            i += 1; // consume ':'
            let f3_start = i;
            while i < len && bytes[i] != b':' {
                i += 1;
            }
            if i >= len || bytes[i] != b':' {
                return Err(format!(
                    "expected 4-field <spec>:<bin>:<cost>:<proof> in --refactored near '{}'",
                    raw[f1_start..i].trim()
                ));
            }
            let cost_s = raw[f3_start..i].trim();
            i += 1; // consume ':'

            let f4_start = i;
            while i < len && !matches!(bytes[i], b',' | b';') {
                i += 1;
            }
            let proof_s = raw[f4_start..i].trim();
            if cost_s.is_empty() || proof_s.is_empty() {
                return Err(format!(
                    "empty cost or proof field in --refactored entry for '{spec_s}'"
                ));
            }
            out.push(RefactoredDistillEntry {
                spec_path: PathBuf::from(spec_s),
                bin_path: Some(PathBuf::from(f2_s)),
                cost_spec: Some(cost_s.to_string()),
                proof_path: PathBuf::from(proof_s),
            });
        } else {
            // 2-field entry: spec:proof
            out.push(RefactoredDistillEntry {
                spec_path: PathBuf::from(spec_s),
                bin_path: None,
                cost_spec: None,
                proof_path: PathBuf::from(f2_s),
            });
        }
    }

    Ok(out)
}

fn parse_cost_spec(raw: &str) -> Result<LinearCostBound, String> {
    let p = Path::new(raw);
    if p.is_file() {
        let txt = fs::read_to_string(p)
            .map_err(|e| format!("failed to read cost file {}: {e}", p.display()))?;
        LinearCostBound::parse_csv(txt.trim())
            .map_err(|e| format!("invalid cost file {}: {e}", p.display()))
    } else {
        LinearCostBound::parse_csv(raw).map_err(|e| format!("invalid cost '{raw}': {e}"))
    }
}

fn cmd_distill(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--lib", "--baseline", "--refactored", "--cas", "--root"],
        &["--dry-run", "--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let lib_path = Path::new(f.req_str("--lib")?);
    let lib_name = lib_path
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("invalid --lib filename {}", lib_path.display()))?
        .to_string();
    // Always reject invalid or reserved stdlib module names (Init, Wrela, Challenge, Solution, etc.).
    validate_stdlib_module_name(&lib_name).map_err(|e| e.to_string())?;

    let lib_bytes = fs::read(lib_path)
        .map_err(|e| format!("failed to read --lib {}: {e}", lib_path.display()))?;
    let lib_src = String::from_utf8(lib_bytes.clone())
        .map_err(|e| format!("--lib {} is not valid UTF-8: {e}", lib_path.display()))?;

    let base_pairs = parse_spec_proof_pairs(f.req_str("--baseline")?)?;
    let ref_entries = parse_refactored_entries(f.req_str("--refactored")?)?;
    if base_pairs.len() != ref_entries.len() {
        return Err(format!(
            "--baseline has {} pairs while --refactored has {} entries",
            base_pairs.len(),
            ref_entries.len()
        ));
    }

    let mut base_map: BTreeMap<BehaviorId, String> = BTreeMap::new();
    for (spec_p, proof_p) in &base_pairs {
        let (_, checked) = load_and_check_spec(spec_p, &root)?;
        let proof = fs::read_to_string(proof_p)
            .map_err(|e| format!("failed to read baseline proof {}: {e}", proof_p.display()))?;
        if base_map.insert(checked.behavior_id, proof).is_some() {
            return Err(format!(
                "duplicate behavior_id {} in --baseline",
                checked.behavior_id
            ));
        }
    }

    let mut distill_pairs = Vec::with_capacity(ref_entries.len());
    let mut behavior_ids = Vec::with_capacity(ref_entries.len());
    let mut checked_ref_items: Vec<(CheckedSpec, &RefactoredDistillEntry, String, String)> =
        Vec::with_capacity(ref_entries.len());

    for entry in &ref_entries {
        let (_, checked) = load_and_check_spec(&entry.spec_path, &root)?;
        let baseline_proof = base_map.get(&checked.behavior_id).ok_or_else(|| {
            format!(
                "refactored spec {} ({}) has no matching entry in --baseline",
                entry.spec_path.display(),
                checked.behavior_id
            )
        })?;
        let refactored_proof = fs::read_to_string(&entry.proof_path).map_err(|e| {
            format!(
                "failed to read refactored proof {}: {e}",
                entry.proof_path.display()
            )
        })?;
        behavior_ids.push(checked.behavior_id);
        distill_pairs.push(DistillPair {
            behavior_id: checked.behavior_id,
            baseline_proof: baseline_proof.clone(),
            refactored_proof: refactored_proof.clone(),
        });
        checked_ref_items.push((checked, entry, baseline_proof.clone(), refactored_proof));
    }

    // 1. Check strict MDL compression & real library usage across k >= 2 distinct behaviors.
    let mdl_report =
        check_mdl_distill(&lib_name, &lib_src, &distill_pairs).map_err(|e| e.to_string())?;

    let dry_run = f.flag_bool("--dry-run");
    let installed_rec = if dry_run {
        None
    } else {
        let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
        cas.check_recovery_invariant().map_err(|e| e.to_string())?;

        let (def_names, thm_names) = app_challenge_names();
        let active_stdlib_mods = match cas.read_verified_stdlib().map_err(|e| e.to_string())? {
            Some((_, man, bytes)) => vec![(man.lib_name, bytes)],
            None => Vec::new(),
        };
        let candidate_stdlib_mods = vec![(lib_name.clone(), lib_bytes.clone())];

        // 2a. Verify all baseline receipts exist and match before running heavy 6-kernel checks.
        let mut verified_baselines = Vec::with_capacity(checked_ref_items.len());
        for (checked, _entry, baseline_proof, _refactored_proof) in &checked_ref_items {
            let verified_baseline = cas
                .resolve_verified_app_binary(checked.behavior_id, None, kernel_id)
                .map_err(|e| {
                    format!(
                        "distill requires an admitted verified baseline receipt in .cas/verified/heads/app/{} for '{}': {e}",
                        checked.behavior_id,
                        checked.name()
                    )
                })?;

            // Authenticate baseline proof against admitted receipt (prevents padded unverified baselines).
            if let Some(expected_src_digest) = verified_baseline.receipt.body.solution_source_digest
            {
                let actual_src_digest = sha256(baseline_proof.as_bytes());
                if actual_src_digest != expected_src_digest {
                    return Err(format!(
                        "baseline proof for '{}' ({}) does not match admitted receipt's solution_source_digest (expected {}, got {})",
                        checked.name(),
                        checked.behavior_id,
                        expected_src_digest,
                        actual_src_digest
                    ));
                }
            }
            verified_baselines.push(verified_baseline);
        }

        // 2b. Verify `--lib` module itself across ALL 6 paranoid kernels + strict axiom checks
        //     and extract the exact kernel constant list declared in `<lib_name>`.
        let (_lib_export, lib_const_names, _lib_verdict) =
            verify_stdlib_module(&root, &lib_name, &lib_src).map_err(|e| {
                format!("6-kernel paranoid verification failed for --lib '{lib_name}': {e}")
            })?;
        verify_kernel_id_unchanged(&root, kernel_id)?;

        // 2c. For EVERY spec pair:
        //    (a) If baseline had no stored solution_source_digest, verify baseline via 6-kernel comparator.
        //    (b) Run full sandboxed 6-kernel `--paranoid` verification on the refactored proof with
        //        the candidate `--lib` module loaded in `sol_ws` (isolated from `Challenge.lean`),
        //        AND verify semantically that `artifacts.solution_export` references at least one
        //        constant declared in `<lib_name>`.
        for ((checked, entry, baseline_proof, refactored_proof), verified_baseline) in
            checked_ref_items.iter().zip(verified_baselines.iter())
        {
            if verified_baseline.receipt.body.solution_source_digest.is_none() {
                // Baseline was admitted via --solution-export without storing Lean source:
                // verify the supplied baseline proof itself through the 6-kernel comparator!
                let base_challenge = checked
                    .emit_challenge_lean(
                        &verified_baseline.words,
                        &verified_baseline.receipt.body.cost_bound,
                    )
                    .map_err(|e| {
                        format!(
                            "failed to emit baseline Challenge.lean for '{}': {e}",
                            checked.name()
                        )
                    })?;
                verify_challenge_and_solution(
                    &root,
                    &base_challenge,
                    Some(baseline_proof),
                    None,
                    &active_stdlib_mods,
                    def_names,
                    thm_names,
                )
                .map_err(|e| {
                    format!(
                        "baseline proof verification failed for '{}': {e}",
                        checked.name()
                    )
                })?;
            }

            let (ref_words, ref_cost) = match (&entry.bin_path, &entry.cost_spec) {
                (Some(bin_p), Some(cost_s)) => {
                    let (_, words) = read_program_file(bin_p).map_err(|e| e.to_string())?;
                    let cost = parse_cost_spec(cost_s)?;
                    (words, cost)
                }
                _ => (
                    verified_baseline.words.clone(),
                    verified_baseline.receipt.body.cost_bound,
                ),
            };

            let ref_challenge = checked
                .emit_challenge_lean(&ref_words, &ref_cost)
                .map_err(|e| {
                    format!(
                        "failed to emit refactored Challenge.lean for '{}': {e}",
                        checked.name()
                    )
                })?;

            let artifacts = verify_challenge_and_solution(
                &root,
                &ref_challenge,
                Some(refactored_proof),
                None,
                &candidate_stdlib_mods,
                def_names,
                thm_names,
            )
            .map_err(|e| {
                format!(
                    "6-kernel paranoid verification failed for refactored proof of '{}' with --lib '{}': {e}",
                    checked.name(),
                    lib_name
                )
            })?;

            if !export_references_any_const(&artifacts.solution_export, &lib_const_names) {
                return Err(format!(
                    "refactored proof for '{}' ({}) does not semantically reference any constant from '{}' in its exported kernel proof term",
                    checked.name(),
                    checked.behavior_id,
                    lib_name
                ));
            }
        }

        // Ensure TCB sources did not drift during stdlib + refactored proof verification!
        verify_kernel_id_unchanged(&root, kernel_id)?;

        // 3. Only AFTER `--lib` AND all k >= 2 baselines + refactored proofs pass 6-kernel
        //    verification, semantic dependency check, and strict MDL compression, admit stdlib.
        let (rec_dig, _) = cas
            .install_verified_stdlib(&lib_bytes, behavior_ids, &mdl_report, kernel_id)
            .map_err(|e| e.to_string())?;
        Some(rec_dig)
    };

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("accepted", JsonValue::Bool(true)),
            ("dry_run", JsonValue::Bool(dry_run)),
            ("mdl", mdl_report.to_json()),
            (
                "install_record_digest",
                match installed_rec {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "MDL distill '{}' ACCEPTED: {} -> {} (lib={}, saved={} across {} specs){}",
            mdl_report.lib_name,
            mdl_report.before_total,
            mdl_report.after_total,
            mdl_report.lib_size,
            mdl_report.saved_units,
            mdl_report.spec_count,
            if dry_run { " [dry-run]" } else { "" }
        );
    }
    Ok(())
}

fn cmd_stdlib(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas"], &["--json"])?;
    let cas = resolve_cas_store(f.flag_str("--cas"), None);
    let active = cas.read_verified_stdlib().map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = match active {
            Some((rec_dig, manifest, bytes)) => JsonValue::object(vec![
                ("installed", JsonValue::Bool(true)),
                ("record_digest", JsonValue::Str(rec_dig.to_hex())),
                ("source_bytes", JsonValue::from(bytes.len())),
                ("manifest", manifest.to_json()),
            ]),
            None => JsonValue::object(vec![("installed", JsonValue::Bool(false))]),
        };
        println!("{}", out.to_pretty_string());
    } else {
        match active {
            Some((rec_dig, manifest, bytes)) => {
                println!(
                    "Verified stdlib: {} ({} bytes, saved={} units across {} specs, record={})",
                    manifest.lib_name,
                    bytes.len(),
                    manifest.mdl_saved_units,
                    manifest.spec_behavior_ids.len(),
                    rec_dig
                );
            }
            None => println!("No verified stdlib installed."),
        }
    }
    Ok(())
}

fn cmd_eval_compiler(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--compiler", "--seed", "--count", "--cas", "--root"],
        &["--admit", "--json"],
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
    let defaults_bytes = fs::read(root.join("wrela").join("defaults.wrela"))
        .map_err(|e| format!("failed to read wrela/defaults.wrela: {e}"))?;

    let compiler = materialize_compiler(f.flag_str("--compiler"), &cas, &root)?;
    cas.ensure_unverified_layout().map_err(|e| e.to_string())?;
    let seq = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let eval_dir = cas.unverified_staging_dir().join(format!(
        "eval_{seed}_{}_{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&eval_dir)
        .map_err(|e| format!("failed to create staging dir {}: {e}", eval_dir.display()))?;

    let specs = generate_specs(seed, count);
    let mut passed = 0usize;
    let mut results_json = Vec::with_capacity(specs.len());

    for (idx, generated) in specs.iter().enumerate() {
        let started = Instant::now();
        let checked = check_generated_spec(generated, &defaults_bytes)?;
        let spec_file = eval_dir.join(format!("{}.wrela", generated.name));
        fs::write(&spec_file, &generated.source)
            .map_err(|e| format!("failed to write generated spec: {e}"))?;
        let out_dir = eval_dir.join(format!("out_{idx}"));

        let eval_res: Result<usize, String> = (|| {
            invoke_compiler(&compiler, &spec_file, &out_dir, &root, &cas)?;
            let bin_path = out_dir.join("prog.bin");
            let (_, words) = read_program_file(&bin_path).map_err(|e| e.to_string())?;
            let Some(LoweredSpec::Pure {
                min_len, max_len, ..
            }) = checked.lowered.as_ref()
            else {
                return Err("expected pure lowered spec".to_string());
            };
            let test_inputs = generate_pure_test_inputs(
                *min_len as usize,
                *max_len as usize,
                seed ^ (idx as u64),
            );
            for tc in &test_inputs {
                let actual = run_pure_qemu(&words, &tc.xs, tc.arg)
                    .map_err(|e| format!("qemu failure on '{}': {e}", tc.label))?;
                let ok = verify_pure_output(
                    checked.lowered.as_ref().unwrap(),
                    &tc.xs,
                    tc.arg,
                    actual,
                )?;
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
                let cost_path = if out_dir.join("cost.csv").is_file() {
                    out_dir.join("cost.csv")
                } else {
                    out_dir.join("cost.txt")
                };
                let cost_csv = fs::read_to_string(&cost_path)
                    .map_err(|e| format!("--admit requires cost.csv/cost.txt: {e}"))?;
                let sol_lean = out_dir.join("Solution.lean");
                let admit_args = vec![
                    "--spec".to_string(),
                    spec_file.display().to_string(),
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
                cmd_admit(&admit_args)?;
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

fn cmd_gc(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--cas"],
        &["--dry-run", "--prune-unverified", "--json"],
    )?;
    let cas = resolve_cas_store(f.flag_str("--cas"), None);
    let rep = cas
        .gc(f.flag_bool("--dry-run"), f.flag_bool("--prune-unverified"))
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("live_objects", JsonValue::from(rep.live_objects)),
            ("deleted_objects", JsonValue::from(rep.deleted_objects)),
            ("deleted_receipts", JsonValue::from(rep.deleted_receipts)),
            ("reclaimed_bytes", JsonValue::Uint(rep.reclaimed_bytes)),
            ("dry_run", JsonValue::Bool(rep.dry_run)),
            (
                "pruned_unverified_files",
                JsonValue::from(rep.pruned_unverified_files),
            ),
            (
                "pruned_unverified_bytes",
                JsonValue::Uint(rep.pruned_unverified_bytes),
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "GC{}: live={} deleted_objects={} deleted_receipts={} reclaimed={}B (pruned_unverified={} files, {}B)",
            if rep.dry_run { " [dry-run]" } else { "" },
            rep.live_objects,
            rep.deleted_objects,
            rep.deleted_receipts,
            rep.reclaimed_bytes,
            rep.pruned_unverified_files,
            rep.pruned_unverified_bytes
        );
    }
    Ok(())
}

fn cmd_recover(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--spec", "--receipt", "--reason", "--cas", "--root"],
        &["--force-rollback", "--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = load_and_check_spec(Path::new(f.req_str("--spec")?), &root)?;
    let receipt_id = Digest::from_hex(f.req_str("--receipt")?)
        .map_err(|e| format!("invalid --receipt digest: {e}"))?;
    let reason = f.flag_str("--reason").unwrap_or("explicit operator recovery");

    let rec_digest = cas
        .recover_app_head(
            checked.behavior_id,
            receipt_id,
            kernel_id,
            reason,
            f.flag_bool("--force-rollback"),
        )
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Recovered verified app head app/{} from receipt {} (record {})",
            checked.behavior_id, receipt_id, rec_digest
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf::encode_program_bytes;
    use wrela_spec::{CostVec, DeployId};

    static BIN_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn make_temp_dir(tag: &str) -> PathBuf {
        let seq = BIN_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = env::temp_dir().join(format!(
            "wrela_cli_{tag}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    fn make_fake_tcb_workspace(tag: &str) -> PathBuf {
        let dir = make_temp_dir(tag);
        let real_defaults = include_bytes!("../../../wrela/defaults.wrela");
        let files: &[(&str, &[u8])] = &[
            ("lean-toolchain", b"leanprover/lean4:v4.37.1\n"),
            ("lakefile.toml", b"name = \"wrela\"\n"),
            ("lake-manifest.json", b"{\"version\":\"1.1.0\"}\n"),
            ("Wrela.lean", b"import Wrela.Constitution.Bridge\n"),
            ("Cargo.toml", b"[workspace]\nmembers = [\"crates/wrela-spec\", \"crates/wrela-gate\"]\n"),
            ("Cargo.lock", b"version = 4\n"),
            ("crates/wrela-spec/Cargo.toml", b"[package]\nname = \"wrela-spec\"\n"),
            ("crates/wrela-gate/Cargo.toml", b"[package]\nname = \"wrela-gate\"\n"),
            ("wrela/GRAMMAR.md", b"# grammar\n"),
            ("wrela/defaults.wrela", real_defaults),
            ("Wrela/Isa/Rv64.lean", b"-- isa\n"),
            ("Wrela/Semantics.lean", b"-- semantics\n"),
            ("Wrela/Constitution/Defaults.lean", b"-- defaults\n"),
            ("Wrela/Constitution/Bridge.lean", b"-- bridge\n"),
            ("crates/wrela-spec/src/lib.rs", b"pub fn s() {}\n"),
            ("crates/wrela-gate/src/main.rs", b"fn main() {}\n"),
            ("crates/wrela-gate/src/policy.rs", b"pub fn p() {}\n"),
            ("crates/wrela-gate/src/procgen.rs", b"pub fn g() {}\n"),
        ];
        for (rel, bytes) in files {
            let full = dir.join(rel);
            fs::create_dir_all(full.parent().unwrap()).unwrap();
            fs::write(&full, bytes).unwrap();
        }
        dir
    }

    fn run_cli_args(args: &[&str]) -> Result<(), String> {
        let owned: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
        run_cli(&owned)
    }

    fn compiled_wrela_bin() -> Option<PathBuf> {
        let exe = env::current_exe().ok()?;
        let deps_dir = exe.parent()?;
        let target_dir = deps_dir.parent()?;
        let bin = target_dir.join("wrela");
        bin.is_file().then_some(bin)
    }

    #[test]
    fn cli_help_and_eval_bin_pure_and_machine_on_qemu() {
        run_cli_args(&["--help"]).expect("in-process --help must succeed");

        let tmp = make_temp_dir("eval");

        // Pure binary: a0 = IN_BASE[0] + a1 (len) + a2 (arg)
        let pure_words = [
            0x0005_3283u32, // ld t0, 0(a0)
            0x00b2_82b3u32, // add t0, t0, a1
            0x00c2_8533u32, // add a0, t0, a2
            0x0000_8067u32, // ret
        ];
        let pure_bin = tmp.join("pure.bin");
        fs::write(&pure_bin, encode_program_bytes(&pure_words)).unwrap();

        run_cli_args(&[
            "eval-bin",
            "--bin",
            pure_bin.to_str().unwrap(),
            "--mode",
            "pure",
            "--input",
            "40,99",
            "--arg",
            "5",
            "--json",
        ])
        .expect("in-process eval-bin pure must succeed");

        // Machine binary: post_state[0] = IN_BASE[0] | (1 << 0) when cmd == 0; status = 0, reply = 7
        let mach_words = [
            0x0005_3283u32, // ld t0, 0(a0)
            0x0012_e293u32, // ori t0, t0, 1
            0x0058_3023u32, // sd t0, 0(a6)
            0x0000_0513u32, // addi a0, x0, 0
            0x0070_0593u32, // addi a1, x0, 7
            0x0000_8067u32, // ret
        ];
        let mach_bin = tmp.join("mach.bin");
        fs::write(&mach_bin, encode_program_bytes(&mach_words)).unwrap();

        run_cli_args(&[
            "eval-bin",
            "--bin",
            mach_bin.to_str().unwrap(),
            "--mode",
            "machine",
            "--input",
            "2",
            "--cmd",
            "0",
            "--out-words",
            "1",
            "--json",
        ])
        .expect("in-process eval-bin machine must succeed");

        // Also invoke the compiled wrela binary directly when built.
        if let Some(bin) = compiled_wrela_bin() {
            let help = Command::new(&bin).arg("--help").output().unwrap();
            assert!(help.status.success());
            let help_txt = String::from_utf8_lossy(&help.stdout);
            assert!(help_txt.contains("check-spec"));
            assert!(help_txt.contains("eval-bin"));
            assert!(help_txt.contains("admit-checker"));

            let out = Command::new(&bin)
                .args([
                    "eval-bin",
                    "--bin",
                    pure_bin.to_str().unwrap(),
                    "--mode",
                    "pure",
                    "--input",
                    "40,99",
                    "--arg",
                    "5",
                    "--json",
                ])
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "eval-bin pure failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let parsed = crate::json::parse_json(&String::from_utf8_lossy(&out.stdout)).unwrap();
            assert_eq!(parsed.req_u64("result").unwrap(), 40 + 2 + 5);
            assert!(!parsed.req_bool("verified").unwrap());

            let out_m = Command::new(&bin)
                .args([
                    "eval-bin",
                    "--bin",
                    mach_bin.to_str().unwrap(),
                    "--mode",
                    "machine",
                    "--input",
                    "2",
                    "--cmd",
                    "0",
                    "--out-words",
                    "1",
                    "--json",
                ])
                .output()
                .unwrap();
            assert!(
                out_m.status.success(),
                "eval-bin machine failed: {}",
                String::from_utf8_lossy(&out_m.stderr)
            );
            let pm = crate::json::parse_json(&String::from_utf8_lossy(&out_m.stdout)).unwrap();
            assert_eq!(pm.req_u64("status").unwrap(), 0);
            assert_eq!(pm.req_u64("reply").unwrap(), 7);
            assert_eq!(pm.req_array("post_state").unwrap()[0].as_u64(), Some(3));
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cli_run_enforces_verified_cas_lineage_sha256_and_kernel_id() {
        let repo = make_fake_tcb_workspace("run_verified");
        let cas_dir = repo.join(".cas");
        let cas = CasStore::new(&cas_dir);

        let spec_src = "\
spec demo_sum {
  input xs: Array<U64>[1..8]
  output total: U64
  ensure total == sum(xs)
  budget steps <= 16 * len(xs) + 32
}
";
        let spec_path = repo.join("demo_sum.wrela");
        fs::write(&spec_path, spec_src).unwrap();
        let (spec_bytes, checked) = load_and_check_spec(&spec_path, &repo).unwrap();
        let kid = kernel_identity_digest(&repo).unwrap();

        // RV64IM summing loop for demo_sum:
        //   addi t0, x0, 0      (sum = 0)
        //   addi t1, x0, 0      (i = 0)
        // loop:
        //   bgeu t1, a1, done   (+28)
        //   slli t2, t1, 3
        //   add  t2, a0, t2
        //   ld   t3, 0(t2)
        //   add  t0, t0, t3
        //   addi t1, t1, 1
        //   jal  x0, -24
        // done:
        //   addi a0, t0, 0
        //   ret
        let sum_words = [
            0x0000_0293u32, // addi t0, x0, 0
            0x0000_0313u32, // addi t1, x0, 0
            0x00b3_7e63u32, // bgeu t1, a1, +28 (7 insns ahead -> done)
            0x0033_1393u32, // slli t2, t1, 3
            0x0075_03b3u32, // add  t2, a0, t2
            0x0003_be03u32, // ld   t3, 0(t2)
            0x01c2_82b3u32, // add  t0, t0, t3
            0x0013_0313u32, // addi t1, t1, 1
            0xfe9f_f06fu32, // jal  x0, -24 (back to bgeu)
            0x0002_8513u32, // addi a0, t0, 0
            0x0000_8067u32, // ret
        ];

        // Admit into .cas/verified/ (all object writes happen inside admit_verified_app under lock).
        let bin_bytes = encode_program_bytes(&sum_words);
        let bin_digest = sha256(&bin_bytes);
        let spec_digest = sha256(&spec_bytes);
        let receipt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 1,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(checked.behavior_id),
                deploy_id: Some(DeployId::new(checked.deploy_id.digest())),
                kernel_id: kid,
                checker_mode: "root".to_string(),
                spec_digest: Some(spec_digest),
                bin_digest,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: LinearCostBound {
                    alu_per_n: 5,
                    alu_const: 4,
                    mem_per_n: 1,
                    mem_const: 0,
                    branch_per_n: 2,
                    branch_const: 2,
                    mul_div_per_n: 0,
                    mul_div_const: 0,
                },
                representative_n: 8,
                representative_cost: CostVec {
                    alu: 44,
                    mem: 8,
                    branch: 18,
                    mul_div: 0,
                },
                code_bytes: bin_bytes.len() as u64,
                niche: classify_rv64_niche(&sum_words, false),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: vec![
                    "Lean default".to_string(),
                    "Lean paranoid".to_string(),
                    "lean4lean".to_string(),
                    "nanoda".to_string(),
                    "con-leche".to_string(),
                    "con-ron".to_string(),
                ],
            },
            ReceiptTelemetry::now(5),
        );
        cas.admit_verified_app(
            &receipt,
            &[bin_bytes.as_slice(), spec_bytes.as_slice()],
            false,
            false,
        )
        .unwrap();

        // 1. `wrela run` succeeds and computes exact sum on qemu-riscv64.
        run_cli_args(&[
            "run",
            "--spec",
            spec_path.to_str().unwrap(),
            "--input",
            "10,20,30,40",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--json",
        ])
        .expect("verified wrela run must succeed");

        if let Some(bin) = compiled_wrela_bin() {
            let run_ok = Command::new(&bin)
                .args([
                    "run",
                    "--spec",
                    spec_path.to_str().unwrap(),
                    "--input",
                    "10,20,30,40",
                    "--cas",
                    cas_dir.to_str().unwrap(),
                    "--root",
                    repo.to_str().unwrap(),
                    "--json",
                ])
                .output()
                .unwrap();
            assert!(
                run_ok.status.success(),
                "verified wrela run failed: {}",
                String::from_utf8_lossy(&run_ok.stderr)
            );
            let parsed = crate::json::parse_json(&String::from_utf8_lossy(&run_ok.stdout)).unwrap();
            assert_eq!(parsed.req_u64("result").unwrap(), 100);
            assert!(parsed.req_bool("verified").unwrap());
        }

        // 2. `--bin` bypass on `wrela run` MUST be rejected!
        let err_bypass = run_cli_args(&[
            "run",
            "--spec",
            spec_path.to_str().unwrap(),
            "--bin",
            "/tmp/nope.bin",
            "--input",
            "1,2",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("--bin bypass on wrela run must fail");
        assert!(err_bypass.contains("eval-bin"));

        // 2b. M3: Out-of-domain input length (pureDomain [1..8]) rejected BEFORE QEMU!
        let err_dom = run_cli_args(&[
            "run",
            "--spec",
            spec_path.to_str().unwrap(),
            "--input",
            "1,2,3,4,5,6,7,8,9",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("out-of-domain pure input must fail");
        assert!(err_dom.contains("pureDomain"), "got: {err_dom}");

        // 2c. M3: Budget (deploy_id) mismatch rejected unless --allow-budget-mismatch is passed!
        let tight_spec_path = repo.join("demo_sum_tight.wrela");
        fs::write(
            &tight_spec_path,
            spec_src.replace("16 * len(xs) + 32", "8 * len(xs) + 16"),
        )
        .unwrap();
        let err_budget = run_cli_args(&[
            "run",
            "--spec",
            tight_spec_path.to_str().unwrap(),
            "--input",
            "10,20,30",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("budget mismatch must fail without --allow-budget-mismatch");
        assert!(err_budget.contains("deploy_id"), "got: {err_budget}");

        run_cli_args(&[
            "run",
            "--spec",
            tight_spec_path.to_str().unwrap(),
            "--input",
            "10,20,30",
            "--allow-budget-mismatch",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect("--allow-budget-mismatch must allow running verified binary across budget change");

        // 3. Tampering with verified binary fails closed!
        let obj_path = cas.object_path(bin_digest);
        let orig = fs::read(&obj_path).unwrap();
        fs::write(&obj_path, b"corrupted").unwrap();
        let err_tampered = run_cli_args(&[
            "run",
            "--spec",
            spec_path.to_str().unwrap(),
            "--input",
            "10,20",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("tampered verified binary must fail");
        assert!(err_tampered.contains("corrupt verified object"));
        fs::write(&obj_path, &orig).unwrap();

        // 4. Editing a TCB file changes kernel_id -> `wrela run` fails closed!
        fs::write(repo.join("Wrela/Isa/Rv64.lean"), b"-- modified isa\n").unwrap();
        let err_stale = run_cli_args(&[
            "run",
            "--spec",
            spec_path.to_str().unwrap(),
            "--input",
            "10,20",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("stale kernel_id must fail");
        assert!(err_stale.contains("kernel_id mismatch"));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn cli_install_compiler_compile_distill_promote_inspect_and_gc() {
        let repo = make_fake_tcb_workspace("full_cli_flow");
        let cas_dir = repo.join(".cas");
        let cas = CasStore::new(&cas_dir);

        // 1. `wrela check-spec` and `wrela kernel-id`
        let spec1_path = repo.join("s1.wrela");
        let spec2_path = repo.join("s2.wrela");
        fs::write(
            &spec1_path,
            "spec s1 {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
        )
        .unwrap();
        fs::write(
            &spec2_path,
            "spec s2 {\n  input xs: Array<U64>[1..16]\n  output y: U64\n  ensure y < len(xs)\n  ensure forall j in 0..len(xs): xs[y] <= xs[j]\n  tie smallest_index\n}\n",
        )
        .unwrap();

        run_cli_args(&[
            "check-spec",
            spec1_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--json",
        ])
        .unwrap();
        run_cli_args(&["kernel-id", "--root", repo.to_str().unwrap(), "--json"]).unwrap();

        // 2. Stage-1 compiler installs ONLY under `.cas/unverified/compilers/` and compiles into `.cas/unverified/staging/`.
        let compiler_script = repo.join("mock_compiler.sh");
        // Writes valid 2-word RV64IM prog.bin (`addi a0, x0, 0; ret`) into $3 (`--out <dir>`).
        fs::write(
            &compiler_script,
            "#!/bin/sh\nset -e\nmkdir -p \"$3\"\nprintf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/prog.bin\"\n",
        )
        .unwrap();
        use std::os::unix::fs::PermissionsExt as _;
        let mut perms = fs::metadata(&compiler_script).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&compiler_script, perms).unwrap();

        run_cli_args(&[
            "install-compiler",
            compiler_script.to_str().unwrap(),
            "--name",
            "mock_v1",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--json",
        ])
        .unwrap();
        assert!(!cas.verified_dir().exists());
        assert!(cas.unverified_compilers_dir().join("active.json").is_file());

        run_cli_args(&[
            "compile",
            spec1_path.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--json",
        ])
        .unwrap();
        // Default compile output landed in `.cas/unverified/staging/`, still zero writes to `.cas/verified/`!
        assert!(!cas.verified_dir().exists());
        assert!(fs::read_dir(cas.unverified_staging_dir()).unwrap().next().is_some());

        // 3. `wrela distill`:
        //    - Rejects reserved stdlib module names like `Init.lean` (C1)
        //    - Accepts valid MDL dry-run when refactored proofs genuinely import and reference `CommonLemmas.`
        //    - Rejects non-dry-run distill when baselines lack admitted verified receipts (C1)
        let lib_path = repo.join("CommonLemmas.lean");
        let shared = "\
theorem shared_bound (a b c d : Nat) (h1 : a <= b) (h2 : b <= c) (h3 : c <= d) :\n\
    a + b <= c + d := by\n\
  have h13 : a <= c := Nat.le_trans h1 h2\n\
  have h24 : b <= d := Nat.le_trans h2 h3\n\
  exact Nat.add_le_add h13 h24\n";
        fs::write(&lib_path, shared).unwrap();
        let b1_path = repo.join("b1.lean");
        let b2_path = repo.join("b2.lean");
        let r1_path = repo.join("r1.lean");
        let r2_path = repo.join("r2.lean");
        fs::write(&b1_path, format!("{shared}theorem p1 : True := trivial\n")).unwrap();
        fs::write(&b2_path, format!("{shared}theorem p2 : True := trivial\n")).unwrap();
        fs::write(
            &r1_path,
            "import CommonLemmas\ntheorem p1 := CommonLemmas.shared_bound\n",
        )
        .unwrap();
        fs::write(
            &r2_path,
            "import CommonLemmas\ntheorem p2 := CommonLemmas.shared_bound\n",
        )
        .unwrap();

        let base_arg = format!(
            "{}:{}, {}:{}",
            spec1_path.display(),
            b1_path.display(),
            spec2_path.display(),
            b2_path.display()
        );
        let ref_arg = format!(
            "{}:{}, {}:{}",
            spec1_path.display(),
            r1_path.display(),
            spec2_path.display(),
            r2_path.display()
        );

        // Reserved module name `Init.lean` MUST be rejected even on --dry-run!
        let bad_lib = repo.join("Init.lean");
        fs::write(&bad_lib, shared).unwrap();
        let err_reserved = run_cli_args(&[
            "distill",
            "--lib",
            bad_lib.to_str().unwrap(),
            "--baseline",
            &base_arg,
            "--refactored",
            &ref_arg,
            "--dry-run",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("distill must reject Init.lean");
        assert!(err_reserved.contains("reserved module"));

        // Non-dry-run distill MUST reject when baseline specs are NOT admitted in `.cas/verified/`!
        let err_unverified = run_cli_args(&[
            "distill",
            "--lib",
            lib_path.to_str().unwrap(),
            "--baseline",
            &base_arg,
            "--refactored",
            &ref_arg,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("non-dry-run distill must reject unverified baselines");
        assert!(err_unverified.contains("admitted verified baseline"));

        // Dry-run succeeds when MDL and library usage pass.
        run_cli_args(&[
            "distill",
            "--lib",
            lib_path.to_str().unwrap(),
            "--baseline",
            &base_arg,
            "--refactored",
            &ref_arg,
            "--dry-run",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--json",
        ])
        .unwrap();

        // Install a verified stdlib via CAS API to test `stdlib`, `inspect`, `ls`, and `gc`.
        let (_, c1) = load_and_check_spec(&spec1_path, &repo).unwrap();
        let (_, c2) = load_and_check_spec(&spec2_path, &repo).unwrap();
        let mdl_rep = check_mdl_distill(
            "CommonLemmas",
            shared,
            &[
                DistillPair {
                    behavior_id: c1.behavior_id,
                    baseline_proof: fs::read_to_string(&b1_path).unwrap(),
                    refactored_proof: fs::read_to_string(&r1_path).unwrap(),
                },
                DistillPair {
                    behavior_id: c2.behavior_id,
                    baseline_proof: fs::read_to_string(&b2_path).unwrap(),
                    refactored_proof: fs::read_to_string(&r2_path).unwrap(),
                },
            ],
        )
        .unwrap();
        let kid = kernel_identity_digest(&repo).unwrap();
        cas.install_verified_stdlib(
            shared.as_bytes(),
            vec![c1.behavior_id, c2.behavior_id],
            &mdl_rep,
            kid,
        )
        .unwrap();

        run_cli_args(&["stdlib", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();
        run_cli_args(&["inspect", "stdlib", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();
        run_cli_args(&["ls", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();

        // 4. `wrela gc --prune-unverified` cleans `.cas/unverified/staging/` while keeping verified stdlib intact.
        run_cli_args(&[
            "gc",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--prune-unverified",
            "--json",
        ])
        .unwrap();
        assert!(fs::read_dir(cas.unverified_staging_dir()).unwrap().next().is_none());
        assert!(cas.read_verified_stdlib().unwrap().is_some());

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn cli_m3_machine_domain_m6_recover_flag_l3_compiler_kid_and_refactored_parser() {
        let repo = make_fake_tcb_workspace("sec_cli_regressions");
        let cas_dir = repo.join(".cas");
        let cas = CasStore::new(&cas_dir);
        let kid = kernel_identity_digest(&repo).unwrap();

        // 1. M3 machineDomain validation for Seats (cap=8): reject len != 1, bit >= cap, out_words != 1
        let seats_spec = "\
machine s8 {
  param cap : U64 = 8
  state durable taken : Bitset<8> = 0
  invariant popcount(taken) <= cap
  on reserve() -> Result<U64, Reject> {
    pick s in 0..cap where !bit(taken, s) tie smallest
    next taken = set_bit(taken, s)
    reply ok(s)
  }
  on release(s : U64) -> Result<Unit, Reject> {
    require s < cap
    require bit(taken, s)
    next taken = clear_bit(taken, s)
    reply ok(())
  }
}
deploy s8 { budget steps <= 128 }
";
        let seats_path = repo.join("s8.wrela");
        fs::write(&seats_path, seats_spec).unwrap();
        let (seats_bytes, seats_checked) = load_and_check_spec(&seats_path, &repo).unwrap();
        let dummy_words = [0x0000_0513u32, 0x0000_8067u32];
        let dummy_bin = encode_program_bytes(&dummy_words);
        let seats_receipt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 1,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(seats_checked.behavior_id),
                deploy_id: Some(seats_checked.deploy_id),
                kernel_id: kid,
                checker_mode: "root".to_string(),
                spec_digest: Some(sha256(&seats_bytes)),
                bin_digest: sha256(&dummy_bin),
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: LinearCostBound::default(),
                representative_n: 1,
                representative_cost: CostVec { alu: 10, mem: 0, branch: 0, mul_div: 0 },
                code_bytes: dummy_bin.len() as u64,
                niche: classify_rv64_niche(&dummy_words, false),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: vec![
                    "Lean default".into(),
                    "Lean paranoid".into(),
                    "lean4lean".into(),
                    "nanoda".into(),
                    "con-leche".into(),
                    "con-ron".into(),
                ],
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_app(
            &seats_receipt,
            &[dummy_bin.as_slice(), seats_bytes.as_slice()],
            false,
            false,
        )
        .unwrap();

        // Bit 8 set violates cap=8!
        let err_bit = run_cli_args(&[
            "run",
            "--spec",
            seats_path.to_str().unwrap(),
            "--input",
            "0x100",
            "--cmd",
            "0",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("bit >= cap must fail machineDomain");
        assert!(err_bit.contains("machineDomain"), "got: {err_bit}");

        // Multiple state words violates seats machineDomain (len == 1)!
        let err_len = run_cli_args(&[
            "run",
            "--spec",
            seats_path.to_str().unwrap(),
            "--input",
            "0,1",
            "--cmd",
            "0",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("len != 1 must fail seats machineDomain");
        assert!(err_len.contains("machineDomain"), "got: {err_len}");

        // Wrong --out-words violates seats machineDomain!
        let err_ow = run_cli_args(&[
            "run",
            "--spec",
            seats_path.to_str().unwrap(),
            "--input",
            "0",
            "--cmd",
            "0",
            "--out-words",
            "2",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("out-words != 1 must fail seats machineDomain");
        assert!(err_ow.contains("machineDomain"), "got: {err_ow}");

        // 1b. M3 machineDomain validation for Ledger (accounts=4): reject len != 4 or out-words != 4
        let ledger_path = repo.join("l4.wrela");
        fs::write(&ledger_path, include_str!("../../../specs/ledger.wrela")).unwrap();
        let (ledger_bytes, ledger_checked) = load_and_check_spec(&ledger_path, &repo).unwrap();
        let ledger_receipt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 1,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(ledger_checked.behavior_id),
                deploy_id: Some(ledger_checked.deploy_id),
                kernel_id: kid,
                checker_mode: "root".to_string(),
                spec_digest: Some(sha256(&ledger_bytes)),
                bin_digest: sha256(&dummy_bin),
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: LinearCostBound::default(),
                representative_n: 1,
                representative_cost: CostVec { alu: 10, mem: 0, branch: 0, mul_div: 0 },
                code_bytes: dummy_bin.len() as u64,
                niche: classify_rv64_niche(&dummy_words, false),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: vec![
                    "Lean default".into(),
                    "Lean paranoid".into(),
                    "lean4lean".into(),
                    "nanoda".into(),
                    "con-leche".into(),
                    "con-ron".into(),
                ],
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_app(
            &ledger_receipt,
            &[dummy_bin.as_slice(), ledger_bytes.as_slice()],
            false,
            false,
        )
        .unwrap();
        let err_l_len = run_cli_args(&[
            "run",
            "--spec",
            ledger_path.to_str().unwrap(),
            "--input",
            "10,20,30",
            "--cmd",
            "0",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("len != accounts must fail ledger machineDomain");
        assert!(err_l_len.contains("machineDomain"), "got: {err_l_len}");
        let err_l_ow = run_cli_args(&[
            "run",
            "--spec",
            ledger_path.to_str().unwrap(),
            "--input",
            "10,20,30,40",
            "--cmd",
            "0",
            "--out-words",
            "2",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("out-words != accounts must fail ledger machineDomain");
        assert!(err_l_ow.contains("machineDomain"), "got: {err_l_ow}");

        // 2. M6 CLI `recover` refuses healthy head without `--force-rollback` and succeeds with it!
        let rid_hex = seats_receipt.receipt_id.to_hex();
        let err_rec = run_cli_args(&[
            "recover",
            "--spec",
            seats_path.to_str().unwrap(),
            "--receipt",
            &rid_hex,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("recover must refuse healthy head without --force-rollback");
        assert!(err_rec.contains("--force-rollback"), "got: {err_rec}");

        run_cli_args(&[
            "recover",
            "--spec",
            seats_path.to_str().unwrap(),
            "--receipt",
            &rid_hex,
            "--force-rollback",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect("recover --force-rollback must succeed");

        // 3. C1 `--refactored` parser handles both 2-field and 4-field with inline CSV cost!
        let parsed = parse_refactored_entries(
            "s1.wrela:r1.lean,s2.wrela:p2.bin:4,8,1,2,2,1,0,0:r2.lean",
        )
        .expect("refactored parser must handle mixed 2-field and 4-field entries");
        assert_eq!(parsed.len(), 2);
        assert_eq!(parsed[0].spec_path, PathBuf::from("s1.wrela"));
        assert_eq!(parsed[0].bin_path, None);
        assert_eq!(parsed[0].proof_path, PathBuf::from("r1.lean"));
        assert_eq!(parsed[1].spec_path, PathBuf::from("s2.wrela"));
        assert_eq!(parsed[1].bin_path, Some(PathBuf::from("p2.bin")));
        assert_eq!(parsed[1].cost_spec.as_deref(), Some("4,8,1,2,2,1,0,0"));
        assert_eq!(parsed[1].proof_path, PathBuf::from("r2.lean"));

        // 4. L3: `materialize_compiler` propagates `kernel_identity_digest` errors instead of `.ok()`!
        cas.install_verified_compiler("stage2_c", b"#!/bin/sh\nexit 0\n", None, kid, "test")
            .unwrap();
        let mat_ok = materialize_compiler(None, &cas, &repo).expect("valid root materializes");
        assert_eq!(mat_ok.tier, "verified_stage2");
        assert!(mat_ok.path.is_file());
        drop(mat_ok);

        fs::remove_file(repo.join("lean-toolchain")).unwrap();
        let mat_err = materialize_compiler(None, &cas, &repo)
            .err()
            .expect("missing TCB file must fail materialize_compiler");
        assert!(mat_err.contains("missing required TCB file"), "got: {mat_err}");

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn cli_h2_admit_rejects_both_solution_lean_and_export_and_c1_detects_kid_drift() {
        let repo = make_fake_tcb_workspace("admit_mutual_excl");
        let cas_dir = repo.join(".cas");
        let kid_before = kernel_identity_digest(&repo).unwrap();

        let spec_path = repo.join("s_sum.wrela");
        fs::write(
            &spec_path,
            "spec s_sum {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
        )
        .unwrap();
        let bin_path = repo.join("prog.bin");
        fs::write(&bin_path, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
        let sol_lean = repo.join("Solution.lean");
        fs::write(&sol_lean, "-- dummy\n").unwrap();
        let sol_exp = repo.join("solution.ndjson");
        fs::write(&sol_exp, "{}\n").unwrap();

        // Passing BOTH --solution-lean and --solution-export MUST fail immediately!
        let err_both = run_cli_args(&[
            "admit",
            "--spec",
            spec_path.to_str().unwrap(),
            "--bin",
            bin_path.to_str().unwrap(),
            "--cost",
            "1,2,0,0,0,0,0,0",
            "--solution-lean",
            sol_lean.to_str().unwrap(),
            "--solution-export",
            sol_exp.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("admit must reject both --solution-lean and --solution-export");
        assert!(
            err_both.contains("not both"),
            "unexpected error for mutually exclusive flags: {err_both}"
        );

        // C1: verify_kernel_id_unchanged passes when TCB is unchanged and fails closed on drift!
        verify_kernel_id_unchanged(&repo, kid_before).expect("unchanged TCB must pass");
        fs::write(repo.join("Wrela/Semantics.lean"), b"-- modified mid-admission\n").unwrap();
        let err_drift = verify_kernel_id_unchanged(&repo, kid_before)
            .expect_err("TCB drift mid-admission must fail closed");
        assert!(err_drift.contains("drifted"), "got: {err_drift}");

        let _ = fs::remove_dir_all(&repo);
    }
}
