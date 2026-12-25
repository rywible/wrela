#![forbid(unsafe_code)]

mod cas;
mod comparator;
mod dst;
mod elf;
mod json;
mod kernel_id;
mod policy;
mod procgen;
mod serve;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use wrela_spec::{
    BehaviorId, CheckedSpec, CostBound, DeployId, Digest, LoweredSpec, MAX_PURE_ABI_ARGS,
    check_bytes, sha256,
};

use crate::cas::{
    ActiveCompiler, AdmissionReceipt, CasError, CasStore, HeadSlot, InstallRecord, ReceiptBody,
    ReceiptKind, ReceiptTelemetry, StdlibManifest, StdlibModulePayload, VerifiedCompilerManifest,
    VerifiedStdlibRecord,
};
use crate::comparator::{
    CHECKER_DEF_NAMES, CHECKER_THEOREM_NAMES, CheckerMode, StdlibMount, app_challenge_names,
    collect_stdlib_sources, emit_checker_challenge_lean, encode_checker_payload,
    export_references_any_const, run_try_proof, sync_trusted_wrela_oleans,
    validate_stdlib_module_name, verify_challenge_and_solution,
    verify_challenge_and_solution_presynced, verify_checker_mode, verify_stdlib_module,
    wait_with_timeout,
};
use crate::elf::{
    EFFECT_BASE, ElfMode, HALT_ADDR, IN_BASE, INIT_SP, MAX_EFFECTS, MAX_INPUT_WORDS, OUT_BASE,
    VerifiedRunOutput, decode_program_bytes, read_program_file, run_machine_qemu, run_pure_qemu,
    run_pure_qemu_v2, run_verified_binary,
};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{
    EXCLUDED_NON_TCB_PATHS, EXCLUDED_POLICY_PATH, KernelId, compute_kernel_identity,
    kernel_identity_digest,
};
use crate::policy::{
    CompositionStyle, DistillPair, MdlReport, check_mdl_distill, classify_rv64_niche,
};
use crate::procgen::{
    check_generated_spec, generate_pure_test_inputs, generate_specs, verify_pure_output,
};

const COMPILER_SANDBOX_TIMEOUT: Duration = Duration::from_secs(60);
const DIFF_RUNNER_TIMEOUT: Duration = Duration::from_secs(30);
const MAX_CHECKER_BOUND_PER_N: u64 = 10_000_000;
const MAX_CHECKER_BOUND_CONST: u64 = 10_000_000;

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
        "serve" => serve::cmd_serve(rest),
        "dst" => dst::cmd_dst(rest),
        "eval-bin" => cmd_eval_bin(rest),
        "try-proof" => cmd_try_proof(rest),
        "ls" => cmd_ls(rest),
        "inspect" => cmd_inspect(rest),
        "distill" => cmd_distill(rest),
        "stdlib" => cmd_stdlib(rest),
        "eval-compiler" => cmd_eval_compiler(rest),
        "gc" => cmd_gc(rest),
        "recover" => cmd_recover(rest),
        "recover-stdlib" => cmd_recover_stdlib(rest),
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
  admit --spec <spec.wrela> --bin <prog.bin> --cost <bound>
        [--solution-lean <file> | --solution-export <file>]
        [--checker root|<k1_hash>] [--proof-payload <csv>]
        [--composition-style <standalone|modular|fused>] [--promote] [--strict-5d]
        [--stdlib <file_or_dir>] [--cas <dir>] [--root <dir>] [--json]
      Verify candidate via 6-kernel --paranoid comparator (or verified K1 checker) and admit into .cas/verified/.
  admit-checker --bin <k1.bin> --cost <bound> --solution-lean <file>
        [--cas <dir>] [--root <dir>] [--json]
      Verify a Stage-2 fast checker (CheckerSound) and admit into .cas/verified/heads/checker/.
  promote --spec <spec.wrela> --receipt <digest> [--strict-5d] [--cas <dir>] [--root <dir>] [--json]
      Promote a verified receipt to .cas/verified/heads/app/<behavior_id> under monotone dominance.
  run --spec <spec.wrela> [--receipt <digest>]
      (--input <csv> [--input2 <csv>] | --inputs <a;b;...> | --state <csv>)
      [--arg <u64> | --args <csv> | --a0 <u64> --a1 <u64> --a2 <u64>]
      [--cmd <u64|handler>] [--out-words <n>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Execute ONLY verified binaries from .cas/verified/ on qemu-riscv64.
  serve --spec <spec.wrela> --caps <caps.json>
      [--state-file <state.json>] [--init-state <csv>] [--out-log <effects.ndjson>]
      (--events <events.ndjson> | --tcp <127.0.0.1:port>) [--max-events <n>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Audited host runtime with verified-only loading, capability gating, and atomic durable_on_ack.
  dst --spec <spec.wrela> [--seed <u64>] [--steps <n>] [--init-state <csv>]
      [--drop-rate <0..100>] [--dup-rate <0..100>] [--reorder-rate <0..100>] [--crash-rate <0..100>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Deterministic simulation tester running the real verified binary under seeded faults and crashes.
  eval-bin --bin <prog.bin> --mode <pure|machine> --input <csv> [--input2 <csv> | --inputs <a;b;...>]
      [--arg <u64> | --args <csv> | --a0 <u64> --a1 <u64> --a2 <u64>]
      [--cmd <u64>] [--out-words <n>] [--out-is-array] [--max-effects <n>] [--root <dir>] [--json]
      Execute an untrusted local RV64IM binary via Lean rv64_diff_runner (when built) + qemu-riscv64.
  try-proof --spec <spec.wrela> --bin <prog.bin> --cost <bound> --solution-lean <file>
      [--stdlib <file_or_dir>] [--root <dir>] [--json]
      Run fast single-kernel Lean elaboration feedback on a candidate proof.
  ls [--cas <dir>] [--spec <spec.wrela>] [--root <dir>] [--json]
      List verified heads, MAP-Elites archives, Pareto frontiers, and Stage-1 compiler.
  inspect <digest_or_slot> [--cas <dir>] [--json]
      Verify and display a head slot (app/<id>, archive/<id>, checker/<id>, compiler, stdlib) or digest.
  distill --lib <Lib.lean> --baseline <s1:p1,s2:p2,...>
      --refactored <s1:p1[,s2:p2] | s1:b1:cost1:p1,...>
      [--append] [--jobs <n>] [--dry-run] [--cas <dir>] [--root <dir>] [--json]
      Verify refactored proofs via 6-kernel --paranoid comparator, check MDL compression, and admit stdlib DAG.
  stdlib [--cas <dir>] [--root <dir>] [--json]
      Display active verified distilled stdlib metadata.
  eval-compiler [--compiler <path>] [--seed <u64>] [--count <n>] [--admit] [--deterministic-tests]
      [--cas <dir>] [--root <dir>] [--json]
      Evaluate a compiler on fresh held-out procedurally generated .wrela specs.
  gc [--cas <dir>] [--dry-run] [--prune-unverified] [--json]
      Run canonical blob-traced GC on .cas/verified/objects/ (with RecoveryRequired guard).
  recover (--spec <spec.wrela> | --stdlib) --receipt <digest> [--reason <text>]
      [--force-rollback] [--cas <dir>] [--root <dir>] [--json]
      Explicitly restore a missing verified app or stdlib head from an existing verified receipt.
  recover-stdlib --receipt <digest> [--reason <text>] [--force-rollback] [--cas <dir>] [--root <dir>] [--json]
      Explicitly restore a missing verified stdlib head from an existing StdlibAdmission receipt."
    );
}

// ---------------------------------------------------------------------------
// Boundary parsing helpers
// ---------------------------------------------------------------------------

pub(crate) struct ParsedFlags {
    positionals: Vec<String>,
    values: BTreeMap<String, String>,
    bools: BTreeMap<String, bool>,
}

impl ParsedFlags {
    pub(crate) fn parse(
        args: &[String],
        value_flags: &[&str],
        bool_flags: &[&str],
    ) -> Result<Self, String> {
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

    pub(crate) fn flag_bool(&self, flag: &str) -> bool {
        self.bools.get(flag).copied().unwrap_or(false)
    }

    pub(crate) fn flag_str(&self, flag: &str) -> Option<&str> {
        self.values.get(flag).map(String::as_str)
    }

    pub(crate) fn req_str(&self, flag: &str) -> Result<&str, String> {
        self.flag_str(flag)
            .ok_or_else(|| format!("missing required option '{flag}'"))
    }
}

pub(crate) fn resolve_repo_root(flag: Option<&str>) -> PathBuf {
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

pub(crate) fn resolve_cas_store(cas_flag: Option<&str>, root_flag: Option<&str>) -> CasStore {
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

pub(crate) fn parse_u64_token(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map_err(|e| format!("invalid hex U64 '{s}': {e}"))
    } else {
        s.parse::<u64>()
            .map_err(|e| format!("invalid decimal U64 '{s}': {e}"))
    }
}

pub(crate) fn parse_u64_csv(raw: &str) -> Result<Vec<u64>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    trimmed.split(',').map(parse_u64_token).collect()
}

fn parse_three_args(f: &ParsedFlags) -> Result<[u64; 3], String> {
    let has_individual =
        f.flag_str("--a0").is_some() || f.flag_str("--a1").is_some() || f.flag_str("--a2").is_some();
    if f.flag_str("--args").is_some() && has_individual {
        return Err("specify either --args <a0,a1,a2> or --a0/--a1/--a2, not both".to_string());
    }
    if let Some(s) = f.flag_str("--args") {
        let vals = parse_u64_csv(s)?;
        if vals.len() > 3 {
            return Err(format!(
                "--args accepts at most 3 U64 values, got {}",
                vals.len()
            ));
        }
        let mut out = [0u64; 3];
        for (i, v) in vals.into_iter().enumerate() {
            out[i] = v;
        }
        return Ok(out);
    }
    let mut out = [0u64; 3];
    for (idx, flag) in ["--a0", "--a1", "--a2"].iter().enumerate() {
        if let Some(s) = f.flag_str(flag) {
            out[idx] = parse_u64_token(s)?;
        }
    }
    Ok(out)
}

fn parse_pure_arrays_from_flags(f: &ParsedFlags) -> Result<Vec<Vec<u64>>, String> {
    if let Some(raw_multi) = f.flag_str("--inputs") {
        if f.flag_str("--input").is_some() || f.flag_str("--input2").is_some() {
            return Err("specify either --inputs <a;b;...> or --input/--input2, not both".to_string());
        }
        if raw_multi.trim().is_empty() {
            return Ok(Vec::new());
        }
        let mut arrays = Vec::new();
        for part in raw_multi.split(';') {
            arrays.push(parse_u64_csv(part)?);
        }
        return Ok(arrays);
    }
    let mut arrays = Vec::new();
    if let Some(raw1) = f.flag_str("--input") {
        arrays.push(parse_u64_csv(raw1)?);
    }
    if let Some(raw2) = f.flag_str("--input2") {
        if arrays.is_empty() {
            return Err("--input2 requires --input".to_string());
        }
        arrays.push(parse_u64_csv(raw2)?);
    }
    Ok(arrays)
}

fn parse_pure_scalars_from_flags(f: &ParsedFlags) -> Result<Vec<u64>, String> {
    let has_individual =
        f.flag_str("--a0").is_some() || f.flag_str("--a1").is_some() || f.flag_str("--a2").is_some();
    let modes = usize::from(f.flag_str("--arg").is_some())
        + usize::from(f.flag_str("--args").is_some())
        + usize::from(has_individual);
    if modes > 1 {
        return Err("specify at most one of --arg, --args, or --a0/--a1/--a2".to_string());
    }
    if let Some(s) = f.flag_str("--arg") {
        return Ok(vec![parse_u64_token(s)?]);
    }
    if let Some(s) = f.flag_str("--args") {
        return parse_u64_csv(s);
    }
    if has_individual {
        let mut out = Vec::new();
        let highest = if f.flag_str("--a2").is_some() {
            3
        } else if f.flag_str("--a1").is_some() {
            2
        } else {
            1
        };
        for flag in ["--a0", "--a1", "--a2"].iter().take(highest) {
            out.push(match f.flag_str(flag) {
                Some(s) => parse_u64_token(s)?,
                None => 0,
            });
        }
        return Ok(out);
    }
    Ok(Vec::new())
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
    spec.representative_n()
}

fn min_n_for_spec(spec: &CheckedSpec) -> u64 {
    spec.size_range().0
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

    let lowered_lean = checked.emit_wrela_spec_lean();
    let kind_str = match &checked.lowered {
        LoweredSpec::Pure(_) => "pure",
        LoweredSpec::Machine(_) => "machine",
        LoweredSpec::Compose(_) => "compose",
    };
    let (min_n, max_n) = checked.size_range();
    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("name", JsonValue::from(checked.name())),
            ("kind", JsonValue::from(kind_str)),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
            ("representative_n", JsonValue::Uint(checked.representative_n())),
            (
                "size_range",
                JsonValue::Array(vec![JsonValue::Uint(min_n), JsonValue::Uint(max_n)]),
            ),
            ("max_effects", JsonValue::Uint(checked.max_effects())),
            ("lowered_lean", JsonValue::Str(lowered_lean)),
            ("english_audit", JsonValue::Str(checked.english_audit)),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!("Spec:        {} ({kind_str})", checked.name());
        println!("BehaviorId:  {}", checked.behavior_id);
        println!("DeployId:    {}", checked.deploy_id);
        println!("WrelaSpec:   {lowered_lean}");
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
                    Some(rec) => rec.manifest.to_json(),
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
                .map(|rec| rec
                    .manifest
                    .modules
                    .iter()
                    .map(|m| m.module_name.as_str())
                    .collect::<Vec<_>>()
                    .join(", "))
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

fn canonicalize_or_abs(path: &Path) -> Result<PathBuf, String> {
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

fn ensure_regular_file(path: &Path) -> Result<(), String> {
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

fn invoke_compiler(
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

struct TempDirGuard {
    dir: PathBuf,
}

impl TempDirGuard {
    fn create(prefix: &str) -> Result<Self, String> {
        let base = env::temp_dir();
        for _ in 0..64 {
            let seq = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("wrela_{prefix}_{}_{seq}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self { dir }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("failed to create temp dir {}: {e}", dir.display())),
            }
        }
        Err(format!("failed to allocate unique temp dir for '{prefix}'"))
    }

    fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

struct LoadedStdlib {
    mounts: Vec<StdlibMount>,
    const_names: Vec<String>,
    digest: Option<Digest>,
    out_of_band_blob: Option<Vec<u8>>,
    _olean_dir: Option<TempDirGuard>,
}

fn materialize_verified_stdlib_mounts(
    rec: &crate::cas::VerifiedStdlibRecord,
) -> Result<(Vec<StdlibMount>, TempDirGuard), String> {
    let dir = TempDirGuard::create("stdlib_mounts")?;
    let mut mounts = Vec::with_capacity(rec.modules.len());
    for m in &rec.modules {
        let olean_path = dir.path().join(format!("{}.olean", m.entry.module_name));
        fs::write(&olean_path, &m.olean_bytes).map_err(|e| {
            format!(
                "failed to materialize verified stdlib .olean '{}': {e}",
                m.entry.module_name
            )
        })?;
        mounts.push(StdlibMount::from_olean(&m.entry.module_name, olean_path));
    }
    Ok((mounts, dir))
}

fn load_stdlib_modules_for_proof(
    stdlib_flag: Option<&str>,
    cas: &CasStore,
    root: &Path,
    kernel_id: KernelId,
) -> Result<LoadedStdlib, String> {
    if let Some(p) = stdlib_flag {
        let modules = collect_stdlib_sources(Path::new(p)).map_err(|e| e.to_string())?;
        if modules.is_empty() {
            return Err(format!("no .lean stdlib modules found at '{p}'"));
        }

        // Fast path: if `--stdlib <path>` already matches the active current-epoch verified
        // stdlib DAG in `.cas/verified/heads/stdlib`, reuse its verified `.olean`s directly.
        if let Ok(Some(rec)) = cas.verify_verified_stdlib(kernel_id)
            && rec.modules.len() == modules.len()
            && rec
                .modules
                .iter()
                .zip(modules.iter())
                .all(|(vm, (name, bytes))| {
                    vm.entry.module_name == *name && vm.entry.source_digest == sha256(bytes)
                })
        {
            let (mounts, dir) = materialize_verified_stdlib_mounts(&rec)?;
            let const_names = rec.manifest.all_const_names();
            return Ok(LoadedStdlib {
                mounts,
                const_names,
                digest: Some(rec.receipt_id),
                out_of_band_blob: None,
                _olean_dir: Some(dir),
            });
        }

        // Out-of-band `--stdlib <path>`: verify EVERY module in topological order across all 6
        // paranoid kernels, strict axiom checks, and Trojan checks FIRST!
        let dir = TempDirGuard::create("oob_stdlib")?;
        let mut mounts = Vec::with_capacity(modules.len());
        let mut combined = Vec::new();
        let mut all_const_names = Vec::new();
        for (name, bytes) in &modules {
            let lib_src = std::str::from_utf8(bytes)
                .map_err(|e| format!("--stdlib module '{name}' is not valid UTF-8: {e}"))?;
            let art = verify_stdlib_module(root, name, lib_src, &mounts).map_err(|e| {
                format!("6-kernel paranoid verification failed for --stdlib '{name}': {e}")
            })?;
            let olean_path = dir.path().join(format!("{name}.olean"));
            fs::write(&olean_path, &art.olean_bytes)
                .map_err(|e| format!("failed to write verified --stdlib .olean '{name}': {e}"))?;
            mounts.push(StdlibMount::from_olean(name, olean_path));
            all_const_names.extend(art.const_names);
            combined.extend_from_slice(name.as_bytes());
            combined.push(0);
            combined.extend_from_slice(bytes);
        }
        let d = sha256(&combined);
        return Ok(LoadedStdlib {
            mounts,
            const_names: all_const_names,
            digest: Some(d),
            out_of_band_blob: Some(combined),
            _olean_dir: Some(dir),
        });
    }

    let active_verified = match cas.verify_verified_stdlib(kernel_id) {
        Ok(v) => v,
        Err(CasError::KernelIdMismatch { .. }) => None,
        Err(e) => return Err(e.to_string()),
    };
    if let Some(rec) = active_verified {
        let (mounts, dir) = materialize_verified_stdlib_mounts(&rec)?;
        let const_names = rec.manifest.all_const_names();
        return Ok(LoadedStdlib {
            mounts,
            const_names,
            digest: Some(rec.receipt_id),
            out_of_band_blob: None,
            _olean_dir: Some(dir),
        });
    }
    Ok(LoadedStdlib {
        mounts: Vec::new(),
        const_names: Vec::new(),
        digest: None,
        out_of_band_blob: None,
        _olean_dir: None,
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

struct AdmitResult {
    #[allow(dead_code)]
    receipt_id: Digest,
    behavior_id: BehaviorId,
    deploy_id: DeployId,
}

const MODULAR_COMPOSITION_SYMBOLS: &[&str] = &[
    "Wrela.Constitution.RelocatableContract",
    "Wrela.Constitution.relocatable_call_lemma",
    "Wrela.Constitution.relocatable_call_lemma_getReg",
];

fn resolve_composition_style(
    lowered: &LoweredSpec,
    requested: Option<CompositionStyle>,
) -> Result<CompositionStyle, String> {
    match lowered {
        LoweredSpec::Pure(_) | LoweredSpec::Machine(_) => match requested {
            None | Some(CompositionStyle::Standalone) => Ok(CompositionStyle::Standalone),
            Some(other) => Err(format!(
                "--composition-style '{}' is only valid for `compose` specifications; '{}' requires 'standalone'",
                other.as_str(),
                lowered.name()
            )),
        },
        LoweredSpec::Compose(_) => match requested {
            None => Ok(CompositionStyle::Fused),
            Some(CompositionStyle::Modular) => Ok(CompositionStyle::Modular),
            Some(CompositionStyle::Fused) => Ok(CompositionStyle::Fused),
            Some(CompositionStyle::Standalone) => Err(format!(
                "--composition-style 'standalone' is invalid for `compose` specification '{}'; use 'modular' or 'fused'",
                lowered.name()
            )),
        },
    }
}

fn verify_modular_composition_export(solution_export: &[u8]) -> Result<(), String> {
    let syms: Vec<String> = MODULAR_COMPOSITION_SYMBOLS
        .iter()
        .map(|&s| s.to_string())
        .collect();
    if !export_references_any_const(solution_export, &syms) {
        return Err(
            "--composition-style 'modular' requires the verified proof export to semantically reference a relocatable composition theorem (Wrela.Constitution.RelocatableContract, Wrela.Constitution.relocatable_call_lemma, or Wrela.Constitution.relocatable_call_lemma_getReg)"
                .to_string(),
        );
    }
    Ok(())
}

fn cmd_admit(args: &[String]) -> Result<(), String> {
    let _ = admit_internal(args, false)?;
    Ok(())
}

fn admit_internal(args: &[String], quiet: bool) -> Result<AdmitResult, String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--bin",
            "--cost",
            "--solution-lean",
            "--solution-export",
            "--checker",
            "--proof-payload",
            "--composition-style",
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

    let requested_style = match f.flag_str("--composition-style") {
        Some(raw) => Some(CompositionStyle::parse(raw)?),
        None => None,
    };

    let spec_path = Path::new(f.req_str("--spec")?);
    let (spec_bytes, checked) = load_and_check_spec(spec_path, &root)?;
    let composition_style = resolve_composition_style(&checked.lowered, requested_style)?;

    let bin_path = Path::new(f.req_str("--bin")?);
    let (bin_bytes, words) = read_program_file(bin_path).map_err(|e| e.to_string())?;

    let cost_bound =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;

    let spec_digest = sha256(&spec_bytes);
    let bin_digest = sha256(&bin_bytes);
    let min_n = min_n_for_spec(&checked);
    let rep_n = representative_n_for_spec(&checked);
    let rep_cost = cost_bound.eval(rep_n);

    match checker_mode {
        CheckerMode::VerifiedK1(k1_digest) => {
            // Stage-2 K1 fast checker execution on sandboxed qemu-riscv64 (zero phantom stamping!).
            let checker_receipt = cas
                .verify_checker_head(k1_digest, kernel_id)
                .map_err(|e| e.to_string())?;
            let k1_bytes = cas
                .get_verified_object(k1_digest)
                .map_err(|e| e.to_string())?;
            let k1_words = decode_program_bytes(&k1_bytes).map_err(|e| e.to_string())?;
            let proof_payload = match f.flag_str("--proof-payload") {
                Some(raw) => parse_u64_csv(raw)?,
                None => Vec::new(),
            };
            let wire =
                encode_checker_payload(&checked.lowered, &words, &cost_bound, &proof_payload)
                    .map_err(|e| e.to_string())?;

            let started = Instant::now();
            let k1_rc = run_pure_qemu(&k1_words, &wire, 0).map_err(|e| {
                format!("verified K1 checker {k1_digest} failed during sandboxed QEMU execution: {e}")
            })?;
            let wall_ms = started.elapsed().as_millis() as u64;

            if k1_rc != 0 {
                return Err(format!(
                    "verified Stage-2 K1 checker {k1_digest} REJECTED candidate (returned x10={k1_rc}, expected 0)"
                ));
            }

            verify_kernel_id_unchanged(&root, kernel_id)?;

            let niche = classify_rv64_niche(&words, false, composition_style);
            let receipt = AdmissionReceipt::new(
                ReceiptBody {
                    schema_version: 2,
                    kind: ReceiptKind::AppAdmission,
                    behavior_id: Some(checked.behavior_id),
                    deploy_id: Some(checked.deploy_id),
                    kernel_id,
                    checker_mode: checker_mode.label(),
                    sandboxed: true,
                    spec_digest: Some(spec_digest),
                    bin_digest,
                    challenge_export_digest: None,
                    proof_export_digest: None,
                    solution_source_digest: None,
                    stdlib_digest: None,
                    cost_bound,
                    min_n,
                    representative_n: rep_n,
                    representative_cost: rep_cost,
                    code_bytes: bin_bytes.len() as u64,
                    composition_style,
                    niche,
                    kernels_ok: checker_receipt.body.kernels_ok,
                    kernels_total: checker_receipt.body.kernels_total,
                    kernel_names: checker_receipt.body.kernel_names.clone(),
                },
                ReceiptTelemetry::now(wall_ms),
            );

            let blobs: [&[u8]; 2] = [spec_bytes.as_slice(), bin_bytes.as_slice()];
            let outcome = cas
                .admit_verified_app(
                    &receipt,
                    &blobs,
                    f.flag_bool("--promote"),
                    f.flag_bool("--strict-5d"),
                )
                .map_err(|e| e.to_string())?;

            if !quiet {
                if f.flag_bool("--json") {
                    let out = JsonValue::object(vec![
                        ("receipt_id", JsonValue::Str(outcome.receipt_id.to_hex())),
                        ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
                        ("bin_digest", JsonValue::Str(bin_digest.to_hex())),
                        ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
                        ("checker_mode", JsonValue::Str(checker_mode.label())),
                        ("checker_return_code", JsonValue::Uint(k1_rc)),
                        ("sandboxed", JsonValue::Bool(true)),
                        ("was_genesis", JsonValue::Bool(outcome.was_genesis)),
                        (
                            "promoted_head_record",
                            match outcome.promoted_head_record {
                                Some(d) => JsonValue::Str(d.to_hex()),
                                None => JsonValue::Null,
                            },
                        ),
                        (
                            "archive_outcome",
                            JsonValue::from(format!("{:?}", outcome.archive_outcome)),
                        ),
                        (
                            "composition_style",
                            JsonValue::from(composition_style.as_str()),
                        ),
                        ("niche", niche.to_json()),
                    ]);
                    println!("{}", out.to_pretty_string());
                } else {
                    println!(
                        "Admitted receipt {} for {} via verified K1 checker {} (x10=0, niche={})",
                        outcome.receipt_id,
                        checked.name(),
                        k1_digest,
                        niche
                    );
                    if let Some(rec) = outcome.promoted_head_record {
                        println!("Active verified head updated: {rec}");
                    }
                }
            }

            Ok(AdmitResult {
                receipt_id: outcome.receipt_id,
                behavior_id: checked.behavior_id,
                deploy_id: checked.deploy_id,
            })
        }
        CheckerMode::Root => {
            if f.flag_str("--proof-payload").is_some() {
                return Err(
                    "--proof-payload is only valid when using --checker <k1_hash>".to_string(),
                );
            }

            let challenge_lean = checked
                .emit_challenge_lean(&words, &cost_bound)
                .map_err(|e| format!("failed to emit Challenge.lean: {e}"))?;

            if f.flag_str("--solution-lean").is_some() && f.flag_str("--solution-export").is_some()
            {
                return Err(
                    "specify exactly one of --solution-lean or --solution-export, not both"
                        .to_string(),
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
                return Err(
                    "must specify either --solution-lean <file> or --solution-export <file>"
                        .to_string(),
                );
            }

            let loaded_stdlib =
                load_stdlib_modules_for_proof(f.flag_str("--stdlib"), &cas, &root, kernel_id)?;
            let (def_names, thm_names) = app_challenge_names();

            let started = Instant::now();
            let artifacts = verify_challenge_and_solution(
                &root,
                &challenge_lean,
                sol_lean_src.as_deref(),
                sol_export_bytes.as_deref(),
                &loaded_stdlib.mounts,
                def_names,
                thm_names,
            )
            .map_err(|e| e.to_string())?;
            let wall_ms = started.elapsed().as_millis() as u64;

            // Ensure TCB sources did not drift while Lean compilation/comparator ran!
            verify_kernel_id_unchanged(&root, kernel_id)?;

            // When `--composition-style modular` is claimed under Root mode, semantically verify
            // that the kernel proof export actually uses a relocatable composition theorem!
            if composition_style == CompositionStyle::Modular {
                verify_modular_composition_export(&artifacts.solution_export)?;
            }

            let ch_exp_digest = sha256(&artifacts.challenge_export);
            let sol_exp_digest = sha256(&artifacts.solution_export);
            let sol_src_digest = sol_lean_src.as_ref().map(|s| sha256(s.as_bytes()));

            // Compute ReuseBucket::StdlibBacked SEMANTICALLY from the kernel proof export.
            let uses_stdlib = !loaded_stdlib.const_names.is_empty()
                && export_references_any_const(
                    &artifacts.solution_export,
                    &loaded_stdlib.const_names,
                );
            let niche = classify_rv64_niche(&words, uses_stdlib, composition_style);

            let receipt = AdmissionReceipt::new(
                ReceiptBody {
                    schema_version: 2,
                    kind: ReceiptKind::AppAdmission,
                    behavior_id: Some(checked.behavior_id),
                    deploy_id: Some(checked.deploy_id),
                    kernel_id,
                    checker_mode: checker_mode.label(),
                    sandboxed: artifacts.verdict.sandboxed,
                    spec_digest: Some(spec_digest),
                    bin_digest,
                    challenge_export_digest: Some(ch_exp_digest),
                    proof_export_digest: Some(sol_exp_digest),
                    solution_source_digest: sol_src_digest,
                    stdlib_digest: loaded_stdlib.digest,
                    cost_bound,
                    min_n,
                    representative_n: rep_n,
                    representative_cost: rep_cost,
                    code_bytes: bin_bytes.len() as u64,
                    composition_style,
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
            if let Some(ref b) = loaded_stdlib.out_of_band_blob {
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

            if !quiet {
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
                        (
                            "archive_outcome",
                            JsonValue::from(format!("{:?}", outcome.archive_outcome)),
                        ),
                        (
                            "composition_style",
                            JsonValue::from(composition_style.as_str()),
                        ),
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
            }

            Ok(AdmitResult {
                receipt_id: outcome.receipt_id,
                behavior_id: checked.behavior_id,
                deploy_id: checked.deploy_id,
            })
        }
    }
}

fn validate_checker_cost_ceiling(cost_bound: &CostBound) -> Result<(), String> {
    if !cost_bound.is_valid() {
        return Err("checker cost bound has zero denominator".to_string());
    }
    let max_n = MAX_INPUT_WORDS as u64;
    let max_total: u128 = (MAX_CHECKER_BOUND_PER_N as u128)
        .saturating_mul(max_n as u128)
        .saturating_add(MAX_CHECKER_BOUND_CONST as u128);
    if cost_bound.total_steps_u128(max_n) > max_total
        || cost_bound.total_steps_u128(0) > MAX_CHECKER_BOUND_CONST as u128
    {
        return Err(format!(
            "checker cost bound '{}' exceeds ceiling (total_steps(0) <= {MAX_CHECKER_BOUND_CONST}, total_steps({max_n}) <= {max_total})",
            cost_bound.to_csv()
        ));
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
    let cost_bound =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    validate_checker_cost_ceiling(&cost_bound)?;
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
            schema_version: 2,
            kind: ReceiptKind::CheckerAdmission,
            behavior_id: None,
            deploy_id: None,
            kernel_id,
            checker_mode: "root".to_string(),
            sandboxed: artifacts.verdict.sandboxed,
            spec_digest: None,
            bin_digest,
            challenge_export_digest: Some(ch_exp_digest),
            proof_export_digest: Some(sol_exp_digest),
            solution_source_digest: Some(sol_src_digest),
            stdlib_digest: None,
            cost_bound,
            min_n: 1,
            representative_n: 1,
            representative_cost: cost_bound.eval(1),
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&words, false, CompositionStyle::Standalone),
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
            "--input2",
            "--inputs",
            "--state",
            "--arg",
            "--args",
            "--a0",
            "--a1",
            "--a2",
            "--cmd",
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

    match &checked.lowered {
        LoweredSpec::Pure(p) => {
            if f.flag_str("--cmd").is_some()
                || f.flag_str("--out-words").is_some()
                || f.flag_str("--state").is_some()
            {
                return Err(
                    "--cmd, --state, and --out-words are only valid for machine/compose specifications"
                        .to_string(),
                );
            }
            let arrays = parse_pure_arrays_from_flags(&f)?;
            if arrays.len() != p.array_bounds.len() {
                return Err(format!(
                    "spec '{}' expects {} input array(s), got {}",
                    checked.name(),
                    p.array_bounds.len(),
                    arrays.len()
                ));
            }
            let mut flat_inputs = Vec::new();
            let mut meta_vec = Vec::with_capacity(MAX_PURE_ABI_ARGS);
            for (idx, (arr, &(min_len, max_len))) in
                arrays.iter().zip(p.array_bounds.iter()).enumerate()
            {
                let n = arr.len() as u64;
                if n < min_len || n > max_len {
                    return Err(format!(
                        "input array {idx} length ({n}) violates pureDomain [{min_len}..{max_len}]"
                    ));
                }
                meta_vec.push(n);
                flat_inputs.extend_from_slice(arr);
            }
            if flat_inputs.len() > MAX_INPUT_WORDS {
                return Err(format!(
                    "total input array words ({}) exceeds ABI limit ({MAX_INPUT_WORDS})",
                    flat_inputs.len()
                ));
            }
            let scalars = parse_pure_scalars_from_flags(&f)?;
            if scalars.len() > p.scalar_count {
                return Err(format!(
                    "spec '{}' expects at most {} scalar arg(s), got {}",
                    checked.name(),
                    p.scalar_count,
                    scalars.len()
                ));
            }
            for idx in 0..p.scalar_count {
                meta_vec.push(scalars.get(idx).copied().unwrap_or(0));
            }
            if meta_vec.len() > MAX_PURE_ABI_ARGS {
                return Err(format!(
                    "spec metadata argument count ({}) exceeds ABI limit ({MAX_PURE_ABI_ARGS})",
                    meta_vec.len()
                ));
            }
            let mut meta_args = [0u64; 5];
            for (idx, &v) in meta_vec.iter().enumerate() {
                meta_args[idx] = v;
            }

            let out = run_pure_qemu_v2(
                &verified.words,
                &flat_inputs,
                meta_args,
                p.out_words,
                p.out_is_array,
            )
            .map_err(|e| e.to_string())?;

            if f.flag_bool("--json") {
                let result_val = if p.out_is_array {
                    JsonValue::Array(out.out_words.into_iter().map(JsonValue::Uint).collect())
                } else {
                    JsonValue::Uint(out.scalar)
                };
                let val = JsonValue::object(vec![
                    ("mode", JsonValue::from("pure")),
                    ("verified", JsonValue::Bool(true)),
                    ("receipt_id", JsonValue::Str(verified.receipt.receipt_id.to_hex())),
                    ("bin_digest", JsonValue::Str(verified.receipt.body.bin_digest.to_hex())),
                    ("record_digest", JsonValue::Str(verified.record_digest.to_hex())),
                    ("lineage_len", JsonValue::from(verified.lineage_len)),
                    ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
                    ("out_is_array", JsonValue::Bool(p.out_is_array)),
                    ("result", result_val),
                ]);
                println!("{}", val.to_pretty_string());
            } else if p.out_is_array {
                let s = out
                    .out_words
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                println!("[{s}]");
            } else {
                println!("{}", out.scalar);
            }
        }
        LoweredSpec::Machine(_) | LoweredSpec::Compose(_) => {
            if f.flag_str("--state").is_some() && f.flag_str("--input").is_some() {
                return Err("specify either --state <csv> or --input <csv>, not both".to_string());
            }
            let raw_state = f
                .flag_str("--state")
                .or_else(|| f.flag_str("--input"))
                .ok_or_else(|| {
                    "missing required state vector (--state <csv> or --input <csv>)".to_string()
                })?;
            let state_words = parse_u64_csv(raw_state)?;
            serve::validate_state_domain(&checked.lowered, &state_words)?;
            let expected_words = checked.lowered.state_word_count();

            let out_words = match f.flag_str("--out-words") {
                Some(s) => parse_u64_token(s)? as usize,
                None => expected_words,
            };
            if out_words != expected_words {
                return Err(format!(
                    "--out-words ({out_words}) violates machineDomain: expected {expected_words}"
                ));
            }

            let cmd = match f.flag_str("--cmd") {
                Some(raw) => {
                    if let Ok(num) = parse_u64_token(raw) {
                        num
                    } else if let Some(h) = checked.handlers().iter().find(|h| h.name == raw) {
                        h.cmd_id
                    } else {
                        return Err(format!(
                            "invalid --cmd '{raw}': neither a U64 nor a handler name of '{}'",
                            checked.name()
                        ));
                    }
                }
                None => 0,
            };
            let cmd_args = parse_three_args(&f)?;
            let max_effects = checked.max_effects() as usize;

            let out = run_machine_qemu(
                &verified.words,
                &state_words,
                cmd,
                cmd_args,
                out_words,
                max_effects,
            )
            .map_err(|e| e.to_string())?;

            let effect_decls = checked.effect_decls();
            let effects_json: Vec<JsonValue> = out
                .effects
                .iter()
                .map(|rec| {
                    let decl = effect_decls.iter().find(|d| d.tag == rec.tag);
                    let port = decl.map(|d| d.name.as_str()).unwrap_or("unknown");
                    let arity = decl.map(|d| d.arity.min(3)).unwrap_or(3);
                    let raw = [rec.arg0, rec.arg1, rec.arg2];
                    JsonValue::object(vec![
                        ("tag", JsonValue::Uint(rec.tag)),
                        ("port", JsonValue::from(port)),
                        (
                            "args",
                            JsonValue::Array(raw[..arity].iter().copied().map(JsonValue::Uint).collect()),
                        ),
                    ])
                })
                .collect();

            let mode_str = if checked.lowered.is_compose() {
                "compose"
            } else {
                "machine"
            };
            if f.flag_bool("--json") {
                let val = JsonValue::object(vec![
                    ("mode", JsonValue::from(mode_str)),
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
                    ("effects", JsonValue::Array(effects_json)),
                ]);
                println!("{}", val.to_pretty_string());
            } else {
                let state_str = out
                    .post_state
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                let effs_str = out
                    .effects
                    .iter()
                    .map(|rec| {
                        let decl = effect_decls.iter().find(|d| d.tag == rec.tag);
                        let port = decl.map(|d| d.name.as_str()).unwrap_or("?");
                        let arity = decl.map(|d| d.arity.min(3)).unwrap_or(3);
                        let raw = [rec.arg0, rec.arg1, rec.arg2];
                        let a = raw[..arity]
                            .iter()
                            .map(u64::to_string)
                            .collect::<Vec<_>>()
                            .join(",");
                        format!("{port}({a})")
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                println!(
                    "status={} reply={} post_state=[{}] effects=[{}] (verified receipt={})",
                    out.status, out.reply, state_str, effs_str, verified.receipt.receipt_id
                );
            }
        }
    }
    Ok(())
}

struct DiffRunnerOutput {
    x10: u64,
    x11: u64,
    x12: u64,
    out: Vec<u64>,
    cost_alu: u64,
    cost_mem: u64,
    cost_branch: u64,
    cost_mul_div: u64,
    cost_total: u64,
}

fn run_rv64_diff_runner_sandboxed(
    runner_bin: &Path,
    words: &[u32],
    inputs: &[u64],
    mode: ElfMode,
) -> Result<DiffRunnerOutput, String> {
    let bwrap_bin = find_on_path("bwrap").ok_or_else(|| {
        "`bwrap` not found on PATH; refusing to execute rv64_diff_runner unsandboxed".to_string()
    })?;
    let abs_runner = canonicalize_or_abs(runner_bin)?;

    let out_count = match mode {
        ElfMode::Pure {
            out_words,
            out_is_array,
            ..
        } => {
            if out_is_array {
                out_words
            } else {
                0
            }
        }
        ElfMode::Machine { out_words, .. } => out_words,
    };

    let mut cfg = String::new();
    cfg.push_str("words");
    for &w in words {
        cfg.push_str(&format!(" 0x{w:08x}"));
    }
    cfg.push('\n');
    cfg.push_str(&format!("reg 1 0x{HALT_ADDR:016x}\n"));
    cfg.push_str(&format!("reg 2 0x{INIT_SP:016x}\n"));
    cfg.push_str(&format!("reg 10 0x{IN_BASE:016x}\n"));
    match mode {
        ElfMode::Pure { meta_args, .. } => {
            for (idx, &v) in meta_args.iter().enumerate() {
                cfg.push_str(&format!("reg {} 0x{v:016x}\n", 11 + idx));
            }
            cfg.push_str(&format!("reg 16 0x{OUT_BASE:016x}\n"));
        }
        ElfMode::Machine { cmd, args, .. } => {
            cfg.push_str(&format!("reg 11 0x{:016x}\n", inputs.len() as u64));
            cfg.push_str(&format!("reg 12 0x{cmd:016x}\n"));
            cfg.push_str(&format!("reg 13 0x{:016x}\n", args[0]));
            cfg.push_str(&format!("reg 14 0x{:016x}\n", args[1]));
            cfg.push_str(&format!("reg 15 0x{:016x}\n", args[2]));
            cfg.push_str(&format!("reg 16 0x{OUT_BASE:016x}\n"));
            cfg.push_str(&format!("reg 17 0x{EFFECT_BASE:016x}\n"));
        }
    }
    if !inputs.is_empty() {
        cfg.push_str("in_words");
        for &v in inputs {
            cfg.push_str(&format!(" 0x{v:016x}"));
        }
        cfg.push('\n');
    }
    cfg.push_str(&format!("out_count {out_count}\n"));
    cfg.push_str("max_steps 1000000\n");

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
        OsString::from("--dev"),
        "/dev".into(),
        "--proc".into(),
        "/proc".into(),
        "--clearenv".into(),
        "--ro-bind".into(),
        abs_runner.as_os_str().to_os_string(),
        abs_runner.as_os_str().to_os_string(),
        "--setenv".into(),
        "PATH".into(),
        "/usr/bin:/bin".into(),
        "--unshare-all".into(),
        "--hostname".into(),
        "wrela-sandbox".into(),
        "--new-session".into(),
        "--die-with-parent".into(),
        "--".into(),
        abs_runner.as_os_str().to_os_string(),
    ]);

    let mut child = Command::new(&bwrap_bin)
        .env_clear()
        .args(&bwrap_args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn sandboxed rv64_diff_runner: {e}"))?;
    if let Some(mut stdin_pipe) = child.stdin.take()
        && let Err(e) = stdin_pipe.write_all(cfg.as_bytes())
        && e.kind() != std::io::ErrorKind::BrokenPipe
    {
        drop(stdin_pipe);
        let _ = child.kill();
        let _ = child.wait();
        return Err(format!("failed to write config to rv64_diff_runner: {e}"));
    }
    let output = wait_with_timeout(child, Path::new("/"), DIFF_RUNNER_TIMEOUT)
        .map_err(|e| format!("rv64_diff_runner failed: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "rv64_diff_runner exited with {:?}: {}",
            output.status.code(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let parsed = parse_json(stdout.trim())
        .map_err(|e| format!("malformed rv64_diff_runner JSON output: {e}"))?;
    let status = parsed.req_str("status")?;
    if status != "halted" {
        let pc = parsed.get("pc").and_then(JsonValue::as_str).unwrap_or("?");
        let steps = parsed.get("steps").and_then(JsonValue::as_u64).unwrap_or(0);
        return Err(format!(
            "rv64_diff_runner rejected binary: Lean Wrela.Isa.Rv64 terminated with status='{status}' at pc={pc} after {steps} steps (expected 'halted')"
        ));
    }
    let regs = parsed.req_array("regs")?;
    if regs.len() < 32 {
        return Err("rv64_diff_runner output missing 32 registers".to_string());
    }
    let x10 = parse_u64_token(
        regs[10]
            .as_str()
            .ok_or_else(|| "rv64_diff_runner reg[10] not string".to_string())?,
    )?;
    let x11 = parse_u64_token(
        regs[11]
            .as_str()
            .ok_or_else(|| "rv64_diff_runner reg[11] not string".to_string())?,
    )?;
    let x12 = parse_u64_token(
        regs[12]
            .as_str()
            .ok_or_else(|| "rv64_diff_runner reg[12] not string".to_string())?,
    )?;
    let mut out = Vec::with_capacity(out_count);
    for item in parsed.req_array("out")? {
        let s = item
            .as_str()
            .ok_or_else(|| "rv64_diff_runner out entry not string".to_string())?;
        out.push(parse_u64_token(s)?);
    }
    let cost_obj = parsed.req_object("cost")?;
    Ok(DiffRunnerOutput {
        x10,
        x11,
        x12,
        out,
        cost_alu: cost_obj.req_u64("alu")?,
        cost_mem: cost_obj.req_u64("mem")?,
        cost_branch: cost_obj.req_u64("branch")?,
        cost_mul_div: cost_obj.req_u64("mulDiv")?,
        cost_total: cost_obj.req_u64("total")?,
    })
}

fn cmd_eval_bin(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--bin",
            "--mode",
            "--input",
            "--input2",
            "--inputs",
            "--state",
            "--arg",
            "--args",
            "--a0",
            "--a1",
            "--a2",
            "--cmd",
            "--out-words",
            "--max-effects",
            "--root",
        ],
        &["--out-is-array", "--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let diff_runner = root
        .join(".lake")
        .join("build")
        .join("bin")
        .join("rv64_diff_runner");
    let has_diff_runner = diff_runner.is_file();

    let (_, words) = read_program_file(Path::new(f.req_str("--bin")?))
        .map_err(|e| e.to_string())?;
    let mode = f.req_str("--mode")?;

    match mode {
        "pure" => {
            let arrays = parse_pure_arrays_from_flags(&f)?;
            let scalars = parse_pure_scalars_from_flags(&f)?;
            let mut flat_inputs = Vec::new();
            let mut meta_vec = Vec::with_capacity(MAX_PURE_ABI_ARGS);
            for arr in &arrays {
                meta_vec.push(arr.len() as u64);
                flat_inputs.extend_from_slice(arr);
            }
            for &s in &scalars {
                meta_vec.push(s);
            }
            if meta_vec.len() > MAX_PURE_ABI_ARGS {
                return Err(format!(
                    "pure metadata args ({}) exceeds ABI limit ({MAX_PURE_ABI_ARGS})",
                    meta_vec.len()
                ));
            }
            let mut meta_args = [0u64; 5];
            for (idx, &v) in meta_vec.iter().enumerate() {
                meta_args[idx] = v;
            }
            let out_is_array = f.flag_bool("--out-is-array");
            let out_words = match f.flag_str("--out-words") {
                Some(s) => parse_u64_token(s)? as usize,
                None => 1,
            };
            let elf_mode = ElfMode::Pure {
                meta_args,
                out_words,
                out_is_array,
            };

            let isa_out = if has_diff_runner {
                Some(run_rv64_diff_runner_sandboxed(
                    &diff_runner,
                    &words,
                    &flat_inputs,
                    elf_mode,
                )?)
            } else {
                None
            };
            let VerifiedRunOutput::Pure(out) = run_verified_binary(&words, &flat_inputs, elf_mode)
                .map_err(|e| e.to_string())?
            else {
                unreachable!()
            };
            if let Some(ref isa) = isa_out {
                if out_is_array {
                    if isa.out != out.out_words {
                        return Err(format!(
                            "Lean Wrela.Isa.Rv64 (out={:?}) and qemu-riscv64 (out={:?}) disagreed",
                            isa.out, out.out_words
                        ));
                    }
                } else if isa.x10 != out.scalar {
                    return Err(format!(
                        "Lean Wrela.Isa.Rv64 (x10={}) and qemu-riscv64 (x10={}) disagreed",
                        isa.x10, out.scalar
                    ));
                }
            }
            if f.flag_bool("--json") {
                let result_val = if out_is_array {
                    JsonValue::Array(out.out_words.into_iter().map(JsonValue::Uint).collect())
                } else {
                    JsonValue::Uint(out.scalar)
                };
                let mut fields = vec![
                    ("mode", JsonValue::from("pure")),
                    ("verified", JsonValue::Bool(false)),
                    ("out_is_array", JsonValue::Bool(out_is_array)),
                    ("result", result_val),
                    ("isa_checked", JsonValue::Bool(isa_out.is_some())),
                ];
                if let Some(ref isa) = isa_out {
                    fields.push((
                        "cost",
                        JsonValue::object(vec![
                            ("alu", JsonValue::Uint(isa.cost_alu)),
                            ("mem", JsonValue::Uint(isa.cost_mem)),
                            ("branch", JsonValue::Uint(isa.cost_branch)),
                            ("mul_div", JsonValue::Uint(isa.cost_mul_div)),
                            ("total", JsonValue::Uint(isa.cost_total)),
                        ]),
                    ));
                }
                let val = JsonValue::object(fields);
                println!("{}", val.to_pretty_string());
            } else if out_is_array {
                let s = out
                    .out_words
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                println!("[{s}]");
            } else {
                println!("{}", out.scalar);
            }
            Ok(())
        }
        "machine" => {
            let raw_in = f
                .flag_str("--state")
                .or_else(|| f.flag_str("--input"))
                .ok_or_else(|| "missing required --input <csv> (or --state <csv>)".to_string())?;
            let inputs = parse_u64_csv(raw_in)?;
            let cmd = match f.flag_str("--cmd") {
                Some(s) => parse_u64_token(s)?,
                None => 0,
            };
            let cmd_args = parse_three_args(&f)?;
            let out_words = match f.flag_str("--out-words") {
                Some(s) => parse_u64_token(s)? as usize,
                None => inputs.len(),
            };
            let max_effects = match f.flag_str("--max-effects") {
                Some(s) => parse_u64_token(s)? as usize,
                None => MAX_EFFECTS,
            };
            let elf_mode = ElfMode::Machine {
                cmd,
                args: cmd_args,
                out_words,
                max_effects,
            };

            let isa_out = if has_diff_runner {
                Some(run_rv64_diff_runner_sandboxed(
                    &diff_runner,
                    &words,
                    &inputs,
                    elf_mode,
                )?)
            } else {
                None
            };
            let out = run_machine_qemu(&words, &inputs, cmd, cmd_args, out_words, max_effects)
                .map_err(|e| e.to_string())?;
            if let Some(ref isa) = isa_out
                && (isa.x10 != out.status
                    || isa.x11 != out.reply
                    || isa.x12 != out.effects.len() as u64
                    || isa.out != out.post_state)
            {
                return Err(format!(
                    "Lean Wrela.Isa.Rv64 (status={}, reply={}, effs={}, post={:?}) and qemu-riscv64 (status={}, reply={}, effs={}, post={:?}) disagreed",
                    isa.x10,
                    isa.x11,
                    isa.x12,
                    isa.out,
                    out.status,
                    out.reply,
                    out.effects.len(),
                    out.post_state
                ));
            }
            if f.flag_bool("--json") {
                let effs_json: Vec<JsonValue> = out
                    .effects
                    .iter()
                    .map(|e| {
                        JsonValue::object(vec![
                            ("tag", JsonValue::Uint(e.tag)),
                            (
                                "args",
                                JsonValue::Array(vec![
                                    JsonValue::Uint(e.arg0),
                                    JsonValue::Uint(e.arg1),
                                    JsonValue::Uint(e.arg2),
                                ]),
                            ),
                        ])
                    })
                    .collect();
                let mut fields = vec![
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
                    ("effects", JsonValue::Array(effs_json)),
                    ("isa_checked", JsonValue::Bool(isa_out.is_some())),
                ];
                if let Some(ref isa) = isa_out {
                    fields.push((
                        "cost",
                        JsonValue::object(vec![
                            ("alu", JsonValue::Uint(isa.cost_alu)),
                            ("mem", JsonValue::Uint(isa.cost_mem)),
                            ("branch", JsonValue::Uint(isa.cost_branch)),
                            ("mul_div", JsonValue::Uint(isa.cost_mul_div)),
                            ("total", JsonValue::Uint(isa.cost_total)),
                        ]),
                    ));
                }
                let val = JsonValue::object(fields);
                println!("{}", val.to_pretty_string());
            } else {
                let state_str = out
                    .post_state
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                println!(
                    "status={} reply={} post_state=[{}] effects={}",
                    out.status,
                    out.reply,
                    state_str,
                    out.effects.len()
                );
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
    let cost =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    let challenge = checked
        .emit_challenge_lean(&words, &cost)
        .map_err(|e| format!("failed to emit Challenge.lean: {e}"))?;
    let solution = fs::read_to_string(f.req_str("--solution-lean")?)
        .map_err(|e| format!("failed to read --solution-lean: {e}"))?;
    let stdlib_mounts: Vec<StdlibMount> = match f.flag_str("--stdlib") {
        Some(p) => collect_stdlib_sources(Path::new(p))
            .map_err(|e| e.to_string())?
            .into_iter()
            .map(|(name, bytes)| StdlibMount::from_source(name, bytes))
            .collect(),
        None => Vec::new(),
    };

    let rep = run_try_proof(&root, &challenge, &solution, &stdlib_mounts)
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

fn parse_cost_spec(raw: &str) -> Result<CostBound, String> {
    let p = Path::new(raw);
    if p.is_file() {
        let txt = fs::read_to_string(p)
            .map_err(|e| format!("failed to read cost file {}: {e}", p.display()))?;
        CostBound::parse(txt.trim())
            .map_err(|e| format!("invalid cost file {}: {e}", p.display()))
    } else {
        CostBound::parse(raw).map_err(|e| format!("invalid cost '{raw}': {e}"))
    }
}

fn validate_append_baseline_reuse(
    existing: &VerifiedStdlibRecord,
    spec_name: &str,
    behavior_id: BehaviorId,
    baseline_stdlib_digest: Option<Digest>,
) -> Result<(), String> {
    if existing.manifest.spec_behavior_ids.contains(&behavior_id)
        && baseline_stdlib_digest != Some(existing.receipt_id)
    {
        return Err(format!(
            "distill --append rejected: spec '{}' ({}) is already in active stdlib spec_behavior_ids, so its admitted baseline receipt must record stdlib_digest == {} (found {:?})",
            spec_name,
            behavior_id,
            existing.receipt_id,
            baseline_stdlib_digest.map(|d| d.to_hex())
        ));
    }
    Ok(())
}

fn resolve_baseline_stdlib_module_digests(
    cas: &CasStore,
    baseline_stdlib_digest: Option<Digest>,
) -> BTreeSet<(String, Digest)> {
    let mut covered = BTreeSet::new();
    let Some(dig) = baseline_stdlib_digest else {
        return covered;
    };
    let Ok(rcpt) = cas.get_verified_receipt(dig) else {
        return covered;
    };
    if rcpt.body.kind != ReceiptKind::StdlibAdmission {
        return covered;
    }
    let Some(man_dig) = rcpt.body.stdlib_digest else {
        return covered;
    };
    let Ok(val) = cas.get_verified_json_object(man_dig) else {
        return covered;
    };
    let Ok(manifest) = StdlibManifest::from_json(&val) else {
        return covered;
    };
    for m in manifest.modules {
        covered.insert((m.module_name, m.source_digest));
    }
    covered
}

/// Charges the `library_size` of every existing parent stdlib module semantically referenced
/// by any refactored proof `P'_i` whose baseline receipt `stdlib_digest` did not already
/// record that parent module (charged once per newly referenced parent module), and re-verifies
/// strict MDL compression `after_total < before_total`.
fn charge_unpaid_parent_stdlib_modules(
    cas: &CasStore,
    existing: &VerifiedStdlibRecord,
    verified_exports: &[(Option<Digest>, Vec<u8>)],
    mdl_report: &mut MdlReport,
) -> Result<Vec<(String, u64)>, String> {
    let mut charged_modules: BTreeMap<String, u64> = BTreeMap::new();
    for (baseline_stdlib_digest, solution_export) in verified_exports {
        if *baseline_stdlib_digest == Some(existing.receipt_id) {
            continue;
        }
        let already_paid = resolve_baseline_stdlib_module_digests(cas, *baseline_stdlib_digest);
        for parent_mod in &existing.manifest.modules {
            if charged_modules.contains_key(&parent_mod.module_name) {
                continue;
            }
            if already_paid.contains(&(parent_mod.module_name.clone(), parent_mod.source_digest)) {
                continue;
            }
            if export_references_any_const(solution_export, &parent_mod.const_names) {
                charged_modules.insert(parent_mod.module_name.clone(), parent_mod.library_size);
            }
        }
    }

    let extra_charge: usize = charged_modules
        .values()
        .fold(0usize, |acc, &sz| acc.saturating_add(sz as usize));
    if extra_charge > 0 {
        let adjusted_after = mdl_report.after_total.saturating_add(extra_charge);
        if adjusted_after >= mdl_report.before_total {
            let names: Vec<String> = charged_modules
                .iter()
                .map(|(n, s)| format!("{n}({s})"))
                .collect();
            return Err(format!(
                "MDL compression gate rejected after charging newly referenced parent stdlib module(s) [{}]: adjusted after_total ({adjusted_after}) >= before_total ({})",
                names.join(", "),
                mdl_report.before_total
            ));
        }
        mdl_report.after_total = adjusted_after;
        mdl_report.saved_units = mdl_report.before_total - adjusted_after;
    }
    Ok(charged_modules.into_iter().collect())
}

fn cmd_distill(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--lib", "--baseline", "--refactored", "--jobs", "--cas", "--root"],
        &["--append", "--dry-run", "--json"],
    )?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let append = f.flag_bool("--append");
    let jobs: usize = match f.flag_str("--jobs") {
        Some(raw) => {
            let n = parse_u64_token(raw)? as usize;
            if n == 0 {
                return Err("--jobs must be >= 1".to_string());
            }
            n
        }
        None => 1,
    };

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
    let mut mdl_report =
        check_mdl_distill(&lib_name, &lib_src, &distill_pairs).map_err(|e| e.to_string())?;

    let dry_run = f.flag_bool("--dry-run");
    let installed_rec = if dry_run {
        None
    } else {
        let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
        cas.check_recovery_invariant().map_err(|e| e.to_string())?;

        // If `--append`, load the active verified stdlib DAG and capture its `record_digest`
        // to close TOCTOU races under `lock_exclusive()` at commit time.
        let existing_stdlib = if append {
            cas.verify_verified_stdlib(kernel_id)
                .map_err(|e| e.to_string())?
        } else {
            None
        };
        let expected_parent_record = existing_stdlib.as_ref().map(|r| r.record_digest);
        let (mut parent_mounts, _parent_mount_dir) = match existing_stdlib.as_ref() {
            Some(rec) => {
                let (mounts, dir) = materialize_verified_stdlib_mounts(rec)?;
                (mounts, Some(dir))
            }
            None => (Vec::new(), None),
        };

        let (def_names, thm_names) = app_challenge_names();

        // 2a. Verify all baseline receipts exist AND have authenticated solution_source_digest
        //     before running heavy 6-kernel checks (rejects unauthenticated --solution-export baselines!).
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

            if let Some(ref existing) = existing_stdlib {
                validate_append_baseline_reuse(
                    existing,
                    checked.name(),
                    checked.behavior_id,
                    verified_baseline.receipt.body.stdlib_digest,
                )?;
            }

            let Some(expected_src_digest) = verified_baseline.receipt.body.solution_source_digest
            else {
                return Err(format!(
                    "baseline receipt {} for '{}' ({}) has no authenticated solution_source_digest (unauthenticated --solution-export baselines are rejected by distill)",
                    verified_baseline.receipt.receipt_id,
                    checked.name(),
                    checked.behavior_id
                ));
            };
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
            verified_baselines.push(verified_baseline);
        }

        // 2b. Verify `--lib` module itself across ALL 6 paranoid kernels + strict axiom checks
        //     (mounting verified parent modules read-only when `--append` is active).
        let lib_art =
            verify_stdlib_module(&root, &lib_name, &lib_src, &parent_mounts).map_err(|e| {
                format!("6-kernel paranoid verification failed for --lib '{lib_name}': {e}")
            })?;
        verify_kernel_id_unchanged(&root, kernel_id)?;

        // Stage the newly verified `.olean` alongside parent mounts for refactored-proof verification!
        let cand_olean_dir = TempDirGuard::create("distill_cand_olean")?;
        let cand_olean_path = cand_olean_dir.path().join(format!("{lib_name}.olean"));
        fs::write(&cand_olean_path, &lib_art.olean_bytes)
            .map_err(|e| format!("failed to write candidate stdlib .olean: {e}"))?;
        parent_mounts.push(StdlibMount::from_olean(&lib_name, cand_olean_path));
        let candidate_mounts = parent_mounts;

        // Pre-prepare Challenge.lean strings for all refactored specs before fanning out workers.
        struct RefVerifyJob {
            spec_name: String,
            behavior_id: BehaviorId,
            ref_challenge: String,
            refactored_proof: String,
        }
        let mut verify_jobs = Vec::with_capacity(checked_ref_items.len());
        for ((checked, entry, _baseline_proof, refactored_proof), verified_baseline) in
            checked_ref_items.iter().zip(verified_baselines.iter())
        {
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
            verify_jobs.push(RefVerifyJob {
                spec_name: checked.name().to_string(),
                behavior_id: checked.behavior_id,
                ref_challenge,
                refactored_proof: refactored_proof.clone(),
            });
        }

        // Sync trusted Wrela `.olean`s once before parallel workers start.
        sync_trusted_wrela_oleans(&root).map_err(|e| e.to_string())?;

        // 2c. Verify EVERY refactored proof across all 6 paranoid kernels (in parallel when `--jobs > 1`)
        //     AND verify semantically that `solution_export` references at least one constant from `<lib_name>`.
        let worker_count = jobs.min(verify_jobs.len()).max(1);
        let next_idx = AtomicUsize::new(0);
        let first_error: Mutex<Option<String>> = Mutex::new(None);
        let collected_exports: Mutex<Vec<Option<Vec<u8>>>> =
            Mutex::new(vec![None; verify_jobs.len()]);

        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(|| loop {
                    if first_error
                        .lock()
                        .unwrap_or_else(|p| p.into_inner())
                        .is_some()
                    {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(job) = verify_jobs.get(idx) else {
                        break;
                    };
                    let res = verify_challenge_and_solution_presynced(
                        &root,
                        &job.ref_challenge,
                        Some(&job.refactored_proof),
                        None,
                        &candidate_mounts,
                        def_names,
                        thm_names,
                    )
                    .map_err(|e| {
                        format!(
                            "6-kernel paranoid verification failed for refactored proof of '{}' with --lib '{}': {e}",
                            job.spec_name, lib_name
                        )
                    })
                    .and_then(|artifacts| {
                        if !export_references_any_const(
                            &artifacts.solution_export,
                            &lib_art.const_names,
                        ) {
                            Err(format!(
                                "refactored proof for '{}' ({}) does not semantically reference any constant from '{}' in its exported kernel proof term",
                                job.spec_name, job.behavior_id, lib_name
                            ))
                        } else {
                            Ok(artifacts.solution_export)
                        }
                    });
                    match res {
                        Ok(export_bytes) => {
                            let mut guard = collected_exports
                                .lock()
                                .unwrap_or_else(|p| p.into_inner());
                            guard[idx] = Some(export_bytes);
                        }
                        Err(err) => {
                            let mut guard = first_error.lock().unwrap_or_else(|p| p.into_inner());
                            if guard.is_none() {
                                *guard = Some(err);
                            }
                            break;
                        }
                    }
                });
            }
        });

        if let Some(err) = first_error.into_inner().unwrap_or_else(|p| p.into_inner()) {
            return Err(err);
        }

        // 2d. Charge any existing parent stdlib modules referenced by any refactored proof P'_i
        //     that were NOT already recorded in that spec's baseline receipt `stdlib_digest`.
        if let Some(ref existing) = existing_stdlib {
            let exports_vec = collected_exports
                .into_inner()
                .unwrap_or_else(|p| p.into_inner());
            let mut verified_exports = Vec::with_capacity(exports_vec.len());
            for (vb, exp_opt) in verified_baselines.iter().zip(exports_vec) {
                let exp = exp_opt.ok_or_else(|| {
                    "internal error: missing verified solution_export for refactored proof"
                        .to_string()
                })?;
                verified_exports.push((vb.receipt.body.stdlib_digest, exp));
            }
            let _ = charge_unpaid_parent_stdlib_modules(
                &cas,
                existing,
                &verified_exports,
                &mut mdl_report,
            )?;
        }

        // Ensure TCB sources did not drift during stdlib + refactored proof verification!
        verify_kernel_id_unchanged(&root, kernel_id)?;

        // 3. Only AFTER `--lib` AND all k >= 2 baselines + refactored proofs pass 6-kernel
        //    verification, semantic dependency check, and strict MDL compression, admit stdlib DAG.
        let lib_kernel_names: Vec<String> = lib_art
            .verdict
            .kernel_details
            .iter()
            .map(|k| k.name.clone())
            .collect();
        let (rec_dig, rcpt_id, manifest) = cas
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: &lib_name,
                    source_bytes: &lib_bytes,
                    olean_bytes: &lib_art.olean_bytes,
                    export_bytes: &lib_art.export_bytes,
                    const_names: lib_art.const_names,
                    deps: lib_art.deps,
                    library_size: mdl_report.lib_size as u64,
                },
                behavior_ids,
                &mdl_report,
                lib_kernel_names,
                kernel_id,
                append,
                expected_parent_record,
            )
            .map_err(|e| e.to_string())?;
        Some((rec_dig, rcpt_id, manifest.modules.len()))
    };

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("accepted", JsonValue::Bool(true)),
            ("dry_run", JsonValue::Bool(dry_run)),
            ("append", JsonValue::Bool(append)),
            ("jobs", JsonValue::from(jobs)),
            ("mdl", mdl_report.to_json()),
            (
                "install_record_digest",
                match installed_rec {
                    Some((d, _, _)) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "receipt_id",
                match installed_rec {
                    Some((_, r, _)) => JsonValue::Str(r.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "stdlib_module_count",
                match installed_rec {
                    Some((_, _, n)) => JsonValue::from(n),
                    None => JsonValue::Null,
                },
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "MDL distill '{}' ACCEPTED: {} -> {} (lib={}, saved={} across {} specs, append={append}, jobs={jobs}){}",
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
    let f = ParsedFlags::parse(args, &["--cas", "--root"], &["--json"])?;
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let explicit_root = f.flag_str("--root");
    let current_kid = match explicit_root {
        Some(r) => Some(kernel_identity_digest(Path::new(r)).map_err(|e| e.to_string())?),
        None => kernel_identity_digest(&resolve_repo_root(None)).ok(),
    };

    if let (Some(_), Some(expected)) = (explicit_root, current_kid) {
        let _ = cas
            .verify_verified_stdlib(expected)
            .map_err(|e| e.to_string())?;
    }
    let active = cas
        .read_verified_stdlib_with_kernel()
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = match active {
            Some(rec) => {
                let kid_matches = current_kid.map(|c| c == rec.kernel_id);
                let total_source_bytes: usize =
                    rec.modules.iter().map(|m| m.source_bytes.len()).sum();
                JsonValue::object(vec![
                    ("installed", JsonValue::Bool(true)),
                    ("record_digest", JsonValue::Str(rec.record_digest.to_hex())),
                    ("receipt_id", JsonValue::Str(rec.receipt_id.to_hex())),
                    ("kernel_id", JsonValue::Str(rec.kernel_id.to_hex())),
                    (
                        "kernel_id_matches",
                        match kid_matches {
                            Some(b) => JsonValue::Bool(b),
                            None => JsonValue::Null,
                        },
                    ),
                    ("module_count", JsonValue::from(rec.modules.len())),
                    ("total_source_bytes", JsonValue::from(total_source_bytes)),
                    ("manifest", rec.manifest.to_json()),
                ])
            }
            None => JsonValue::object(vec![("installed", JsonValue::Bool(false))]),
        };
        println!("{}", out.to_pretty_string());
    } else {
        match active {
            Some(rec) => {
                let status = match current_kid {
                    Some(c) if c == rec.kernel_id => "current kernel_id",
                    Some(_) => "STALE kernel_id",
                    None => "kernel_id unchecked",
                };
                let mod_summary = rec
                    .manifest
                    .modules
                    .iter()
                    .map(|m| {
                        if m.deps.is_empty() {
                            format!("{} ({} consts)", m.module_name, m.const_names.len())
                        } else {
                            format!(
                                "{} [deps:{}] ({} consts)",
                                m.module_name,
                                m.deps.join("+"),
                                m.const_names.len()
                            )
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(" -> ");
                println!(
                    "Verified stdlib DAG ({} module(s)): {mod_summary} (saved={} units across {} specs, record={}, kernel_id={} [{}])",
                    rec.manifest.modules.len(),
                    rec.manifest.mdl_saved_units,
                    rec.manifest.spec_behavior_ids.len(),
                    rec.record_digest,
                    rec.kernel_id,
                    status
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
        let salt_seq = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        nanos
            ^ (std::process::id() as u64).rotate_left(17)
            ^ salt_seq.wrapping_mul(0x9e37_79b9_7f4a_7c15)
    };
    let defaults_bytes = fs::read(root.join("wrela").join("defaults.wrela"))
        .map_err(|e| format!("failed to read wrela/defaults.wrela: {e}"))?;

    let compiler = materialize_compiler(f.flag_str("--compiler"), &cas, &root)?;
    cas.ensure_unverified_layout().map_err(|e| e.to_string())?;
    let seq = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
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
        &["--stdlib", "--force-rollback", "--json"],
    )?;
    if f.flag_bool("--stdlib") {
        if f.flag_str("--spec").is_some() {
            return Err("specify either --spec <spec.wrela> or --stdlib, not both".to_string());
        }
        return recover_stdlib_with_flags(&f);
    }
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

fn cmd_recover_stdlib(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--receipt", "--reason", "--cas", "--root"],
        &["--force-rollback", "--json"],
    )?;
    recover_stdlib_with_flags(&f)
}

fn recover_stdlib_with_flags(f: &ParsedFlags) -> Result<(), String> {
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let receipt_id = Digest::from_hex(f.req_str("--receipt")?)
        .map_err(|e| format!("invalid --receipt digest: {e}"))?;
    let reason = f
        .flag_str("--reason")
        .unwrap_or("explicit operator stdlib recovery");

    let rec_digest = cas
        .recover_stdlib_head(receipt_id, kernel_id, reason, f.flag_bool("--force-rollback"))
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("slot", JsonValue::from("stdlib")),
            ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Recovered verified stdlib head from receipt {} (record {})",
            receipt_id, rec_digest
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf::encode_program_bytes;
    use wrela_spec::CostVec;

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
            ("crates/wrela-gate/src/serve.rs", b"pub fn serve() {}\n"),
            ("crates/wrela-gate/src/dst.rs", b"pub fn dst() {}\n"),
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

        // Machine binary: post_state[0] = IN_BASE[0] | (1 << 0) when cmd == 0; status = 0, reply = 7, effect_count = 0
        let mach_words = [
            0x0005_3283u32, // ld t0, 0(a0)
            0x0012_e293u32, // ori t0, t0, 1
            0x0058_3023u32, // sd t0, 0(a6)
            0x0000_0513u32, // addi a0, x0, 0
            0x0070_0593u32, // addi a1, x0, 7
            0x0000_0613u32, // addi a2, x0, 0 (effect_count = 0)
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
                sandboxed: true,
                spec_digest: Some(spec_digest),
                bin_digest,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(5, 4, 1, 0, 2, 2, 0, 0),
                min_n: 1,
                representative_n: 8,
                representative_cost: CostVec {
                    alu: 44,
                    mem: 8,
                    branch: 18,
                    mul_div: 0,
                },
                code_bytes: bin_bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&sum_words, false, CompositionStyle::Standalone),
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
            StdlibModulePayload {
                module_name: "CommonLemmas",
                source_bytes: shared.as_bytes(),
                olean_bytes: b"fake_common_lemmas_olean",
                export_bytes: b"{\"mod\":\"CommonLemmas\"}\n",
                const_names: vec!["CommonLemmas.shared_bound".to_string()],
                deps: Vec::new(),
                library_size: mdl_rep.lib_size as u64,
            },
            vec![c1.behavior_id, c2.behavior_id],
            &mdl_rep,
            vec![
                "Lean default".into(),
                "Lean paranoid".into(),
                "lean4lean".into(),
                "nanoda".into(),
                "con-leche".into(),
                "con-ron".into(),
            ],
            kid,
            false,
            None,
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
                sandboxed: true,
                spec_digest: Some(sha256(&seats_bytes)),
                bin_digest: sha256(&dummy_bin),
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::zero(),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec { alu: 10, mem: 0, branch: 0, mul_div: 0 },
                code_bytes: dummy_bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&dummy_words, false, CompositionStyle::Standalone),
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
                sandboxed: true,
                spec_digest: Some(sha256(&ledger_bytes)),
                bin_digest: sha256(&dummy_bin),
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::zero(),
                min_n: 4,
                representative_n: 4,
                representative_cost: CostVec { alu: 10, mem: 0, branch: 0, mul_div: 0 },
                code_bytes: dummy_bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&dummy_words, false, CompositionStyle::Standalone),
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
        cas.install_verified_compiler(
            "stage2_c",
            b"#!/bin/sh\nexit 0\n",
            None,
            CostBound::zero(),
            kid,
            "test",
        )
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

    #[test]
    fn stage3_p0_compiler_sandbox_toctou_eval_bin_diff_runner_ledger_n_k1_checker_and_distill() {
        let repo = make_fake_tcb_workspace("stage3_hardening");
        let cas_dir = repo.join(".cas");
        let cas = CasStore::new(&cas_dir);
        let kid = kernel_identity_digest(&repo).unwrap();
        let six_kernels = vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ];

        // 1. P0 #3: `representative_n_for_spec` returns `accounts` (4) for Ledger(4), 1 for Seats, max_len for Pure.
        let ledger_path = repo.join("ledger.wrela");
        fs::write(&ledger_path, include_str!("../../../specs/ledger.wrela")).unwrap();
        let (_, ledger_checked) = load_and_check_spec(&ledger_path, &repo).unwrap();
        assert_eq!(representative_n_for_spec(&ledger_checked), 4);
        assert_eq!(min_n_for_spec(&ledger_checked), 4);

        let seats_path = repo.join("seats.wrela");
        fs::write(&seats_path, include_str!("../../../specs/seats.wrela")).unwrap();
        let (_, seats_checked) = load_and_check_spec(&seats_path, &repo).unwrap();
        assert_eq!(representative_n_for_spec(&seats_checked), 1);
        assert_eq!(min_n_for_spec(&seats_checked), 1);

        let argmin_path = repo.join("argmin.wrela");
        fs::write(&argmin_path, include_str!("../../../specs/search_argmin.wrela")).unwrap();
        let (_, argmin_checked) = load_and_check_spec(&argmin_path, &repo).unwrap();
        assert_eq!(representative_n_for_spec(&argmin_checked), 1024);
        assert_eq!(min_n_for_spec(&argmin_checked), 1);

        // 2. P0 #1: `invoke_compiler` runs inside `bwrap` and blocks writing `spec_file` or `.cas/verified/`!
        cas.ensure_verified_layout().unwrap();
        let pwn_target = cas.verified_dir().join("pwned.txt");
        let hostile_compiler = repo.join("hostile_compiler.sh");
        fs::write(
            &hostile_compiler,
            format!(
                "#!/bin/sh\nset -e\n\
                 if echo TAMPER > \"$1\" 2>/dev/null; then exit 41; fi\n\
                 if echo PWN > '{}' 2>/dev/null; then exit 42; fi\n\
                 mkdir -p \"$3\"\n\
                 printf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/prog.bin\"\n",
                pwn_target.display()
            ),
        )
        .unwrap();
        use std::os::unix::fs::PermissionsExt as _;
        let mut perms = fs::metadata(&hostile_compiler).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&hostile_compiler, perms).unwrap();

        let mat = materialize_compiler(Some(hostile_compiler.to_str().unwrap()), &cas, &repo).unwrap();
        let out_dir = repo.join("compiler_out");
        let orig_spec = fs::read(&argmin_path).unwrap();
        invoke_compiler(&mat, &argmin_path, &out_dir, &repo, &cas)
            .expect("sandboxed compiler must succeed only when writes to spec and .cas/verified fail");
        assert_eq!(fs::read(&argmin_path).unwrap(), orig_spec, "spec_file must be unmodified");
        assert!(!pwn_target.exists(), ".cas/verified/pwned.txt must not exist on host");

        // 3. P0 #2: `eval-bin` with real Lean `rv64_diff_runner` rejects JOP HALT_ADDR+0x1c,
        //    unaligned LD, and < RAM_BASE read!
        let real_repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let real_diff_runner = real_repo_root
            .join(".lake")
            .join("build")
            .join("bin")
            .join("rv64_diff_runner");
        if real_diff_runner.is_file() {
            // a) JOP jumping to HALT_ADDR + 0x1c (`addi t0, ra, 0x1c; jalr x0, t0, 0`)
            let jop_bin = repo.join("exploit_jop.bin");
            fs::write(&jop_bin, encode_program_bytes(&[0x01c0_8293, 0x0002_8067])).unwrap();
            let err_jop = run_cli_args(&[
                "eval-bin",
                "--bin",
                jop_bin.to_str().unwrap(),
                "--mode",
                "pure",
                "--input",
                "1,2,3",
                "--root",
                real_repo_root.to_str().unwrap(),
            ])
            .expect_err("rv64_diff_runner MUST reject JOP jump to HALT_ADDR+0x1c");
            assert!(err_jop.contains("rv64_diff_runner"), "got: {err_jop}");

            // b) Unaligned LD (`ld t0, 1(a0); ret`)
            let unalign_bin = repo.join("exploit_unaligned.bin");
            fs::write(&unalign_bin, encode_program_bytes(&[0x0015_3283, 0x0000_8067])).unwrap();
            let err_unalign = run_cli_args(&[
                "eval-bin",
                "--bin",
                unalign_bin.to_str().unwrap(),
                "--mode",
                "pure",
                "--input",
                "1,2,3",
                "--root",
                real_repo_root.to_str().unwrap(),
            ])
            .expect_err("rv64_diff_runner MUST reject unaligned LD");
            assert!(err_unalign.contains("rv64_diff_runner"), "got: {err_unalign}");

            // c) Read below RAM_BASE (`ld t0, -0x800(a0); ret` -> 0x3ffff800)
            let below_ram_bin = repo.join("exploit_below_ram.bin");
            fs::write(&below_ram_bin, encode_program_bytes(&[0x8005_3283, 0x0000_8067])).unwrap();
            let err_below = run_cli_args(&[
                "eval-bin",
                "--bin",
                below_ram_bin.to_str().unwrap(),
                "--mode",
                "pure",
                "--input",
                "1,2,3",
                "--root",
                real_repo_root.to_str().unwrap(),
            ])
            .expect_err("rv64_diff_runner MUST reject read below RAM_BASE");
            assert!(err_below.contains("rv64_diff_runner"), "got: {err_below}");
        }

        // 4. P1 #5: Real Stage-2 `--checker <k1_hash>` execution on QEMU (accept when 0, fail closed when 1)
        //    + `admit-checker` rejects `u64::MAX` bounds!
        let k1_max_err = run_cli_args(&[
            "admit-checker",
            "--bin",
            out_dir.join("prog.bin").to_str().unwrap(),
            "--cost",
            "18446744073709551615,0,0,0,0,0,0,0",
            "--solution-lean",
            argmin_path.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("admit-checker MUST reject u64::MAX bounds");
        assert!(k1_max_err.contains("exceeds ceiling"), "got: {k1_max_err}");

        // Candidate 2-word pure binary: `addi a0, x0, 0; ret`
        let cand_bin = repo.join("cand_2w.bin");
        fs::write(&cand_bin, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
        let sum_spec = repo.join("sum_k1.wrela");
        fs::write(
            &sum_spec,
            "spec sum_k1 {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
        )
        .unwrap();
        let (_, sum_checked) = load_and_check_spec(&sum_spec, &repo).unwrap();

        // Install two verified K1 checkers into `.cas/verified/heads/checker/`:
        //   k1_accept: checks wire[count_idx] (cand_words.len()) == 2 -> returns 0 iff 2 words!
        //   k1_reject: always returns 1 (`addi a0, x0, 1; ret`)
        let count_word_idx = wrela_spec::encode_spec_wire(&sum_checked.lowered).len() + 20;
        let count_byte_off = (count_word_idx * 8) as u32;
        let ld_t0_count = ((count_byte_off & 0x0fff) << 20) | (10 << 15) | (0x3 << 12) | (5 << 7) | 0x03;
        let k1_accept_words = [ld_t0_count, 0xffe2_8513u32, 0x0000_8067u32];
        let k1_reject_words = [0x0010_0513u32, 0x0000_8067u32];
        let admit_k1 = |words: &[u32]| -> Digest {
            let bytes = encode_program_bytes(words);
            let dig = sha256(&bytes);
            let rcpt = AdmissionReceipt::new(
                ReceiptBody {
                    schema_version: 2,
                    kind: ReceiptKind::CheckerAdmission,
                    behavior_id: None,
                    deploy_id: None,
                    kernel_id: kid,
                    checker_mode: "root".to_string(),
                    sandboxed: true,
                    spec_digest: None,
                    bin_digest: dig,
                    challenge_export_digest: None,
                    proof_export_digest: None,
                    solution_source_digest: None,
                    stdlib_digest: None,
                    cost_bound: CostBound::from_linear(0, 4, 0, 1, 0, 1, 0, 0),
                    min_n: 1,
                    representative_n: 1,
                    representative_cost: CostVec { alu: 4, mem: 1, branch: 1, mul_div: 0 },
                    code_bytes: bytes.len() as u64,
                    composition_style: CompositionStyle::Standalone,
                    niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                    kernels_ok: 6,
                    kernels_total: 6,
                    kernel_names: six_kernels.clone(),
                },
                ReceiptTelemetry::now(1),
            );
            cas.admit_verified_checker(&rcpt, &[bytes.as_slice()]).unwrap();
            dig
        };
        let k1_accept_dig = admit_k1(&k1_accept_words);
        let k1_reject_dig = admit_k1(&k1_reject_words);

        // Rejecting K1 checker MUST fail closed (never falls back to root, never writes app head)!
        let err_k1_rej = run_cli_args(&[
            "admit",
            "--spec",
            sum_spec.to_str().unwrap(),
            "--bin",
            cand_bin.to_str().unwrap(),
            "--cost",
            "0,1,0,0,0,1,0,0",
            "--checker",
            &k1_reject_dig.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("rejecting K1 checker MUST fail closed");
        assert!(err_k1_rej.contains("REJECTED"), "got: {err_k1_rej}");
        assert!(cas.read_head(&HeadSlot::App(sum_checked.behavior_id)).unwrap().is_none());

        // Pure spec MUST reject `--composition-style modular` and `--composition-style fused`!
        let err_pure_mod = run_cli_args(&[
            "admit",
            "--spec",
            sum_spec.to_str().unwrap(),
            "--bin",
            cand_bin.to_str().unwrap(),
            "--cost",
            "alu=1,mem=0,branch=1,mul_div=0",
            "--composition-style",
            "modular",
            "--checker",
            &k1_accept_dig.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("pure spec MUST reject --composition-style modular");
        assert!(err_pure_mod.contains("only valid for `compose`"), "got: {err_pure_mod}");

        let err_pure_fus = run_cli_args(&[
            "admit",
            "--spec",
            sum_spec.to_str().unwrap(),
            "--bin",
            cand_bin.to_str().unwrap(),
            "--cost",
            "alu=1,mem=0,branch=1,mul_div=0",
            "--composition-style",
            "fused",
            "--checker",
            &k1_accept_dig.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("pure spec MUST reject --composition-style fused");
        assert!(err_pure_fus.contains("only valid for `compose`"), "got: {err_pure_fus}");

        // Accepting K1 checker executes on QEMU over encoded v2 wire, admits receipt stamped
        // `k1:<hash>` with `CompositionStyle::Standalone`, and `wrela run` verifies the transitive chain!
        run_cli_args(&[
            "admit",
            "--spec",
            sum_spec.to_str().unwrap(),
            "--bin",
            cand_bin.to_str().unwrap(),
            "--cost",
            "alu=1,mem=0,branch=1,mul_div=0",
            "--composition-style",
            "standalone",
            "--checker",
            &k1_accept_dig.to_hex(),
            "--proof-payload",
            "0xdeadbeef",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--json",
        ])
        .expect("accepting K1 checker must admit cleanly without --solution-lean");
        let resolved = cas
            .resolve_verified_app_binary(sum_checked.behavior_id, None, kid)
            .expect("transitive k1 trust chain must resolve cleanly");
        assert_eq!(resolved.receipt.body.checker_mode, format!("k1:{k1_accept_dig}"));
        assert_eq!(resolved.receipt.body.composition_style, CompositionStyle::Standalone);
        assert_eq!(resolved.receipt.body.niche.composition_style, CompositionStyle::Standalone);
        assert!(resolved.receipt.body.sandboxed);

        // 5. P0 #4: `wrela distill` rejects baselines without authenticated `solution_source_digest`!
        let sum_spec2 = repo.join("sum_k1_b.wrela");
        fs::write(
            &sum_spec2,
            "spec sum_k1_b {\n  input xs: Array<U64>[1..12]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
        )
        .unwrap();
        run_cli_args(&[
            "admit",
            "--spec",
            sum_spec2.to_str().unwrap(),
            "--bin",
            cand_bin.to_str().unwrap(),
            "--cost",
            "0,1,0,0,0,1,0,0",
            "--checker",
            &k1_accept_dig.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .unwrap();
        let shared = "\
theorem shared_bound (a b c d : Nat) (h1 : a <= b) (h2 : b <= c) (h3 : c <= d) :\n\
    a + b <= c + d := by\n\
  have h13 : a <= c := Nat.le_trans h1 h2\n\
  have h24 : b <= d := Nat.le_trans h2 h3\n\
  exact Nat.add_le_add h13 h24\n";
        let lib_p = repo.join("MyLib.lean");
        let b1_p = repo.join("base1.lean");
        let b2_p = repo.join("base2.lean");
        let r1_p = repo.join("ref1.lean");
        let r2_p = repo.join("ref2.lean");
        fs::write(&lib_p, shared).unwrap();
        fs::write(&b1_p, format!("{shared}theorem p1 : True := trivial\n")).unwrap();
        fs::write(&b2_p, format!("{shared}theorem p2 : True := trivial\n")).unwrap();
        fs::write(&r1_p, "import MyLib\ntheorem p1 := MyLib.shared_bound\n").unwrap();
        fs::write(&r2_p, "import MyLib\ntheorem p2 := MyLib.shared_bound\n").unwrap();
        let err_distill = run_cli_args(&[
            "distill",
            "--lib",
            lib_p.to_str().unwrap(),
            "--baseline",
            &format!("{}:{}, {}:{}", sum_spec.display(), b1_p.display(), sum_spec2.display(), b2_p.display()),
            "--refactored",
            &format!("{}:{}, {}:{}", sum_spec.display(), r1_p.display(), sum_spec2.display(), r2_p.display()),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("distill MUST reject baselines without authenticated solution_source_digest");
        assert!(err_distill.contains("solution_source_digest"), "got: {err_distill}");

        // 6. P1 #6: `recover-stdlib` restores missing `heads/stdlib`!
        let mdl = crate::policy::MdlReport {
            lib_name: "MyLib".to_string(),
            lib_size: 20,
            before_total: 200,
            after_total: 100,
            saved_units: 100,
            spec_count: 2,
        };
        let (_, stdlib_rcpt, _) = cas
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "MyLib",
                    source_bytes: shared.as_bytes(),
                    olean_bytes: b"mylib_olean",
                    export_bytes: b"{\"mod\":\"MyLib\"}\n",
                    const_names: vec!["shared_bound".into()],
                    deps: Vec::new(),
                    library_size: 20,
                },
                vec![sum_checked.behavior_id],
                &mdl,
                six_kernels,
                kid,
                false,
                None,
            )
            .unwrap();
        fs::remove_file(cas.head_path(&HeadSlot::Stdlib)).unwrap();
        run_cli_args(&[
            "recover-stdlib",
            "--receipt",
            &stdlib_rcpt.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--json",
        ])
        .expect("recover-stdlib must restore missing heads/stdlib");
        assert!(cas.verify_verified_stdlib(kid).unwrap().is_some());

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn stage3_eval_compiler_clean_single_json_and_seed_decoupling() {
        // Verify generated spec names never embed `<seed>` (`eval_task_<idx>`).
        let specs = generate_specs(987_654_321, 3);
        for (idx, s) in specs.iter().enumerate() {
            assert_eq!(s.name, format!("eval_task_{idx}"));
            assert!(
                !s.source.contains("987654321"),
                "generated spec source must not expose seed: {}",
                s.source
            );
        }

        // Verify `admit_internal(..., quiet=true)` and `eval-compiler --json` emit a single clean
        // JSON document (zero leading non-JSON lines) when run via the compiled `wrela` binary
        // against a v2-compatible compiler producing real RV64IM argmin/argmax binaries.
        let Some(bin) = compiled_wrela_bin() else {
            return;
        };
        let real_repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let tmp = make_temp_dir("eval_clean_json");
        let cas_dir = tmp.join("cas");
        let compiler_v2 = tmp.join("test_v2_compiler.py");
        let compiler_src = r#"#!/usr/bin/env python3
import argparse, pathlib, re, struct, sys

def enc_i(imm, rs1, funct3, rd, op):
    return ((imm & 0xFFF) << 20) | ((rs1 & 31) << 15) | ((funct3 & 7) << 12) | ((rd & 31) << 7) | (op & 0x7F)

def enc_b(imm, rs2, rs1, funct3, op=0x63):
    u = imm & 0x1FFF
    return (((u >> 12) & 1) << 31) | (((u >> 5) & 0x3F) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | ((funct3 & 7) << 12) | (((u >> 1) & 0xF) << 8) | (((u >> 11) & 1) << 7) | op

def enc_j(imm, rd, op=0x6F):
    u = imm & 0x1FFFFF
    return (((u >> 20) & 1) << 31) | (((u >> 1) & 0x3FF) << 21) | (((u >> 11) & 1) << 20) | (((u >> 12) & 0xFF) << 12) | ((rd & 31) << 7) | op

def main():
    p = argparse.ArgumentParser()
    p.add_argument("spec")
    p.add_argument("--out", required=True)
    p.add_argument("--opt", default="fast")
    p.add_argument("--stdlib", default=None)
    args = p.parse_args()
    txt = pathlib.Path(args.spec).read_text()
    is_argmax = bool(re.search(r"forall\s+(\w+)\s+in\s+0\.\.len\(\w+\):\s+\w+\[\1\]\s*<=\s*\w+\[\w+\]", txt))
    is_largest = "tie largest_index" in txt
    # x5=best_idx, x6=best_val, x7=i, x28=ptr, x29=val; a0(x10)=IN_BASE, a1(x11)=len
    if is_argmax:
        skip_br = enc_b(12, 6, 29, 0x6) if is_largest else enc_b(12, 29, 6, 0x7)  # bltu x29,x6 / bgeu x6,x29
    else:
        skip_br = enc_b(12, 29, 6, 0x6) if is_largest else enc_b(12, 6, 29, 0x7)  # bltu x6,x29 / bgeu x29,x6
    words = [
        enc_i(0, 0, 0, 5, 0x13),      # 0: addi x5, x0, 0
        enc_i(0, 10, 3, 6, 0x03),     # 1: ld x6, 0(a0)
        enc_i(1, 0, 0, 7, 0x13),      # 2: addi x7, x0, 1
        enc_i(8, 10, 0, 28, 0x13),    # 3: addi x28, a0, 8
        enc_b(32, 11, 7, 0x7),        # 4: bgeu x7, a1, done (12)
        enc_i(0, 28, 3, 29, 0x03),    # 5: ld x29, 0(x28)
        skip_br,                      # 6: skip update -> 9
        enc_i(0, 7, 0, 5, 0x13),      # 7: addi x5, x7, 0
        enc_i(0, 29, 0, 6, 0x13),     # 8: addi x6, x29, 0
        enc_i(1, 7, 0, 7, 0x13),      # 9: addi x7, x7, 1
        enc_i(8, 28, 0, 28, 0x13),    # 10: addi x28, x28, 8
        enc_j(-28, 0),                # 11: jal x0, loop (4)
        enc_i(0, 5, 0, 10, 0x13),     # 12: addi a0, x5, 0
        enc_i(0, 1, 0, 0, 0x67),      # 13: jalr x0, 0(ra)
    ]
    out_dir = pathlib.Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "prog.bin").write_bytes(b"".join(struct.pack("<I", w) for w in words))
    (out_dir / "cost.txt").write_text("0,0,5,1,10,0,0,1,1,2,0,0,2,1,2,0,0,0,1,0\n")

if __name__ == "__main__":
    main()
"#;
        fs::write(&compiler_v2, compiler_src).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            let mut perms = fs::metadata(&compiler_v2).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&compiler_v2, perms).unwrap();
        }
        let out = Command::new(&bin)
            .args([
                "eval-compiler",
                "--compiler",
                compiler_v2.to_str().unwrap(),
                "--seed",
                "2026",
                "--count",
                "2",
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                real_repo_root.to_str().unwrap(),
                "--json",
            ])
            .output()
            .expect("eval-compiler invocation");
        assert!(
            out.status.success(),
            "eval-compiler failed: {}\nstdout: {}",
            String::from_utf8_lossy(&out.stderr),
            String::from_utf8_lossy(&out.stdout)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.trim_start().starts_with('{'),
            "stdout must begin immediately with JSON object, got:\n{stdout}"
        );
        let parsed = parse_json(stdout.trim())
            .expect("eval-compiler --json stdout must parse as a single clean JSON document");
        assert_eq!(parsed.req_u64("passed").unwrap(), 2);
        assert_eq!(parsed.req_u64("total").unwrap(), 2);
        let results = parsed.req_array("results").unwrap();
        assert_eq!(results[0].req_str("spec").unwrap(), "eval_task_0");
        assert_eq!(results[1].req_str("spec").unwrap(), "eval_task_1");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn stage3a_stale_stdlib_no_deadlock_out_overmount_symlinks_and_diff_runner() {
        use std::os::unix::fs::{PermissionsExt as _, symlink};

        let repo = make_fake_tcb_workspace("stage3a_audit_fixes");
        let cas_dir = repo.join(".cas");
        let cas = CasStore::new(&cas_dir);
        let kid1 = kernel_identity_digest(&repo).unwrap();
        let kid2 = KernelId::new(sha256(b"new_tcb_epoch_kernel_id"));
        let bid = BehaviorId::new(sha256(b"behavior_s3a_stdlib"));
        let six_kernels = vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ];

        // 1. HIGH #1: Stale `heads/stdlib` (bound to kid1) must NOT deadlock standalone admission
        //    under a new `kernel_id` (kid2), while corrupt `heads/stdlib` MUST still fail closed!
        let mdl = crate::policy::MdlReport {
            lib_name: "EpochLib".to_string(),
            lib_size: 20,
            before_total: 200,
            after_total: 100,
            saved_units: 100,
            spec_count: 2,
        };
        cas.install_verified_stdlib(
            StdlibModulePayload {
                module_name: "EpochLib",
                source_bytes: b"theorem ok : True := trivial\n",
                olean_bytes: b"epoch_lib_olean",
                export_bytes: b"{\"mod\":\"EpochLib\"}\n",
                const_names: vec!["EpochLib.ok".into()],
                deps: Vec::new(),
                library_size: 20,
            },
            vec![bid],
            &mdl,
            six_kernels,
            kid1,
            false,
            None,
        )
        .unwrap();

        let loaded_same = load_stdlib_modules_for_proof(None, &cas, &repo, kid1)
            .expect("matching epoch stdlib must auto-load");
        assert_eq!(loaded_same.mounts.len(), 1);
        assert!(loaded_same.digest.is_some());

        let loaded_new_epoch = load_stdlib_modules_for_proof(None, &cas, &repo, kid2)
            .expect("stale-epoch stdlib must be skipped (not deadlock) under new kernel_id");
        assert!(loaded_new_epoch.mounts.is_empty());
        assert!(loaded_new_epoch.digest.is_none());

        // Corrupt heads/stdlib checksum -> MUST still fail closed (never silently treated as None)!
        let stdlib_head = cas.head_path(&HeadSlot::Stdlib);
        let orig_stdlib_head = fs::read(&stdlib_head).unwrap();
        fs::write(&stdlib_head, b"{\"record_digest\":\"00\",\"head_sha256\":\"bad\"}").unwrap();
        let corrupt_err = load_stdlib_modules_for_proof(None, &cas, &repo, kid2)
            .err()
            .expect("corrupt heads/stdlib must fail closed");
        assert!(
            corrupt_err.contains("corrupt") || corrupt_err.contains("head"),
            "unexpected error for corrupt stdlib head: {corrupt_err}"
        );
        fs::write(&stdlib_head, &orig_stdlib_head).unwrap();

        // 2. HIGH #2: `invoke_compiler` rejects `--out` overlapping `<repo>`, TCB/build subtrees,
        //    or compiler binary (and does not create forbidden subdirs).
        let dummy_compiler = repo.join("dummy_comp.sh");
        fs::write(
            &dummy_compiler,
            "#!/bin/sh\nmkdir -p \"$3\"\nprintf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/prog.bin\"\n",
        )
        .unwrap();
        let mut perms = fs::metadata(&dummy_compiler).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&dummy_compiler, perms).unwrap();
        let mat = materialize_compiler(Some(dummy_compiler.to_str().unwrap()), &cas, &repo).unwrap();

        let spec_path = repo.join("s_out_test.wrela");
        fs::write(
            &spec_path,
            "spec s_out_test {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
        )
        .unwrap();

        let err_repo = invoke_compiler(&mat, &spec_path, &repo, &repo, &cas)
            .expect_err("--out <repo> MUST be rejected");
        assert!(err_repo.contains("refusing to invoke compiler"), "got: {err_repo}");

        let err_crates = invoke_compiler(&mat, &spec_path, &repo.join("crates"), &repo, &cas)
            .expect_err("--out <repo>/crates MUST be rejected");
        assert!(
            err_crates.contains("protected repository subtree"),
            "got: {err_crates}"
        );

        let forbidden_new_sub = repo.join("crates").join("never_created_sub");
        let err_sub = invoke_compiler(&mat, &spec_path, &forbidden_new_sub, &repo, &cas)
            .expect_err("--out <repo>/crates/never_created_sub MUST be rejected");
        assert!(
            err_sub.contains("protected repository subtree"),
            "got: {err_sub}"
        );
        assert!(
            !forbidden_new_sub.exists(),
            "rejected --out inside protected subtree must not be created"
        );

        for sub in ["Wrela", "wrela", "target"] {
            let err_tcb = invoke_compiler(&mat, &spec_path, &repo.join(sub), &repo, &cas)
                .expect_err("protected TCB/build subtree MUST be rejected");
            assert!(
                err_tcb.contains("protected repository subtree"),
                "subtree {sub} error: {err_tcb}"
            );
        }

        // Compiler in isolated directory -> `--out <compiler_dir>` MUST be rejected!
        let comp_dir = make_temp_dir("comp_overlap");
        let comp_in_dir = comp_dir.join("c.sh");
        fs::write(&comp_in_dir, "#!/bin/sh\nexit 0\n").unwrap();
        let mut cperms = fs::metadata(&comp_in_dir).unwrap().permissions();
        cperms.set_mode(0o755);
        fs::set_permissions(&comp_in_dir, cperms).unwrap();
        let mat_dir = materialize_compiler(Some(comp_in_dir.to_str().unwrap()), &cas, &repo).unwrap();
        let err_comp = invoke_compiler(&mat_dir, &spec_path, &comp_dir, &repo, &cas)
            .expect_err("--out containing compiler binary MUST be rejected");
        assert!(err_comp.contains("compiler binary"), "got: {err_comp}");
        let _ = fs::remove_dir_all(&comp_dir);

        // 3. MEDIUM #4: `ensure_regular_file` and compilers creating symlinks at `cost.txt` or `prog.bin`!
        let sym_tmp = make_temp_dir("sym_helper");
        let real_f = sym_tmp.join("real.txt");
        fs::write(&real_f, "ok").unwrap();
        let link_f = sym_tmp.join("link.txt");
        symlink(&real_f, &link_f).unwrap();
        assert!(ensure_regular_file(&real_f).is_ok());
        assert!(
            ensure_regular_file(&link_f)
                .expect_err("symlink must be rejected")
                .contains("symlink")
        );
        assert!(
            ensure_regular_file(&sym_tmp)
                .expect_err("directory must be rejected")
                .contains("non-regular")
        );
        let _ = fs::remove_dir_all(&sym_tmp);

        // Compiler emitting symlink at `cost.txt` -> rejected by BOTH `compile` and `eval-compiler`!
        let sym_cost_comp = repo.join("sym_cost_comp.sh");
        fs::write(
            &sym_cost_comp,
            "#!/bin/sh\nset -e\nmkdir -p \"$3\"\n\
             printf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/prog.bin\"\n\
             echo '1,1,0,0,0,1,0,0' > \"$3/real_cost.txt\"\n\
             ln -s real_cost.txt \"$3/cost.txt\"\n",
        )
        .unwrap();
        let mut p1 = fs::metadata(&sym_cost_comp).unwrap().permissions();
        p1.set_mode(0o755);
        fs::set_permissions(&sym_cost_comp, p1).unwrap();

        let sym_out1 = repo.join("sym_out_cost");
        let err_compile_cost = run_cli_args(&[
            "compile",
            spec_path.to_str().unwrap(),
            "--compiler",
            sym_cost_comp.to_str().unwrap(),
            "--out",
            sym_out1.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("wrela compile MUST reject symlink cost.txt");
        assert!(err_compile_cost.contains("symlink"), "got: {err_compile_cost}");

        let err_eval_cost = run_cli_args(&[
            "eval-compiler",
            "--compiler",
            sym_cost_comp.to_str().unwrap(),
            "--seed",
            "2026",
            "--count",
            "1",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("wrela eval-compiler MUST reject symlink cost.txt");
        assert!(err_eval_cost.contains("eval-compiler failed"), "got: {err_eval_cost}");

        // Compiler emitting symlink at `prog.bin` -> rejected by `compile`!
        let sym_bin_comp = repo.join("sym_bin_comp.sh");
        fs::write(
            &sym_bin_comp,
            "#!/bin/sh\nset -e\nmkdir -p \"$3\"\n\
             printf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/real_prog.bin\"\n\
             ln -s real_prog.bin \"$3/prog.bin\"\n",
        )
        .unwrap();
        let mut p2 = fs::metadata(&sym_bin_comp).unwrap().permissions();
        p2.set_mode(0o755);
        fs::set_permissions(&sym_bin_comp, p2).unwrap();

        let sym_out2 = repo.join("sym_out_bin");
        let err_compile_bin = run_cli_args(&[
            "compile",
            spec_path.to_str().unwrap(),
            "--compiler",
            sym_bin_comp.to_str().unwrap(),
            "--out",
            sym_out2.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("wrela compile MUST reject symlink prog.bin");
        assert!(err_compile_bin.contains("symlink"), "got: {err_compile_bin}");

        // 4. LOW #6: DIFF_RUNNER_TIMEOUT == 30s and BrokenPipe still reaps child & surfaces stderr!
        assert_eq!(DIFF_RUNNER_TIMEOUT, Duration::from_secs(30));
        let early_exit_runner = repo.join("early_exit_runner.sh");
        fs::write(
            &early_exit_runner,
            "#!/bin/sh\necho 'RUNNER_DIAG_MARKER' >&2\nexit 7\n",
        )
        .unwrap();
        let mut p3 = fs::metadata(&early_exit_runner).unwrap().permissions();
        p3.set_mode(0o755);
        fs::set_permissions(&early_exit_runner, p3).unwrap();
        let big_inputs = vec![0x1122_3344_5566_7788u64; 1024];
        let runner_err = run_rv64_diff_runner_sandboxed(
            &early_exit_runner,
            &[0x0000_8067],
            &big_inputs,
            ElfMode::Pure {
                meta_args: [big_inputs.len() as u64, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .err()
        .expect("early-exiting runner must fail and surface stderr");
        assert!(
            runner_err.contains("RUNNER_DIAG_MARKER"),
            "expected stderr to surface even on early exit/BrokenPipe, got: {runner_err}"
        );

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn audit_h2_h4_h5_run_invariants_distill_append_accounting_and_composition_style() {
        let repo = make_fake_tcb_workspace("audit_h2_h4_h5");
        let cas_dir = repo.join(".cas");
        let cas = CasStore::new(&cas_dir);
        let kid = kernel_identity_digest(&repo).unwrap();
        let six_kernels = vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ];

        // 1. HIGH #2: `cmd_run` rejects a machine state that passes length/bitset checks but
        //    violates a real lowered `WPred` invariant (`tokens <= 10`) BEFORE QEMU!
        let rl_path = repo.join("rl_run.wrela");
        fs::write(
            &rl_path,
            "machine rl_run {\n  param cap : U64 = 10\n  state durable tokens : U64 = 10\n  invariant tokens <= cap\n  on poke() -> Result<U64, Reject> { reply ok(tokens) }\n  budget steps <= 64\n}\n",
        )
        .unwrap();
        let (rl_bytes, rl_checked) = load_and_check_spec(&rl_path, &repo).unwrap();
        let rl_words = [0x0000_0513u32, 0x0000_8067u32];
        let rl_bin = encode_program_bytes(&rl_words);
        let rl_rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(rl_checked.behavior_id),
                deploy_id: Some(rl_checked.deploy_id),
                kernel_id: kid,
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: Some(sha256(&rl_bytes)),
                bin_digest: sha256(&rl_bin),
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec { alu: 2, mem: 0, branch: 1, mul_div: 0 },
                code_bytes: rl_bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&rl_words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels.clone(),
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_app(&rl_rcpt, &[rl_bin.as_slice(), rl_bytes.as_slice()], false, false)
            .unwrap();
        let err_run_inv = run_cli_args(&[
            "run",
            "--spec",
            rl_path.to_str().unwrap(),
            "--state",
            "11",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("wrela run must reject state violating lowered machine invariant tokens <= 10");
        assert!(
            err_run_inv.contains("machineDomain") && err_run_inv.contains("invariant"),
            "got: {err_run_inv}"
        );

        // 2. HIGH #4: `wrela distill --append` double-counting & free-riding prevention!
        let bid1 = BehaviorId::new(sha256(b"distill_s1"));
        let bid2 = BehaviorId::new(sha256(b"distill_s2"));
        let mdl_parent = MdlReport {
            lib_name: "ParentLib".to_string(),
            lib_size: 400,
            before_total: 1000,
            after_total: 500,
            saved_units: 500,
            spec_count: 2,
        };
        let (_, parent_rcpt_id, _) = cas
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "ParentLib",
                    source_bytes: b"theorem parent_lemma : True := trivial\n",
                    olean_bytes: b"PARENT_OLEAN",
                    export_bytes: b"{}\n",
                    const_names: vec!["ParentLib.parent_lemma".into()],
                    deps: Vec::new(),
                    library_size: 400,
                },
                vec![bid1, bid2],
                &mdl_parent,
                six_kernels.clone(),
                kid,
                false,
                None,
            )
            .unwrap();
        let existing_stdlib = cas.verify_verified_stdlib(kid).unwrap().unwrap();

        // 2a. Reusing bid1 from `existing.manifest.spec_behavior_ids` without baseline
        //     `stdlib_digest == Some(existing.receipt_id)` MUST be rejected!
        assert!(
            validate_append_baseline_reuse(&existing_stdlib, "s1", bid1, None)
                .unwrap_err()
                .contains("stdlib_digest")
        );
        assert!(
            validate_append_baseline_reuse(&existing_stdlib, "s1", bid1, Some(sha256(b"older")))
                .unwrap_err()
                .contains("stdlib_digest")
        );
        assert!(
            validate_append_baseline_reuse(&existing_stdlib, "s1", bid1, Some(parent_rcpt_id))
                .is_ok()
        );

        // 2b. Free-riding on `ParentLib` (size 400) by new specs whose baselines had
        //     `stdlib_digest == None`: charging `ParentLib` pushes after_total (200 + 400 = 600)
        //     >= before_total (500) -> REJECTED!
        let parent_ref_export = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"ParentLib\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"parent_lemma\"}}\n",
            "{\"const\":{\"levels\":[],\"name\":2}}\n",
        )
        .as_bytes()
        .to_vec();
        let mut mdl_freeride = MdlReport {
            lib_name: "TinyJunk".to_string(),
            lib_size: 20,
            before_total: 500,
            after_total: 200,
            saved_units: 300,
            spec_count: 2,
        };
        let err_free = charge_unpaid_parent_stdlib_modules(
            &cas,
            &existing_stdlib,
            &[(None, parent_ref_export.clone()), (None, parent_ref_export.clone())],
            &mut mdl_freeride,
        )
        .expect_err("free-riding on ParentLib must be rejected when charged size breaks MDL");
        assert!(err_free.contains("ParentLib(400)"), "got: {err_free}");

        // 2c. When strict compression STILL holds after charging `ParentLib` ONCE (not twice!),
        //     after_total increases by 400 (once) and succeeds!
        let mut mdl_still_compresses = MdlReport {
            lib_name: "GoodExt".to_string(),
            lib_size: 20,
            before_total: 900,
            after_total: 200,
            saved_units: 700,
            spec_count: 2,
        };
        let charged = charge_unpaid_parent_stdlib_modules(
            &cas,
            &existing_stdlib,
            &[(None, parent_ref_export.clone()), (None, parent_ref_export.clone())],
            &mut mdl_still_compresses,
        )
        .expect("charging ParentLib once should still compress 900 -> 600");
        assert_eq!(charged, vec![("ParentLib".to_string(), 400)]);
        assert_eq!(mdl_still_compresses.after_total, 600);
        assert_eq!(mdl_still_compresses.saved_units, 300);

        // 2d. When baseline ALREADY recorded `parent_rcpt_id`, ParentLib is NOT double-charged!
        let mut mdl_already_paid = MdlReport {
            lib_name: "GoodExt2".to_string(),
            lib_size: 20,
            before_total: 500,
            after_total: 200,
            saved_units: 300,
            spec_count: 2,
        };
        let charged_none = charge_unpaid_parent_stdlib_modules(
            &cas,
            &existing_stdlib,
            &[
                (Some(parent_rcpt_id), parent_ref_export.clone()),
                (Some(parent_rcpt_id), parent_ref_export),
            ],
            &mut mdl_already_paid,
        )
        .expect("parent already recorded in baseline stdlib_digest must not be double-charged");
        assert!(charged_none.is_empty());
        assert_eq!(mdl_already_paid.after_total, 200);

        // 3. HIGH #5: `--composition-style` consistency & `Modular` relocatable symbol verification!
        let comp_path = repo.join("comp_style.wrela");
        fs::write(
            &comp_path,
            "machine cs_a {\n  state durable x : U64 = 0\n  on ping(v : U64) -> Result<U64, Reject> {\n    next x = v\n    reply ok(x)\n  }\n}\ncompose comp_style {\n  use a : cs_a\n  expose on ping(v : U64) -> a.ping(v)\n  budget steps <= 128\n}\n",
        )
        .unwrap();
        let (_, comp_checked) = load_and_check_spec(&comp_path, &repo).unwrap();

        // Pure & Machine allow ONLY Standalone; Compose defaults to Fused and rejects Standalone.
        assert_eq!(
            resolve_composition_style(&rl_checked.lowered, None).unwrap(),
            CompositionStyle::Standalone
        );
        assert!(resolve_composition_style(&rl_checked.lowered, Some(CompositionStyle::Modular)).is_err());
        assert!(resolve_composition_style(&rl_checked.lowered, Some(CompositionStyle::Fused)).is_err());
        assert_eq!(
            resolve_composition_style(&comp_checked.lowered, None).unwrap(),
            CompositionStyle::Fused
        );
        assert_eq!(
            resolve_composition_style(&comp_checked.lowered, Some(CompositionStyle::Modular)).unwrap(),
            CompositionStyle::Modular
        );
        assert_eq!(
            resolve_composition_style(&comp_checked.lowered, Some(CompositionStyle::Fused)).unwrap(),
            CompositionStyle::Fused
        );
        assert!(
            resolve_composition_style(&comp_checked.lowered, Some(CompositionStyle::Standalone))
                .unwrap_err()
                .contains("standalone")
        );

        // `verify_modular_composition_export` rejects exports without relocatable symbols and accepts valid ones!
        let plain_export = b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Wrela\"}}\n";
        assert!(
            verify_modular_composition_export(plain_export)
                .unwrap_err()
                .contains("RelocatableContract")
        );
        for sym in ["RelocatableContract", "relocatable_call_lemma", "relocatable_call_lemma_getReg"] {
            let modular_export = format!(
                "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"Wrela\"}}}}\n\
                 {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"Constitution\"}}}}\n\
                 {{\"in\":3,\"str\":{{\"pre\":2,\"str\":\"{sym}\"}}}}\n\
                 {{\"const\":{{\"levels\":[],\"name\":3}}}}\n"
            );
            verify_modular_composition_export(modular_export.as_bytes())
                .unwrap_or_else(|e| panic!("symbol {sym} must satisfy modular verification: {e}"));
        }

        // End-to-end CLI check on Compose spec with a K1 checker returning 0:
        //   - rejects `--composition-style standalone`
        //   - defaults to `Fused` when omitted
        //   - accepts `--composition-style modular`
        let k1_ok_words = [0x0000_0513u32, 0x0000_8067u32]; // addi a0, x0, 0; ret
        let k1_ok_bytes = encode_program_bytes(&k1_ok_words);
        let k1_ok_dig = sha256(&k1_ok_bytes);
        let k1_rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::CheckerAdmission,
                behavior_id: None,
                deploy_id: None,
                kernel_id: kid,
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: k1_ok_dig,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec { alu: 2, mem: 0, branch: 1, mul_div: 0 },
                code_bytes: k1_ok_bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&k1_ok_words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels,
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_checker(&k1_rcpt, &[k1_ok_bytes.as_slice()])
            .unwrap();
        let cand_bin = repo.join("comp_cand.bin");
        fs::write(&cand_bin, &k1_ok_bytes).unwrap();

        let err_comp_standalone = run_cli_args(&[
            "admit",
            "--spec",
            comp_path.to_str().unwrap(),
            "--bin",
            cand_bin.to_str().unwrap(),
            "--cost",
            "0,2,0,0,0,1,0,0",
            "--composition-style",
            "standalone",
            "--checker",
            &k1_ok_dig.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect_err("compose spec MUST reject --composition-style standalone");
        assert!(err_comp_standalone.contains("standalone"), "got: {err_comp_standalone}");

        // Omitting `--composition-style` on compose spec defaults to `Fused`!
        run_cli_args(&[
            "admit",
            "--spec",
            comp_path.to_str().unwrap(),
            "--bin",
            cand_bin.to_str().unwrap(),
            "--cost",
            "0,2,0,0,0,1,0,0",
            "--checker",
            &k1_ok_dig.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect("compose spec with default style must admit as Fused");
        let resolved_comp = cas
            .resolve_verified_app_binary(comp_checked.behavior_id, None, kid)
            .unwrap();
        assert_eq!(resolved_comp.receipt.body.composition_style, CompositionStyle::Fused);

        // Explicit `--composition-style modular` on compose spec succeeds and records Modular niche!
        run_cli_args(&[
            "admit",
            "--spec",
            comp_path.to_str().unwrap(),
            "--bin",
            cand_bin.to_str().unwrap(),
            "--cost",
            "0,2,0,0,0,1,0,0",
            "--composition-style",
            "modular",
            "--checker",
            &k1_ok_dig.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .expect("compose spec with --composition-style modular must admit cleanly");
        let (_, comp_arch) = cas.read_archive(comp_checked.behavior_id).unwrap().unwrap();
        assert_eq!(
            comp_arch.cells.len(),
            2,
            "Fused and Modular compose admissions must occupy distinct MAP-Elites cells"
        );

        let _ = fs::remove_dir_all(&repo);
    }
}
