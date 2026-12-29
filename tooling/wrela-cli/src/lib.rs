#![forbid(unsafe_code)]

//! Tier 2A Wrela CLI crate delegating mathematical admission, stdlib verification,
//! and `try-proof` strictly to the adjacent Tier 0A `wrela-admit` binary.
//!
//! Strictly EXCLUDED from `core_kernel_id` (`wrela.kernel_id`).

pub mod admit_exec;
pub mod cli;
pub mod cmd_checkpoint;
pub mod cmd_distill;
pub mod cmd_intent;
pub mod cmd_lifecycle;
pub mod cmd_resident;
pub mod cmd_time;
pub mod compiler_exec;

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use wrela_admit::cas::{
    CandidateIndex, CasError, CasStore, CompositionStyle, ExecutionPlanId, HeadSlot,
    HostCapabilities, InstallRecord, ProoflibManifest, SelectionConstraints, SpecStdlibManifest,
    TargetId, VerifiedPayload, find_zstd_bin, is_zstd_bytes, zstd_decompress,
};
use wrela_admit::elf::{
    EFFECT_BASE, ElfMode, HALT_ADDR, IN_BASE, INIT_SP, MAX_EFFECTS, MAX_INPUT_WORDS,
    MAX_OUTPUT_WORDS, OUT_BASE, VerifiedRunOutput, decode_program_bytes,
    max_program_words_for_target, read_program_file, read_program_file_for_limit,
    read_program_file_with_zkr, run_machine_qemu_with_zkr, run_verified_binary_for_profile,
    run_verified_binary_with_zkr,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{
    CoreKernelId, EXCLUDED_NON_TCB_PATHS, EXCLUDED_NON_TCB_PREFIXES, EXCLUDED_POLICY_PATH,
    KERNEL_ID_DOMAIN, TargetConeId, compute_core_kernel_identity, core_kernel_identity_digest,
    runtime_identity_digest,
};
use wrela_dst::{cmd_compare_specs, cmd_dst as dst_cmd_entry};
use wrela_obs::{cmd_diff_shadow as obs_cmd_diff_shadow, run_obs_subcommand};
use wrela_policy::bridge::{
    to_admit_behavior_id, to_admit_deploy_id, to_admit_digest, to_spec_digest,
};
use wrela_policy::cas_admin::{CasAdminExt, VerifiedCompilerManifest};
use wrela_policy::challenge::{
    BWRAP_TMPFS_SIZE_BYTES, StdlibMount, collect_stdlib_sources, wait_with_timeout,
};
use wrela_policy::policy::evaluate_critic_eval_json;
use wrela_policy::scratch::TempDirGuard;
use wrela_serve_core::{
    CapabilityManifest, CheckpointFieldDurability, CheckpointFieldSchema, EffectDesc, HandlerDesc,
    MachineRuntimeMeta, NonBlockingTcpSink, SecretMask, ServeCoreConfig, ServeCoreRuntime,
    WasmLaunchConfig, WasmRunner, probe_qemu_version,
};
#[cfg(unix)]
use wrela_serve_core::{NonBlockingPipeSink, NonBlockingUnixSink};
use wrela_sidecars::{
    ReplayCapturePolicy, SecretScrubber, ServeCliExtFlags, ServeConfig, ServeOptions, ServeRuntime,
    ShadowTarget, TelemetryPolicy, TelemetrySink, TopologyBinding, default_telemetry_dir,
    validate_state_domain,
};
use wrela_spec::{
    AuditZoom, BehaviorId, CheckedSpec, CostBound, DeployId, DeployTelemetryConfig, Digest,
    LoweredExtendedSpec, LoweredSpec, MAX_PURE_ABI_ARGS, render_english_audit_zoomed, sha256,
};

use crate::admit_exec::{
    promote_via_admit, push_stdlib_mount_args, recover_app_via_admit, recover_compiler_via_admit,
    recover_prooflib_via_admit, recover_stdlib_via_admit, resolve_lean_tools_via_admit,
    rollback_via_admit, run_wrela_admit_json, sync_oleans_via_admit, try_proof_via_admit,
    verify_stdlib_via_admit,
};
use crate::cli::{
    ParsedFlags, find_on_path, load_and_check_spec, materialize_verified_prooflib_mounts,
    parse_pure_arrays_from_flags, parse_pure_scalars_from_flags, parse_three_args, parse_u64_csv,
    parse_u64_token, print_help, read_defaults_bytes, reject_path_overlapping_any_cas,
    resolve_cas_store, resolve_repo_root, resolve_spec_ids, spec_allows_zkr,
};
use crate::cmd_checkpoint::cmd_checkpoint;
use crate::cmd_distill::{cmd_distill, cmd_prooflib, cmd_stdlib};
use crate::cmd_intent::{cmd_imply, cmd_lint_spec, cmd_probe};
use crate::cmd_lifecycle::{
    cmd_admit_compiler, extended_spec_kind_str, spec_ext_meta_to_json, validate_stage2_cost_ceiling,
};
use crate::cmd_resident::cmd_resident;
use crate::cmd_time::cmd_time_monitor;
use crate::compiler_exec::{canonicalize_or_abs, cmd_compile, cmd_eval_compiler};

pub const DIFF_RUNNER_TIMEOUT: Duration = Duration::from_secs(30);

/// Top-level CLI dispatcher for `wrela`.
pub fn run_cli(args: &[String]) -> Result<(), String> {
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
        "expand" => cmd_expand(rest),
        "emit-challenge" => cmd_emit_challenge(rest),
        "probe" => cmd_probe(rest),
        "imply" => cmd_imply(rest),
        "lint-spec" => cmd_lint_spec(rest),
        "compare-specs" => cmd_compare_specs(rest),
        "diff-shadow" => cmd_diff_shadow(rest),
        "kernel-id" => cmd_kernel_id(rest),
        "capabilities" => cmd_capabilities(rest),
        "compile" => cmd_compile(rest),
        "admit" => cmd_admit(rest),
        "admit-adapter" => cmd_admit_adapter(rest),
        "admit-checker" => cmd_admit_checker(rest),
        "admit-compiler" => cmd_admit_compiler(rest),
        "promote" => cmd_promote(rest),
        "select" => cmd_select(rest),
        "rollback" => cmd_rollback(rest),
        "run" => cmd_run(rest),
        "serve" => cmd_serve(rest),
        "checkpoint" => cmd_checkpoint(rest),
        "resident" => cmd_resident(rest),
        "time-monitor" => cmd_time_monitor(rest),
        "dst" => dst_cmd_entry(rest),
        "obs" => cmd_obs(rest),
        "eval-bin" => cmd_eval_bin(rest),
        "try-proof" => cmd_try_proof(rest),
        "ls" => cmd_ls(rest),
        "inspect" => cmd_inspect(rest),
        "distill" => cmd_distill(rest),
        "prooflib" => cmd_prooflib(rest),
        "stdlib" => cmd_stdlib(rest),
        "eval-compiler" => cmd_eval_compiler(rest),
        "gc" => cmd_gc(rest),
        "recover" => cmd_recover(rest),
        "recover-stdlib" => cmd_recover_stdlib(rest),
        "recover-prooflib" => cmd_recover_prooflib(rest),
        other => Err(format!(
            "unknown subcommand '{other}' (run `wrela --help` for usage)"
        )),
    }
}

// ---------------------------------------------------------------------------
// Subcommand implementations
// ---------------------------------------------------------------------------

fn cmd_check_spec(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--root", "--zoom", "--spec"], &["--json"])?;
    f.ensure_max_positionals(1, "check-spec")?;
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
                "usage: wrela check-spec <spec.wrela> [--zoom summary|full] [--json] [--root <dir>]"
                    .to_string(),
            );
        }
    };
    let zoom_opt = match f.flag_str("--zoom") {
        None => None,
        Some("summary") => Some(AuditZoom::Summary),
        Some("full") => Some(AuditZoom::Full),
        Some(other) => {
            return Err(format!(
                "invalid --zoom '{other}' (expected 'summary' or 'full')"
            ));
        }
    };

    let root = resolve_repo_root(f.flag_str("--root"));
    let spec_path = Path::new(spec_arg);
    let raw_spec = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    if wrela_spec::canonical::is_canonical_source(&raw_spec) {
        let defaults_bytes = read_defaults_bytes(&root)?;
        let checked = wrela_spec::canonical::check_canonical_bytes(&raw_spec, &defaults_bytes, &[])
            .map_err(|e| format!("canonical check failed for {}: {e}", spec_path.display()))?;
        let has_deploy = checked.bundle.deploy.is_some();
        let target = checked
            .bundle
            .deploy
            .as_ref()
            .map(|d| d.target.as_str())
            .unwrap_or("none");
        let memory_mode = checked
            .bundle
            .deploy
            .as_ref()
            .map(|d| d.memory_mode.as_str())
            .unwrap_or("none");
        if f.flag_bool("--json") {
            let out = JsonValue::object(vec![
                ("name", JsonValue::from(checked.name())),
                ("kind", JsonValue::from(checked.kind_str())),
                ("spec_version", JsonValue::from(checked.spec_version)),
                (
                    "source_authority",
                    JsonValue::from(checked.source_authority),
                ),
                ("checker_version", JsonValue::Uint(checked.checker_version)),
                ("tlv_version", JsonValue::Uint(checked.tlv_version)),
                ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
                ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
                ("has_deploy", JsonValue::Bool(has_deploy)),
                ("target", JsonValue::from(target)),
                ("memory_mode", JsonValue::from(memory_mode)),
                (
                    "size_range",
                    JsonValue::Array(vec![
                        JsonValue::Uint(checked.min_n),
                        JsonValue::Uint(checked.max_n),
                    ]),
                ),
                ("max_effects", JsonValue::Uint(checked.max_effects())),
            ]);
            println!("{}", out.to_pretty_string());
        } else {
            println!(
                "Spec:            {} ({}, {})",
                checked.name(),
                checked.kind_str(),
                checked.spec_version
            );
            println!("SpecVersion:     {}", checked.spec_version);
            println!("SourceAuthority: {}", checked.source_authority);
            println!("CheckerVersion:  {}", checked.checker_version);
            println!("BehaviorId:      {}", checked.behavior_id);
            println!("DeployId:        {}", checked.deploy_id);
            if has_deploy {
                println!(
                    "Deploy:          target={target} memory_mode={memory_mode} max_effects={}",
                    checked.max_effects()
                );
            }
        }
        return Ok(());
    }
    let (_, checked) = load_and_check_spec(spec_path, &root)?;

    let lowered_lean = checked.emit_wrela_spec_lean();
    let kind_str = match &checked.lowered {
        LoweredSpec::Pure(_) => "pure",
        LoweredSpec::Machine(_) => "machine",
        LoweredSpec::Compose(_) => "compose",
    };
    let (min_n, max_n) = checked.size_range();
    let zoom_label = match zoom_opt {
        Some(AuditZoom::Summary) => "summary",
        Some(AuditZoom::Full) | None => "full",
    };
    let audit_text = match zoom_opt {
        Some(AuditZoom::Summary) => {
            render_english_audit_zoomed(&checked.ast, &checked.lowered, None, AuditZoom::Summary)
        }
        Some(AuditZoom::Full) | None => checked.english_audit.clone(),
    };
    let ext_meta_json = spec_ext_meta_to_json(&checked.spec_meta);

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("name", JsonValue::from(checked.name())),
            ("kind", JsonValue::from(kind_str)),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
            (
                "representative_n",
                JsonValue::Uint(checked.representative_n()),
            ),
            (
                "size_range",
                JsonValue::Array(vec![JsonValue::Uint(min_n), JsonValue::Uint(max_n)]),
            ),
            ("max_effects", JsonValue::Uint(checked.max_effects())),
            ("zoom", JsonValue::from(zoom_label)),
            ("lowered_lean", JsonValue::Str(lowered_lean)),
            ("english_audit", JsonValue::Str(audit_text)),
            ("ext_metadata", ext_meta_json),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!("Spec:        {} ({kind_str})", checked.name());
        println!("BehaviorId:  {}", checked.behavior_id);
        println!("DeployId:    {}", checked.deploy_id);
        if checked.spec_meta.is_extended {
            println!(
                "ExtMetadata: kind={} target={} secrets={} vocabs={} critic={} hyper={}",
                extended_spec_kind_str(checked.spec_meta.spec_kind),
                checked.spec_meta.target_isa.as_deref().unwrap_or("default"),
                checked.spec_meta.secret_fields.len(),
                checked.spec_meta.vocab_imports.len(),
                checked.spec_meta.has_critic,
                checked.spec_meta.has_hyperproperty
            );
        }
        println!("WrelaSpec:   {lowered_lean}");
        println!("Audit ({zoom_label}):\n{audit_text}");
    }
    Ok(())
}

fn resolve_optional_stdlib_dir(
    stdlib_flag: Option<&str>,
    root_flag: Option<&str>,
) -> Result<Option<PathBuf>, String> {
    if let Some(s) = stdlib_flag {
        let p = PathBuf::from(s);
        if !p.is_dir() {
            return Err(format!(
                "--stdlib-dir '{}' does not exist or is not a directory",
                p.display()
            ));
        }
        return Ok(Some(p));
    }
    if let Some(r) = root_flag {
        let cand = PathBuf::from(r).join("stdlib");
        if cand.is_dir() {
            return Ok(Some(cand));
        }
        return Ok(None);
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut cur = Some(cwd.as_path());
        while let Some(dir) = cur {
            if dir.join("stdlib").join("manifest.json").is_file() {
                return Ok(Some(dir.join("stdlib")));
            }
            cur = dir.parent();
        }
    }
    Ok(None)
}

fn read_defaults_or_embedded(root_flag: Option<&str>) -> Result<Vec<u8>, String> {
    if let Some(r) = root_flag {
        return read_defaults_bytes(Path::new(r));
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut cur = Some(cwd.as_path());
        while let Some(dir) = cur {
            let p = dir.join("wrela").join("defaults.wrela");
            if p.is_file() {
                return fs::read(&p)
                    .map_err(|e| format!("failed to read defaults at {}: {e}", p.display()));
            }
            cur = dir.parent();
        }
    }
    Ok(wrela_spec::authoring::EMBEDDED_DEFAULTS_WRELA.to_vec())
}

fn write_expanded_bundle_dir(
    out_dir: &Path,
    exp: &wrela_spec::authoring::ExpandedSpec,
) -> Result<(), String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create --out-dir {}: {e}", out_dir.display()))?;
    let files: [(&str, Vec<u8>); 7] = [
        ("canonical.wrela", exp.canonical_source.as_bytes().to_vec()),
        ("behavior.tlv", exp.behavior_tlv.clone()),
        ("deploy.tlv", exp.deploy_tlv.clone()),
        ("source_map.json", exp.source_map_json().into_bytes()),
        ("import_lock.json", exp.import_lock_json().into_bytes()),
        ("derivation.json", exp.derivation_json().into_bytes()),
        ("obligations.json", exp.obligations_json().into_bytes()),
    ];
    for (fname, bytes) in files {
        let p = out_dir.join(fname);
        fs::write(&p, bytes).map_err(|e| format!("failed to write {}: {e}", p.display()))?;
    }
    Ok(())
}

fn cmd_expand(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--out-dir", "--stdlib-dir", "--root", "--spec"],
        &["--json"],
    )?;
    f.ensure_max_positionals(1, "expand")?;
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
                "usage: wrela expand <spec.wrela> [--out-dir <dir>] [--stdlib-dir <dir>] [--root <dir>] [--json]"
                    .to_string(),
            );
        }
    };

    let spec_path = Path::new(spec_arg);
    let raw_spec = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    let stdlib_dir = resolve_optional_stdlib_dir(f.flag_str("--stdlib-dir"), f.flag_str("--root"))?;
    let defaults_bytes = read_defaults_or_embedded(f.flag_str("--root"))?;

    let opts = wrela_spec::authoring::ExpandOptions {
        stdlib_dir: stdlib_dir.as_deref(),
        defaults_bytes: Some(&defaults_bytes),
        explicit_packages: std::collections::BTreeMap::new(),
    };
    let expanded_all = wrela_spec::authoring::expand_authoring_all(&raw_spec, &opts)
        .map_err(|e| format!("expand failed for {}: {e}", spec_path.display()))?;

    if let Some(out_s) = f.flag_str("--out-dir") {
        let out_dir = Path::new(out_s);
        let root = resolve_repo_root(f.flag_str("--root"));
        let cas = resolve_cas_store(None, f.flag_str("--root"));
        let _ = reject_path_overlapping_any_cas(out_dir, "--out-dir", cas.root(), &root, true)?;
        if expanded_all.len() == 1 {
            write_expanded_bundle_dir(out_dir, &expanded_all[0])?;
        } else {
            for exp in &expanded_all {
                write_expanded_bundle_dir(&out_dir.join(&exp.name), exp)?;
            }
        }
    }

    if f.flag_bool("--json") {
        if expanded_all.len() == 1 {
            let exp = &expanded_all[0];
            let mut val = parse_json(&exp.summary_json())
                .map_err(|e| format!("internal expand json error: {e}"))?;
            if let JsonValue::Object(ref mut kvs) = val
                && let Some(out_s) = f.flag_str("--out-dir")
            {
                kvs.push(("out_dir".to_string(), JsonValue::from(out_s)));
            }
            println!("{}", val.to_pretty_string());
        } else {
            let mut items = Vec::with_capacity(expanded_all.len());
            for exp in &expanded_all {
                items.push(
                    parse_json(&exp.summary_json())
                        .map_err(|e| format!("internal expand json error: {e}"))?,
                );
            }
            let mut fields = vec![
                ("source_authority", JsonValue::from("canonical_only")),
                ("authored_certified", JsonValue::Bool(false)),
                ("count", JsonValue::from(expanded_all.len())),
                ("expansions", JsonValue::Array(items)),
            ];
            if let Some(out_s) = f.flag_str("--out-dir") {
                fields.push(("out_dir", JsonValue::from(out_s)));
            }
            println!("{}", JsonValue::object(fields).to_pretty_string());
        }
    } else {
        for exp in &expanded_all {
            println!(
                "Spec:               {} ({}, {})",
                exp.name, exp.kind, exp.spec_version
            );
            println!(
                "SourceAuthority:    {} (authored_certified={})",
                exp.source_authority, exp.authored_certified
            );
            println!("BehaviorId:         {}", exp.behavior_id);
            println!("DeployId:           {}", exp.deploy_id);
            println!("WitnessSchema:      {}", exp.derivation.schema_version);
            println!("WitnessDigest:      {}", exp.derivation.witness_digest);
            println!(
                "ExpansionStats:     imports={} instantiations={} steps={} source_map_lines={}",
                exp.import_lock.len(),
                exp.derivation.instantiations.len(),
                exp.derivation.steps.len(),
                exp.source_map.len()
            );
            if !exp.obligations.env_assumptions.is_empty() {
                println!("Assumptions:");
                for a in &exp.obligations.env_assumptions {
                    println!("  - {a}");
                }
            }
            if !exp.obligations.exposed_choices.is_empty() {
                println!("ExposedChoices:");
                for c in &exp.obligations.exposed_choices {
                    println!("  - {c}");
                }
            }
            if let Some(out_s) = f.flag_str("--out-dir") {
                if expanded_all.len() == 1 {
                    println!("WrittenBundle:      {out_s}");
                } else {
                    println!("WrittenBundle:      {out_s}/{}", exp.name);
                }
            }
        }
    }
    Ok(())
}

fn cmd_emit_challenge(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--authored",
            "--stdlib-dir",
            "--bin",
            "--cost",
            "--out",
            "--canonical-out",
            "--derivation-out",
            "--behavior-tlv-out",
            "--deploy-tlv-out",
            "--min-n",
            "--max-n",
            "--root",
        ],
        &["--json"],
    )?;
    f.ensure_max_positionals(1, "emit-challenge")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let bin_arg = f.req_str("--bin")?;
    let cost_bound =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;

    if let Some(auth_arg) = f.flag_str("--authored") {
        if f.flag_str("--spec").is_some() || !f.positionals.is_empty() {
            return Err(
                "cannot combine --authored with --spec or positional <spec.wrela>".to_string(),
            );
        }
        let auth_path = Path::new(auth_arg);
        let authored_bytes = fs::read(auth_path)
            .map_err(|e| format!("failed to read authored spec {}: {e}", auth_path.display()))?;
        let defaults_bytes = read_defaults_bytes(&root)?;
        let default_stdlib = root.join("stdlib");
        let stdlib_dir_buf = f
            .flag_str("--stdlib-dir")
            .map(PathBuf::from)
            .or_else(|| default_stdlib.is_dir().then_some(default_stdlib));
        let opts = wrela_spec::authoring::ExpandOptions {
            stdlib_dir: stdlib_dir_buf.as_deref(),
            defaults_bytes: Some(&defaults_bytes),
            explicit_packages: std::collections::BTreeMap::new(),
        };
        let exp = wrela_spec::authoring::expand_authoring(&authored_bytes, &opts)
            .map_err(|e| format!("authored expansion failed for {}: {e}", auth_path.display()))?;
        let bundle = wrela_spec::canonical::parse_canonical(exp.canonical_source.as_bytes())
            .map_err(|e| format!("expanded canonical parse failed: {e}"))?;
        let allow_zkr = bundle
            .deploy
            .as_ref()
            .is_some_and(|d| d.target.eq_ignore_ascii_case("rv64ima_zkr"));
        let max_words = match bundle.deploy.as_ref() {
            Some(d) => max_program_words_for_target(&d.target).map_err(|e| e.to_string())?,
            None => wrela_admit::elf::MAX_PROGRAM_WORDS,
        };
        let (_, words) = read_program_file_for_limit(Path::new(bin_arg), allow_zkr, max_words)
            .map_err(|e| e.to_string())?;
        let (req_min, req_max) = bundle.behavior.size_range();
        let min_n = match f.flag_str("--min-n") {
            Some(s) => parse_u64_token(s)?,
            None => req_min,
        };
        let max_n = match f.flag_str("--max-n") {
            Some(s) => parse_u64_token(s)?,
            None => req_max,
        };
        let challenge_lean = exp
            .emit_authored_challenge_lean(&authored_bytes, &words, &cost_bound, min_n, max_n)
            .map_err(|e| format!("failed to emit authored Challenge.lean: {e}"))?;
        let ch_sha = sha256(challenge_lean.as_bytes());
        if let Some(out_p) = f.flag_str("--out") {
            fs::write(out_p, &challenge_lean)
                .map_err(|e| format!("failed to write --out '{out_p}': {e}"))?;
        }
        if let Some(canon_p) = f.flag_str("--canonical-out") {
            fs::write(canon_p, exp.canonical_source.as_bytes())
                .map_err(|e| format!("failed to write --canonical-out '{canon_p}': {e}"))?;
        }
        if let Some(deriv_p) = f.flag_str("--derivation-out") {
            fs::write(deriv_p, exp.derivation_json())
                .map_err(|e| format!("failed to write --derivation-out '{deriv_p}': {e}"))?;
        }
        if let Some(beh_p) = f.flag_str("--behavior-tlv-out") {
            fs::write(beh_p, &exp.behavior_tlv)
                .map_err(|e| format!("failed to write --behavior-tlv-out '{beh_p}': {e}"))?;
        }
        if let Some(dep_p) = f.flag_str("--deploy-tlv-out") {
            fs::write(dep_p, &exp.deploy_tlv)
                .map_err(|e| format!("failed to write --deploy-tlv-out '{dep_p}': {e}"))?;
        }
        let prov_json = JsonValue::object(vec![
            (
                "authored_sha256",
                JsonValue::Str(exp.derivation.authored_source_sha256.to_hex()),
            ),
            (
                "import_lock_digest",
                JsonValue::Str(exp.import_lock_digest().to_hex()),
            ),
            (
                "witness_digest",
                JsonValue::Str(exp.derivation.witness_digest.to_hex()),
            ),
        ]);
        if f.flag_bool("--json") {
            let mut fields = vec![
                ("name", JsonValue::from(exp.name.as_str())),
                ("kind", JsonValue::from(exp.kind)),
                ("spec_version", JsonValue::from(exp.spec_version)),
                (
                    "source_authority",
                    JsonValue::from(wrela_admit::canon_roundtrip::AUTHORED_CERTIFIED_AUTHORITY),
                ),
                ("authored_certified", JsonValue::Bool(true)),
                ("checker_version", JsonValue::Uint(exp.checker_version)),
                ("tlv_version", JsonValue::Uint(exp.tlv_version)),
                ("behavior_id", JsonValue::Str(exp.behavior_id.to_hex())),
                ("deploy_id", JsonValue::Str(exp.deploy_id.to_hex())),
                ("provenance", prov_json),
                ("min_n", JsonValue::Uint(min_n)),
                ("max_n", JsonValue::Uint(max_n)),
                ("challenge_sha256", JsonValue::Str(ch_sha.to_hex())),
                ("challenge_lean", JsonValue::Str(challenge_lean)),
            ];
            if let Some(out_p) = f.flag_str("--out") {
                fields.push(("out_path", JsonValue::from(out_p)));
            }
            println!("{}", JsonValue::object(fields).to_pretty_string());
        } else if let Some(out_p) = f.flag_str("--out") {
            println!(
                "Emitted authored Challenge.lean to {out_p} (spec={}, source_authority=authored_certified, BehaviorId={}, DeployId={}, witness_digest={})",
                exp.name, exp.behavior_id, exp.deploy_id, exp.derivation.witness_digest
            );
        } else {
            print!("{challenge_lean}");
        }
        return Ok(());
    }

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
                "usage: wrela emit-challenge (--spec <spec.wrela> | --authored <spec.wrela>) --bin <prog.bin> --cost <bound> [--out <Challenge.lean>] [--min-n <u64>] [--max-n <u64>] [--root <dir>] [--json]"
                    .to_string(),
            );
        }
    };
    let spec_path = Path::new(spec_arg);
    let raw_spec = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;

    if !wrela_spec::canonical::is_canonical_source(&raw_spec) {
        return Err(format!(
            "spec {} is not a canonical specification (use `--authored` for authored syntax or `wrela expand` first)",
            spec_path.display()
        ));
    }
    let defaults_bytes = read_defaults_bytes(&root)?;
    let checked = wrela_spec::canonical::check_canonical_bytes(&raw_spec, &defaults_bytes, &[])
        .map_err(|e| format!("canonical check failed for {}: {e}", spec_path.display()))?;
    let allow_zkr = checked
        .bundle
        .deploy
        .as_ref()
        .is_some_and(|d| d.target.eq_ignore_ascii_case("rv64ima_zkr"));
    let max_words = match checked.bundle.deploy.as_ref() {
        Some(d) => max_program_words_for_target(&d.target).map_err(|e| e.to_string())?,
        None => wrela_admit::elf::MAX_PROGRAM_WORDS,
    };
    let (_, words) = read_program_file_for_limit(Path::new(bin_arg), allow_zkr, max_words)
        .map_err(|e| e.to_string())?;
    let min_n = match f.flag_str("--min-n") {
        Some(s) => parse_u64_token(s)?,
        None => checked.min_n,
    };
    let max_n = match f.flag_str("--max-n") {
        Some(s) => parse_u64_token(s)?,
        None => checked.max_n,
    };
    if min_n > max_n {
        return Err(format!(
            "invalid size range for canonical spec '{}': --min-n ({min_n}) > --max-n ({max_n})",
            checked.name()
        ));
    }
    if min_n > checked.min_n || max_n < checked.max_n {
        return Err(format!(
            "canonical size range ({min_n}..={max_n}) does not cover required behavior size range ({}..={}) for '{}'",
            checked.min_n,
            checked.max_n,
            checked.name()
        ));
    }
    let challenge_lean = checked
        .emit_challenge_lean(&words, &cost_bound, min_n, max_n)
        .map_err(|e| format!("failed to emit canonical Challenge.lean: {e}"))?;
    let ch_sha = sha256(challenge_lean.as_bytes());
    if let Some(out_p) = f.flag_str("--out") {
        fs::write(out_p, &challenge_lean)
            .map_err(|e| format!("failed to write --out '{out_p}': {e}"))?;
    }
    if let Some(beh_p) = f.flag_str("--behavior-tlv-out") {
        fs::write(beh_p, &checked.behavior_tlv)
            .map_err(|e| format!("failed to write --behavior-tlv-out '{beh_p}': {e}"))?;
    }
    if let Some(dep_p) = f.flag_str("--deploy-tlv-out") {
        fs::write(dep_p, &checked.deploy_tlv)
            .map_err(|e| format!("failed to write --deploy-tlv-out '{dep_p}': {e}"))?;
    }
    if f.flag_bool("--json") {
        let mut fields = vec![
            ("name", JsonValue::from(checked.name())),
            ("kind", JsonValue::from(checked.kind_str())),
            ("spec_version", JsonValue::from(checked.spec_version)),
            (
                "source_authority",
                JsonValue::from(checked.source_authority),
            ),
            ("checker_version", JsonValue::Uint(checked.checker_version)),
            ("tlv_version", JsonValue::Uint(checked.tlv_version)),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
            ("min_n", JsonValue::Uint(min_n)),
            ("max_n", JsonValue::Uint(max_n)),
            ("challenge_sha256", JsonValue::Str(ch_sha.to_hex())),
            ("challenge_lean", JsonValue::Str(challenge_lean)),
        ];
        if let Some(out_p) = f.flag_str("--out") {
            fields.push(("out_path", JsonValue::from(out_p)));
        }
        println!("{}", JsonValue::object(fields).to_pretty_string());
    } else if let Some(out_p) = f.flag_str("--out") {
        println!(
            "Emitted canonical Challenge.lean to {out_p} (spec={}, source_authority={}, checker_version={}, BehaviorId={}, DeployId={})",
            checked.name(),
            checked.source_authority,
            checked.checker_version,
            checked.behavior_id,
            checked.deploy_id
        );
    } else {
        print!("{challenge_lean}");
    }
    Ok(())
}

fn cmd_kernel_id(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--root"], &["--json"])?;
    f.ensure_no_positionals("kernel-id")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let identity = compute_core_kernel_identity(&root).map_err(|e| e.to_string())?;
    let runtime_id = runtime_identity_digest(&root).ok();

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
            ("domain", JsonValue::from(KERNEL_ID_DOMAIN)),
            (
                "core_kernel_id",
                JsonValue::Str(identity.core_kernel_id.to_hex()),
            ),
            (
                "kernel_id",
                JsonValue::Str(identity.core_kernel_id.to_hex()),
            ),
            (
                "empty_target_cone_id",
                JsonValue::Str(TargetConeId::empty().to_hex()),
            ),
            (
                "runtime_id",
                match runtime_id {
                    Some(rid) => JsonValue::Str(rid.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "excluded_policy_path",
                JsonValue::from(EXCLUDED_POLICY_PATH),
            ),
            (
                "excluded_non_tcb_paths",
                JsonValue::Array(
                    EXCLUDED_NON_TCB_PATHS
                        .iter()
                        .map(|&p| JsonValue::from(p))
                        .collect(),
                ),
            ),
            (
                "excluded_non_tcb_prefixes",
                JsonValue::Array(
                    EXCLUDED_NON_TCB_PREFIXES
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
        println!("{}", identity.core_kernel_id);
    }
    Ok(())
}

fn resolve_pinned_tool_path(
    tool: &str,
    lean_tools: Option<&crate::admit_exec::ResolvedLeanTools>,
) -> Option<PathBuf> {
    let candidate = match tool {
        "lean" => lean_tools
            .and_then(|e| e.lean.clone())
            .filter(|p| p.is_file())
            .or_else(|| find_on_path("lean")),
        "lake" => lean_tools
            .and_then(|e| e.lake.clone())
            .filter(|p| p.is_file())
            .or_else(|| find_on_path("lake")),
        "leanexport" => lean_tools
            .and_then(|e| e.leanexport.clone())
            .filter(|p| p.is_file())
            .or_else(|| find_on_path("leanexport")),
        "zstd" => find_zstd_bin().ok().or_else(|| find_on_path("zstd")),
        other => find_on_path(other),
    }?;
    Some(fs::canonicalize(&candidate).unwrap_or(candidate))
}

fn sha256_file_hex(path: &Path) -> Option<String> {
    let bytes = fs::read(path).ok()?;
    Some(sha256(&bytes).to_hex())
}

fn cmd_capabilities(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas", "--root"], &["--warm-cache", "--json"])?;
    f.ensure_no_positionals("capabilities")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));

    let lean_tools = resolve_lean_tools_via_admit(&root).ok();
    let tools = [
        "qemu-riscv64",
        "bwrap",
        "lake",
        "lean",
        "leanexport",
        "zstd",
    ];
    let mut tool_entries: Vec<(String, JsonValue)> = Vec::with_capacity(tools.len());
    let mut tool_digest_entries: Vec<(String, JsonValue)> = Vec::with_capacity(tools.len());
    for &t in &tools {
        let resolved = resolve_pinned_tool_path(t, lean_tools.as_ref());
        let digest = resolved.as_deref().and_then(sha256_file_hex);
        tool_entries.push((
            t.to_string(),
            match &resolved {
                Some(p) => JsonValue::Str(p.display().to_string()),
                None => JsonValue::Null,
            },
        ));
        tool_digest_entries.push((
            t.to_string(),
            match digest {
                Some(h) => JsonValue::Str(h),
                None => JsonValue::Null,
            },
        ));
    }

    let kid_res = core_kernel_identity_digest(&root);
    let runtime_res = runtime_identity_digest(&root);
    if f.flag_bool("--warm-cache") {
        let _ = kid_res
            .as_ref()
            .map_err(|e| format!("cannot warm .olean cache without valid core_kernel_id: {e}"))?;
        sync_oleans_via_admit(&root, "core")?;
    }

    let stage2_compiler = cas.read_head(&HeadSlot::Compiler).ok().flatten();
    let prooflib_head = cas.read_verified_prooflib().ok().flatten();
    let spec_stdlib_head = cas.read_verified_spec_stdlib().ok().flatten();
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
                "core_kernel_id",
                match &kid_res {
                    Ok(k) => JsonValue::Str(k.to_hex()),
                    Err(e) => JsonValue::Str(format!("unavailable: {e}")),
                },
            ),
            (
                "kernel_id",
                match &kid_res {
                    Ok(k) => JsonValue::Str(k.to_hex()),
                    Err(e) => JsonValue::Str(format!("unavailable: {e}")),
                },
            ),
            (
                "runtime_id",
                match &runtime_res {
                    Ok(r) => JsonValue::Str(r.to_hex()),
                    Err(e) => JsonValue::Str(format!("unavailable: {e}")),
                },
            ),
            ("tools", JsonValue::Object(tool_entries)),
            ("tool_digests", JsonValue::Object(tool_digest_entries)),
            ("base_cone_cache", JsonValue::Null),
            (
                "stage2_verified_compiler_record",
                match &stage2_compiler {
                    Some(h) => JsonValue::Str(h.record_digest.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            (
                "verified_prooflib",
                match &prooflib_head {
                    Some(rec) => rec.manifest.to_json(),
                    None => JsonValue::Null,
                },
            ),
            (
                "verified_spec_stdlib",
                match &spec_stdlib_head {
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
        for ((name, val), (_, dig)) in tool_entries.iter().zip(tool_digest_entries.iter()) {
            let status = val.as_str().unwrap_or("MISSING");
            let sha_note = dig
                .as_str()
                .map(|h| format!(" (sha256:{}..)", &h[..12.min(h.len())]))
                .unwrap_or_default();
            println!("  {name:<14} {status}{sha_note}");
        }
        println!(
            "Stage-2 verified compiler:   {}",
            stage2_compiler
                .map(|h| h.record_digest.to_hex())
                .unwrap_or_else(|| "none".to_string())
        );
        println!(
            "Verified prooflib:           {}",
            prooflib_head
                .map(|rec| rec
                    .manifest
                    .modules
                    .iter()
                    .map(|m| m.module_name.as_str())
                    .collect::<Vec<_>>()
                    .join(", "))
                .unwrap_or_else(|| "none".to_string())
        );
        println!(
            "Verified spec stdlib:        {}",
            spec_stdlib_head
                .map(|rec| rec
                    .manifest
                    .packages
                    .iter()
                    .map(|p| p.package_name.as_str())
                    .collect::<Vec<_>>()
                    .join(", "))
                .unwrap_or_else(|| "none".to_string())
        );
        println!("Verified K1 checkers:        {}", checkers.len());
    }
    Ok(())
}

pub struct LoadedStdlib {
    pub mounts: Vec<StdlibMount>,
    pub const_names: Vec<String>,
    pub target_modules: Vec<String>,
    pub digest: Option<Digest>,
    pub out_of_band_blob: Option<Vec<u8>>,
    _olean_dir: Option<TempDirGuard>,
}

pub fn load_stdlib_modules_for_proof(
    stdlib_flag: Option<&str>,
    cas: &CasStore,
    root: &Path,
    kernel_id: CoreKernelId,
) -> Result<LoadedStdlib, String> {
    if let Some(p) = stdlib_flag {
        let modules = collect_stdlib_sources(Path::new(p)).map_err(|e| e.to_string())?;
        if modules.is_empty() {
            return Err(format!("no .lean stdlib modules found at '{p}'"));
        }

        let cas_prooflib = match cas.verify_verified_prooflib(kernel_id, Some(root)) {
            Ok(v) => v,
            Err(CasError::CoreKernelIdMismatch { .. } | CasError::TargetConeIdMismatch { .. }) => {
                None
            }
            Err(e) => return Err(e.to_string()),
        };
        if let Some(rec) = cas_prooflib
            && rec.modules.len() == modules.len()
            && rec
                .modules
                .iter()
                .zip(modules.iter())
                .all(|(vm, (name, bytes))| {
                    vm.entry.module_name == *name
                        && vm.entry.source_digest == to_admit_digest(sha256(bytes))
                })
        {
            let (mounts, dir) = materialize_verified_prooflib_mounts(&rec)?;
            let const_names = rec.manifest.all_const_names();
            return Ok(LoadedStdlib {
                mounts,
                const_names,
                target_modules: rec.target_modules,
                digest: Some(to_spec_digest(rec.receipt_id)),
                out_of_band_blob: None,
                _olean_dir: Some(dir),
            });
        }

        let dir = TempDirGuard::create("oob_prooflib")?;
        let mut mounts = Vec::with_capacity(modules.len());
        let mut combined = Vec::new();
        let mut all_const_names = Vec::new();
        let mut target_mods = BTreeSet::new();
        for (name, bytes) in &modules {
            let lib_src = std::str::from_utf8(bytes)
                .map_err(|e| format!("--prooflib module '{name}' is not valid UTF-8: {e}"))?;
            let art = verify_stdlib_via_admit(root, name, lib_src, &mounts).map_err(|e| {
                format!("6-kernel paranoid verification failed for --prooflib '{name}': {e}")
            })?;
            let olean_path = dir.path().join(format!("{name}.olean"));
            fs::write(&olean_path, &art.olean_bytes)
                .map_err(|e| format!("failed to write verified --prooflib .olean '{name}': {e}"))?;
            mounts.push(StdlibMount::from_olean_with_source(
                name,
                olean_path,
                bytes.clone(),
            ));
            all_const_names.extend(art.const_names);
            target_mods.extend(art.target_modules);
            combined.extend_from_slice(name.as_bytes());
            combined.push(0);
            combined.extend_from_slice(bytes);
        }
        let d = sha256(&combined);
        return Ok(LoadedStdlib {
            mounts,
            const_names: all_const_names,
            target_modules: target_mods.into_iter().collect(),
            digest: Some(d),
            out_of_band_blob: Some(combined),
            _olean_dir: Some(dir),
        });
    }

    let active_verified = match cas.verify_verified_prooflib(kernel_id, Some(root)) {
        Ok(v) => v,
        Err(CasError::CoreKernelIdMismatch { .. } | CasError::TargetConeIdMismatch { .. }) => None,
        Err(e) => return Err(e.to_string()),
    };
    if let Some(rec) = active_verified {
        let (mounts, dir) = materialize_verified_prooflib_mounts(&rec)?;
        let const_names = rec.manifest.all_const_names();
        return Ok(LoadedStdlib {
            mounts,
            const_names,
            target_modules: rec.target_modules,
            digest: Some(to_spec_digest(rec.receipt_id)),
            out_of_band_blob: None,
            _olean_dir: Some(dir),
        });
    }
    Ok(LoadedStdlib {
        mounts: Vec::new(),
        const_names: Vec::new(),
        target_modules: Vec::new(),
        digest: None,
        out_of_band_blob: None,
        _olean_dir: None,
    })
}

pub struct AdmitResult {
    pub receipt_id: Digest,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
}

pub fn resolve_composition_style(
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

pub fn resolve_composition_style_for_checked(
    checked: &CheckedSpec,
    requested: Option<CompositionStyle>,
) -> Result<CompositionStyle, String> {
    if let Some(ref v3) = checked.lowered_spec {
        match v3 {
            LoweredExtendedSpec::Compose(_) => match requested {
                None => Ok(CompositionStyle::Fused),
                Some(CompositionStyle::Modular) => Ok(CompositionStyle::Modular),
                Some(CompositionStyle::Fused) => Ok(CompositionStyle::Fused),
                Some(CompositionStyle::Standalone) => Err(format!(
                    "--composition-style 'standalone' is invalid for `compose` specification '{}'; use 'modular' or 'fused'",
                    checked.name()
                )),
            },
            _ => match requested {
                None | Some(CompositionStyle::Standalone) => Ok(CompositionStyle::Standalone),
                Some(other) => Err(format!(
                    "--composition-style '{}' is only valid for `compose` specifications; '{}' requires 'standalone'",
                    other.as_str(),
                    checked.name()
                )),
            },
        }
    } else {
        resolve_composition_style(&checked.lowered, requested)
    }
}

fn cmd_admit(args: &[String]) -> Result<(), String> {
    let _ = admit_internal(args, false)?;
    Ok(())
}

pub fn admit_internal(args: &[String], quiet: bool) -> Result<AdmitResult, String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--authored",
            "--authored-spec",
            "--derivation",
            "--stdlib-dir",
            "--import-src",
            "--bin",
            "--target",
            "--cost",
            "--challenge-lean",
            "--solution-lean",
            "--solution-export",
            "--composition-style",
            "--plan-kind",
            "--worker-min",
            "--worker-max",
            "--component-receipt",
            "--component-role",
            "--shared-pages",
            "--prooflib",
            "--stdlib",
            "--cas",
            "--root",
        ],
        &["--canonical-only", "--promote", "--strict-5d", "--json"],
    )?;
    f.ensure_no_positionals("admit")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;

    let requested_style = match f.flag_str("--composition-style") {
        Some(raw) => Some(CompositionStyle::parse(raw)?),
        None => None,
    };

    if f.flag_str("--authored").is_some() && f.flag_str("--authored-spec").is_some() {
        return Err("specify at most one of --authored or --authored-spec, not both".to_string());
    }
    let authored_arg = f
        .flag_str("--authored")
        .or_else(|| f.flag_str("--authored-spec"));
    let derivation_arg = f.flag_str("--derivation");
    match (authored_arg, derivation_arg) {
        (Some(_), None) => {
            return Err(
                "omitted derivation: authored admission requires --derivation <derivation.json> (fail-closed; no silent fallback to canonical_only)".to_string(),
            );
        }
        (None, Some(_)) => {
            return Err(
                "--derivation requires --authored <authored.wrela> (fail-closed)".to_string(),
            );
        }
        _ => {}
    }

    if f.flag_str("--solution-lean").is_some() && f.flag_str("--solution-export").is_some() {
        return Err(
            "specify exactly one of --solution-lean or --solution-export, not both".to_string(),
        );
    }
    if f.flag_str("--solution-lean").is_none() && f.flag_str("--solution-export").is_none() {
        return Err(
            "must specify either --solution-lean <file> or --solution-export <file>".to_string(),
        );
    }

    if let (Some(auth_arg), Some(deriv_arg)) = (authored_arg, derivation_arg) {
        if f.flag_bool("--canonical-only") {
            return Err(
                "cannot combine --canonical-only with --authored / --derivation".to_string(),
            );
        }
        let auth_path = Path::new(auth_arg);
        let authored_bytes = fs::read(auth_path)
            .map_err(|e| format!("failed to read authored spec {}: {e}", auth_path.display()))?;
        let defaults_bytes = read_defaults_bytes(&root)?;
        let default_stdlib = root.join("stdlib");
        let stdlib_dir_buf = f
            .flag_str("--stdlib-dir")
            .map(PathBuf::from)
            .or_else(|| default_stdlib.is_dir().then_some(default_stdlib));
        let mut explicit_packages = std::collections::BTreeMap::new();
        for item in f.flag_strs("--import-src") {
            let (pkg, p_str) = item.split_once('=').ok_or_else(|| {
                format!("invalid --import-src '{item}' (expected '<pkg>=<file>')")
            })?;
            let raw = fs::read(p_str)
                .map_err(|e| format!("failed to read --import-src '{pkg}={p_str}': {e}"))?;
            explicit_packages.insert(
                pkg.to_string(),
                wrela_spec::authoring::InMemoryPackage {
                    package_name: pkg.to_string(),
                    version: "1.0.0".into(),
                    source_bytes: raw,
                    deps: Vec::new(),
                },
            );
        }
        let opts = wrela_spec::authoring::ExpandOptions {
            stdlib_dir: stdlib_dir_buf.as_deref(),
            defaults_bytes: Some(&defaults_bytes),
            explicit_packages,
        };
        let exp = wrela_spec::authoring::expand_authoring(&authored_bytes, &opts)
            .map_err(|e| format!("authored expansion failed for {}: {e}", auth_path.display()))?;
        let bundle = wrela_spec::canonical::parse_canonical(exp.canonical_source.as_bytes())
            .map_err(|e| format!("expanded canonical parse failed: {e}"))?;
        if bundle.deploy.is_none() {
            return Err(format!(
                "authored spec '{}' requires a `deploy {{ ... }}` block for RV64 admission",
                exp.name
            ));
        }
        let composition_style = match (&bundle.behavior, requested_style) {
            (wrela_spec::canonical::CanonBehavior::Compose(_), None) => CompositionStyle::Fused,
            (wrela_spec::canonical::CanonBehavior::Compose(_), Some(s))
                if s != CompositionStyle::Standalone =>
            {
                s
            }
            (_, None | Some(CompositionStyle::Standalone)) => CompositionStyle::Standalone,
            (_, Some(other)) => {
                return Err(format!(
                    "--composition-style '{}' is invalid for authored {} spec '{}'",
                    other.as_str(),
                    exp.kind,
                    exp.name
                ));
            }
        };
        let allow_zkr = bundle
            .deploy
            .as_ref()
            .is_some_and(|d| d.target.eq_ignore_ascii_case("rv64ima_zkr"));
        let max_words = match bundle.deploy.as_ref() {
            Some(d) => max_program_words_for_target(&d.target).map_err(|e| e.to_string())?,
            None => wrela_admit::elf::MAX_PROGRAM_WORDS,
        };
        let bin_arg = f.req_str("--bin")?;
        let (_, words) = read_program_file_for_limit(Path::new(bin_arg), allow_zkr, max_words)
            .map_err(|e| e.to_string())?;
        let cost_bound =
            CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
        let (min_n, rep_n) = bundle.behavior.size_range();
        let challenge_lean = exp
            .emit_authored_challenge_lean(&authored_bytes, &words, &cost_bound, min_n, rep_n)
            .map_err(|e| format!("failed to emit authored Challenge.lean: {e}"))?;

        let tmp = TempDirGuard::create("cli_admit_authored")?;
        let ch_path = tmp.path().join("Challenge.lean");
        fs::write(&ch_path, &challenge_lean)
            .map_err(|e| format!("failed to write staged Challenge.lean: {e}"))?;
        let canon_path = if let Some(sp) = f.flag_str("--spec") {
            PathBuf::from(sp)
        } else {
            let p = tmp.path().join("canonical.wrela");
            fs::write(&p, exp.canonical_source.as_bytes())
                .map_err(|e| format!("failed to write staged canonical.wrela: {e}"))?;
            p
        };
        let beh_path = tmp.path().join("behavior.tlv");
        let dep_path = tmp.path().join("deploy.tlv");
        fs::write(&beh_path, &exp.behavior_tlv)
            .map_err(|e| format!("failed to stage behavior.tlv: {e}"))?;
        fs::write(&dep_path, &exp.deploy_tlv)
            .map_err(|e| format!("failed to stage deploy.tlv: {e}"))?;

        if f.flag_str("--prooflib").is_some() && f.flag_str("--stdlib").is_some() {
            return Err("specify at most one of --prooflib or --stdlib, not both".to_string());
        }
        let prooflib_arg = f.flag_str("--prooflib").or_else(|| f.flag_str("--stdlib"));
        let loaded_stdlib = load_stdlib_modules_for_proof(prooflib_arg, &cas, &root, kernel_id)?;

        let mut admit_args = vec![
            "admit".to_string(),
            "--spec".to_string(),
            canon_path.display().to_string(),
            "--authored-spec".to_string(),
            auth_arg.to_string(),
            "--derivation".to_string(),
            deriv_arg.to_string(),
            "--behavior-tlv".to_string(),
            beh_path.display().to_string(),
            "--deploy-tlv".to_string(),
            dep_path.display().to_string(),
            "--bin".to_string(),
            bin_arg.to_string(),
            "--cost".to_string(),
            cost_bound.to_csv(),
            "--behavior-id".to_string(),
            exp.behavior_id.to_hex(),
            "--deploy-id".to_string(),
            exp.deploy_id.to_hex(),
            "--min-n".to_string(),
            min_n.to_string(),
            "--rep-n".to_string(),
            rep_n.to_string(),
            "--composition-style".to_string(),
            composition_style.as_str().to_string(),
            "--challenge-lean".to_string(),
            ch_path.display().to_string(),
            "--cas".to_string(),
            cas.root().display().to_string(),
            "--root".to_string(),
            root.display().to_string(),
            "--json".to_string(),
        ];
        for (idx, (pkg, raw)) in exp.import_pins.iter().enumerate() {
            let pp = tmp.path().join(format!("import_pin_{idx}.wrela"));
            fs::write(&pp, raw).map_err(|e| format!("failed to stage import pin '{pkg}': {e}"))?;
            admit_args.push("--import-src".to_string());
            admit_args.push(format!("{pkg}={}", pp.display()));
        }
        if let Some(t) = f.flag_str("--target") {
            admit_args.push("--target".to_string());
            admit_args.push(t.to_string());
        }
        if allow_zkr {
            admit_args.push("--allow-zkr".to_string());
        }
        if f.flag_bool("--promote") {
            admit_args.push("--promote".to_string());
        }
        if f.flag_bool("--strict-5d") {
            admit_args.push("--strict-5d".to_string());
        }
        if let Some(p) = f.flag_str("--solution-lean") {
            admit_args.push("--solution-lean".to_string());
            admit_args.push(p.to_string());
        }
        if let Some(p) = f.flag_str("--solution-export") {
            admit_args.push("--solution-export".to_string());
            admit_args.push(p.to_string());
        }
        push_stdlib_mount_args(
            &mut admit_args,
            tmp.path(),
            "prooflib",
            &loaded_stdlib.mounts,
        )?;
        if let Some(d) = loaded_stdlib.digest {
            admit_args.push("--prooflib-digest".to_string());
            admit_args.push(d.to_hex());
        }
        if let Some(ref oob) = loaded_stdlib.out_of_band_blob {
            let oob_path = tmp.path().join("prooflib_oob.bin");
            fs::write(&oob_path, oob)
                .map_err(|e| format!("failed to write prooflib OOB blob: {e}"))?;
            admit_args.push("--prooflib-oob-blob".to_string());
            admit_args.push(oob_path.display().to_string());
        }
        for cn in &loaded_stdlib.const_names {
            admit_args.push("--prooflib-const-name".to_string());
            admit_args.push(cn.clone());
        }
        for tm in &loaded_stdlib.target_modules {
            admit_args.push("--prooflib-target-module".to_string());
            admit_args.push(tm.clone());
        }

        let out = run_wrela_admit_json(&admit_args)?;
        let receipt_id = Digest::from_hex(out.req_str("receipt_id")?)
            .map_err(|e| format!("invalid receipt_id from wrela-admit: {e}"))?;

        if !quiet {
            if f.flag_bool("--json") {
                println!("{}", out.to_pretty_string());
            } else {
                let v = out.req_object("verdict")?;
                let sa = out
                    .get("source_authority")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("authored_certified");
                println!(
                    "Admitted authored receipt {} for {} ({}/{} kernels, source_authority={}, checker_version={})",
                    receipt_id,
                    exp.name,
                    v.req_u64("kernels_ok")?,
                    v.req_u64("kernels_total")?,
                    sa,
                    exp.checker_version,
                );
                if let Some(prov) = out.get("provenance") {
                    println!(
                        "Provenance: authored_sha256={} import_lock_digest={} witness_digest={}",
                        prov.get("authored_sha256")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("-"),
                        prov.get("import_lock_digest")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("-"),
                        prov.get("witness_digest")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("-"),
                    );
                }
                if let Some(rec) = out.get("promoted_head_record").and_then(JsonValue::as_str) {
                    println!("Active verified head updated: {rec}");
                }
            }
        }
        return Ok(AdmitResult {
            receipt_id,
            behavior_id: exp.behavior_id,
            deploy_id: exp.deploy_id,
        });
    }

    let spec_arg = f.req_str("--spec")?;
    let spec_path = Path::new(spec_arg);
    let raw_spec = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    if wrela_spec::authoring::is_authoring_source(&raw_spec) {
        return Err(format!(
            "authored spec '{}' cannot be admitted without a certified derivation witness: pass `--authored {} --derivation <derivation.json>` (or expand via `wrela expand` and explicitly submit the normalized canonical file)",
            spec_path.display(),
            spec_path.display()
        ));
    }
    if !wrela_spec::canonical::is_canonical_source(&raw_spec) {
        return Err(format!(
            "spec '{}' is not a canonical Wrela specification (must begin with `canonical`; use `--authored <file> --derivation <derivation.json>` for authored syntax)",
            spec_path.display()
        ));
    }
    let defaults_bytes = read_defaults_bytes(&root)?;
    let checked = wrela_spec::canonical::check_canonical_bytes(&raw_spec, &defaults_bytes, &[])
        .map_err(|e| format!("canonical check failed for {}: {e}", spec_path.display()))?;
    if checked.bundle.deploy.is_none() {
        return Err(format!(
            "canonical spec '{}' requires a `deploy {{ ... }}` block for RV64 admission",
            checked.name()
        ));
    }
    let composition_style = match (&checked.bundle.behavior, requested_style) {
        (wrela_spec::canonical::CanonBehavior::Compose(_), None) => CompositionStyle::Fused,
        (wrela_spec::canonical::CanonBehavior::Compose(_), Some(s))
            if s != CompositionStyle::Standalone =>
        {
            s
        }
        (_, None | Some(CompositionStyle::Standalone)) => CompositionStyle::Standalone,
        (_, Some(other)) => {
            return Err(format!(
                "--composition-style '{}' is invalid for canonical {} spec '{}'",
                other.as_str(),
                checked.kind_str(),
                checked.name()
            ));
        }
    };
    let dep_target = checked
        .bundle
        .deploy
        .as_ref()
        .map(|d| d.target.as_str())
        .unwrap_or("rv64im");
    if let Some(req_target) = f.flag_str("--target")
        && req_target.trim() != dep_target
    {
        return Err(format!(
            "--target '{}' does not match canonical deploy target '{dep_target}' (fail-closed)",
            req_target.trim()
        ));
    }
    let target_desc = wrela_admit::cas::TargetDescriptor::for_registered_target(dep_target)?;
    let allow_zkr = target_desc.allows_zkr();
    let bin_arg = f.req_str("--bin")?;
    let cost_bound =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    let (min_n, rep_n) = (checked.min_n, checked.max_n);
    let tmp = TempDirGuard::create("cli_admit")?;
    let ch_path = if target_desc.is_wasm() {
        let bin_bytes = fs::read(bin_arg)
            .map_err(|e| format!("failed to read Wasm module '{bin_arg}': {e}"))?;
        let _ = target_desc.validate_raw_artifact(&bin_bytes)?;
        if let Some(ch_arg) = f.flag_str("--challenge-lean") {
            PathBuf::from(ch_arg)
        } else {
            let bin_sha = wrela_admit::sha256::sha256(&bin_bytes);
            let default_fuel = cost_bound.eval(rep_n).total().saturating_mul(2).max(32);
            let challenge_lean = checked
                .emit_wasm_challenge_lean(
                    &bin_bytes,
                    bin_sha.as_bytes(),
                    &cost_bound,
                    min_n,
                    rep_n,
                    default_fuel,
                )
                .map_err(|e| format!("failed to emit canonical Wasm Challenge.lean: {e}"))?;
            let p = tmp.path().join("Challenge.lean");
            fs::write(&p, &challenge_lean)
                .map_err(|e| format!("failed to write staged Wasm Challenge.lean: {e}"))?;
            p
        }
    } else {
        let max_words = max_program_words_for_target(dep_target).map_err(|e| e.to_string())?;
        let (_, words) = read_program_file_for_limit(Path::new(bin_arg), allow_zkr, max_words)
            .map_err(|e| e.to_string())?;
        let challenge_lean = if let Some(ch_arg) = f.flag_str("--challenge-lean") {
            fs::read_to_string(ch_arg)
                .map_err(|e| format!("failed to read --challenge-lean '{ch_arg}': {e}"))?
        } else {
            checked
                .emit_challenge_lean(&words, &cost_bound, min_n, rep_n)
                .map_err(|e| format!("failed to emit canonical Challenge.lean: {e}"))?
        };
        let p = tmp.path().join("Challenge.lean");
        fs::write(&p, &challenge_lean)
            .map_err(|e| format!("failed to write staged Challenge.lean: {e}"))?;
        p
    };

    if f.flag_str("--prooflib").is_some() && f.flag_str("--stdlib").is_some() {
        return Err("specify at most one of --prooflib or --stdlib, not both".to_string());
    }
    let prooflib_arg = f.flag_str("--prooflib").or_else(|| f.flag_str("--stdlib"));
    let loaded_stdlib = load_stdlib_modules_for_proof(prooflib_arg, &cas, &root, kernel_id)?;

    let mut admit_args = vec![
        "admit".to_string(),
        "--spec".to_string(),
        spec_arg.to_string(),
        "--bin".to_string(),
        bin_arg.to_string(),
        "--cost".to_string(),
        cost_bound.to_csv(),
        "--behavior-id".to_string(),
        checked.behavior_id.to_hex(),
        "--deploy-id".to_string(),
        checked.deploy_id.to_hex(),
        "--min-n".to_string(),
        min_n.to_string(),
        "--rep-n".to_string(),
        rep_n.to_string(),
        "--composition-style".to_string(),
        composition_style.as_str().to_string(),
        "--challenge-lean".to_string(),
        ch_path.display().to_string(),
        "--cas".to_string(),
        cas.root().display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    admit_exec::push_canonical_tlv_args(&mut admit_args, tmp.path(), &checked)?;
    if let Some(t) = f.flag_str("--target") {
        admit_args.push("--target".to_string());
        admit_args.push(t.to_string());
    }
    if let Some(pk) = f.flag_str("--plan-kind") {
        admit_args.push("--plan-kind".to_string());
        admit_args.push(pk.to_string());
    }
    if let Some(wm) = f.flag_str("--worker-min") {
        admit_args.push("--worker-min".to_string());
        admit_args.push(wm.to_string());
    }
    if let Some(wx) = f.flag_str("--worker-max") {
        admit_args.push("--worker-max".to_string());
        admit_args.push(wx.to_string());
    }
    if let Some(sp) = f.flag_str("--shared-pages") {
        admit_args.push("--shared-pages".to_string());
        admit_args.push(sp.to_string());
    }
    for cr in f.flag_strs("--component-receipt") {
        admit_args.push("--component-receipt".to_string());
        admit_args.push(cr.clone());
    }
    for role in f.flag_strs("--component-role") {
        admit_args.push("--component-role".to_string());
        admit_args.push(role.clone());
    }
    if allow_zkr {
        admit_args.push("--allow-zkr".to_string());
    }
    if f.flag_bool("--promote") {
        admit_args.push("--promote".to_string());
    }
    if f.flag_bool("--strict-5d") {
        admit_args.push("--strict-5d".to_string());
    }
    if let Some(p) = f.flag_str("--solution-lean") {
        admit_args.push("--solution-lean".to_string());
        admit_args.push(p.to_string());
    }
    if let Some(p) = f.flag_str("--solution-export") {
        admit_args.push("--solution-export".to_string());
        admit_args.push(p.to_string());
    }
    push_stdlib_mount_args(
        &mut admit_args,
        tmp.path(),
        "prooflib",
        &loaded_stdlib.mounts,
    )?;
    if let Some(d) = loaded_stdlib.digest {
        admit_args.push("--prooflib-digest".to_string());
        admit_args.push(d.to_hex());
    }
    if let Some(ref oob) = loaded_stdlib.out_of_band_blob {
        let oob_path = tmp.path().join("prooflib_oob.bin");
        fs::write(&oob_path, oob).map_err(|e| format!("failed to write prooflib OOB blob: {e}"))?;
        admit_args.push("--prooflib-oob-blob".to_string());
        admit_args.push(oob_path.display().to_string());
    }
    for cn in &loaded_stdlib.const_names {
        admit_args.push("--prooflib-const-name".to_string());
        admit_args.push(cn.clone());
    }
    for tm in &loaded_stdlib.target_modules {
        admit_args.push("--prooflib-target-module".to_string());
        admit_args.push(tm.clone());
    }

    let out = run_wrela_admit_json(&admit_args)?;
    let receipt_id = Digest::from_hex(out.req_str("receipt_id")?)
        .map_err(|e| format!("invalid receipt_id from wrela-admit: {e}"))?;

    if !quiet {
        if f.flag_bool("--json") {
            println!("{}", out.to_pretty_string());
        } else {
            let v = out.req_object("verdict")?;
            println!(
                "Admitted canonical receipt {} for {} ({}/{} kernels, source_authority={}, checker_version={})",
                receipt_id,
                checked.name(),
                v.req_u64("kernels_ok")?,
                v.req_u64("kernels_total")?,
                checked.source_authority,
                checked.checker_version,
            );
            if let Some(rec) = out.get("promoted_head_record").and_then(JsonValue::as_str) {
                println!("Active verified head updated: {rec}");
            }
        }
    }
    Ok(AdmitResult {
        receipt_id,
        behavior_id: checked.behavior_id,
        deploy_id: checked.deploy_id,
    })
}

fn validate_checker_cost_ceiling(cost_bound: &CostBound) -> Result<(), String> {
    validate_stage2_cost_ceiling(cost_bound, "checker")
}

fn cmd_admit_adapter(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--bin",
            "--solution-lean",
            "--solution-export",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    f.ensure_no_positionals("admit-adapter")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let mut admit_args = vec![
        "admit-adapter".to_string(),
        "--bin".to_string(),
        f.req_str("--bin")?.to_string(),
        "--cas".to_string(),
        cas.root().display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if let Some(p) = f.flag_str("--solution-lean") {
        admit_args.push("--solution-lean".to_string());
        admit_args.push(p.to_string());
    }
    if let Some(p) = f.flag_str("--solution-export") {
        admit_args.push("--solution-export".to_string());
        admit_args.push(p.to_string());
    }
    let out = run_wrela_admit_json(&admit_args)?;
    if f.flag_bool("--json") {
        println!("{}", out.to_pretty_string());
    } else {
        let v = out.req_object("verdict")?;
        println!(
            "Admitted fixed Wasm frame adapter {} (receipt {}, {}/{} kernels, target_cone_id={})",
            out.req_str("adapter_sha256")?,
            out.req_str("receipt_id")?,
            v.req_u64("kernels_ok")?,
            v.req_u64("kernels_total")?,
            out.req_str("target_cone_id")?,
        );
    }
    Ok(())
}

fn cmd_admit_checker(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--bin", "--cost", "--solution-lean", "--cas", "--root"],
        &["--json"],
    )?;
    f.ensure_no_positionals("admit-checker")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));

    let bin_arg = f.req_str("--bin")?;
    let _ = read_program_file(Path::new(bin_arg)).map_err(|e| e.to_string())?;
    let cost_bound =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    validate_checker_cost_ceiling(&cost_bound)?;
    let sol_arg = f.req_str("--solution-lean")?;

    let admit_args = vec![
        "admit-checker".to_string(),
        "--bin".to_string(),
        bin_arg.to_string(),
        "--cost".to_string(),
        cost_bound.to_csv(),
        "--solution-lean".to_string(),
        sol_arg.to_string(),
        "--cas".to_string(),
        cas.root().display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    let out = run_wrela_admit_json(&admit_args)?;

    if f.flag_bool("--json") {
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Admitted verified Stage-2 checker {} (receipt {}, record {})",
            out.req_str("checker_bin_digest")?,
            out.req_str("receipt_id")?,
            out.req_str("install_record_digest")?,
        );
    }
    Ok(())
}

fn cmd_promote(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--behavior",
            "--behavior-id",
            "--receipt",
            "--critic-eval",
            "--cas",
            "--root",
        ],
        &["--strict-5d", "--json"],
    )?;
    f.ensure_no_positionals("promote")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let behavior_id = if let Some(b) = f
        .flag_str("--behavior")
        .or_else(|| f.flag_str("--behavior-id"))
    {
        BehaviorId::from_hex(b).map_err(|e| format!("invalid --behavior digest: {e}"))?
    } else {
        resolve_spec_ids(Path::new(f.req_str("--spec")?), &root)?.1
    };
    let receipt_id = Digest::from_hex(f.req_str("--receipt")?)
        .map_err(|e| format!("invalid --receipt digest: {e}"))?;

    let critic_gate = match f.flag_str("--critic-eval") {
        Some(eval_path) => {
            let raw = fs::read_to_string(eval_path)
                .map_err(|e| format!("failed to read --critic-eval '{eval_path}': {e}"))?;
            let val = parse_json(&raw)
                .map_err(|e| format!("invalid JSON in --critic-eval '{eval_path}': {e}"))?;
            let report = evaluate_critic_eval_json(&val)?;
            if !report.accepted {
                let reason = report
                    .rejection_reason
                    .map(|r| format!("{r:?}"))
                    .unwrap_or_else(|| "statistical gate rejected".to_string());
                return Err(format!(
                    "statistical critic promotion gate rejected ({}): {}",
                    report.kind, reason
                ));
            }
            Some(report)
        }
        None => None,
    };

    let rec_digest = promote_via_admit(
        &root,
        cas.root(),
        to_admit_behavior_id(behavior_id),
        to_admit_digest(receipt_id),
        f.flag_bool("--strict-5d"),
    )?;

    if f.flag_bool("--json") {
        let mut fields = vec![
            ("behavior_id", JsonValue::Str(behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
        ];
        if let Some(ref report) = critic_gate {
            fields.push(("statistical_gate", report.detail_json.clone()));
        }
        let out = JsonValue::object(fields);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Promoted receipt {} to active verified head candidates/{} (record {}){}",
            receipt_id,
            behavior_id,
            rec_digest,
            match &critic_gate {
                Some(r) => format!(" [statistical gate '{}': accepted]", r.kind),
                None => String::new(),
            }
        );
    }
    Ok(())
}

fn cmd_select(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--behavior",
            "--behavior-id",
            "--spec",
            "--target",
            "--target-id",
            "--target-arch",
            "--isa-profile",
            "--mem-profile",
            "--guest-abi",
            "--obs-model",
            "--memory-mode",
            "--execution-plan-id",
            "--execution-plan-kind",
            "--max-budget",
            "--max-total-steps",
            "--max-mem-bytes",
            "--max-code-bytes",
            "--supported-features",
            "--receipt",
            "--cas",
            "--root",
        ],
        &["--no-shared-regions", "--no-simd128", "--json"],
    )?;
    f.ensure_no_positionals("select")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let behavior_id = if let Some(b) = f
        .flag_str("--behavior")
        .or_else(|| f.flag_str("--behavior-id"))
    {
        wrela_admit::sha256::BehaviorId::from_hex(b)
            .map_err(|e| format!("invalid --behavior digest: {e}"))?
    } else {
        to_admit_behavior_id(resolve_spec_ids(Path::new(f.req_str("--spec")?), &root)?.1)
    };

    let mut constraints = SelectionConstraints::default();
    if let Some(t) = f.flag_str("--target") {
        if let Ok(tid) = TargetId::from_hex(t) {
            constraints.target_id = Some(tid);
        } else {
            constraints.target_name = Some(t.to_string());
        }
    }
    if let Some(tid) = f.flag_str("--target-id") {
        constraints.target_id =
            Some(TargetId::from_hex(tid).map_err(|e| format!("invalid --target-id: {e}"))?);
    }
    constraints.target_arch = f.flag_str("--target-arch").map(ToOwned::to_owned);
    constraints.isa_profile = f.flag_str("--isa-profile").map(ToOwned::to_owned);
    constraints.mem_profile = f.flag_str("--mem-profile").map(ToOwned::to_owned);
    constraints.guest_abi = f.flag_str("--guest-abi").map(ToOwned::to_owned);
    constraints.obs_model = f.flag_str("--obs-model").map(ToOwned::to_owned);
    constraints.memory_mode = f.flag_str("--memory-mode").map(ToOwned::to_owned);
    if let Some(ep) = f.flag_str("--execution-plan-id") {
        constraints.execution_plan_id = Some(
            ExecutionPlanId::from_hex(ep)
                .map_err(|e| format!("invalid --execution-plan-id: {e}"))?,
        );
    }
    constraints.execution_plan_kind = f.flag_str("--execution-plan-kind").map(ToOwned::to_owned);
    if let Some(cb) = f.flag_str("--max-budget") {
        constraints.max_budget = Some(
            wrela_admit::cas::CostBound::parse(cb)
                .map_err(|e| format!("invalid --max-budget: {e}"))?,
        );
    }
    if let Some(ms) = f.flag_str("--max-total-steps") {
        constraints.max_total_steps = Some(parse_u64_token(ms)?);
    }
    if let Some(mm) = f.flag_str("--max-mem-bytes") {
        constraints.max_mem_bytes = Some(parse_u64_token(mm)?);
    }
    if let Some(mc) = f.flag_str("--max-code-bytes") {
        constraints.max_code_bytes = Some(parse_u64_token(mc)?);
    }
    if let Some(sf) = f.flag_str("--supported-features") {
        let set: std::collections::BTreeSet<String> = sf
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        constraints.supported_features = Some(set);
    }
    if let Some(r) = f.flag_str("--receipt") {
        constraints.pinned_receipt_id = Some(
            wrela_admit::sha256::Digest::from_hex(r)
                .map_err(|e| format!("invalid --receipt digest: {e}"))?,
        );
    }

    let host_caps = if f.flag_bool("--no-shared-regions") || f.flag_bool("--no-simd128") {
        let mut caps = wrela_admit::cas::HostCapabilities::rv64_and_wasm_default();
        if !f.flag_bool("--no-shared-regions") {
            caps.enable_shared_regions();
        }
        if f.flag_bool("--no-simd128") {
            caps.supported_features.remove("simd128");
            caps.supported_obs_models.remove("wasm_simd_step_obs");
        }
        Some(caps)
    } else {
        None
    };
    let sel = cas
        .select_candidate(
            behavior_id,
            &constraints,
            host_caps
                .as_ref()
                .map(|c| c as &dyn wrela_admit::cas::HostCapabilityProbe),
            kernel_id,
            Some(&root),
        )
        .map_err(|e| e.to_string())?;
    if f.flag_bool("--json") {
        println!("{}", sel.to_json().to_pretty_string());
    } else {
        println!(
            "Selected receipt {} for behavior {} (target={}/{}, mode={} [requested={}], plan={}, evaluated={}, compatible={}, rejected={}, {}us)",
            sel.selected.receipt_id,
            sel.behavior_id,
            sel.selected.isa_profile,
            sel.selected.mem_profile,
            sel.selected.memory_mode,
            sel.requested_memory_mode,
            sel.selected.execution_plan_id,
            sel.evaluated_count,
            sel.compatible_count,
            sel.rejected.len(),
            sel.elapsed_us
        );
    }
    Ok(())
}

fn cmd_rollback(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--behavior",
            "--behavior-id",
            "--spec",
            "--target",
            "--target-id",
            "--receipt",
            "--reason",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    f.ensure_no_positionals("rollback")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let behavior_id = if let Some(b) = f
        .flag_str("--behavior")
        .or_else(|| f.flag_str("--behavior-id"))
    {
        wrela_admit::sha256::BehaviorId::from_hex(b)
            .map_err(|e| format!("invalid --behavior digest: {e}"))?
    } else {
        to_admit_behavior_id(resolve_spec_ids(Path::new(f.req_str("--spec")?), &root)?.1)
    };
    let target = f.flag_str("--target").or_else(|| f.flag_str("--target-id"));
    let receipt_id = match f.flag_str("--receipt") {
        Some(r) => Some(
            wrela_admit::sha256::Digest::from_hex(r)
                .map_err(|e| format!("invalid --receipt digest: {e}"))?,
        ),
        None => None,
    };
    let reason = f
        .flag_str("--reason")
        .unwrap_or("explicit operator rollback");
    let out = rollback_via_admit(&root, cas.root(), behavior_id, target, receipt_id, reason)?;
    if f.flag_bool("--json") {
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Rolled back behavior {} target {} to receipt {} (record {}, lineage={})",
            out.req_str("behavior_id")?,
            out.req_str("target_id")?,
            out.req_str("active_receipt_id")?,
            out.req_str("install_record_digest")?,
            out.req_u64("lineage_len")?,
        );
    }
    Ok(())
}

fn cmd_run(args: &[String]) -> Result<(), String> {
    if args.iter().any(|a| a == "--bin" || a.starts_with("--bin=")) {
        return Err(
            "`wrela run` executes ONLY verified binaries from .cas/ (no `--bin` bypass); use `wrela eval-bin` for untrusted local binaries"
                .to_string(),
        );
    }

    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--receipt",
            "--target",
            "--memory-mode",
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
    f.ensure_no_positionals("run")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let spec_path = Path::new(f.req_str("--spec")?);
    let raw_spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;

    let specific_receipt = match f.flag_str("--receipt") {
        Some(hex) => {
            Some(Digest::from_hex(hex).map_err(|e| format!("invalid --receipt digest: {e}"))?)
        }
        None => None,
    };

    let mut constraints = SelectionConstraints {
        pinned_receipt_id: specific_receipt.map(to_admit_digest),
        memory_mode: f.flag_str("--memory-mode").map(ToOwned::to_owned),
        ..SelectionConstraints::default()
    };
    if let Some(t) = f.flag_str("--target") {
        if let Ok(tid) = TargetId::from_hex(t) {
            constraints.target_id = Some(tid);
        } else {
            constraints.target_name = Some(t.to_string());
        }
    }

    let host_caps = HostCapabilities::rv64_and_wasm_default();
    let runtime_id_opt = runtime_identity_digest(&root).ok();

    if wrela_spec::canonical::is_canonical_source(&raw_spec_bytes) {
        let defaults_bytes = read_defaults_bytes(&root)?;
        let checked =
            wrela_spec::canonical::check_canonical_bytes(&raw_spec_bytes, &defaults_bytes, &[])
                .map_err(|e| format!("canonical check failed for {}: {e}", spec_path.display()))?;
        let verified = cas
            .select_and_load_verified_executable(
                to_admit_behavior_id(checked.behavior_id),
                &constraints,
                Some(&host_caps),
                kernel_id,
                Some(&root),
            )
            .map_err(|e| e.to_string())?;
        if !f.flag_bool("--allow-budget-mismatch")
            && checked.bundle.deploy.is_some()
            && verified.receipt.body.deploy_id != Some(to_admit_deploy_id(checked.deploy_id))
        {
            return Err(format!(
                "verified receipt {} deploy_id ({:?}) does not match spec deploy_id ({}); re-admit for this budget or pass --allow-budget-mismatch",
                verified.receipt.receipt_id,
                verified.receipt.body.deploy_id.map(|d| d.to_hex()),
                checked.deploy_id
            ));
        }
        match &checked.bundle.behavior {
            wrela_spec::canonical::CanonBehavior::Pure(p) => {
                let mut array_bounds = Vec::new();
                let mut scalar_count = 0usize;
                for param in &p.params {
                    match &param.ty {
                        wrela_spec::canonical::CanonType::Seq {
                            min_len, max_len, ..
                        } => array_bounds.push((*min_len, *max_len)),
                        _ => scalar_count += 1,
                    }
                }
                let arrays = parse_pure_arrays_from_flags(&f)?;
                if arrays.len() != array_bounds.len() {
                    return Err(format!(
                        "canonical spec '{}' expects {} input array(s), got {}",
                        p.name,
                        array_bounds.len(),
                        arrays.len()
                    ));
                }
                let mut flat_inputs = Vec::new();
                let mut meta_vec = Vec::with_capacity(MAX_PURE_ABI_ARGS);
                for (idx, (arr, &(min_len, max_len))) in
                    arrays.iter().zip(array_bounds.iter()).enumerate()
                {
                    let n = arr.len() as u64;
                    if n < min_len || n > max_len {
                        return Err(format!(
                            "input array {idx} length ({n}) outside [{min_len}..{max_len}]"
                        ));
                    }
                    meta_vec.push(n);
                    flat_inputs.extend_from_slice(arr);
                }
                let scalars = parse_pure_scalars_from_flags(&f)?;
                if scalars.len() > scalar_count {
                    return Err(format!(
                        "canonical spec '{}' expects at most {} scalar arg(s), got {}",
                        p.name,
                        scalar_count,
                        scalars.len()
                    ));
                }
                for idx in 0..scalar_count {
                    meta_vec.push(scalars.get(idx).copied().unwrap_or(0));
                }
                let mut meta_args = [0u64; 5];
                for (idx, &v) in meta_vec.iter().take(5).enumerate() {
                    meta_args[idx] = v;
                }
                let (out_words, out_is_array) = match &p.ret_ty {
                    wrela_spec::canonical::CanonType::Seq { max_len, .. } => {
                        (*max_len as usize, true)
                    }
                    _ => (0usize, false),
                };

                let (scalar_res, out_arr_res, engine_name, engine_version, adapter_meta) =
                    match &verified.payload {
                        VerifiedPayload::Rv64 { profile, words } => {
                            let engine_ver = probe_qemu_version()?;
                            let VerifiedRunOutput::Pure(out) = run_verified_binary_for_profile(
                                *profile,
                                words,
                                &flat_inputs,
                                ElfMode::Pure {
                                    meta_args,
                                    out_words,
                                    out_is_array,
                                },
                                verified.target.allows_zkr(),
                            )
                            .map_err(|e| e.to_string())?
                            else {
                                unreachable!()
                            };
                            (out.scalar, out.out_words, "qemu-riscv64", engine_ver, None)
                        }
                        VerifiedPayload::Wasm { raw_bytes } => {
                            let mut runner = WasmRunner::load_verified(
                                raw_bytes,
                                &cas,
                                kernel_id,
                                Some(&root),
                                WasmLaunchConfig::default(),
                            )
                            .map_err(|e| e.to_string())?;
                            let mut payload_bytes =
                                Vec::with_capacity((flat_inputs.len() + scalar_count) * 8);
                            for &w in &flat_inputs {
                                payload_bytes.extend_from_slice(&w.to_le_bytes());
                            }
                            for idx in 0..scalar_count {
                                let s = scalars.get(idx).copied().unwrap_or(0);
                                payload_bytes.extend_from_slice(&s.to_le_bytes());
                            }
                            let reply = runner
                                .call_pure_frame(&payload_bytes)
                                .map_err(|e| e.to_string())?;
                            if reply.status != 0 {
                                return Err(format!(
                                    "isolated Wasm pure execution rejected input (status={})",
                                    reply.status
                                ));
                            }
                            let (scalar_val, arr_val) = if out_is_array {
                                if !reply.output_bytes.len().is_multiple_of(8) {
                                    return Err(format!(
                                        "isolated Wasm pure array output length {} is not a multiple of 8",
                                        reply.output_bytes.len()
                                    ));
                                }
                                let (chunks, _) = reply.output_bytes.as_chunks::<8>();
                                let words: Vec<u64> =
                                    chunks.iter().map(|&c| u64::from_le_bytes(c)).collect();
                                (words.len() as u64, words)
                            } else {
                                if reply.output_bytes.len() != 8 {
                                    return Err(format!(
                                        "isolated Wasm pure scalar output length {} != 8 bytes",
                                        reply.output_bytes.len()
                                    ));
                                }
                                (
                                    u64::from_le_bytes(
                                        reply.output_bytes[0..8].try_into().unwrap(),
                                    ),
                                    Vec::new(),
                                )
                            };
                            (
                                scalar_val,
                                arr_val,
                                "wasmtime",
                                runner.engine_version().to_string(),
                                Some((runner.adapter_receipt_id(), runner.adapter_sha256())),
                            )
                        }
                    };

                if f.flag_bool("--json") {
                    let result_val = if out_is_array {
                        JsonValue::Array(out_arr_res.into_iter().map(JsonValue::Uint).collect())
                    } else {
                        JsonValue::Uint(scalar_res)
                    };
                    let mut fields = vec![
                        ("mode", JsonValue::from("pure")),
                        ("verified", JsonValue::Bool(true)),
                        (
                            "receipt_id",
                            JsonValue::Str(verified.receipt.receipt_id.to_hex()),
                        ),
                        (
                            "target_id",
                            JsonValue::Str(verified.target.target_id().to_hex()),
                        ),
                        (
                            "execution_plan_id",
                            JsonValue::Str(verified.execution_plan.execution_plan_id().to_hex()),
                        ),
                        (
                            "memory_mode",
                            JsonValue::from(verified.receipt.body.memory_mode.as_str()),
                        ),
                        (
                            "target_arch",
                            JsonValue::from(verified.receipt.body.target_arch.as_str()),
                        ),
                        (
                            "isa_profile",
                            JsonValue::from(verified.receipt.body.isa_profile.as_str()),
                        ),
                        (
                            "mem_profile",
                            JsonValue::from(verified.receipt.body.mem_profile.as_str()),
                        ),
                        ("engine_name", JsonValue::from(engine_name)),
                        ("engine_version", JsonValue::Str(engine_version)),
                        (
                            "runtime_id",
                            runtime_id_opt
                                .map_or(JsonValue::Null, |rid| JsonValue::Str(rid.to_hex())),
                        ),
                        (
                            "artifact_sha256",
                            JsonValue::Str(verified.receipt.body.artifact_sha256.to_hex()),
                        ),
                        ("result", result_val),
                    ];
                    if let Some((adp_rid, adp_sha)) = adapter_meta {
                        fields.push(("adapter_receipt_id", JsonValue::Str(adp_rid.to_hex())));
                        fields.push(("adapter_sha256", JsonValue::Str(adp_sha.to_hex())));
                    }
                    let val = JsonValue::object(fields);
                    println!("{}", val.to_pretty_string());
                } else if out_is_array {
                    let s = out_arr_res
                        .iter()
                        .map(u64::to_string)
                        .collect::<Vec<_>>()
                        .join(",");
                    println!("[{s}]");
                } else {
                    println!("result = {scalar_res}");
                }
                return Ok(());
            }
            wrela_spec::canonical::CanonBehavior::Transition(tr) => {
                let meta = canonical_transition_to_machine_meta(
                    tr,
                    to_admit_behavior_id(checked.behavior_id),
                    to_admit_deploy_id(checked.deploy_id),
                    checked.max_effects(),
                )?;
                let raw_state = f
                    .flag_str("--state")
                    .or_else(|| f.flag_str("--input"))
                    .ok_or_else(|| {
                        "missing required state vector (--state <csv> or --input <csv>)".to_string()
                    })?;
                let state_words = parse_u64_csv(raw_state)?;
                if state_words.len() != meta.state_word_count {
                    return Err(format!(
                        "state vector length ({}) != spec state_word_count ({})",
                        state_words.len(),
                        meta.state_word_count
                    ));
                }
                let cmd = match f.flag_str("--cmd") {
                    Some(raw) => {
                        if let Ok(num) = parse_u64_token(raw) {
                            num
                        } else if let Some(h) = meta.handlers.iter().find(|h| h.name == raw) {
                            h.cmd_id
                        } else {
                            return Err(format!(
                                "invalid --cmd '{raw}': neither a U64 nor a handler name of '{}'",
                                meta.spec_name
                            ));
                        }
                    }
                    None => 0,
                };
                let cmd_args = parse_three_args(&f)?;
                let (status, reply, post_state, effects, engine_name, engine_version, adapter_meta) =
                    match &verified.payload {
                        VerifiedPayload::Rv64 { profile, words } => {
                            let engine_ver = probe_qemu_version()?;
                            let VerifiedRunOutput::Machine(out) = run_verified_binary_for_profile(
                                *profile,
                                words,
                                &state_words,
                                ElfMode::Machine {
                                    cmd,
                                    args: cmd_args,
                                    out_words: meta.state_word_count,
                                    max_effects: meta.max_effects,
                                },
                                verified.target.allows_zkr(),
                            )
                            .map_err(|e| e.to_string())?
                            else {
                                unreachable!()
                            };
                            (
                                out.status,
                                out.reply,
                                out.post_state,
                                out.effects,
                                "qemu-riscv64",
                                engine_ver,
                                None,
                            )
                        }
                        VerifiedPayload::Wasm { raw_bytes } => {
                            let mut runner = WasmRunner::load_verified(
                                raw_bytes,
                                &cas,
                                kernel_id,
                                Some(&root),
                                WasmLaunchConfig::default(),
                            )
                            .map_err(|e| e.to_string())?;
                            let arg_count = meta
                                .handlers
                                .iter()
                                .find(|h| h.cmd_id == cmd)
                                .map_or(0, |h| h.arg_count.min(3));
                            let step = runner
                                .call_canonical_machine_step(
                                    &state_words,
                                    cmd,
                                    &cmd_args[..arg_count],
                                    meta.max_effects,
                                )
                                .map_err(|e| e.to_string())?;
                            let post = if step.status == 0 {
                                step.post_state_words.clone()
                            } else {
                                state_words.clone()
                            };
                            (
                                step.status,
                                step.reply,
                                post,
                                step.effects.clone(),
                                "wasmtime",
                                runner.engine_version().to_string(),
                                Some((runner.adapter_receipt_id(), runner.adapter_sha256())),
                            )
                        }
                    };
                let effects_json: Vec<JsonValue> = effects
                    .iter()
                    .map(|rec| {
                        let decl = meta.effects.iter().find(|d| d.tag == rec.tag);
                        let port = decl.map(|d| d.name.as_str()).unwrap_or("unknown");
                        let arity = decl.map(|d| d.arity.min(3)).unwrap_or(3);
                        let raw = [rec.arg0, rec.arg1, rec.arg2];
                        JsonValue::object(vec![
                            ("tag", JsonValue::Uint(rec.tag)),
                            ("port", JsonValue::from(port)),
                            (
                                "args",
                                JsonValue::Array(
                                    raw[..arity].iter().copied().map(JsonValue::Uint).collect(),
                                ),
                            ),
                        ])
                    })
                    .collect();
                if f.flag_bool("--json") {
                    let mut fields = vec![
                        ("mode", JsonValue::from("transition")),
                        ("verified", JsonValue::Bool(true)),
                        (
                            "receipt_id",
                            JsonValue::Str(verified.receipt.receipt_id.to_hex()),
                        ),
                        (
                            "target_id",
                            JsonValue::Str(verified.target.target_id().to_hex()),
                        ),
                        (
                            "execution_plan_id",
                            JsonValue::Str(verified.execution_plan.execution_plan_id().to_hex()),
                        ),
                        (
                            "memory_mode",
                            JsonValue::from(verified.receipt.body.memory_mode.as_str()),
                        ),
                        (
                            "target_arch",
                            JsonValue::from(verified.receipt.body.target_arch.as_str()),
                        ),
                        (
                            "isa_profile",
                            JsonValue::from(verified.receipt.body.isa_profile.as_str()),
                        ),
                        (
                            "mem_profile",
                            JsonValue::from(verified.receipt.body.mem_profile.as_str()),
                        ),
                        ("engine_name", JsonValue::from(engine_name)),
                        ("engine_version", JsonValue::Str(engine_version)),
                        (
                            "runtime_id",
                            runtime_id_opt
                                .map_or(JsonValue::Null, |rid| JsonValue::Str(rid.to_hex())),
                        ),
                        ("status", JsonValue::Uint(status)),
                        ("reply", JsonValue::Uint(reply)),
                        (
                            "post_state",
                            JsonValue::Array(post_state.into_iter().map(JsonValue::Uint).collect()),
                        ),
                        ("effects", JsonValue::Array(effects_json)),
                    ];
                    if let Some((adp_rid, adp_sha)) = adapter_meta {
                        fields.push(("adapter_receipt_id", JsonValue::Str(adp_rid.to_hex())));
                        fields.push(("adapter_sha256", JsonValue::Str(adp_sha.to_hex())));
                    }
                    println!("{}", JsonValue::object(fields).to_pretty_string());
                } else {
                    let state_str = post_state
                        .iter()
                        .map(u64::to_string)
                        .collect::<Vec<_>>()
                        .join(",");
                    println!(
                        "status={status} reply={reply} post_state=[{state_str}] effects={} (verified receipt={})",
                        effects.len(),
                        verified.receipt.receipt_id
                    );
                }
                return Ok(());
            }
            other => {
                return Err(format!(
                    "canonical '{}' execution via `wrela run` is only supported for pure and transition specs",
                    other.kind_str()
                ));
            }
        }
    }

    let (_, checked) = load_and_check_spec(spec_path, &root)?;

    let verified = cas
        .select_and_load_verified_executable(
            to_admit_behavior_id(checked.behavior_id),
            &constraints,
            Some(&host_caps),
            kernel_id,
            Some(&root),
        )
        .map_err(|e| e.to_string())?;
    let allow_zkr = spec_allows_zkr(&checked) && verified.target.allows_zkr();

    if !f.flag_bool("--allow-budget-mismatch")
        && verified.receipt.body.deploy_id != Some(to_admit_deploy_id(checked.deploy_id))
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

            let (scalar_res, out_arr_res, engine_name, engine_version, adapter_meta) =
                match &verified.payload {
                    VerifiedPayload::Rv64 { profile, words } => {
                        let engine_ver = probe_qemu_version()?;
                        let VerifiedRunOutput::Pure(out) = run_verified_binary_for_profile(
                            *profile,
                            words,
                            &flat_inputs,
                            ElfMode::Pure {
                                meta_args,
                                out_words: p.out_words,
                                out_is_array: p.out_is_array,
                            },
                            allow_zkr,
                        )
                        .map_err(|e| e.to_string())?
                        else {
                            unreachable!()
                        };
                        (out.scalar, out.out_words, "qemu-riscv64", engine_ver, None)
                    }
                    VerifiedPayload::Wasm { raw_bytes } => {
                        let mut runner = WasmRunner::load_verified(
                            raw_bytes,
                            &cas,
                            kernel_id,
                            Some(&root),
                            WasmLaunchConfig::default(),
                        )
                        .map_err(|e| e.to_string())?;
                        let mut payload_bytes =
                            Vec::with_capacity((flat_inputs.len() + p.scalar_count) * 8);
                        for &w in &flat_inputs {
                            payload_bytes.extend_from_slice(&w.to_le_bytes());
                        }
                        for idx in 0..p.scalar_count {
                            let s = scalars.get(idx).copied().unwrap_or(0);
                            payload_bytes.extend_from_slice(&s.to_le_bytes());
                        }
                        let reply = runner
                            .call_pure_frame(&payload_bytes)
                            .map_err(|e| e.to_string())?;
                        if reply.status != 0 {
                            return Err(format!(
                                "isolated Wasm pure execution rejected input (status={})",
                                reply.status
                            ));
                        }
                        let (scalar_val, arr_val) = if p.out_is_array {
                            if !reply.output_bytes.len().is_multiple_of(8) {
                                return Err(format!(
                                    "isolated Wasm pure array output length {} is not a multiple of 8",
                                    reply.output_bytes.len()
                                ));
                            }
                            let (chunks, _) = reply.output_bytes.as_chunks::<8>();
                            let words: Vec<u64> =
                                chunks.iter().map(|&c| u64::from_le_bytes(c)).collect();
                            (words.len() as u64, words)
                        } else {
                            if reply.output_bytes.len() != 8 {
                                return Err(format!(
                                    "isolated Wasm pure scalar output length {} != 8 bytes",
                                    reply.output_bytes.len()
                                ));
                            }
                            (
                                u64::from_le_bytes(reply.output_bytes[0..8].try_into().unwrap()),
                                Vec::new(),
                            )
                        };
                        (
                            scalar_val,
                            arr_val,
                            "wasmtime",
                            runner.engine_version().to_string(),
                            Some((runner.adapter_receipt_id(), runner.adapter_sha256())),
                        )
                    }
                };

            if f.flag_bool("--json") {
                let result_val = if p.out_is_array {
                    JsonValue::Array(out_arr_res.into_iter().map(JsonValue::Uint).collect())
                } else {
                    JsonValue::Uint(scalar_res)
                };
                let mut fields = vec![
                    ("mode", JsonValue::from("pure")),
                    ("verified", JsonValue::Bool(true)),
                    (
                        "receipt_id",
                        JsonValue::Str(verified.receipt.receipt_id.to_hex()),
                    ),
                    (
                        "target_id",
                        JsonValue::Str(verified.target.target_id().to_hex()),
                    ),
                    (
                        "execution_plan_id",
                        JsonValue::Str(verified.execution_plan.execution_plan_id().to_hex()),
                    ),
                    (
                        "memory_mode",
                        JsonValue::from(verified.receipt.body.memory_mode.as_str()),
                    ),
                    (
                        "target_arch",
                        JsonValue::from(verified.receipt.body.target_arch.as_str()),
                    ),
                    (
                        "isa_profile",
                        JsonValue::from(verified.receipt.body.isa_profile.as_str()),
                    ),
                    (
                        "mem_profile",
                        JsonValue::from(verified.receipt.body.mem_profile.as_str()),
                    ),
                    ("engine_name", JsonValue::from(engine_name)),
                    ("engine_version", JsonValue::Str(engine_version)),
                    (
                        "runtime_id",
                        runtime_id_opt.map_or(JsonValue::Null, |rid| JsonValue::Str(rid.to_hex())),
                    ),
                    (
                        "artifact_sha256",
                        JsonValue::Str(verified.receipt.body.artifact_sha256.to_hex()),
                    ),
                    (
                        "artifact_len",
                        JsonValue::Uint(verified.receipt.body.artifact_len),
                    ),
                    (
                        "record_digest",
                        JsonValue::Str(verified.record_digest.to_hex()),
                    ),
                    ("lineage_len", JsonValue::from(verified.lineage_len)),
                    ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
                    ("out_is_array", JsonValue::Bool(p.out_is_array)),
                    ("result", result_val),
                ];
                if let Some((adp_rid, adp_sha)) = adapter_meta {
                    fields.push(("adapter_receipt_id", JsonValue::Str(adp_rid.to_hex())));
                    fields.push(("adapter_sha256", JsonValue::Str(adp_sha.to_hex())));
                }
                let val = JsonValue::object(fields);
                println!("{}", val.to_pretty_string());
            } else if p.out_is_array {
                let s = out_arr_res
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                println!("[{s}]");
            } else {
                println!("{scalar_res}");
            }
        }
        LoweredSpec::Machine(_) | LoweredSpec::Compose(_) => {
            if f.flag_str("--input2").is_some() || f.flag_str("--inputs").is_some() {
                return Err(
                    "--input2 and --inputs are only valid for pure specifications; machine/compose specifications accept --state <csv> or --input <csv>"
                        .to_string(),
                );
            }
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
            validate_state_domain(&checked.lowered, &state_words)?;
            let expected_words = checked.lowered.state_word_count();

            let out_words = match f.flag_str("--out-words") {
                Some(s) => {
                    let v = parse_u64_token(s)?;
                    if v > MAX_OUTPUT_WORDS as u64 {
                        return Err(format!(
                            "--out-words ({v}) exceeds ABI limit MAX_OUTPUT_WORDS ({MAX_OUTPUT_WORDS})"
                        ));
                    }
                    usize::try_from(v)
                        .map_err(|_| format!("--out-words ({v}) exceeds platform usize"))?
                }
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
            let max_effects = usize::try_from(checked.max_effects()).map_err(|_| {
                format!(
                    "spec max_effects ({}) exceeds platform usize",
                    checked.max_effects()
                )
            })?;

            let (
                out_status,
                out_reply,
                out_post_state,
                out_effects,
                engine_name,
                engine_version,
                adapter_meta,
            ) = match &verified.payload {
                VerifiedPayload::Rv64 { profile, words } => {
                    let engine_ver = probe_qemu_version()?;
                    let VerifiedRunOutput::Machine(out) = run_verified_binary_for_profile(
                        *profile,
                        words,
                        &state_words,
                        ElfMode::Machine {
                            cmd,
                            args: cmd_args,
                            out_words,
                            max_effects,
                        },
                        allow_zkr,
                    )
                    .map_err(|e| e.to_string())?
                    else {
                        unreachable!()
                    };
                    (
                        out.status,
                        out.reply,
                        out.post_state,
                        out.effects,
                        "qemu-riscv64",
                        engine_ver,
                        None,
                    )
                }
                VerifiedPayload::Wasm { raw_bytes } => {
                    let mut runner = WasmRunner::load_verified(
                        raw_bytes,
                        &cas,
                        kernel_id,
                        Some(&root),
                        WasmLaunchConfig::default(),
                    )
                    .map_err(|e| e.to_string())?;
                    let step = runner
                        .call_machine_step(&state_words, cmd, cmd_args, max_effects)
                        .map_err(|e| e.to_string())?;
                    let post = if step.status == 0 {
                        step.post_state_words.clone()
                    } else {
                        state_words.clone()
                    };
                    (
                        step.status,
                        step.reply,
                        post,
                        step.effects.clone(),
                        "wasmtime",
                        runner.engine_version().to_string(),
                        Some((runner.adapter_receipt_id(), runner.adapter_sha256())),
                    )
                }
            };

            let effect_decls = checked.effect_decls();
            let effects_json: Vec<JsonValue> = out_effects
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
                            JsonValue::Array(
                                raw[..arity].iter().copied().map(JsonValue::Uint).collect(),
                            ),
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
                let mut fields = vec![
                    ("mode", JsonValue::from(mode_str)),
                    ("verified", JsonValue::Bool(true)),
                    (
                        "receipt_id",
                        JsonValue::Str(verified.receipt.receipt_id.to_hex()),
                    ),
                    (
                        "target_id",
                        JsonValue::Str(verified.target.target_id().to_hex()),
                    ),
                    (
                        "execution_plan_id",
                        JsonValue::Str(verified.execution_plan.execution_plan_id().to_hex()),
                    ),
                    (
                        "memory_mode",
                        JsonValue::from(verified.receipt.body.memory_mode.as_str()),
                    ),
                    (
                        "target_arch",
                        JsonValue::from(verified.receipt.body.target_arch.as_str()),
                    ),
                    (
                        "isa_profile",
                        JsonValue::from(verified.receipt.body.isa_profile.as_str()),
                    ),
                    (
                        "mem_profile",
                        JsonValue::from(verified.receipt.body.mem_profile.as_str()),
                    ),
                    ("engine_name", JsonValue::from(engine_name)),
                    ("engine_version", JsonValue::Str(engine_version)),
                    (
                        "runtime_id",
                        runtime_id_opt.map_or(JsonValue::Null, |rid| JsonValue::Str(rid.to_hex())),
                    ),
                    (
                        "artifact_sha256",
                        JsonValue::Str(verified.receipt.body.artifact_sha256.to_hex()),
                    ),
                    (
                        "artifact_len",
                        JsonValue::Uint(verified.receipt.body.artifact_len),
                    ),
                    (
                        "record_digest",
                        JsonValue::Str(verified.record_digest.to_hex()),
                    ),
                    ("lineage_len", JsonValue::from(verified.lineage_len)),
                    ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
                    ("status", JsonValue::Uint(out_status)),
                    ("reply", JsonValue::Uint(out_reply)),
                    (
                        "post_state",
                        JsonValue::Array(out_post_state.into_iter().map(JsonValue::Uint).collect()),
                    ),
                    ("effects", JsonValue::Array(effects_json)),
                ];
                if let Some((adp_rid, adp_sha)) = adapter_meta {
                    fields.push(("adapter_receipt_id", JsonValue::Str(adp_rid.to_hex())));
                    fields.push(("adapter_sha256", JsonValue::Str(adp_sha.to_hex())));
                }
                let val = JsonValue::object(fields);
                println!("{}", val.to_pretty_string());
            } else {
                let state_str = out_post_state
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                let effs_str = out_effects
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
                    "status={out_status} reply={out_reply} post_state=[{state_str}] effects=[{effs_str}] (verified receipt={})",
                    verified.receipt.receipt_id
                );
            }
        }
    }
    Ok(())
}

struct PartitionedServeArgs {
    core_args: Vec<String>,
    ext_args: Vec<String>,
    has_cli_retention: bool,
    has_cli_max_bytes: bool,
    has_cli_replays: bool,
    has_cli_sink: bool,
}

fn partition_serve_args(args: &[String]) -> Result<PartitionedServeArgs, String> {
    let mut core_args = Vec::with_capacity(args.len());
    let mut ext_args = Vec::new();
    let mut has_cli_retention = false;
    let mut has_cli_max_bytes = false;
    let mut has_cli_replays = false;
    let mut has_cli_sink = false;

    let mut i = 0usize;
    while i < args.len() {
        let arg = &args[i];
        let (raw_flag, inline_val) = match arg.split_once('=') {
            Some((k, v)) if k.starts_with("--") => (k, Some(v)),
            _ => (arg.as_str(), None),
        };
        let mapped_ext = match raw_flag {
            "--shadow" => Some("--shadow"),
            "--secret-fields" => Some("--secret-fields"),
            "--telemetry-retention-secs" => {
                has_cli_retention = true;
                Some("--telemetry-retention-secs")
            }
            "--telemetry-max-bytes" => {
                has_cli_max_bytes = true;
                Some("--telemetry-max-bytes")
            }
            "--telemetry-replays" | "--replay-capture" => {
                has_cli_replays = true;
                Some("--telemetry-replays")
            }
            "--telemetry-sink" => {
                has_cli_sink = true;
                Some("--telemetry-sink")
            }
            "--topology" => Some("--topology"),
            _ => None,
        };
        if let Some(ext_flag) = mapped_ext {
            if let Some(val) = inline_val {
                ext_args.push(format!("{ext_flag}={val}"));
                i += 1;
            } else {
                let Some(val) = args.get(i + 1) else {
                    return Err(format!("flag '{raw_flag}' requires a value"));
                };
                ext_args.push(ext_flag.to_string());
                ext_args.push(val.clone());
                i += 2;
            }
        } else {
            core_args.push(arg.clone());
            i += 1;
        }
    }

    Ok(PartitionedServeArgs {
        core_args,
        ext_args,
        has_cli_retention,
        has_cli_max_bytes,
        has_cli_replays,
        has_cli_sink,
    })
}

/// Maps a `.wrela` `deploy telemetry { ... }` block onto `wrela-serve`'s `TelemetryPolicy`,
/// translating grammar synonyms (`"none"` -> `"never"`, `"all"` -> `"always"`,
/// `"on_reject"` -> `"on_divergence_or_reject"`, `otlp("<path>")` -> `otlp_file:<path>`,
/// `prometheus("<path>")` -> `prometheus_file:<path>`, `wrela_collector("<addr>")` ->
/// `wrela_collector:<addr>`) and failing closed on invalid or incomplete configurations.
pub fn map_deploy_telemetry_policy(
    dt: &DeployTelemetryConfig,
    base: &TelemetryPolicy,
    has_cli_retention: bool,
    has_cli_max_bytes: bool,
    has_cli_replays: bool,
    has_cli_sink: bool,
) -> Result<TelemetryPolicy, String> {
    let mut policy = base.clone();
    if !has_cli_retention && dt.retention_secs > 0 {
        policy.retention_secs = dt.retention_secs;
    }
    if !has_cli_max_bytes && dt.max_size_bytes > 0 {
        policy.max_size_bytes = dt.max_size_bytes;
    }
    if !has_cli_replays {
        let mapped_replays = match dt.replays.trim() {
            "none" | "never" => "never",
            "all" | "always" => "always",
            "on_reject" | "on_divergence_or_reject" => "on_divergence_or_reject",
            other => other,
        };
        policy.replays = ReplayCapturePolicy::parse(mapped_replays).map_err(|e| {
            format!(
                "invalid deploy telemetry replays policy '{}': {e}",
                dt.replays
            )
        })?;
    }
    if !has_cli_sink {
        let sink_kind = dt.sink.trim();
        let sink_str = match (sink_kind, dt.sink_endpoint.as_deref()) {
            ("local_ring", None) => "local_ring".to_string(),
            ("local_ring", Some(ep)) => {
                return Err(format!(
                    "deploy telemetry sink 'local_ring' does not accept an endpoint ('{ep}')"
                ));
            }
            ("otlp", Some(ep)) => format!("otlp_file:{ep}"),
            ("otlp", None) => {
                return Err(
                    "deploy telemetry sink 'otlp' requires a file path endpoint, e.g. otlp(\"out.json\")"
                        .to_string(),
                );
            }
            ("prometheus", Some(ep)) => format!("prometheus_file:{ep}"),
            ("prometheus", None) => {
                return Err(
                    "deploy telemetry sink 'prometheus' requires a file path endpoint, e.g. prometheus(\"out.prom\")"
                        .to_string(),
                );
            }
            ("wrela_collector", Some(ep)) => format!("wrela_collector:{ep}"),
            ("wrela_collector", None) => {
                return Err(
                    "deploy telemetry sink 'wrela_collector' requires a loopback address endpoint, e.g. wrela_collector(\"127.0.0.1:9000\")"
                        .to_string(),
                );
            }
            (other, Some(ep)) => format!("{other}:{ep}"),
            (other, None) => other.to_string(),
        };
        policy.sink = TelemetrySink::parse(&sink_str)
            .map_err(|e| format!("invalid deploy telemetry sink '{}': {e}", dt.sink))?;
    }
    Ok(policy)
}

fn canon_type_is_secret(ty: &wrela_spec::canonical::CanonType) -> bool {
    use wrela_spec::canonical::CanonType;
    match ty {
        CanonType::Secret(_) => true,
        CanonType::Linear(inner) | CanonType::Option(inner) => canon_type_is_secret(inner),
        CanonType::Seq { elem, .. } => canon_type_is_secret(elem),
        CanonType::Map { key, val, .. } => canon_type_is_secret(key) || canon_type_is_secret(val),
        CanonType::Result { ok, err } => canon_type_is_secret(ok) || canon_type_is_secret(err),
        _ => false,
    }
}

fn canon_expr_references_secret(
    expr: &wrela_spec::canonical::CanonExpr,
    secret_states: &BTreeSet<&str>,
    secret_vars: &BTreeSet<String>,
) -> bool {
    use wrela_spec::canonical::CanonExpr;
    match expr {
        CanonExpr::UnitLit
        | CanonExpr::BoolLit(_)
        | CanonExpr::U64Lit(_)
        | CanonExpr::I64Lit(_)
        | CanonExpr::RatLit { .. }
        | CanonExpr::StrLit(_) => false,
        CanonExpr::Var(name) => secret_vars.contains(name.as_str()),
        CanonExpr::Old(name) | CanonExpr::Next(name) => {
            secret_states.contains(name.as_str()) || secret_vars.contains(name.as_str())
        }
        CanonExpr::Field { base, .. } => {
            canon_expr_references_secret(base, secret_states, secret_vars)
        }
        CanonExpr::Index { base, idx } => {
            canon_expr_references_secret(base, secret_states, secret_vars)
                || canon_expr_references_secret(idx, secret_states, secret_vars)
        }
        CanonExpr::Call { args, .. } => args
            .iter()
            .any(|a| canon_expr_references_secret(a, secret_states, secret_vars)),
        CanonExpr::UnOp { arg, .. } => {
            canon_expr_references_secret(arg, secret_states, secret_vars)
        }
        CanonExpr::BinOp { lhs, rhs, .. } => {
            canon_expr_references_secret(lhs, secret_states, secret_vars)
                || canon_expr_references_secret(rhs, secret_states, secret_vars)
        }
        CanonExpr::Let { name, val, body } => {
            if canon_expr_references_secret(val, secret_states, secret_vars) {
                return true;
            }
            let mut inner = secret_vars.clone();
            inner.remove(name.as_str());
            canon_expr_references_secret(body, secret_states, &inner)
        }
        CanonExpr::If {
            cond,
            then_e,
            else_e,
        } => {
            canon_expr_references_secret(cond, secret_states, secret_vars)
                || canon_expr_references_secret(then_e, secret_states, secret_vars)
                || canon_expr_references_secret(else_e, secret_states, secret_vars)
        }
        CanonExpr::Match { scrut, arms } => {
            if canon_expr_references_secret(scrut, secret_states, secret_vars) {
                return true;
            }
            arms.iter().any(|(_ctor, bindings, body)| {
                let mut inner = secret_vars.clone();
                for b in bindings {
                    inner.remove(b.as_str());
                }
                canon_expr_references_secret(body, secret_states, &inner)
            })
        }
        CanonExpr::Quant {
            var, lo, hi, body, ..
        } => {
            if canon_expr_references_secret(lo, secret_states, secret_vars)
                || canon_expr_references_secret(hi, secret_states, secret_vars)
            {
                return true;
            }
            let mut inner = secret_vars.clone();
            inner.remove(var.as_str());
            canon_expr_references_secret(body, secret_states, &inner)
        }
    }
}

pub(crate) fn canonical_transition_to_machine_meta(
    tr: &wrela_spec::canonical::CanonTransition,
    behavior_id: wrela_admit::sha256::BehaviorId,
    deploy_id: wrela_admit::sha256::DeployId,
    max_effects: u64,
) -> Result<MachineRuntimeMeta, String> {
    let mut durable_word_indices = Vec::new();
    let mut default_init_words = Vec::with_capacity(tr.states.len());
    let mut abi_secret_indices = Vec::new();
    let mut secret_mask = SecretMask::new();
    let mut secret_state_names: BTreeSet<&str> = BTreeSet::new();
    let mut schema_fields = Vec::with_capacity(tr.states.len());
    for (idx, field) in tr.states.iter().enumerate() {
        let init_val = match &field.init {
            wrela_spec::canonical::CanonExpr::U64Lit(v) => *v,
            wrela_spec::canonical::CanonExpr::BoolLit(b) => u64::from(*b),
            _ => 0,
        };
        default_init_words.push(init_val);
        let is_secret = field.durability == wrela_spec::canonical::CanonDurability::Secret
            || canon_type_is_secret(&field.ty);
        match field.durability {
            wrela_spec::canonical::CanonDurability::Durable
            | wrela_spec::canonical::CanonDurability::Secret => {
                durable_word_indices.push(idx);
            }
            wrela_spec::canonical::CanonDurability::Ephemeral => {}
        }
        if is_secret {
            abi_secret_indices.push(idx);
            secret_mask.word_indices.insert(idx);
            secret_state_names.insert(field.name.as_str());
        }
        let durability = if is_secret {
            CheckpointFieldDurability::Secret
        } else {
            match field.durability {
                wrela_spec::canonical::CanonDurability::Durable => {
                    CheckpointFieldDurability::Durable
                }
                wrela_spec::canonical::CanonDurability::Ephemeral => {
                    CheckpointFieldDurability::Ephemeral
                }
                wrela_spec::canonical::CanonDurability::Secret => CheckpointFieldDurability::Secret,
            }
        };
        schema_fields.push(CheckpointFieldSchema {
            name: field.name.clone(),
            ty: wrela_spec::authoring::format_canon_type(&field.ty),
            word_count: 1,
            durability,
        });
    }
    let mut handlers = Vec::with_capacity(tr.handlers.len());
    let mut effects: Vec<EffectDesc> = Vec::new();
    for (cmd_idx, h) in tr.handlers.iter().enumerate() {
        let cmd_id = cmd_idx as u64;
        handlers.push(HandlerDesc {
            cmd_id,
            name: h.name.clone(),
            arg_count: h.params.len(),
        });
        let mut handler_secret_vars: BTreeSet<String> = secret_state_names
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        for (p_idx, p) in h.params.iter().enumerate() {
            if canon_type_is_secret(&p.ty) {
                secret_mask.handler_args.insert((cmd_id, p_idx));
                secret_mask
                    .handler_name_args
                    .insert((h.name.clone(), p_idx));
                handler_secret_vars.insert(p.name.clone());
            } else {
                // Public parameter shadows a same-named state field for plain `Var(p.name)`.
                handler_secret_vars.remove(p.name.as_str());
            }
        }
        if canon_type_is_secret(&h.ok_ty) {
            secret_mask.secret_reply_cmds.insert(cmd_id);
            secret_mask.secret_reply_handlers.insert(h.name.clone());
        }
        for eff in &h.emits {
            if !effects.iter().any(|e| e.name == eff.name) {
                let tag = effects.len() as u64;
                effects.push(EffectDesc {
                    tag,
                    name: eff.name.clone(),
                    arity: eff.args.len(),
                });
            }
            for (arg_idx, arg_expr) in eff.args.iter().enumerate() {
                if canon_expr_references_secret(arg_expr, &secret_state_names, &handler_secret_vars)
                {
                    secret_mask
                        .secret_effect_args
                        .insert((eff.name.clone(), arg_idx));
                }
            }
        }
    }
    let max_eff = usize::try_from(max_effects)
        .map_err(|_| format!("max_effects ({max_effects}) exceeds platform usize"))?;
    Ok(MachineRuntimeMeta {
        spec_name: tr.name.clone(),
        behavior_id,
        deploy_id,
        state_word_count: tr.states.len(),
        durable_word_indices,
        default_init_words,
        abi_secret_indices,
        secret_mask,
        handlers,
        effects,
        max_effects: max_eff,
        allow_zkr: false,
        canonical_handler_abi: true,
        schema_fields: Some(schema_fields),
    })
}

fn cmd_serve(args: &[String]) -> Result<(), String> {
    let partitioned = partition_serve_args(args)?;
    let ext = ServeCliExtFlags::parse(&partitioned.ext_args)?;

    let f = ParsedFlags::parse(
        &partitioned.core_args,
        &[
            "--spec",
            "--receipt",
            "--target",
            "--memory-mode",
            "--execution-plan-id",
            "--workers",
            "--caps",
            "--state-file",
            "--init-state",
            "--out-log",
            "--telemetry-dir",
            "--sidecar-tcp",
            "--sidecar-unix",
            "--sidecar-pipe",
            "--events",
            "--tcp",
            "--max-events",
            "--cas",
            "--root",
        ],
        &["--allow-budget-mismatch", "--json"],
    )?;
    f.ensure_no_positionals("serve")?;

    let events_opt = f.flag_str("--events");
    let tcp_opt = f.flag_str("--tcp");
    match (events_opt, tcp_opt) {
        (Some(_), Some(_)) => {
            return Err(
                "specify exactly one of --events <ndjson> or --tcp <loopback:port>, not both"
                    .to_string(),
            );
        }
        (None, None) => {
            return Err(
                "must specify either --events <ndjson> or --tcp <loopback:port>".to_string(),
            );
        }
        _ => {}
    }

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let spec_path = Path::new(f.req_str("--spec")?);
    let raw_spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    let manifest = CapabilityManifest::from_file(Path::new(f.req_str("--caps")?))?;
    let init_state = match f.flag_str("--init-state") {
        Some(raw) => Some(parse_u64_csv(raw)?),
        None => None,
    };
    let max_events = match f.flag_str("--max-events") {
        Some(raw) => {
            let n = parse_u64_token(raw)?;
            if n == 0 {
                return Err("--max-events must be >= 1".to_string());
            }
            Some(n)
        }
        None => None,
    };
    let allow_budget_mismatch = f.flag_bool("--allow-budget-mismatch");
    let (target_name, target_id) = match f.flag_str("--target") {
        Some(t) => {
            if let Ok(tid) = TargetId::from_hex(t) {
                (None, Some(tid))
            } else {
                (Some(t.to_string()), None)
            }
        }
        None => (None, None),
    };
    let memory_mode = f.flag_str("--memory-mode").map(ToOwned::to_owned);
    let execution_plan_id = f
        .flag_str("--execution-plan-id")
        .map(|h| {
            ExecutionPlanId::from_hex(h)
                .map_err(|e| format!("invalid --execution-plan-id '{h}': {e}"))
        })
        .transpose()?;
    let workers = match f.flag_str("--workers") {
        Some(raw) => wrela_serve_core::WorkerCountPolicy::parse(raw)?,
        None => wrela_serve_core::WorkerCountPolicy::One,
    };

    if wrela_spec::canonical::is_canonical_source(&raw_spec_bytes) {
        let defaults_bytes = read_defaults_bytes(&root)?;
        let checked =
            wrela_spec::canonical::check_canonical_bytes(&raw_spec_bytes, &defaults_bytes, &[])
                .map_err(|e| format!("canonical check failed for {}: {e}", spec_path.display()))?;
        let wrela_spec::canonical::CanonBehavior::Transition(ref tr) = checked.bundle.behavior
        else {
            return Err(format!(
                "`wrela serve` requires a stateful `transition` or `machine` specification; '{}' is '{}'",
                checked.name(),
                checked.kind_str()
            ));
        };
        if let Some(sf) = f.flag_str("--state-file") {
            let _ = reject_path_overlapping_any_cas(
                Path::new(sf),
                "--state-file",
                cas.root(),
                &root,
                false,
            )?;
        }
        if let Some(ol) = f.flag_str("--out-log") {
            let _ = reject_path_overlapping_any_cas(
                Path::new(ol),
                "--out-log",
                cas.root(),
                &root,
                false,
            )?;
        }
        for path in f.flag_strs("--sidecar-unix") {
            if path.is_empty() {
                return Err("invalid empty --sidecar-unix path".into());
            }
            let _ = reject_path_overlapping_any_cas(
                Path::new(path),
                "--sidecar-unix",
                cas.root(),
                &root,
                false,
            )?;
        }
        for path in f.flag_strs("--sidecar-pipe") {
            if path.is_empty() {
                return Err("invalid empty --sidecar-pipe path".into());
            }
            let _ = reject_path_overlapping_any_cas(
                Path::new(path),
                "--sidecar-pipe",
                cas.root(),
                &root,
                false,
            )?;
        }
        let mut meta = canonical_transition_to_machine_meta(
            tr,
            to_admit_behavior_id(checked.behavior_id),
            to_admit_deploy_id(checked.deploy_id),
            checked.max_effects(),
        )?;
        for &idx in &ext.secret_fields {
            meta.secret_mask.word_indices.insert(idx);
        }
        let receipt_id = f
            .flag_str("--receipt")
            .map(|h| {
                wrela_admit::sha256::Digest::from_hex(h)
                    .map_err(|e| format!("invalid --receipt digest '{h}': {e}"))
            })
            .transpose()?;
        let mut rt = ServeCoreRuntime::load(
            meta,
            manifest.clone(),
            &cas,
            kernel_id,
            ServeCoreConfig {
                state_file: f.flag_str("--state-file").map(PathBuf::from),
                init_state,
                out_log: f.flag_str("--out-log").map(PathBuf::from),
                secret_base_fallback: None,
                allow_budget_mismatch,
                receipt_id,
                target_name,
                target_id,
                memory_mode,
                execution_plan_id,
                repo_root: Some(root),
                host_capabilities: None,
                wasm_policy: WasmLaunchConfig::default(),
                workers,
            },
        )?;
        for addr in f.flag_strs("--sidecar-tcp") {
            rt.add_sidecar_sink(Box::new(NonBlockingTcpSink::connect_loopback(addr)?));
        }
        #[cfg(unix)]
        for path in f.flag_strs("--sidecar-unix") {
            rt.add_sidecar_sink(Box::new(NonBlockingUnixSink::connect_unix(Path::new(
                path,
            ))?));
        }
        #[cfg(unix)]
        for path in f.flag_strs("--sidecar-pipe") {
            rt.add_sidecar_sink(Box::new(NonBlockingPipeSink::open_fifo(Path::new(path))?));
        }
        #[cfg(not(unix))]
        if !f.flag_strs("--sidecar-unix").is_empty() || !f.flag_strs("--sidecar-pipe").is_empty() {
            return Err("--sidecar-unix and --sidecar-pipe require Unix".into());
        }
        let bind_addr = tcp_opt
            .map(|raw| manifest.validate_tcp_bind(raw))
            .transpose()?;
        rt.emit_run_start();
        if let Some(events_path) = events_opt {
            let run_res = rt.run_events_file(Path::new(events_path), max_events);
            rt.emit_run_end();
            let responses = run_res?;
            let summary = rt.summary();
            if f.flag_bool("--json") {
                println!("{}", summary.to_json(Some(&responses)).to_pretty_string());
            } else {
                println!(
                    "serve '{}' complete: target={} total={} accepted={} rejected={} capability_denials={} effects_dispatched={} durable_seq={}",
                    summary.spec_name,
                    summary.evidence.isa_profile,
                    summary.total_events,
                    summary.accepted_events,
                    summary.rejected_events,
                    summary.capability_denials,
                    summary.effects_dispatched,
                    summary.durable_seq,
                );
            }
            return Ok(());
        }
        if let Some(bind_addr) = bind_addr {
            let run_res = rt.run_tcp_server(bind_addr, max_events, |local_addr| {
                println!("LISTENING {local_addr}");
                std::io::stdout()
                    .flush()
                    .map_err(|e| format!("failed to flush stdout: {e}"))
            });
            rt.emit_run_end();
            run_res?;
            if f.flag_bool("--json") {
                println!("{}", rt.summary().to_json(None).to_pretty_string());
            }
        }
        return Ok(());
    }

    let (spec_bytes, checked) = load_and_check_spec(spec_path, &root)?;
    let primary_source = String::from_utf8_lossy(&spec_bytes).into_owned();
    let telemetry_dir = f
        .flag_str("--telemetry-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| default_telemetry_dir(&root));

    // Apply `deploy telemetry { ... }` defaults from the spec unless overridden by CLI flags.
    let telemetry_policy = match checked.deploy_telemetry() {
        Some(dt) => map_deploy_telemetry_policy(
            dt,
            &ext.telemetry_policy,
            partitioned.has_cli_retention,
            partitioned.has_cli_max_bytes,
            partitioned.has_cli_replays,
            partitioned.has_cli_sink,
        )?,
        None => ext.telemetry_policy.clone(),
    };

    // Guard ALL writable runtime paths against BOTH `cas.root()` AND default `<root>/.cas`!
    let _ = reject_path_overlapping_any_cas(
        &telemetry_dir,
        "--telemetry-dir",
        cas.root(),
        &root,
        true,
    )?;
    if let Some(sf) = f.flag_str("--state-file") {
        let _ = reject_path_overlapping_any_cas(
            Path::new(sf),
            "--state-file",
            cas.root(),
            &root,
            false,
        )?;
    }
    if let Some(ol) = f.flag_str("--out-log") {
        let _ =
            reject_path_overlapping_any_cas(Path::new(ol), "--out-log", cas.root(), &root, false)?;
    }
    for path in f.flag_strs("--sidecar-unix") {
        if path.is_empty() {
            return Err("invalid empty --sidecar-unix path".into());
        }
        let _ = reject_path_overlapping_any_cas(
            Path::new(path),
            "--sidecar-unix",
            cas.root(),
            &root,
            false,
        )?;
    }
    for path in f.flag_strs("--sidecar-pipe") {
        if path.is_empty() {
            return Err("invalid empty --sidecar-pipe path".into());
        }
        let _ = reject_path_overlapping_any_cas(
            Path::new(path),
            "--sidecar-pipe",
            cas.root(),
            &root,
            false,
        )?;
    }
    telemetry_policy.validate_with_telemetry_dir(Some(cas.root()), Some(&telemetry_dir))?;
    telemetry_policy.validate_with_telemetry_dir(Some(&root.join(".cas")), Some(&telemetry_dir))?;

    let mut primary_scrubber =
        SecretScrubber::from_indices(checked.secret_word_indices().iter().copied());
    primary_scrubber.add_word_indices(ext.secret_fields.iter().copied());

    let mut shadow_targets = Vec::with_capacity(ext.shadows.len());
    for shadow_arg in &ext.shadows {
        let (s_bytes, s_checked) = load_and_check_spec(&shadow_arg.spec_path, &root)?;
        let mut s_scrubber =
            SecretScrubber::from_indices(s_checked.secret_word_indices().iter().copied());
        s_scrubber.add_word_indices(ext.secret_fields.iter().copied());
        let s_word_count = s_checked.lowered.state_word_count();
        let s_init = init_state
            .as_ref()
            .filter(|st| {
                st.len() == s_word_count && validate_state_domain(&s_checked.lowered, st).is_ok()
            })
            .cloned();
        let mut target = ShadowTarget::new(s_checked)
            .with_source(String::from_utf8_lossy(&s_bytes).into_owned())
            .with_secret_scrubber(s_scrubber)
            .with_allow_budget_mismatch(allow_budget_mismatch);
        if let Some(rid) = shadow_arg.receipt_id {
            target = target.with_receipt_id(rid);
        }
        if let Some(st) = s_init {
            target = target.with_init_state(st);
        }
        shadow_targets.push(target);
    }

    let mut options = ServeOptions::from_config(ServeConfig {
        state_file: f.flag_str("--state-file").map(PathBuf::from),
        init_state,
        out_log: f.flag_str("--out-log").map(PathBuf::from),
        telemetry_dir: Some(telemetry_dir),
        allow_budget_mismatch,
    })
    .with_primary_source(primary_source)
    .with_telemetry_policy(telemetry_policy)
    .with_secret_scrubber(primary_scrubber)
    .with_shadows(shadow_targets)
    .with_repo_root(root.clone());

    if let Some(raw_rcpt) = f.flag_str("--receipt") {
        let rid = Digest::from_hex(raw_rcpt)
            .map_err(|e| format!("invalid --receipt digest '{raw_rcpt}': {e}"))?;
        options = options.with_primary_receipt_id(rid);
    }
    if let Some(tn) = target_name {
        options = options.with_target_name(tn);
    }
    if let Some(tid) = target_id {
        options = options.with_target_id(tid);
    }
    if let Some(mm) = memory_mode {
        options = options.with_memory_mode(mm);
    }
    if let Some(epid) = execution_plan_id {
        options = options.with_execution_plan_id(epid);
    }
    options = options.with_workers(workers);
    if let Some(ref topo_path) = ext.topology_path {
        let topo = TopologyBinding::from_file(topo_path)?;
        options = options.with_topology(topo);
    }

    let mut runtime =
        ServeRuntime::load_with_options(checked, manifest.clone(), &cas, kernel_id, options)?;
    for addr in f.flag_strs("--sidecar-tcp") {
        runtime.add_sidecar_sink(Box::new(NonBlockingTcpSink::connect_loopback(addr)?));
    }
    #[cfg(unix)]
    for path in f.flag_strs("--sidecar-unix") {
        runtime.add_sidecar_sink(Box::new(NonBlockingUnixSink::connect_unix(Path::new(
            path,
        ))?));
    }
    #[cfg(unix)]
    for path in f.flag_strs("--sidecar-pipe") {
        runtime.add_sidecar_sink(Box::new(NonBlockingPipeSink::open_fifo(Path::new(path))?));
    }
    #[cfg(not(unix))]
    if !f.flag_strs("--sidecar-unix").is_empty() || !f.flag_strs("--sidecar-pipe").is_empty() {
        return Err("--sidecar-unix and --sidecar-pipe require Unix".into());
    }

    let bind_addr = tcp_opt
        .map(|raw| manifest.validate_tcp_bind(raw))
        .transpose()?;

    runtime.emit_run_start();
    if let Some(events_path) = events_opt {
        let run_res = runtime.run_events_file(Path::new(events_path), max_events);
        runtime.emit_run_end();
        let responses = run_res?;
        let _ = runtime.flush_telemetry()?;
        let summary = runtime.summary();
        if f.flag_bool("--json") {
            let mut summary_json = summary.to_json(Some(&responses));
            if !runtime.shadow_runtime().is_empty()
                && let JsonValue::Object(ref mut entries) = summary_json
            {
                entries.push((
                    "shadow_mode".to_string(),
                    JsonValue::from(wrela_sidecars::SHADOW_CAPTURE_ONLY_MODE),
                ));
                entries.push((
                    "shadow_count".to_string(),
                    JsonValue::from(runtime.shadow_runtime().instances().len()),
                ));
                entries.push((
                    "shadow_diffs_count".to_string(),
                    JsonValue::from(runtime.all_shadow_diffs().len()),
                ));
            }
            println!("{}", summary_json.to_pretty_string());
        } else {
            println!(
                "serve '{}' complete: total={} accepted={} rejected={} capability_denials={} effects_dispatched={} durable_seq={}{}",
                summary.spec_name,
                summary.total_events,
                summary.accepted_events,
                summary.rejected_events,
                summary.capability_denials,
                summary.effects_dispatched,
                summary.durable_seq,
                if runtime.shadow_runtime().is_empty() {
                    String::new()
                } else {
                    format!(
                        " shadows={} (CAPTURE_ONLY, diffs={})",
                        runtime.shadow_runtime().instances().len(),
                        runtime.all_shadow_diffs().len()
                    )
                }
            );
        }
        return Ok(());
    }

    if let Some(bind_addr) = bind_addr {
        let run_res = runtime.run_tcp_server(bind_addr, max_events, |local_addr| {
            println!("LISTENING {local_addr}");
            std::io::stdout()
                .flush()
                .map_err(|e| format!("failed to flush stdout: {e}"))
        });
        runtime.emit_run_end();
        run_res?;
        let _ = runtime.flush_telemetry()?;
    }

    Ok(())
}

const OBS_KNOWN_VALUE_FLAGS: &[&str] = &[
    "--telemetry-dir",
    "--max-size-bytes",
    "--retention-secs",
    "--shadow",
    "--primary-run",
    "--shadow-run",
    "--primary-spec",
    "--shadow-spec",
    "--events",
    "--init-state",
    "--spec",
    "--receipt",
    "--secret-override",
    "--out",
    "--scratch-dir",
    "--held-out-seeds",
    "--cas",
    "--root",
];

/// Extracts the last value supplied for `flag` in `args`, skipping paired values of other
/// `known_value_flags` so flag values cannot be misinterpreted as flag names.
pub fn extract_flag_value<'a>(
    args: &'a [String],
    flag: &str,
    known_value_flags: &[&str],
) -> Option<&'a str> {
    let prefix = format!("{flag}=");
    let mut found: Option<&'a str> = None;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some(val) = arg.strip_prefix(&prefix) {
            found = Some(val);
            i += 1;
            continue;
        }
        if arg == flag {
            if let Some(val) = args.get(i + 1) {
                found = Some(val.as_str());
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if known_value_flags.contains(&arg) {
            i += 2;
            continue;
        }
        i += 1;
    }
    found
}

fn guard_obs_paths_against_any_cas(
    args: &[String],
    cas_root: &Path,
    repo_root: &Path,
) -> Result<(), String> {
    for flag in ["--telemetry-dir", "--out", "--scratch-dir"] {
        if let Some(raw) = extract_flag_value(args, flag, OBS_KNOWN_VALUE_FLAGS) {
            let _ =
                reject_path_overlapping_any_cas(Path::new(raw), flag, cas_root, repo_root, true)?;
        }
    }
    Ok(())
}

fn cmd_diff_shadow(args: &[String]) -> Result<(), String> {
    let root_flag = extract_flag_value(args, "--root", OBS_KNOWN_VALUE_FLAGS);
    let cas_flag = extract_flag_value(args, "--cas", OBS_KNOWN_VALUE_FLAGS);
    let root = resolve_repo_root(root_flag);
    let cas = resolve_cas_store(cas_flag, root_flag);
    guard_obs_paths_against_any_cas(args, cas.root(), &root)?;
    obs_cmd_diff_shadow(args, &root, &cas)
}

fn cmd_obs(args: &[String]) -> Result<(), String> {
    let sub_args = args.get(1..).unwrap_or(&[]);
    let root_flag = extract_flag_value(sub_args, "--root", OBS_KNOWN_VALUE_FLAGS);
    let cas_flag = extract_flag_value(sub_args, "--cas", OBS_KNOWN_VALUE_FLAGS);
    let root = resolve_repo_root(root_flag);
    let cas = resolve_cas_store(cas_flag, root_flag);
    guard_obs_paths_against_any_cas(sub_args, cas.root(), &root)?;
    run_obs_subcommand(args, &root, &cas)
}

pub struct DiffRunnerOutput {
    pub x10: u64,
    pub x11: u64,
    pub x12: u64,
    pub out: Vec<u64>,
    pub cost_alu: u64,
    pub cost_mem: u64,
    pub cost_branch: u64,
    pub cost_mul_div: u64,
    pub cost_total: u64,
}

pub fn run_rv64_diff_runner_sandboxed(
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

    let mut bwrap_args: Vec<OsString> = vec!["--ro-bind".into(), "/".into(), "/".into()];
    for mask_dir in ["/home", "/root", "/run", "/run/user", "/var", "/tmp"] {
        if Path::new(mask_dir).exists() {
            bwrap_args.push("--size".into());
            bwrap_args.push(BWRAP_TMPFS_SIZE_BYTES.into());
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
            "rv64_diff_runner rejected binary: Lean WrelaCore.Isa.Rv64 terminated with status='{status}' at pc={pc} after {steps} steps (expected 'halted')"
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
        &[
            "--out-is-array",
            "--require-isa-oracle",
            "--allow-zkr",
            "--json",
        ],
    )?;
    f.ensure_no_positionals("eval-bin")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let diff_runner = root
        .join(".lake")
        .join("build")
        .join("bin")
        .join("rv64_diff_runner");
    let has_diff_runner = diff_runner.is_file();
    if !has_diff_runner {
        if f.flag_bool("--require-isa-oracle") {
            return Err(format!(
                "--require-isa-oracle failed: Lean rv64_diff_runner binary not found at {} (build it with `lake build rv64_diff_runner`)",
                diff_runner.display()
            ));
        }
        if !f.flag_bool("--json") {
            eprintln!(
                "WARNING: rv64_diff_runner not found at {}; running QEMU-only evaluation without Lean WrelaCore.Isa.Rv64 cross-check (pass --require-isa-oracle to fail closed)",
                diff_runner.display()
            );
        }
    }
    let isa_oracle_warning: Option<String> = if !has_diff_runner {
        Some(format!(
            "rv64_diff_runner not found at {}; QEMU-only evaluation without Lean WrelaCore.Isa.Rv64 cross-check",
            diff_runner.display()
        ))
    } else {
        None
    };

    let allow_zkr = f.flag_bool("--allow-zkr");
    let (_, words) = read_program_file_with_zkr(Path::new(f.req_str("--bin")?), allow_zkr)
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
                Some(s) => {
                    let v = parse_u64_token(s)?;
                    if v > MAX_OUTPUT_WORDS as u64 {
                        return Err(format!(
                            "--out-words ({v}) exceeds ABI limit MAX_OUTPUT_WORDS ({MAX_OUTPUT_WORDS})"
                        ));
                    }
                    usize::try_from(v)
                        .map_err(|_| format!("--out-words ({v}) exceeds platform usize"))?
                }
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
            let VerifiedRunOutput::Pure(out) =
                run_verified_binary_with_zkr(&words, &flat_inputs, elf_mode, allow_zkr)
                    .map_err(|e| e.to_string())?
            else {
                unreachable!()
            };
            if let Some(ref isa) = isa_out {
                if out_is_array {
                    if isa.out != out.out_words {
                        return Err(format!(
                            "Lean WrelaCore.Isa.Rv64 (out={:?}) and qemu-riscv64 (out={:?}) disagreed",
                            isa.out, out.out_words
                        ));
                    }
                } else if isa.x10 != out.scalar {
                    return Err(format!(
                        "Lean WrelaCore.Isa.Rv64 (x10={}) and qemu-riscv64 (x10={}) disagreed",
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
                if let Some(ref warn) = isa_oracle_warning {
                    fields.push(("isa_oracle_warning", JsonValue::Str(warn.clone())));
                }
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
            if f.flag_str("--input2").is_some() || f.flag_str("--inputs").is_some() {
                return Err(
                    "--input2 and --inputs are only valid for pure mode; machine mode accepts --state <csv> or --input <csv>"
                        .to_string(),
                );
            }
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
                Some(s) => {
                    let v = parse_u64_token(s)?;
                    if v > MAX_OUTPUT_WORDS as u64 {
                        return Err(format!(
                            "--out-words ({v}) exceeds ABI limit MAX_OUTPUT_WORDS ({MAX_OUTPUT_WORDS})"
                        ));
                    }
                    usize::try_from(v)
                        .map_err(|_| format!("--out-words ({v}) exceeds platform usize"))?
                }
                None => inputs.len(),
            };
            let max_effects = match f.flag_str("--max-effects") {
                Some(s) => {
                    let v = parse_u64_token(s)?;
                    if v > MAX_EFFECTS as u64 {
                        return Err(format!(
                            "--max-effects ({v}) exceeds ABI limit MAX_EFFECTS ({MAX_EFFECTS})"
                        ));
                    }
                    usize::try_from(v)
                        .map_err(|_| format!("--max-effects ({v}) exceeds platform usize"))?
                }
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
            let out = run_machine_qemu_with_zkr(
                &words,
                &inputs,
                cmd,
                cmd_args,
                out_words,
                max_effects,
                allow_zkr,
            )
            .map_err(|e| e.to_string())?;
            if let Some(ref isa) = isa_out
                && (isa.x10 != out.status
                    || isa.x11 != out.reply
                    || isa.x12 != out.effects.len() as u64
                    || isa.out != out.post_state)
            {
                return Err(format!(
                    "Lean WrelaCore.Isa.Rv64 (status={}, reply={}, effs={}, post={:?}) and qemu-riscv64 (status={}, reply={}, effs={}, post={:?}) disagreed",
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
                        JsonValue::Array(out.post_state.into_iter().map(JsonValue::Uint).collect()),
                    ),
                    ("effects", JsonValue::Array(effs_json)),
                    ("isa_checked", JsonValue::Bool(isa_out.is_some())),
                ];
                if let Some(ref warn) = isa_oracle_warning {
                    fields.push(("isa_oracle_warning", JsonValue::Str(warn.clone())));
                }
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
            "--target",
            "--cost",
            "--challenge-lean",
            "--solution-lean",
            "--prooflib",
            "--stdlib",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    f.ensure_no_positionals("try-proof")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let spec_path = Path::new(f.req_str("--spec")?);
    let raw_spec = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    if !wrela_spec::canonical::is_canonical_source(&raw_spec) {
        return Err(format!(
            "spec {} is not a canonical specification (use `wrela expand` first)",
            spec_path.display()
        ));
    }
    let defaults_bytes = read_defaults_bytes(&root)?;
    let checked = wrela_spec::canonical::check_canonical_bytes(&raw_spec, &defaults_bytes, &[])
        .map_err(|e| format!("canonical check failed for {}: {e}", spec_path.display()))?;
    let allow_zkr = checked
        .bundle
        .deploy
        .as_ref()
        .is_some_and(|d| d.target.to_ascii_lowercase().contains("zkr"));
    let (_, words) = read_program_file_with_zkr(Path::new(f.req_str("--bin")?), allow_zkr)
        .map_err(|e| e.to_string())?;
    let cost =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    let challenge = checked
        .emit_challenge_lean(&words, &cost, checked.min_n, checked.max_n)
        .map_err(|e| format!("failed to emit canonical Challenge.lean: {e}"))?;
    let solution = fs::read_to_string(f.req_str("--solution-lean")?)
        .map_err(|e| format!("failed to read --solution-lean: {e}"))?;
    // Match `wrela admit`: when `--prooflib` is omitted, automatically load the active verified
    // prooflib DAG from `.cas/heads/prooflib` (if bound to the current `kernel_id`).
    if f.flag_str("--prooflib").is_some() && f.flag_str("--stdlib").is_some() {
        return Err("specify at most one of --prooflib or --stdlib, not both".to_string());
    }
    let mut _cas_stdlib_guard: Option<TempDirGuard> = None;
    let stdlib_mounts: Vec<StdlibMount> =
        match f.flag_str("--prooflib").or_else(|| f.flag_str("--stdlib")) {
            Some(p) => collect_stdlib_sources(Path::new(p))
                .map_err(|e| e.to_string())?
                .into_iter()
                .map(|(name, bytes)| StdlibMount::from_source(name, bytes))
                .collect(),
            None => {
                if let Ok(kid) = core_kernel_identity_digest(&root) {
                    match cas.verify_verified_prooflib(kid, Some(&root)) {
                        Ok(Some(rec)) => {
                            let (mounts, dir) = materialize_verified_prooflib_mounts(&rec)?;
                            _cas_stdlib_guard = Some(dir);
                            mounts
                        }
                        Ok(None)
                        | Err(
                            CasError::CoreKernelIdMismatch { .. }
                            | CasError::TargetConeIdMismatch { .. },
                        ) => Vec::new(),
                        Err(e) => return Err(e.to_string()),
                    }
                } else {
                    Vec::new()
                }
            }
        };

    let rep = try_proof_via_admit(&root, &challenge, &solution, &stdlib_mounts)?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("ok", JsonValue::Bool(rep.ok)),
            ("stdout", JsonValue::Str(rep.stdout.clone())),
            ("stderr", JsonValue::Str(rep.stderr.clone())),
        ]);
        println!("{}", out.to_pretty_string());
    } else if rep.ok {
        println!(
            "try-proof OK (single-kernel feedback only; run `wrela admit` for 6-kernel admission)"
        );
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
    f.ensure_no_positionals("ls")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));

    let filter_bid: Option<wrela_admit::sha256::BehaviorId> = match f.flag_str("--spec") {
        Some(sp) => Some(to_admit_behavior_id(
            resolve_spec_ids(Path::new(sp), &root)?.1,
        )),
        None => None,
    };

    let heads = cas.list_verified_heads().map_err(|e| e.to_string())?;

    let mut head_items = Vec::new();
    let mut indexed_candidates = Vec::new();
    for (slot, head) in &heads {
        if let Some(bid) = filter_bid {
            let matches = match slot {
                HeadSlot::Candidates(b) | HeadSlot::Archive(b) => *b == bid,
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
            (
                "core_kernel_id",
                JsonValue::Str(top.core_kernel_id.to_hex()),
            ),
            ("kernel_id", JsonValue::Str(top.core_kernel_id.to_hex())),
            (
                "target_cone_id",
                JsonValue::Str(top.target_cone_id.to_hex()),
            ),
            ("lineage_len", JsonValue::from(chain.len())),
            ("reason", JsonValue::Str(top.reason.clone())),
        ]));
        if let HeadSlot::Candidates(bid) = slot
            && let Ok(Some((_, _, idx))) = cas.read_candidate_index(*bid)
        {
            let active_ids = idx.active_receipt_ids();
            let cands: Vec<JsonValue> = idx
                .candidates
                .values()
                .map(|e| {
                    JsonValue::object(vec![
                        ("receipt_id", JsonValue::Str(e.receipt_id.to_hex())),
                        ("target_id", JsonValue::Str(e.target_id.to_hex())),
                        (
                            "execution_plan_id",
                            JsonValue::Str(e.execution_plan_id.to_hex()),
                        ),
                        ("memory_mode", JsonValue::from(e.memory_mode.as_str())),
                        ("target_arch", JsonValue::from(e.target_arch.as_str())),
                        ("isa_profile", JsonValue::from(e.isa_profile.as_str())),
                        ("mem_profile", JsonValue::from(e.mem_profile.as_str())),
                        (
                            "artifact_format",
                            JsonValue::from(e.artifact_format.as_str()),
                        ),
                        (
                            "artifact_sha256",
                            JsonValue::Str(e.artifact_sha256.to_hex()),
                        ),
                        ("artifact_len", JsonValue::Uint(e.artifact_len)),
                        (
                            "is_active",
                            JsonValue::Bool(active_ids.contains(&e.receipt_id)),
                        ),
                    ])
                })
                .collect();
            indexed_candidates.push(JsonValue::object(vec![
                ("behavior_id", JsonValue::Str(bid.to_hex())),
                ("candidates", JsonValue::Array(cands)),
            ]));
        }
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
            ("indexed_candidates", JsonValue::Array(indexed_candidates)),
            ("archive", archive_json.unwrap_or(JsonValue::Null)),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!("Verified heads ({}):", head_items.len());
        for item in &head_items {
            println!(
                "  {} -> target={} (lineage={}, kernel={})",
                item.req_str("slot").unwrap_or(""),
                &item.req_str("target_digest").unwrap_or("")
                    [..12.min(item.req_str("target_digest").unwrap_or("").len())],
                item.req_u64("lineage_len").unwrap_or(0),
                &item.req_str("kernel_id").unwrap_or("")
                    [..12.min(item.req_str("kernel_id").unwrap_or("").len())],
            );
        }
    }
    Ok(())
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas", "--root"], &["--json"])?;
    f.ensure_max_positionals(1, "inspect")?;
    let target = f.positionals.first().ok_or_else(|| {
        "usage: wrela inspect <digest_or_slot> [--cas <dir>] [--root <dir>] [--json]".to_string()
    })?;
    let explicit_root = f.flag_str("--root");
    let cas = resolve_cas_store(f.flag_str("--cas"), explicit_root);
    let current_kid = match explicit_root {
        Some(r) => Some(core_kernel_identity_digest(Path::new(r)).map_err(|e| e.to_string())?),
        None => core_kernel_identity_digest(&resolve_repo_root(None)).ok(),
    };

    let out = if let Ok(slot) = HeadSlot::parse_slot_key(target) {
        let head = cas
            .read_head(&slot)
            .map_err(|e| e.to_string())?
            .ok_or_else(|| format!("verified head '{}' not found", slot.canonical_slot_key()))?;
        let chain = cas
            .verify_install_chain(&slot, head.record_digest)
            .map_err(|e| e.to_string())?;
        let head_kid = chain[0].1.core_kernel_id;
        let head_cone = chain[0].1.target_cone_id;
        if let (Some(_), Some(expected)) = (explicit_root, current_kid)
            && head_kid != expected
        {
            return Err(format!(
                "core_kernel_id mismatch for head '{}': expected {expected}, found {head_kid}",
                slot.canonical_slot_key()
            ));
        }
        let kid_matches = current_kid.map(|c| c == head_kid);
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
            ("core_kernel_id", JsonValue::Str(head_kid.to_hex())),
            ("kernel_id", JsonValue::Str(head_kid.to_hex())),
            ("target_cone_id", JsonValue::Str(head_cone.to_hex())),
            (
                "kernel_id_matches",
                match kid_matches {
                    Some(b) => JsonValue::Bool(b),
                    None => JsonValue::Null,
                },
            ),
            ("head", head.to_json()),
            ("lineage", JsonValue::Array(lineage)),
            ("target", target_json),
        ])
    } else if let Ok(dig) = wrela_admit::sha256::Digest::from_hex(target) {
        if cas.receipt_path(dig).is_file() {
            let receipt = cas.get_verified_receipt(dig).map_err(|e| e.to_string())?;
            if let (Some(_), Some(expected)) = (explicit_root, current_kid)
                && receipt.body.core_kernel_id != expected
            {
                return Err(format!(
                    "core_kernel_id mismatch for receipt {dig}: expected {expected}, found {}",
                    receipt.body.core_kernel_id
                ));
            }
            let kid_matches = current_kid.map(|c| c == receipt.body.core_kernel_id);
            JsonValue::object(vec![
                ("kind", JsonValue::from("verified_receipt")),
                (
                    "kernel_id_matches",
                    match kid_matches {
                        Some(b) => JsonValue::Bool(b),
                        None => JsonValue::Null,
                    },
                ),
                ("receipt", receipt.to_json()),
            ])
        } else {
            let disk_path = cas.object_path(dig);
            match cas.get_verified_object(dig) {
                Ok(bytes) => {
                    if is_zstd_bytes(&bytes) {
                        let raw = zstd_decompress(&bytes)
                            .map_err(|e| format!("corrupt zstd verified object {dig}: {e}"))?;
                        JsonValue::object(vec![
                            ("kind", JsonValue::from("verified_zstd_object")),
                            ("digest", JsonValue::Str(dig.to_hex())),
                            ("compressed", JsonValue::Bool(true)),
                            ("bytes", JsonValue::from(bytes.len())),
                            ("uncompressed_bytes", JsonValue::from(raw.len())),
                        ])
                    } else if let Ok(text) = std::str::from_utf8(&bytes)
                        && let Ok(parsed) = parse_json(text)
                    {
                        let obj_kind = if let Ok(rec) = InstallRecord::from_json(&parsed) {
                            if let (Some(_), Some(expected)) = (explicit_root, current_kid)
                                && rec.core_kernel_id != expected
                            {
                                return Err(format!(
                                    "core_kernel_id mismatch for install_record {dig}: expected {expected}, found {}",
                                    rec.core_kernel_id
                                ));
                            }
                            "install_record"
                        } else if CandidateIndex::from_json(&parsed).is_ok() {
                            "candidate_index"
                        } else if SpecStdlibManifest::from_json(&parsed).is_ok() {
                            "spec_stdlib_manifest"
                        } else if ProoflibManifest::from_json(&parsed).is_ok() {
                            "prooflib_manifest"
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
                Err(CasError::CorruptObject { .. })
                    if disk_path.is_file()
                        && fs::read(&disk_path)
                            .map(|b| is_zstd_bytes(&b))
                            .unwrap_or(false) =>
                {
                    let raw = cas
                        .get_verified_export_object(dig)
                        .map_err(|e| e.to_string())?;
                    let compressed_len = fs::metadata(&disk_path).map(|m| m.len()).unwrap_or(0);
                    JsonValue::object(vec![
                        ("kind", JsonValue::from("verified_zstd_object")),
                        ("digest", JsonValue::Str(dig.to_hex())),
                        ("compressed", JsonValue::Bool(true)),
                        ("bytes", JsonValue::Uint(compressed_len)),
                        ("uncompressed_bytes", JsonValue::from(raw.len())),
                    ])
                }
                Err(e) => return Err(e.to_string()),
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

fn dir_size_bytes(path: &Path) -> u64 {
    let Ok(meta) = fs::symlink_metadata(path) else {
        return 0;
    };
    if meta.file_type().is_symlink() || meta.file_type().is_file() {
        return meta.len();
    }
    if !meta.file_type().is_dir() {
        return 0;
    }
    let mut total = 0u64;
    if let Ok(rd) = fs::read_dir(path) {
        for entry in rd.flatten() {
            total = total.saturating_add(dir_size_bytes(&entry.path()));
        }
    }
    total
}

fn prune_stale_runtime_cache(
    root: &Path,
    current_kid: CoreKernelId,
    dry_run: bool,
) -> Result<(usize, u64), String> {
    let cache_root = root.join(".wrela-runtime").join("cache");
    if !cache_root.is_dir() {
        return Ok((0, 0));
    }
    let current_hex = current_kid.to_hex();
    let mut pruned_dirs = 0usize;
    let mut reclaimed_bytes = 0u64;
    let mut entries = Vec::new();
    for entry_res in fs::read_dir(&cache_root)
        .map_err(|e| format!("failed to read {}: {e}", cache_root.display()))?
    {
        let entry = entry_res
            .map_err(|e| format!("failed to read entry in {}: {e}", cache_root.display()))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        entries.push((name, entry.path()));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    for (name, path) in entries {
        if name == current_hex {
            continue;
        }
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| format!("failed to inspect cache entry {}: {e}", path.display()))?;
        let sz = dir_size_bytes(&path);
        if !dry_run {
            if meta.file_type().is_dir() && !meta.file_type().is_symlink() {
                fs::remove_dir_all(&path).map_err(|e| {
                    format!("failed to remove stale cache dir {}: {e}", path.display())
                })?;
            } else {
                fs::remove_file(&path).map_err(|e| {
                    format!("failed to remove stale cache entry {}: {e}", path.display())
                })?;
            }
        }
        pruned_dirs += 1;
        reclaimed_bytes = reclaimed_bytes.saturating_add(sz);
    }
    Ok((pruned_dirs, reclaimed_bytes))
}

fn cmd_gc(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas", "--root"], &["--dry-run", "--json"])?;
    f.ensure_no_positionals("gc")?;
    let explicit_root = f.flag_str("--root");
    let cas = resolve_cas_store(f.flag_str("--cas"), explicit_root);
    let dry_run = f.flag_bool("--dry-run");
    let current_kid = match explicit_root {
        Some(r) => Some((
            PathBuf::from(r),
            core_kernel_identity_digest(Path::new(r)).map_err(|e| e.to_string())?,
        )),
        None => {
            let inferred = resolve_repo_root(None);
            core_kernel_identity_digest(&inferred)
                .ok()
                .map(|k| (inferred, k))
        }
    };

    let rep = cas.gc(dry_run).map_err(|e| e.to_string())?;
    let (pruned_cache_dirs, reclaimed_cache_bytes) = match current_kid {
        Some((ref root_dir, kid)) => prune_stale_runtime_cache(root_dir, kid, dry_run)?,
        None => (0, 0),
    };

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("live_objects", JsonValue::from(rep.live_objects)),
            ("deleted_objects", JsonValue::from(rep.deleted_objects)),
            ("deleted_receipts", JsonValue::from(rep.deleted_receipts)),
            ("reclaimed_bytes", JsonValue::Uint(rep.reclaimed_bytes)),
            ("pruned_cache_dirs", JsonValue::from(pruned_cache_dirs)),
            (
                "reclaimed_cache_bytes",
                JsonValue::Uint(reclaimed_cache_bytes),
            ),
            ("dry_run", JsonValue::Bool(rep.dry_run)),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "GC{}: live={} deleted_objects={} deleted_receipts={} reclaimed={}B pruned_cache_dirs={} reclaimed_cache={}B",
            if rep.dry_run { " [dry-run]" } else { "" },
            rep.live_objects,
            rep.deleted_objects,
            rep.deleted_receipts,
            rep.reclaimed_bytes,
            pruned_cache_dirs,
            reclaimed_cache_bytes
        );
    }
    Ok(())
}

fn cmd_recover(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--spec", "--receipt", "--reason", "--cas", "--root"],
        &[
            "--stdlib",
            "--prooflib",
            "--compiler",
            "--force-rollback",
            "--json",
        ],
    )?;
    f.ensure_no_positionals("recover")?;
    let mode_count = usize::from(f.flag_str("--spec").is_some())
        + usize::from(f.flag_bool("--stdlib"))
        + usize::from(f.flag_bool("--prooflib"))
        + usize::from(f.flag_bool("--compiler"));
    if mode_count > 1 {
        return Err(
            "specify exactly one of --spec <spec.wrela>, --stdlib, --prooflib, or --compiler"
                .to_string(),
        );
    }
    if f.flag_bool("--prooflib") {
        return recover_prooflib_with_flags(&f);
    }
    if f.flag_bool("--stdlib") {
        return recover_stdlib_with_flags(&f);
    }
    if f.flag_bool("--compiler") {
        return recover_compiler_with_flags(&f);
    }
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let (_, behavior_id, _) = resolve_spec_ids(Path::new(f.req_str("--spec")?), &root)?;
    let receipt_id = Digest::from_hex(f.req_str("--receipt")?)
        .map_err(|e| format!("invalid --receipt digest: {e}"))?;
    let reason = f
        .flag_str("--reason")
        .unwrap_or("explicit operator recovery");

    let rec_digest = recover_app_via_admit(
        &root,
        cas.root(),
        to_admit_behavior_id(behavior_id),
        to_admit_digest(receipt_id),
        reason,
        f.flag_bool("--force-rollback"),
    )?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Recovered verified app head app/{} from receipt {} (record {})",
            behavior_id, receipt_id, rec_digest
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
    f.ensure_no_positionals("recover-stdlib")?;
    recover_stdlib_with_flags(&f)
}

fn cmd_recover_prooflib(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--receipt", "--reason", "--cas", "--root"],
        &["--force-rollback", "--json"],
    )?;
    f.ensure_no_positionals("recover-prooflib")?;
    recover_prooflib_with_flags(&f)
}

fn recover_prooflib_with_flags(f: &ParsedFlags) -> Result<(), String> {
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let receipt_id = Digest::from_hex(f.req_str("--receipt")?)
        .map_err(|e| format!("invalid --receipt digest: {e}"))?;
    let reason = f
        .flag_str("--reason")
        .unwrap_or("explicit operator prooflib recovery");

    let rec_digest = recover_prooflib_via_admit(
        &root,
        cas.root(),
        to_admit_digest(receipt_id),
        reason,
        f.flag_bool("--force-rollback"),
    )?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("slot", JsonValue::from("prooflib")),
            ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Recovered verified prooflib head from receipt {} (record {})",
            receipt_id, rec_digest
        );
    }
    Ok(())
}

fn recover_compiler_with_flags(f: &ParsedFlags) -> Result<(), String> {
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let receipt_id = Digest::from_hex(f.req_str("--receipt")?)
        .map_err(|e| format!("invalid --receipt digest: {e}"))?;
    let reason = f
        .flag_str("--reason")
        .unwrap_or("explicit operator Stage-2 compiler recovery");

    let rec_digest = recover_compiler_via_admit(
        &root,
        cas.root(),
        to_admit_digest(receipt_id),
        reason,
        f.flag_bool("--force-rollback"),
    )?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("slot", JsonValue::from("compiler")),
            ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Recovered verified Stage-2 compiler head from receipt {} (record {})",
            receipt_id, rec_digest
        );
    }
    Ok(())
}

fn recover_stdlib_with_flags(f: &ParsedFlags) -> Result<(), String> {
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let receipt_id = Digest::from_hex(f.req_str("--receipt")?)
        .map_err(|e| format!("invalid --receipt digest: {e}"))?;
    let reason = f
        .flag_str("--reason")
        .unwrap_or("explicit operator stdlib recovery");

    let rec_digest = recover_stdlib_via_admit(
        &root,
        cas.root(),
        to_admit_digest(receipt_id),
        reason,
        f.flag_bool("--force-rollback"),
    )?;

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
    use wrela_serve_core::{DispatchedEffect, REDACTED_SECRET_MARKER};
    use wrela_spec::canonical::{
        CanonBinOp, CanonDurability, CanonEffectCall, CanonExpr, CanonHandler, CanonParam,
        CanonStateField, CanonTransition, CanonType,
    };

    #[test]
    fn canonical_transition_meta_scrubs_secret_type_fields_and_effect_args() {
        let tr = CanonTransition {
            name: "secret_vault".into(),
            states: vec![
                CanonStateField {
                    durability: CanonDurability::Secret,
                    name: "vault_key".into(),
                    ty: CanonType::U64,
                    init: CanonExpr::U64Lit(0),
                },
                CanonStateField {
                    durability: CanonDurability::Durable,
                    name: "typed_secret".into(),
                    ty: CanonType::Secret(Box::new(CanonType::U64)),
                    init: CanonExpr::U64Lit(0),
                },
                CanonStateField {
                    durability: CanonDurability::Ephemeral,
                    name: "ephem_secret".into(),
                    ty: CanonType::Secret(Box::new(CanonType::U64)),
                    init: CanonExpr::U64Lit(0),
                },
                CanonStateField {
                    durability: CanonDurability::Durable,
                    name: "pub_count".into(),
                    ty: CanonType::U64,
                    init: CanonExpr::U64Lit(10),
                },
            ],
            invariants: Vec::new(),
            conserves: Vec::new(),
            releases: Vec::new(),
            handlers: vec![CanonHandler {
                name: "rotate".into(),
                params: vec![
                    CanonParam {
                        name: "delta".into(),
                        ty: CanonType::U64,
                    },
                    CanonParam {
                        name: "new_pin".into(),
                        ty: CanonType::Secret(Box::new(CanonType::U64)),
                    },
                ],
                ok_ty: CanonType::Secret(Box::new(CanonType::U64)),
                err_ty: CanonType::U64,
                dom: CanonExpr::BoolLit(true),
                accept: CanonExpr::BoolLit(true),
                changes: vec!["vault_key".into(), "pub_count".into()],
                emits: vec![
                    CanonEffectCall {
                        name: "audit_param".into(),
                        args: vec![
                            CanonExpr::BinOp {
                                op: CanonBinOp::Add,
                                lhs: Box::new(CanonExpr::Var("new_pin".into())),
                                rhs: Box::new(CanonExpr::U64Lit(1)),
                            },
                            CanonExpr::Next("pub_count".into()),
                        ],
                    },
                    CanonEffectCall {
                        name: "audit_state".into(),
                        args: vec![
                            CanonExpr::Old("vault_key".into()),
                            CanonExpr::Next("typed_secret".into()),
                            CanonExpr::Var("ephem_secret".into()),
                        ],
                    },
                ],
                ensure: CanonExpr::BoolLit(true),
            }],
        };

        let bid = wrela_admit::sha256::BehaviorId::new(wrela_admit::sha256::sha256(b"test_bid"));
        let did = wrela_admit::sha256::DeployId::new(wrela_admit::sha256::sha256(b"test_did"));
        let meta = canonical_transition_to_machine_meta(&tr, bid, did, 4).unwrap();

        // All 3 secret state fields (durability=Secret OR CanonType::Secret) are marked secret.
        assert_eq!(meta.abi_secret_indices, vec![0, 1, 2]);
        assert_eq!(meta.durable_word_indices, vec![0, 1, 3]);
        assert!(meta.secret_mask.is_secret_word(0));
        assert!(meta.secret_mask.is_secret_word(1));
        assert!(meta.secret_mask.is_secret_word(2));
        assert!(!meta.secret_mask.is_secret_word(3));

        // Secret effect args are populated for both secret param expressions and secret state refs.
        assert!(meta.secret_mask.is_secret_effect_arg("audit_param", 0));
        assert!(!meta.secret_mask.is_secret_effect_arg("audit_param", 1));
        assert!(meta.secret_mask.is_secret_effect_arg("audit_state", 0));
        assert!(meta.secret_mask.is_secret_effect_arg("audit_state", 1));
        assert!(meta.secret_mask.is_secret_effect_arg("audit_state", 2));

        // Verify live JSON redaction of the emitted effect word!
        let canary = 0xDEAD_BEEF_CAFE_BABEu64;
        let eff = DispatchedEffect {
            seq: 1,
            index: 0,
            tag: 0,
            port: "audit_param".into(),
            args: vec![canary, 42],
            secret_arg_mask: meta.secret_mask.effect_secret_arg_mask("audit_param", 2),
        };
        let rendered = eff.to_json_with_mask(&meta.secret_mask);
        let args = rendered.req_array("args").unwrap();
        assert_eq!(args[0].as_str(), Some(REDACTED_SECRET_MARKER));
        assert_eq!(args[1].as_u64(), Some(42));
        assert!(!rendered.to_canonical_string().contains(&canary.to_string()));
    }
}
