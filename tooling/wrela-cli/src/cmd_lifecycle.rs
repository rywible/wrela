//! Lifecycle TCB CLI subcommands delegating admission strictly to the adjacent `wrela-admit` binary:
//! - 6-kernel CAS Refutation Proofs (`refute` -> `.cas/heads/refutation/<behavior_id>`)
//! - 6-kernel Prior-Epoch Receipt Lifting (`lift-receipt` -> `.cas/heads/lift/<behavior_id>`)
//! - 6-kernel Stage-2 Verified Compiler Admission (`admit-compiler` -> `.cas/heads/compiler`)
//! - Structured `ExtendedSpecMeta` JSON serialization for `check-spec`.

use std::fs;
use std::path::Path;

use wrela_admit::elf::{MAX_INPUT_WORDS, decode_program_bytes, read_program_file};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_policy::bridge::{to_admit_digest, to_spec_cost_bound};
use wrela_policy::challenge::{
    emit_lift_challenge_lean, emit_lift_solution_lean, emit_refute_challenge_lean,
};
use wrela_policy::scratch::TempDirGuard;
use wrela_spec::{CostBound, Digest, ExtendedSpecKind, ExtendedSpecMeta};

use crate::admit_exec::{push_spec_tlv_args, push_stdlib_mount_args, run_wrela_admit_json};
use crate::cli::{
    ParsedFlags, load_and_check_spec, reject_unlowered_v3_behavior,
    reject_v3_behavior_for_v2_only_path, resolve_cas_store, resolve_repo_root,
};
use crate::load_stdlib_modules_for_proof;

const MAX_STAGE2_BOUND_PER_N: u64 = 10_000_000;
const MAX_STAGE2_BOUND_CONST: u64 = 10_000_000;

/// Canonical lowercase string tag for `ExtendedSpecKind`.
pub const fn extended_spec_kind_str(kind: ExtendedSpecKind) -> &'static str {
    match kind {
        ExtendedSpecKind::Pure => "pure",
        ExtendedSpecKind::Machine => "machine",
        ExtendedSpecKind::Compose => "compose",
        ExtendedSpecKind::Stream => "stream",
        ExtendedSpecKind::Relate => "relate",
        ExtendedSpecKind::Protocol => "protocol",
        ExtendedSpecKind::Crn => "crn",
        ExtendedSpecKind::Vocab => "vocab",
        ExtendedSpecKind::AsyncCompose => "async_compose",
    }
}

/// Serializes `ExtendedSpecMeta` cleanly into structured JSON for `wrela check-spec --json`.
pub fn spec_v3_meta_to_json(meta: &ExtendedSpecMeta) -> JsonValue {
    let opt_u64 = |v: Option<u64>| v.map_or(JsonValue::Null, JsonValue::Uint);
    let opt_str = |v: Option<&str>| v.map_or(JsonValue::Null, JsonValue::from);

    let extern_ports: Vec<JsonValue> = meta
        .extern_ports
        .iter()
        .map(|ep| {
            JsonValue::object(vec![
                ("name", JsonValue::from(ep.name.as_str())),
                (
                    "effects",
                    JsonValue::Array(
                        ep.effects
                            .iter()
                            .map(|s| JsonValue::from(s.as_str()))
                            .collect(),
                    ),
                ),
                (
                    "events",
                    JsonValue::Array(
                        ep.events
                            .iter()
                            .map(|s| JsonValue::from(s.as_str()))
                            .collect(),
                    ),
                ),
                (
                    "assumptions",
                    JsonValue::Array(
                        ep.assumptions
                            .iter()
                            .map(|s| JsonValue::from(s.as_str()))
                            .collect(),
                    ),
                ),
            ])
        })
        .collect();

    let deploy_telemetry = meta
        .deploy_telemetry
        .as_ref()
        .map_or(JsonValue::Null, |tel| {
            JsonValue::object(vec![
                ("retention_secs", JsonValue::Uint(tel.retention_secs)),
                ("retention_ns", JsonValue::Uint(tel.retention_ns)),
                ("max_size_bytes", JsonValue::Uint(tel.max_size_bytes)),
                ("replays", JsonValue::from(tel.replays.as_str())),
                ("sink", JsonValue::from(tel.sink.as_str())),
                ("sink_endpoint", opt_str(tel.sink_endpoint.as_deref())),
            ])
        });

    let deploy_topology = meta
        .deploy_topology
        .as_ref()
        .map_or(JsonValue::Null, |topo| {
            JsonValue::object(vec![
                ("nodes", opt_u64(topo.nodes)),
                (
                    "replicas",
                    JsonValue::object(
                        topo.replicas
                            .iter()
                            .map(|(k, v)| (k.as_str(), JsonValue::Uint(*v)))
                            .collect(),
                    ),
                ),
                ("failure_domains", opt_str(topo.failure_domains.as_deref())),
                (
                    "placements",
                    JsonValue::Array(
                        topo.placements
                            .iter()
                            .map(|(r, t)| {
                                JsonValue::object(vec![
                                    ("role", JsonValue::from(r.as_str())),
                                    ("target", JsonValue::from(t.as_str())),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "transports",
                    JsonValue::Array(
                        topo.transports
                            .iter()
                            .map(|(s, p)| {
                                JsonValue::object(vec![
                                    ("scope", JsonValue::from(s.as_str())),
                                    ("protocol", JsonValue::from(p.as_str())),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "coord",
                    topo.coord.map_or(JsonValue::Null, |(x, y)| {
                        JsonValue::Array(vec![JsonValue::Uint(x), JsonValue::Uint(y)])
                    }),
                ),
                ("neighborhood", opt_u64(topo.neighborhood)),
                ("max_wire_length", opt_u64(topo.max_wire_length)),
            ])
        });

    let deploy_optimize = meta
        .deploy_optimize
        .as_ref()
        .map_or(JsonValue::Null, |opt| {
            JsonValue::object(vec![
                ("is_pareto", JsonValue::Bool(opt.is_pareto)),
                (
                    "goals",
                    JsonValue::Array(
                        opt.goals
                            .iter()
                            .map(|(d, m)| {
                                JsonValue::object(vec![
                                    ("direction", JsonValue::from(d.as_str())),
                                    ("metric", JsonValue::from(m.as_str())),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "critics",
                    JsonValue::Array(
                        opt.critics
                            .iter()
                            .map(|c| JsonValue::from(c.as_str()))
                            .collect(),
                    ),
                ),
            ])
        });

    JsonValue::object(vec![
        ("is_v3_plus", JsonValue::Bool(meta.is_v3_plus)),
        (
            "has_v3_plus_behavior",
            JsonValue::Bool(meta.has_v3_plus_behavior),
        ),
        (
            "has_v3_plus_deploy",
            JsonValue::Bool(meta.has_v3_plus_deploy),
        ),
        (
            "spec_kind",
            JsonValue::from(extended_spec_kind_str(meta.spec_kind)),
        ),
        (
            "stratification_level",
            JsonValue::Uint(meta.stratification_level),
        ),
        (
            "secret_fields",
            JsonValue::Array(
                meta.secret_fields
                    .iter()
                    .map(|s| JsonValue::from(s.as_str()))
                    .collect(),
            ),
        ),
        (
            "secret_word_indices",
            JsonValue::Array(
                meta.secret_word_indices
                    .iter()
                    .copied()
                    .map(JsonValue::from)
                    .collect(),
            ),
        ),
        (
            "linear_types",
            JsonValue::Array(
                meta.linear_types
                    .iter()
                    .map(|s| JsonValue::from(s.as_str()))
                    .collect(),
            ),
        ),
        ("extern_ports", JsonValue::Array(extern_ports)),
        (
            "vocab_imports",
            JsonValue::Array(
                meta.vocab_imports
                    .iter()
                    .map(|s| JsonValue::from(s.as_str()))
                    .collect(),
            ),
        ),
        ("has_critic", JsonValue::Bool(meta.has_critic)),
        ("target_isa", opt_str(meta.target_isa.as_deref())),
        ("recover_steps", opt_u64(meta.recover_steps)),
        ("productive_stream", JsonValue::Bool(meta.productive_stream)),
        ("has_hyperproperty", JsonValue::Bool(meta.has_hyperproperty)),
        (
            "has_persist_barrier",
            JsonValue::Bool(meta.has_persist_barrier),
        ),
        ("has_ode", JsonValue::Bool(meta.has_ode)),
        ("erased_bits_budget", opt_u64(meta.erased_bits_budget)),
        ("queries_budget", opt_u64(meta.queries_budget)),
        ("delta_len_budget", opt_u64(meta.delta_len_budget)),
        ("deadline_ns", opt_u64(meta.deadline_ns)),
        ("jitter_ns", opt_u64(meta.jitter_ns)),
        ("deploy_telemetry", deploy_telemetry),
        ("deploy_topology", deploy_topology),
        ("deploy_optimize", deploy_optimize),
    ])
}

/// Validates Stage-2 checker or compiler cost bounds against safe ABI ceilings.
pub fn validate_stage2_cost_ceiling(cost_bound: &CostBound, label: &str) -> Result<(), String> {
    if !cost_bound.is_valid() {
        return Err(format!("{label} cost bound has zero denominator"));
    }
    let max_n = MAX_INPUT_WORDS as u64;
    let max_total: u128 = (MAX_STAGE2_BOUND_PER_N as u128)
        .saturating_mul(max_n as u128)
        .saturating_add(MAX_STAGE2_BOUND_CONST as u128);
    if cost_bound.total_steps_u128(max_n) > max_total
        || cost_bound.total_steps_u128(0) > MAX_STAGE2_BOUND_CONST as u128
    {
        return Err(format!(
            "{label} cost bound '{}' exceeds ceiling (total_steps(0) <= {MAX_STAGE2_BOUND_CONST}, total_steps({max_n}) <= {max_total})",
            cost_bound.to_csv()
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// CAS Refutation Proofs (`wrela refute`)
// ---------------------------------------------------------------------------

pub fn cmd_refute(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--solution-lean",
            "--solution-export",
            "--prooflib",
            "--stdlib",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    f.ensure_max_positionals(1, "refute")?;

    let spec_arg = match (f.flag_str("--spec"), f.positionals.first()) {
        (Some(_), Some(_)) => return Err("specify either --spec <file.wrela> or positional <file.wrela>, not both".into()),
        (Some(s), None) => s,
        (None, Some(s)) => s.as_str(),
        (None, None) => return Err("usage: wrela refute --spec <spec.wrela> --solution-lean <file.lean> [--cas <dir>] [--root <dir>] [--json]".into()),
    };
    if f.flag_str("--solution-lean").is_some() && f.flag_str("--solution-export").is_some() {
        return Err("specify exactly one of --solution-lean or --solution-export, not both".into());
    }
    if f.flag_str("--solution-lean").is_none() && f.flag_str("--solution-export").is_none() {
        return Err(
            "must specify either --solution-lean <file> or --solution-export <file>".into(),
        );
    }

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = load_and_check_spec(Path::new(spec_arg), &root)?;
    reject_unlowered_v3_behavior(&checked, "refute")?;
    if f.flag_str("--prooflib").is_some() && f.flag_str("--stdlib").is_some() {
        return Err("specify at most one of --prooflib or --stdlib, not both".into());
    }
    let prooflib_arg = f.flag_str("--prooflib").or_else(|| f.flag_str("--stdlib"));
    let loaded_stdlib = load_stdlib_modules_for_proof(prooflib_arg, &cas, &root, kernel_id)?;

    let (challenge_lean, req_const) = if checked.v3_meta.has_v3_plus_behavior {
        let ch = checked
            .emit_v3_refute_challenge_lean()
            .map_err(|e| format!("failed to emit v3 refute Challenge.lean: {e}"))?;
        (ch, "WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt")
    } else {
        let ch = emit_refute_challenge_lean(&checked.lowered)?;
        (ch, "WrelaCore.Constitution.Lift.SpecImpossible")
    };

    let tmp = TempDirGuard::create("cli_refute")?;
    let ch_path = tmp.path().join("Challenge.lean");
    fs::write(&ch_path, &challenge_lean)
        .map_err(|e| format!("failed to write staged refute Challenge.lean: {e}"))?;

    let mut admit_args = vec![
        "refute".to_string(),
        "--spec".to_string(),
        spec_arg.to_string(),
        "--behavior-id".to_string(),
        checked.behavior_id.to_hex(),
        "--challenge-lean".to_string(),
        ch_path.display().to_string(),
        "--required-const".to_string(),
        req_const.to_string(),
        "--cas".to_string(),
        cas.root().display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    push_spec_tlv_args(&mut admit_args, tmp.path(), &checked)?;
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

    let out = run_wrela_admit_json(&admit_args)?;
    if f.flag_bool("--json") {
        println!("{}", out.to_pretty_string());
    } else {
        let ref_kind = if checked.v3_meta.has_v3_plus_behavior {
            "SpecImpossibleV3"
        } else {
            "SpecImpossible"
        };
        let v = out.req_object("verdict")?;
        println!(
            "Admitted verified {ref_kind} refutation {} for '{}' (slot {}, record {}, {}/{} kernels)",
            out.req_str("receipt_id")?,
            checked.name(),
            out.req_str("slot")?,
            out.req_str("record_digest")?,
            v.req_u64("kernels_ok")?,
            v.req_u64("kernels_total")?,
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Prior-Epoch Receipt Lifting (`wrela lift-receipt`)
// ---------------------------------------------------------------------------

pub fn cmd_lift_receipt(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--v2-receipt",
            "--receipt",
            "--spec",
            "--trusted-source-kernel-id",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    f.ensure_max_positionals(1, "lift-receipt")?;

    let raw_receipt = match (f.flag_str("--v2-receipt"), f.flag_str("--receipt")) {
        (Some(_), Some(_)) => return Err("specify either --v2-receipt or --receipt, not both".into()),
        (Some(r), None) | (None, Some(r)) => r,
        (None, None) => return Err("usage: wrela lift-receipt --v2-receipt <receipt_id> --spec <spec.wrela> [--trusted-source-kernel-id <64-hex>]... [--cas <dir>] [--root <dir>] [--json]".into()),
    };
    let source_receipt_id = Digest::from_hex(raw_receipt)
        .map_err(|e| format!("invalid v2 receipt digest '{raw_receipt}': {e}"))?;

    let spec_arg = match (f.flag_str("--spec"), f.positionals.first()) {
        (Some(_), Some(_)) => {
            return Err(
                "specify either --spec <file.wrela> or positional <file.wrela>, not both".into(),
            );
        }
        (Some(s), None) => s,
        (None, Some(s)) => s.as_str(),
        (None, None) => return Err("missing required option '--spec'".into()),
    };

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = load_and_check_spec(Path::new(spec_arg), &root)?;
    reject_v3_behavior_for_v2_only_path(&checked, "lift-receipt")?;

    let raw_trusted = f.flag_strs("--trusted-source-kernel-id");
    for raw in raw_trusted {
        let _ = CoreKernelId::from_hex(raw)
            .map_err(|e| format!("invalid --trusted-source-kernel-id '{raw}': {e}"))?;
    }

    let source_receipt = cas
        .get_verified_receipt(to_admit_digest(source_receipt_id))
        .map_err(|e| e.to_string())?;
    if source_receipt.body.behavior_id.map(|b| b.to_hex()) != Some(checked.behavior_id.to_hex()) {
        return Err(format!(
            "source receipt {source_receipt_id} behavior_id ({:?}) does not match --spec '{}' behavior_id ({})",
            source_receipt.body.behavior_id.map(|b| b.to_hex()),
            checked.name(),
            checked.behavior_id
        ));
    }

    let bin_bytes = cas
        .get_verified_object(source_receipt.body.bin_digest)
        .map_err(|e| e.to_string())?;
    let words = decode_program_bytes(&bin_bytes).map_err(|e| e.to_string())?;
    let spec_cost = to_spec_cost_bound(source_receipt.body.cost_bound);
    let challenge_lean = emit_lift_challenge_lean(&checked.lowered, &words, &spec_cost)?;
    let solution_lean = emit_lift_solution_lean(&checked.lowered, &words, &spec_cost)?;

    let tmp = TempDirGuard::create("cli_lift")?;
    let ch_path = tmp.path().join("Challenge.lean");
    let sol_path = tmp.path().join("Solution.lean");
    fs::write(&ch_path, &challenge_lean)
        .map_err(|e| format!("failed to write lift Challenge.lean: {e}"))?;
    fs::write(&sol_path, &solution_lean)
        .map_err(|e| format!("failed to write lift Solution.lean: {e}"))?;

    let mut admit_args = vec![
        "lift".to_string(),
        "--v2-receipt".to_string(),
        source_receipt_id.to_hex(),
        "--spec".to_string(),
        spec_arg.to_string(),
        "--behavior-id".to_string(),
        checked.behavior_id.to_hex(),
        "--deploy-id".to_string(),
        checked.deploy_id.to_hex(),
        "--challenge-lean".to_string(),
        ch_path.display().to_string(),
        "--solution-lean".to_string(),
        sol_path.display().to_string(),
        "--cas".to_string(),
        cas.root().display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    push_spec_tlv_args(&mut admit_args, tmp.path(), &checked)?;
    if raw_trusted.is_empty() {
        admit_args.push("--trusted-source-kernel-id".to_string());
        admit_args.push(kernel_id.to_hex());
    } else {
        for raw in raw_trusted {
            admit_args.push("--trusted-source-kernel-id".to_string());
            admit_args.push(raw.clone());
        }
    }

    let out = run_wrela_admit_json(&admit_args)?;
    if f.flag_bool("--json") {
        println!("{}", out.to_pretty_string());
    } else {
        let v = out.req_object("verdict")?;
        println!(
            "Lifted prior-epoch receipt {} -> {} for '{}' (slot {}, record {}, {}/{} kernels)",
            out.req_str("source_receipt_id")?,
            out.req_str("receipt_id")?,
            checked.name(),
            out.req_str("slot")?,
            out.req_str("record_digest")?,
            v.req_u64("kernels_ok")?,
            v.req_u64("kernels_total")?,
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stage-2 Verified Compiler Admission (`wrela admit-compiler`)
// ---------------------------------------------------------------------------

pub fn cmd_admit_compiler(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--bin",
            "--cost",
            "--solution-lean",
            "--name",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    f.ensure_no_positionals("admit-compiler")?;

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let bin_path = f.req_str("--bin")?;
    let _ = read_program_file(Path::new(bin_path)).map_err(|e| e.to_string())?;
    let cost_bound =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    validate_stage2_cost_ceiling(&cost_bound, "compiler")?;
    let sol_path = f.req_str("--solution-lean")?;

    let mut admit_args = vec![
        "admit-compiler".to_string(),
        "--bin".to_string(),
        bin_path.to_string(),
        "--cost".to_string(),
        cost_bound.to_csv(),
        "--solution-lean".to_string(),
        sol_path.to_string(),
        "--cas".to_string(),
        cas.root().display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if let Some(name) = f.flag_str("--name") {
        admit_args.push("--name".to_string());
        admit_args.push(name.to_string());
    }

    let out = run_wrela_admit_json(&admit_args)?;
    if f.flag_bool("--json") {
        println!("{}", out.to_pretty_string());
    } else {
        let v = out.req_object("verdict")?;
        println!(
            "Admitted verified Stage-2 compiler '{}' ({}, {} words, {}/{} kernels, receipt {}, record {})",
            out.req_str("compiler_name")?,
            out.req_str("compiler_bin_digest")?,
            out.req_u64("word_count")?,
            v.req_u64("kernels_ok")?,
            v.req_u64("kernels_total")?,
            out.req_str("receipt_id")?,
            out.req_str("install_record_digest")?,
        );
    }
    Ok(())
}
