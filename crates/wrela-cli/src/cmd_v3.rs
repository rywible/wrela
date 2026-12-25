//! v3, v4, and v5+ CLI subcommands:
//! - Intent & Consistency Engine (`probe`, `imply`, `lint-spec`)
//! - 6-kernel CAS Refutation Proofs (`refute` -> `.cas/heads/refutation/<behavior_id>`)
//! - 6-kernel Prior-Epoch Receipt Lifting (`lift-receipt` -> `.cas/heads/lift/<behavior_id>`)
//! - 6-kernel Stage-2 Verified Compiler Admission (`admit-compiler` -> `.cas/heads/compiler`)
//! - Structured `SpecV3Metadata` JSON serialization for `check-spec`.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use wrela_gate::cas::CasStore;
use wrela_gate::comparator::{
    COMPILER_DEF_NAMES, COMPILER_THEOREM_NAMES, emit_compiler_challenge_lean,
    verify_and_admit_refutation, verify_and_lift_receipt, verify_challenge_and_solution,
};
use wrela_gate::elf::{MAX_INPUT_WORDS, read_program_file};
use wrela_gate::intent::{IntentOptions, run_imply, run_lint_spec, run_probe};
use wrela_gate::json::JsonValue;
use wrela_gate::kernel_id::kernel_identity_digest;
use wrela_spec::{CostBound, Digest, ExtendedSpecKind, SpecV3Metadata, sha256};

use crate::cli::{
    ParsedFlags, load_and_check_spec, parse_u64_token, resolve_cas_store, resolve_repo_root,
    verify_kernel_id_unchanged,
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

/// Serializes `SpecV3Metadata` cleanly into structured JSON for `wrela check-spec --json`.
pub fn spec_v3_meta_to_json(meta: &SpecV3Metadata) -> JsonValue {
    let opt_u64 = |v: Option<u64>| match v {
        Some(n) => JsonValue::Uint(n),
        None => JsonValue::Null,
    };
    let opt_str = |v: Option<&str>| match v {
        Some(s) => JsonValue::from(s),
        None => JsonValue::Null,
    };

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

    let deploy_telemetry = match &meta.deploy_telemetry {
        Some(tel) => JsonValue::object(vec![
            ("retention_secs", JsonValue::Uint(tel.retention_secs)),
            ("retention_ns", JsonValue::Uint(tel.retention_ns)),
            ("max_size_bytes", JsonValue::Uint(tel.max_size_bytes)),
            ("replays", JsonValue::from(tel.replays.as_str())),
            ("sink", JsonValue::from(tel.sink.as_str())),
            ("sink_endpoint", opt_str(tel.sink_endpoint.as_deref())),
        ]),
        None => JsonValue::Null,
    };

    let deploy_topology = match &meta.deploy_topology {
        Some(topo) => JsonValue::object(vec![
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
                        .map(|(role, target)| {
                            JsonValue::object(vec![
                                ("role", JsonValue::from(role.as_str())),
                                ("target", JsonValue::from(target.as_str())),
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
                        .map(|(scope, proto)| {
                            JsonValue::object(vec![
                                ("scope", JsonValue::from(scope.as_str())),
                                ("protocol", JsonValue::from(proto.as_str())),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "coord",
                match topo.coord {
                    Some((x, y)) => JsonValue::Array(vec![JsonValue::Uint(x), JsonValue::Uint(y)]),
                    None => JsonValue::Null,
                },
            ),
            ("neighborhood", opt_u64(topo.neighborhood)),
            ("max_wire_length", opt_u64(topo.max_wire_length)),
        ]),
        None => JsonValue::Null,
    };

    let deploy_optimize = match &meta.deploy_optimize {
        Some(opt) => JsonValue::object(vec![
            ("is_pareto", JsonValue::Bool(opt.is_pareto)),
            (
                "goals",
                JsonValue::Array(
                    opt.goals
                        .iter()
                        .map(|(dir, metric)| {
                            JsonValue::object(vec![
                                ("direction", JsonValue::from(dir.as_str())),
                                ("metric", JsonValue::from(metric.as_str())),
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
        ]),
        None => JsonValue::Null,
    };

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
        (
            "productive_stream",
            JsonValue::Bool(meta.productive_stream),
        ),
        (
            "has_hyperproperty",
            JsonValue::Bool(meta.has_hyperproperty),
        ),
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
// Intent & Consistency Engine (`probe`, `imply`, `lint-spec`)
// ---------------------------------------------------------------------------

fn parse_intent_common(
    args: &[String],
    subcommand: &str,
) -> Result<(PathBuf, PathBuf, IntentOptions, bool), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--cas",
            "--root",
            "--scratch-dir",
            "--max-steps",
            "--z3",
            "--python",
        ],
        &["--json", "--emit-lean"],
    )?;

    let spec_raw = match (f.flag_str("--spec"), f.positionals.first()) {
        (Some(_), Some(_)) => {
            return Err(format!(
                "wrela {subcommand}: specify either positional <spec.wrela> or --spec <spec.wrela>, not both"
            ));
        }
        (Some(s), None) => s,
        (None, Some(s)) => s.as_str(),
        (None, None) => {
            return Err(format!(
                "usage: wrela {subcommand} <spec.wrela> [--json] [--emit-lean] [--cas <dir>] [--root <dir>]"
            ));
        }
    };

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));

    // Resolve spec path relative to CWD when it exists locally so callers in arbitrary working
    // directories work alongside `--root <repo_root>`, otherwise let `intent.rs` join with `root`.
    let spec_candidate = Path::new(spec_raw);
    let spec_path = if spec_candidate.is_absolute() {
        spec_candidate.to_path_buf()
    } else if spec_candidate.is_file() {
        env::current_dir()
            .map(|cwd| cwd.join(spec_candidate))
            .unwrap_or_else(|_| spec_candidate.to_path_buf())
    } else {
        spec_candidate.to_path_buf()
    };

    let max_steps = match f.flag_str("--max-steps") {
        Some(raw) => {
            let v = parse_u64_token(raw)?;
            if v == 0 {
                return Err("--max-steps must be >= 1".to_string());
            }
            u32::try_from(v).map_err(|_| format!("--max-steps ({v}) exceeds u32"))?
        }
        None => IntentOptions::default().max_steps,
    };

    let opts = IntentOptions {
        python_bin: f.flag_str("--python").map(PathBuf::from),
        z3_bin: f.flag_str("--z3").map(PathBuf::from),
        scratch_root: f.flag_str("--scratch-dir").map(PathBuf::from),
        cas_root: Some(cas.root().to_path_buf()),
        max_steps,
        emit_lean: f.flag_bool("--emit-lean"),
        ..IntentOptions::default()
    };

    Ok((root, spec_path, opts, f.flag_bool("--json")))
}

/// `wrela probe <file.wrela> [--json] [--emit-lean] [--cas <dir>] [--root <dir>]`
pub fn cmd_probe(args: &[String]) -> Result<(), String> {
    let (root, spec_path, opts, as_json) = parse_intent_common(args, "probe")?;
    let report = run_probe(&root, &spec_path, &opts).map_err(|e| e.to_string())?;

    if as_json {
        println!("{}", report.raw.to_pretty_string());
    } else {
        println!(
            "probe '{}' ({}) — Z3 queries={}, badges: [PROVED]={} [ASSUMED]={} [CRITIC]={}",
            report.meta.spec_name,
            report.meta.spec_kind,
            report.meta.z3_queries,
            report.meta.badges.proved,
            report.meta.badges.assumed,
            report.meta.badges.critic
        );
        for finding in &report.findings {
            println!(
                "  {} [{}] {} ({}): {}",
                finding.badge,
                finding.severity,
                finding.category,
                finding.target,
                finding.scenario
            );
            if let Some(ref fix) = finding.suggested_fix {
                println!("    suggested fix: {fix}");
            }
            if opts.emit_lean
                && let Some(ref stub) = finding.lean_witness_stub
            {
                println!("    lean stub:\n{stub}");
            }
        }
        for g in &report.verified_guarantees {
            println!("  {} {}: {}", g.badge, g.target, g.property);
        }
        for ext in &report.extern_assumptions {
            println!(
                "  {} extern {}.{} ({} assumption(s))",
                ext.badge, ext.vocab, ext.port, ext.assumption_count
            );
        }
    }
    Ok(())
}

/// `wrela imply <file.wrela> [--json] [--cas <dir>] [--root <dir>]`
pub fn cmd_imply(args: &[String]) -> Result<(), String> {
    let (root, spec_path, opts, as_json) = parse_intent_common(args, "imply")?;
    let report = run_imply(&root, &spec_path, &opts).map_err(|e| e.to_string())?;

    if as_json {
        println!("{}", report.raw.to_pretty_string());
    } else {
        println!(
            "imply '{}' ({}) — ok={}, Z3 queries={}, badges: [PROVED]={} [ASSUMED]={} [CRITIC]={}",
            report.meta.spec_name,
            report.meta.spec_kind,
            report.ok,
            report.meta.z3_queries,
            report.meta.badges.proved,
            report.meta.badges.assumed,
            report.meta.badges.critic
        );
        for imp in &report.implications {
            println!(
                "  {} [{}] {}: {}",
                imp.badge, imp.category, imp.target, imp.statement
            );
        }
        for tc in &report.topology_checks {
            println!("  {} topology [{}]: {}", tc.badge, tc.status, tc.message);
        }
        for bad in &report.impossibilities {
            println!(
                "  {} IMPOSSIBLE ({}/{}): {}",
                bad.badge, bad.target, bad.check, bad.message
            );
        }
        for cost in &report.cost_breakdown {
            println!(
                "  {} cost '{}': mem={}B latency_delta={}us",
                cost.badge, cost.guarantee, cost.memory_bytes, cost.latency_delta_micros
            );
        }
    }

    if !report.ok {
        return Err(format!(
            "imply found {} impossibility/conflict(s) in '{}'",
            report.impossibilities.len(),
            report.meta.spec_name
        ));
    }
    Ok(())
}

/// `wrela lint-spec <file.wrela> [--json] [--cas <dir>] [--root <dir>]`
pub fn cmd_lint_spec(args: &[String]) -> Result<(), String> {
    let (root, spec_path, opts, as_json) = parse_intent_common(args, "lint-spec")?;
    let report = run_lint_spec(&root, &spec_path, &opts).map_err(|e| e.to_string())?;

    if as_json {
        println!("{}", report.raw.to_pretty_string());
    } else {
        println!(
            "lint-spec '{}' ({}) — ok={}, unsat_cores={}, garden_of_eden={}, vacuity_issues={}",
            report.meta.spec_name,
            report.meta.spec_kind,
            report.ok,
            report.unsat_cores.len(),
            report.garden_of_eden.len(),
            report.vacuity_issues.len()
        );
        for core in &report.unsat_cores {
            println!(
                "  {} UNSAT CORE ({}/{}): {} ({} clause(s))",
                core.badge,
                core.target,
                core.kind,
                core.reason,
                core.core_clauses.len()
            );
        }
        for goe in &report.garden_of_eden {
            println!(
                "  {} GARDEN-OF-EDEN {}.{} (cmd={}, inductive={}): {}",
                goe.badge,
                goe.machine,
                goe.handler,
                goe.cmd_id,
                goe.inductively_proved_unreachable,
                goe.reason
            );
        }
        for vac in &report.vacuity_issues {
            println!("  {} VACUITY {}: {}", vac.badge, vac.target, vac.reason);
        }
    }

    if !report.ok {
        return Err(format!(
            "lint-spec failed for '{}': {} unsat core(s), {} garden-of-eden handler(s), {} vacuity issue(s)",
            report.meta.spec_name,
            report.unsat_cores.len(),
            report.garden_of_eden.len(),
            report.vacuity_issues.len()
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// CAS Refutation Proofs (`wrela refute`)
// ---------------------------------------------------------------------------

/// `wrela refute --spec <file.wrela> (--solution-lean <file.lean> | --solution-export <file>) [--cas <dir>] [--root <dir>] [--json]`
pub fn cmd_refute(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--solution-lean",
            "--solution-export",
            "--stdlib",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;

    let spec_arg = match (f.flag_str("--spec"), f.positionals.first()) {
        (Some(_), Some(_)) => {
            return Err("specify either --spec <file.wrela> or positional <file.wrela>, not both".to_string());
        }
        (Some(s), None) => s,
        (None, Some(s)) => s.as_str(),
        (None, None) => {
            return Err(
                "usage: wrela refute --spec <spec.wrela> --solution-lean <file.lean> [--cas <dir>] [--root <dir>] [--json]"
                    .to_string(),
            );
        }
    };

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
            fs::read(p).map_err(|e| format!("failed to read --solution-export {p}: {e}"))?,
        ),
        None => None,
    };
    if sol_lean_src.is_none() && sol_export_bytes.is_none() {
        return Err(
            "must specify either --solution-lean <file> or --solution-export <file>".to_string(),
        );
    }

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (spec_bytes, checked) = load_and_check_spec(Path::new(spec_arg), &root)?;
    let loaded_stdlib =
        load_stdlib_modules_for_proof(f.flag_str("--stdlib"), &cas, &root, kernel_id)?;

    let admitted = verify_and_admit_refutation(
        &root,
        &cas,
        checked.behavior_id,
        &checked.lowered,
        &spec_bytes,
        sol_lean_src.as_deref(),
        sol_export_bytes.as_deref(),
        &loaded_stdlib.mounts,
    )
    .map_err(|e| e.to_string())?;

    verify_kernel_id_unchanged(&root, kernel_id)?;

    let slot = format!("refutation/{}", checked.behavior_id);
    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(admitted.outcome.receipt_id.to_hex())),
            (
                "record_digest",
                JsonValue::Str(admitted.outcome.record_digest.to_hex()),
            ),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
            ("slot", JsonValue::Str(slot)),
            ("verdict", admitted.verdict.to_json()),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Admitted verified SpecImpossible refutation {} for '{}' (slot {}, record {}, {}/{} kernels)",
            admitted.outcome.receipt_id,
            checked.name(),
            slot,
            admitted.outcome.record_digest,
            admitted.verdict.kernels_ok,
            admitted.verdict.kernels_total
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Prior-Epoch Receipt Lifting (`wrela lift-receipt`)
// ---------------------------------------------------------------------------

/// `wrela lift-receipt (--v2-receipt <id> | --receipt <id>) --spec <file.wrela> [--cas <dir>] [--root <dir>] [--json]`
pub fn cmd_lift_receipt(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--v2-receipt", "--receipt", "--spec", "--cas", "--root"],
        &["--json"],
    )?;

    let raw_receipt = match (f.flag_str("--v2-receipt"), f.flag_str("--receipt")) {
        (Some(_), Some(_)) => {
            return Err("specify either --v2-receipt or --receipt, not both".to_string());
        }
        (Some(r), None) | (None, Some(r)) => r,
        (None, None) => {
            return Err(
                "usage: wrela lift-receipt --v2-receipt <receipt_id> --spec <spec.wrela> [--cas <dir>] [--root <dir>] [--json]"
                    .to_string(),
            );
        }
    };
    let source_receipt_id = Digest::from_hex(raw_receipt)
        .map_err(|e| format!("invalid v2 receipt digest '{raw_receipt}': {e}"))?;

    let spec_arg = match (f.flag_str("--spec"), f.positionals.first()) {
        (Some(_), Some(_)) => {
            return Err("specify either --spec <file.wrela> or positional <file.wrela>, not both".to_string());
        }
        (Some(s), None) => s,
        (None, Some(s)) => s.as_str(),
        (None, None) => {
            return Err("missing required option '--spec'".to_string());
        }
    };

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = load_and_check_spec(Path::new(spec_arg), &root)?;

    let lifted = verify_and_lift_receipt(&root, &cas, source_receipt_id, &checked.lowered)
        .map_err(|e| e.to_string())?;

    verify_kernel_id_unchanged(&root, kernel_id)?;

    let slot = format!("lift/{}", lifted.lift_manifest.behavior_id);
    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(lifted.outcome.receipt_id.to_hex())),
            (
                "lift_manifest_digest",
                JsonValue::Str(lifted.outcome.lift_manifest_digest.to_hex()),
            ),
            (
                "record_digest",
                JsonValue::Str(lifted.outcome.record_digest.to_hex()),
            ),
            (
                "behavior_id",
                JsonValue::Str(lifted.lift_manifest.behavior_id.to_hex()),
            ),
            (
                "source_receipt_id",
                JsonValue::Str(lifted.lift_manifest.source_receipt_id.to_hex()),
            ),
            (
                "source_kernel_id",
                JsonValue::Str(lifted.lift_manifest.source_kernel_id.to_hex()),
            ),
            (
                "target_kernel_id",
                JsonValue::Str(lifted.lift_manifest.target_kernel_id.to_hex()),
            ),
            ("slot", JsonValue::Str(slot)),
            ("verdict", lifted.verdict.to_json()),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Lifted prior-epoch receipt {} -> {} for '{}' (slot {}, record {}, {}/{} kernels)",
            lifted.lift_manifest.source_receipt_id,
            lifted.outcome.receipt_id,
            checked.name(),
            slot,
            lifted.outcome.record_digest,
            lifted.verdict.kernels_ok,
            lifted.verdict.kernels_total
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stage-2 Verified Compiler Admission (`wrela admit-compiler`)
// ---------------------------------------------------------------------------

/// `wrela admit-compiler --bin <C.bin> --cost <bound> --solution-lean <file.lean> [--name <name>] [--cas <dir>] [--root <dir>] [--json]`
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

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;

    let bin_path = Path::new(f.req_str("--bin")?);
    let (bin_bytes, words) = read_program_file(bin_path).map_err(|e| e.to_string())?;
    let cost_bound =
        CostBound::parse(f.req_str("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    validate_stage2_cost_ceiling(&cost_bound, "compiler")?;
    let sol_src = fs::read_to_string(f.req_str("--solution-lean")?)
        .map_err(|e| format!("failed to read --solution-lean: {e}"))?;

    let challenge_lean =
        emit_compiler_challenge_lean(&words, &cost_bound).map_err(|e| e.to_string())?;

    let started = Instant::now();
    let artifacts = verify_challenge_and_solution(
        &root,
        &challenge_lean,
        Some(&sol_src),
        None,
        &[],
        COMPILER_DEF_NAMES,
        COMPILER_THEOREM_NAMES,
    )
    .map_err(|e| e.to_string())?;
    let wall_ms = started.elapsed().as_millis() as u64;

    verify_kernel_id_unchanged(&root, kernel_id)?;

    let sol_export_stored = CasStore::encode_export_for_storage(&artifacts.solution_export)
        .map_err(|e| e.to_string())?;
    let bin_digest = sha256(&bin_bytes);
    let proof_export_digest = sha256(&sol_export_stored);

    let compiler_name = f
        .flag_str("--name")
        .map(ToString::to_string)
        .or_else(|| {
            bin_path
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
        })
        .unwrap_or_else(|| "stage2_compiler".to_string());

    let reason = format!(
        "verified Stage-2 CompilerSound admission '{compiler_name}' ({}/{} kernels, wall_ms={wall_ms}, bin={bin_digest})",
        artifacts.verdict.kernels_ok, artifacts.verdict.kernels_total
    );
    let rec_digest = cas
        .install_verified_compiler(
            compiler_name.clone(),
            &bin_bytes,
            Some(&sol_export_stored),
            cost_bound,
            kernel_id,
            reason,
        )
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("compiler_name", JsonValue::Str(compiler_name)),
            ("compiler_bin_digest", JsonValue::Str(bin_digest.to_hex())),
            (
                "proof_export_digest",
                JsonValue::Str(proof_export_digest.to_hex()),
            ),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
            ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
            ("cost_bound", JsonValue::Str(cost_bound.to_csv())),
            ("word_count", JsonValue::from(words.len())),
            ("wall_time_ms", JsonValue::Uint(wall_ms)),
            ("verdict", artifacts.verdict.to_json()),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Admitted verified Stage-2 compiler '{}' ({}, {} words, {}/{} kernels, record {})",
            compiler_name,
            bin_digest,
            words.len(),
            artifacts.verdict.kernels_ok,
            artifacts.verdict.kernels_total,
            rec_digest
        );
    }
    Ok(())
}
