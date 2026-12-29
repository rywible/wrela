//! Lifecycle TCB CLI subcommands delegating admission strictly to the adjacent `wrela-admit` binary:
//! - 6-kernel Stage-2 Verified Compiler Admission (`admit-compiler` -> `.cas/heads/compiler`)
//! - Structured `ExtendedSpecMeta` JSON serialization for `check-spec`.

use std::path::Path;

use wrela_admit::elf::{MAX_INPUT_WORDS, read_program_file};
use wrela_admit::json::JsonValue;
use wrela_spec::{CostBound, ExtendedSpecKind, ExtendedSpecMeta};

use crate::admit_exec::run_wrela_admit_json;
use crate::cli::{ParsedFlags, resolve_cas_store, resolve_repo_root};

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
pub fn spec_ext_meta_to_json(meta: &ExtendedSpecMeta) -> JsonValue {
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
        ("is_extended", JsonValue::Bool(meta.is_extended)),
        (
            "has_extended_behavior",
            JsonValue::Bool(meta.has_extended_behavior),
        ),
        (
            "has_extended_deploy",
            JsonValue::Bool(meta.has_extended_deploy),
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
