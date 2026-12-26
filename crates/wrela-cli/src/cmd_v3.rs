//! v3, v4, and v5+ TCB CLI subcommands:
//! - 6-kernel CAS Refutation Proofs (`refute` -> `.cas/heads/refutation/<behavior_id>`)
//! - 6-kernel Prior-Epoch Receipt Lifting (`lift-receipt` -> `.cas/heads/lift/<behavior_id>`)
//! - 6-kernel Stage-2 Verified Compiler Admission (`admit-compiler` -> `.cas/heads/compiler`)
//! - Structured `SpecV3Metadata` JSON serialization for `check-spec`.

use std::fs;
use std::path::Path;
use std::time::Instant;

use wrela_gate::cas::{AdmissionReceipt, ReceiptBody, ReceiptKind, ReceiptTelemetry};
use wrela_gate::comparator::{
    COMPILER_DEF_NAMES, COMPILER_THEOREM_NAMES, emit_compiler_challenge_lean,
    verify_and_admit_refutation, verify_and_lift_receipt_with_trusted_epochs,
    verify_challenge_and_solution,
};
use wrela_gate::elf::{MAX_INPUT_WORDS, read_program_file};
use wrela_gate::json::JsonValue;
use wrela_gate::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_gate::policy::classify_rv64_niche;
use wrela_gate::tcb_policy::CompositionStyle;
use wrela_spec::{CostBound, Digest, ExtendedSpecKind, SpecV3Metadata, sha256};

use crate::cli::{
    ParsedFlags, load_and_check_spec, reject_unlowered_v3_behavior,
    reject_v3_behavior_for_v2_only_path, resolve_cas_store, resolve_repo_root,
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
    f.ensure_max_positionals(1, "refute")?;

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
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (spec_bytes, checked) = load_and_check_spec(Path::new(spec_arg), &root)?;
    reject_unlowered_v3_behavior(&checked, "refute")?;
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
        loaded_stdlib.digest,
        loaded_stdlib.out_of_band_blob.as_deref(),
        kernel_id,
    )
    .map_err(|e| e.to_string())?;

    let slot = format!("refutation/{}", checked.behavior_id);
    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(admitted.outcome.receipt_id.to_hex())),
            (
                "record_digest",
                JsonValue::Str(admitted.outcome.record_digest.to_hex()),
            ),
            ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
            ("core_kernel_id", JsonValue::Str(kernel_id.to_hex())),
            ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
            (
                "target_cone_id",
                JsonValue::Str(admitted.receipt.body.target_cone_id.to_hex()),
            ),
            (
                "target_modules",
                JsonValue::Array(
                    admitted
                        .receipt
                        .body
                        .target_modules
                        .iter()
                        .cloned()
                        .map(JsonValue::Str)
                        .collect(),
                ),
            ),
            (
                "stdlib_digest",
                match loaded_stdlib.digest {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            ("slot", JsonValue::Str(slot)),
            ("verdict", admitted.verdict.to_json()),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        let ref_kind = if checked.v3_meta.has_v3_plus_behavior {
            "SpecImpossibleV3"
        } else {
            "SpecImpossible"
        };
        println!(
            "Admitted verified {ref_kind} refutation {} for '{}' (slot {}, record {}, {}/{} kernels)",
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

/// `wrela lift-receipt (--v2-receipt <id> | --receipt <id>) --spec <file.wrela> [--trusted-source-kernel-id <64-hex>]... [--cas <dir>] [--root <dir>] [--json]`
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
        (Some(_), Some(_)) => {
            return Err("specify either --v2-receipt or --receipt, not both".to_string());
        }
        (Some(r), None) | (None, Some(r)) => r,
        (None, None) => {
            return Err(
                "usage: wrela lift-receipt --v2-receipt <receipt_id> --spec <spec.wrela> [--trusted-source-kernel-id <64-hex>]... [--cas <dir>] [--root <dir>] [--json]"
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
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = load_and_check_spec(Path::new(spec_arg), &root)?;
    reject_v3_behavior_for_v2_only_path(&checked, "lift-receipt")?;

    // Default to `&[kernel_id]` when `--trusted-source-kernel-id` is omitted so arbitrary
    // untrusted/revoked prior epochs are NEVER lifted without explicit operator attestation.
    let raw_trusted = f.flag_strs("--trusted-source-kernel-id");
    let trusted_source_kernel_ids: Vec<CoreKernelId> = if raw_trusted.is_empty() {
        vec![kernel_id]
    } else {
        let mut ids = Vec::with_capacity(raw_trusted.len());
        for raw in raw_trusted {
            let kid = CoreKernelId::from_hex(raw).map_err(|e| {
                format!("invalid --trusted-source-kernel-id '{raw}': {e}")
            })?;
            ids.push(kid);
        }
        ids
    };

    // Fail fast before running Lean if the source receipt's behavior_id does not match `--spec`.
    let source_receipt = cas
        .get_verified_receipt(source_receipt_id)
        .map_err(|e| e.to_string())?;
    if source_receipt.body.behavior_id != Some(checked.behavior_id) {
        return Err(format!(
            "source receipt {source_receipt_id} behavior_id ({:?}) does not match --spec '{}' behavior_id ({})",
            source_receipt.body.behavior_id.map(|b| b.to_hex()),
            checked.name(),
            checked.behavior_id
        ));
    }

    let lifted = verify_and_lift_receipt_with_trusted_epochs(
        &root,
        &cas,
        source_receipt_id,
        checked.behavior_id,
        &checked.lowered,
        &trusted_source_kernel_ids,
        kernel_id,
    )
    .map_err(|e| e.to_string())?;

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
                "source_core_kernel_id",
                JsonValue::Str(lifted.lift_manifest.source_core_kernel_id.to_hex()),
            ),
            (
                "source_kernel_id",
                JsonValue::Str(lifted.lift_manifest.source_core_kernel_id.to_hex()),
            ),
            (
                "target_core_kernel_id",
                JsonValue::Str(lifted.lift_manifest.target_core_kernel_id.to_hex()),
            ),
            (
                "target_kernel_id",
                JsonValue::Str(lifted.lift_manifest.target_core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(lifted.lift_manifest.target_cone_id.to_hex()),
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
    f.ensure_no_positionals("admit-compiler")?;

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;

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

    // Hash UNCOMPRESSED export NDJSON bytes so ReceiptBody digests are independent of zstd level.
    let bin_digest = sha256(&bin_bytes);
    let ch_exp_digest = sha256(&artifacts.challenge_export);
    let sol_exp_digest = sha256(&artifacts.solution_export);
    let sol_src_digest = sha256(sol_src.as_bytes());

    let compiler_name = f
        .flag_str("--name")
        .map(ToString::to_string)
        .or_else(|| {
            bin_path
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
        })
        .unwrap_or_else(|| "stage2_compiler".to_string());

    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::CompilerAdmission,
            behavior_id: None,
            deploy_id: None,
            core_kernel_id: kernel_id,
            target_cone_id: artifacts.target_cone_id,
            target_modules: artifacts.target_modules.clone(),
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

    let reason = format!(
        "verified Stage-2 CompilerSound admission '{compiler_name}' ({}/{} kernels, wall_ms={wall_ms}, receipt={}, bin={bin_digest})",
        artifacts.verdict.kernels_ok,
        artifacts.verdict.kernels_total,
        receipt.receipt_id
    );
    let blobs: [&[u8]; 4] = [
        bin_bytes.as_slice(),
        artifacts.challenge_export.as_slice(),
        artifacts.solution_export.as_slice(),
        sol_src.as_bytes(),
    ];
    let rec_digest = cas
        .admit_verified_compiler(&receipt, &blobs, reason)
        .map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("compiler_name", JsonValue::Str(compiler_name)),
            ("receipt_id", JsonValue::Str(receipt.receipt_id.to_hex())),
            ("compiler_bin_digest", JsonValue::Str(bin_digest.to_hex())),
            (
                "challenge_export_digest",
                JsonValue::Str(ch_exp_digest.to_hex()),
            ),
            (
                "proof_export_digest",
                JsonValue::Str(sol_exp_digest.to_hex()),
            ),
            ("install_record_digest", JsonValue::Str(rec_digest.to_hex())),
            ("core_kernel_id", JsonValue::Str(kernel_id.to_hex())),
            ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
            (
                "target_cone_id",
                JsonValue::Str(artifacts.target_cone_id.to_hex()),
            ),
            ("cost_bound", JsonValue::Str(cost_bound.to_csv())),
            ("word_count", JsonValue::from(words.len())),
            ("wall_time_ms", JsonValue::Uint(wall_ms)),
            ("verdict", artifacts.verdict.to_json()),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Admitted verified Stage-2 compiler '{}' ({}, {} words, {}/{} kernels, receipt {}, record {})",
            compiler_name,
            bin_digest,
            words.len(),
            artifacts.verdict.kernels_ok,
            artifacts.verdict.kernels_total,
            receipt.receipt_id,
            rec_digest
        );
    }
    Ok(())
}
