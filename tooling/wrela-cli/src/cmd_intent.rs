//! Non-TCB Intent & Consistency Engine CLI handlers (`probe`, `imply`, `lint-spec`).
//!
//! Explicitly excluded from `kernel_id` (`tcb/wrela-admit/src/kernel_id.rs`) alongside
//! `tooling/wrela-policy/src/intent.rs` so Z3 intent heuristics and CLI formatting never enter
//! the audited TCB or invalidate verified proofs.

use std::env;
use std::path::{Path, PathBuf};

use wrela_policy::intent::{
    DEFAULT_CERTIFY_LEAN_TIMEOUT, IntentMeta, IntentOptions, run_imply, run_lint_spec, run_probe,
};

use crate::cli::{
    ParsedFlags, parse_u64_token, reject_path_overlapping_any_cas, resolve_cas_store,
    resolve_repo_root,
};

fn format_badge_summary(meta: &IntentMeta) -> String {
    let b = meta.badges;
    format!(
        "[PROVED]={} [SMT-UNSAT-CORE]={} [SMT-BOUNDED]={} [COUNTEREXAMPLE]={} [ASSUMED]={} [CRITIC]={}",
        b.proved, b.smt_unsat_core, b.smt_bounded, b.counterexample, b.assumed, b.critic
    )
}

fn print_lean_certification_summary(meta: &IntentMeta) {
    let lc = meta.lean_certification;
    if lc.enabled {
        println!(
            "  lean-cert (bwrap={}): checked={} certified={} failed={} ({} ms)",
            lc.sandboxed, lc.checked, lc.certified, lc.failed, lc.elapsed_ms
        );
    }
}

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
        &["--json", "--emit-lean", "--certify-lean"],
    )?;
    f.ensure_max_positionals(1, subcommand)?;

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
                "usage: wrela {subcommand} <spec.wrela> [--json] [--emit-lean] [--certify-lean] [--cas <dir>] [--root <dir>]"
            ));
        }
    };

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));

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

    let certify_lean = f.flag_bool("--certify-lean");
    let defaults = IntentOptions::default();
    let opts = IntentOptions {
        python_bin: f.flag_str("--python").map(PathBuf::from),
        z3_bin: f.flag_str("--z3").map(PathBuf::from),
        scratch_root: Some(scratch_root),
        cas_root: Some(cas.root().to_path_buf()),
        max_steps,
        emit_lean: f.flag_bool("--emit-lean"),
        certify_lean,
        timeout: if certify_lean {
            DEFAULT_CERTIFY_LEAN_TIMEOUT
        } else {
            defaults.timeout
        },
    };

    Ok((root, spec_path, opts, f.flag_bool("--json")))
}

/// `wrela probe <file.wrela> [--json] [--emit-lean] [--certify-lean] [--cas <dir>] [--root <dir>]`
pub fn cmd_probe(args: &[String]) -> Result<(), String> {
    let (root, spec_path, opts, as_json) = parse_intent_common(args, "probe")?;
    let report = run_probe(&root, &spec_path, &opts).map_err(|e| e.to_string())?;

    if as_json {
        println!("{}", report.raw.to_pretty_string());
    } else {
        println!(
            "probe '{}' ({}) — Z3 queries={}, badges: {}",
            report.meta.spec_name,
            report.meta.spec_kind,
            report.meta.z3_queries,
            format_badge_summary(&report.meta),
        );
        print_lean_certification_summary(&report.meta);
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

/// `wrela imply <file.wrela> [--json] [--emit-lean] [--certify-lean] [--cas <dir>] [--root <dir>]`
pub fn cmd_imply(args: &[String]) -> Result<(), String> {
    let (root, spec_path, opts, as_json) = parse_intent_common(args, "imply")?;
    let report = run_imply(&root, &spec_path, &opts).map_err(|e| e.to_string())?;

    if as_json {
        println!("{}", report.raw.to_pretty_string());
    } else {
        println!(
            "imply '{}' ({}) — ok={}, Z3 queries={}, badges: {}",
            report.meta.spec_name,
            report.meta.spec_kind,
            report.ok,
            report.meta.z3_queries,
            format_badge_summary(&report.meta),
        );
        print_lean_certification_summary(&report.meta);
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

/// `wrela lint-spec <file.wrela> [--json] [--emit-lean] [--certify-lean] [--cas <dir>] [--root <dir>]`
pub fn cmd_lint_spec(args: &[String]) -> Result<(), String> {
    let (root, spec_path, opts, as_json) = parse_intent_common(args, "lint-spec")?;
    let report = run_lint_spec(&root, &spec_path, &opts).map_err(|e| e.to_string())?;

    if as_json {
        println!("{}", report.raw.to_pretty_string());
    } else {
        println!(
            "lint-spec '{}' ({}) — ok={}, unsat_cores={}, garden_of_eden={}, vacuity_issues={}, badges: {}",
            report.meta.spec_name,
            report.meta.spec_kind,
            report.ok,
            report.unsat_cores.len(),
            report.garden_of_eden.len(),
            report.vacuity_issues.len(),
            format_badge_summary(&report.meta),
        );
        print_lean_certification_summary(&report.meta);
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
