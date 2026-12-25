//! Distilled stdlib DAG verification, MDL parent-module charging, parallel proof
//! checking (`distill`), and active stdlib inspection (`stdlib`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use wrela_spec::{BehaviorId, CheckedSpec, CostBound, Digest, sha256};

use crate::cas::{
    CasStore, ReceiptKind, StdlibManifest, StdlibModulePayload, VerifiedStdlibRecord,
};
use crate::cli::{
    ParsedFlags, TempDirGuard, load_and_check_spec, materialize_verified_stdlib_mounts,
    parse_u64_token, resolve_cas_store, resolve_repo_root, verify_kernel_id_unchanged,
};
use crate::comparator::{
    StdlibMount, app_challenge_names, export_references_any_const, sync_trusted_wrela_oleans,
    validate_stdlib_module_name, verify_challenge_and_solution_presynced, verify_stdlib_module,
};
use crate::elf::read_program_file;
use crate::json::JsonValue;
use crate::kernel_id::kernel_identity_digest;
use crate::policy::{DistillPair, MdlReport, check_mdl_distill};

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

pub(crate) struct RefactoredDistillEntry {
    pub(crate) spec_path: PathBuf,
    pub(crate) bin_path: Option<PathBuf>,
    pub(crate) cost_spec: Option<String>,
    pub(crate) proof_path: PathBuf,
}

/// Parses `--refactored` entries supporting BOTH:
/// - `<spec.wrela>:<sol_new.lean>` (loads verified `bin` & `cost` from `.cas/verified/heads/app/<behavior_id>`)
/// - `<spec.wrela>:<prog.bin>:<cost_csv_or_file>:<sol_new.lean>` (preserves commas inside 8-tuple `<cost_csv>`)
///
/// Entries may be separated by `,` or `;`.
pub(crate) fn parse_refactored_entries(raw: &str) -> Result<Vec<RefactoredDistillEntry>, String> {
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

pub(crate) fn validate_append_baseline_reuse(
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
pub(crate) fn charge_unpaid_parent_stdlib_modules(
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

pub(crate) fn cmd_distill(args: &[String]) -> Result<(), String> {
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

pub(crate) fn cmd_stdlib(args: &[String]) -> Result<(), String> {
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
