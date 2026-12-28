//! Distilled prooflib DAG verification, MDL parent-module charging, parallel proof
//! checking (`distill`), active prooflib inspection (`prooflib`), curated spec stdlib
//! inspection/installation/resolution (`stdlib`), and crash-recoverable migration
//! (`migrate-stdlib-heads`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use wrela_admit::cas::{
    CasStore, PROOFLIB_MANIFEST_SCHEMA_KIND, ProoflibManifest, ReceiptKind,
    SPEC_STDLIB_MANIFEST_SCHEMA_KIND, StdlibManifest, VerifiedProoflibRecord,
    validate_stdlib_module_name,
};
use wrela_admit::elf::read_program_file_with_zkr;
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::core_kernel_identity_digest;
use wrela_policy::bridge::{
    to_admit_behavior_id, to_admit_digest, to_spec_cost_bound, to_spec_digest,
};
use wrela_policy::cas_admin::CasAdminExt;
use wrela_policy::challenge::{
    StdlibMount, app_challenge_names, export_references_any_const_from_roots,
};
use wrela_policy::policy::{DistillPair, MdlReport, check_mdl_distill};
use wrela_policy::scratch::TempDirGuard;
use wrela_spec::{BehaviorId, CHALLENGE_THEOREM_NAMES, CheckedSpec, CostBound, Digest, sha256};

use crate::admit_exec::{
    install_prooflib_via_admit, migrate_stdlib_heads_via_admit, run_wrela_admit_json,
    sync_oleans_via_admit, verify_challenge_via_admit, verify_stdlib_via_admit,
};

use crate::cli::{
    ParsedFlags, load_and_check_spec, materialize_verified_prooflib_mounts, parse_u64_token,
    reject_unlowered_v3_behavior, resolve_cas_store, resolve_repo_root, spec_allows_zkr,
    verify_kernel_id_unchanged,
};

fn parse_spec_proof_pairs(raw: &str) -> Result<Vec<(PathBuf, PathBuf)>, String> {
    let mut out = Vec::new();
    for item in raw.split(',') {
        let trimmed = item.trim();
        if trimmed.is_empty() {
            continue;
        }
        let (spec_s, proof_s) = trimmed
            .split_once(':')
            .ok_or_else(|| format!("expected <spec.wrela>:<proof.lean> pair, got '{trimmed}'"))?;
        out.push((PathBuf::from(spec_s.trim()), PathBuf::from(proof_s.trim())));
    }
    Ok(out)
}

pub struct RefactoredDistillEntry {
    pub spec_path: PathBuf,
    pub bin_path: Option<PathBuf>,
    pub cost_spec: Option<String>,
    pub proof_path: PathBuf,
}

/// Parses `--refactored` entries supporting BOTH:
/// - `<spec.wrela>:<sol_new.lean>` (loads verified `bin` & `cost` from `.cas/heads/app/<behavior_id>`)
/// - `<spec.wrela>:<prog.bin>:<cost_csv_or_file>:<sol_new.lean>` (preserves commas inside 8-tuple `<cost_csv>`)
///
/// Entries may be separated by `,` or `;`.
pub fn parse_refactored_entries(raw: &str) -> Result<Vec<RefactoredDistillEntry>, String> {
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
        i += 1;

        let f2_start = i;
        while i < len && !matches!(bytes[i], b':' | b',' | b';') {
            i += 1;
        }
        let f2_s = raw[f2_start..i].trim();
        if spec_s.is_empty() || f2_s.is_empty() {
            return Err("empty field in --refactored entry".to_string());
        }

        if i < len && bytes[i] == b':' {
            i += 1;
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
            i += 1;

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
        CostBound::parse(txt.trim()).map_err(|e| format!("invalid cost file {}: {e}", p.display()))
    } else {
        CostBound::parse(raw).map_err(|e| format!("invalid cost '{raw}': {e}"))
    }
}

pub fn validate_append_baseline_reuse(
    existing: &VerifiedProoflibRecord,
    spec_name: &str,
    behavior_id: BehaviorId,
    baseline_stdlib_digest: Option<Digest>,
) -> Result<(), String> {
    if existing
        .manifest
        .provenance
        .spec_behavior_ids
        .contains(&to_admit_behavior_id(behavior_id))
        && baseline_stdlib_digest != Some(to_spec_digest(existing.receipt_id))
    {
        return Err(format!(
            "distill --append rejected: spec '{}' ({}) is already in active prooflib spec_behavior_ids, so its admitted baseline receipt must record stdlib_digest == {} (found {:?})",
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
) -> BTreeSet<(String, wrela_admit::sha256::Digest)> {
    let mut covered = BTreeSet::new();
    let Some(dig) = baseline_stdlib_digest else {
        return covered;
    };
    let Ok(rcpt) = cas.get_verified_receipt(to_admit_digest(dig)) else {
        return covered;
    };
    let Some(man_dig) = rcpt.body.stdlib_digest else {
        return covered;
    };
    let Ok(val) = cas.get_verified_json_object(man_dig) else {
        return covered;
    };
    match rcpt.body.kind {
        ReceiptKind::ProoflibAdmission => {
            if let Ok(manifest) = ProoflibManifest::from_json(&val) {
                for m in manifest.modules {
                    covered.insert((m.module_name, m.source_digest));
                }
            }
        }
        ReceiptKind::StdlibAdmission => {
            if let Ok(manifest) = StdlibManifest::from_json(&val) {
                for m in manifest.modules {
                    covered.insert((m.module_name, m.source_digest));
                }
            }
        }
        _ => {}
    }
    covered
}

/// Charges the `library_size` of every existing parent prooflib module semantically referenced
/// by any refactored proof `P'_i` whose baseline receipt `stdlib_digest` did not already
/// record that parent module (charged once per newly referenced parent module), and re-verifies
/// strict MDL compression `after_total < before_total`.
pub fn charge_unpaid_parent_stdlib_modules(
    cas: &CasStore,
    existing: &VerifiedProoflibRecord,
    verified_exports: &[(Option<Digest>, Vec<u8>)],
    mdl_report: &mut MdlReport,
) -> Result<Vec<(String, u64)>, String> {
    let mut charged_modules: BTreeMap<String, u64> = BTreeMap::new();
    for (baseline_stdlib_digest, solution_export) in verified_exports {
        if *baseline_stdlib_digest == Some(to_spec_digest(existing.receipt_id)) {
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
            if export_references_any_const_from_roots(
                solution_export,
                CHALLENGE_THEOREM_NAMES,
                &parent_mod.const_names,
            ) {
                charged_modules.insert(parent_mod.module_name.clone(), parent_mod.library_size);
            }
        }
    }

    let extra_charge: usize = charged_modules.values().fold(0usize, |acc, &sz| {
        acc.saturating_add(usize::try_from(sz).unwrap_or(usize::MAX))
    });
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

pub fn cmd_distill(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--lib",
            "--baseline",
            "--refactored",
            "--jobs",
            "--cas",
            "--root",
        ],
        &["--append", "--dry-run", "--json"],
    )?;
    f.ensure_no_positionals("distill")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let append = f.flag_bool("--append");
    let jobs: usize = match f.flag_str("--jobs") {
        Some(raw) => {
            let v = parse_u64_token(raw)?;
            let n =
                usize::try_from(v).map_err(|_| format!("--jobs ({v}) exceeds platform usize"))?;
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
        reject_unlowered_v3_behavior(&checked, "distill")?;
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

    let mut mdl_report =
        check_mdl_distill(&lib_name, &lib_src, &distill_pairs).map_err(|e| e.to_string())?;

    let dry_run = f.flag_bool("--dry-run");
    let installed_rec = if dry_run {
        None
    } else {
        let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
        cas.check_recovery_invariant().map_err(|e| e.to_string())?;

        let existing_prooflib = if append {
            cas.verify_verified_prooflib(kernel_id, Some(&root))
                .map_err(|e| e.to_string())?
        } else {
            None
        };
        let expected_parent_record = existing_prooflib.as_ref().map(|r| r.record_digest);
        let (mut parent_mounts, _parent_mount_dir) = match existing_prooflib.as_ref() {
            Some(rec) => {
                let (mounts, dir) = materialize_verified_prooflib_mounts(rec)?;
                (mounts, Some(dir))
            }
            None => (Vec::new(), None),
        };

        let (def_names, thm_names) = app_challenge_names();

        let mut verified_baselines = Vec::with_capacity(checked_ref_items.len());
        for (checked, _entry, baseline_proof, _refactored_proof) in &checked_ref_items {
            let verified_baseline = cas
                .resolve_verified_app_binary(
                    to_admit_behavior_id(checked.behavior_id),
                    None,
                    kernel_id,
                    Some(&root),
                )
                .map_err(|e| {
                    format!(
                        "distill requires an admitted verified baseline receipt in .cas/heads/app/{} for '{}': {e}",
                        checked.behavior_id,
                        checked.name()
                    )
                })?;

            if let Some(ref existing) = existing_prooflib {
                validate_append_baseline_reuse(
                    existing,
                    checked.name(),
                    checked.behavior_id,
                    verified_baseline
                        .receipt
                        .body
                        .stdlib_digest
                        .map(to_spec_digest),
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
            let actual_src_digest = to_admit_digest(sha256(baseline_proof.as_bytes()));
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

        let lib_art =
            verify_stdlib_via_admit(&root, &lib_name, &lib_src, &parent_mounts).map_err(|e| {
                format!("6-kernel paranoid verification failed for --lib '{lib_name}': {e}")
            })?;
        verify_kernel_id_unchanged(&root, kernel_id)?;

        let cand_olean_dir = TempDirGuard::create("distill_cand_olean")?;
        let cand_olean_path = cand_olean_dir.path().join(format!("{lib_name}.olean"));
        fs::write(&cand_olean_path, &lib_art.olean_bytes)
            .map_err(|e| format!("failed to write candidate stdlib .olean: {e}"))?;
        parent_mounts.push(StdlibMount::from_olean_with_source(
            &lib_name,
            cand_olean_path,
            lib_bytes.clone(),
        ));
        let candidate_mounts = parent_mounts;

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
                    let (_, words) = read_program_file_with_zkr(bin_p, spec_allows_zkr(checked))
                        .map_err(|e| e.to_string())?;
                    let cost = parse_cost_spec(cost_s)?;
                    (words, cost)
                }
                _ => (
                    verified_baseline.words.clone(),
                    to_spec_cost_bound(verified_baseline.receipt.body.cost_bound),
                ),
            };
            let ref_challenge = if checked.lowered_v3.is_some() {
                checked.emit_v3_challenge_lean(&ref_words, &ref_cost)
            } else {
                checked.emit_challenge_lean(&ref_words, &ref_cost)
            }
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

        if verify_jobs.iter().any(|j| {
            j.ref_challenge
                .contains("import WrelaCore.Constitution.ExtendedSpec")
        }) {
            sync_oleans_via_admit(&root, "v3")?;
        } else {
            sync_oleans_via_admit(&root, "wrela")?;
        }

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
                    let res = verify_challenge_via_admit(
                        &root,
                        &job.ref_challenge,
                        &job.refactored_proof,
                        &candidate_mounts,
                        def_names,
                        thm_names,
                        true,
                        &[],
                    )
                    .map_err(|e| {
                        format!(
                            "6-kernel paranoid verification failed for refactored proof of '{}' with --lib '{}': {e}",
                            job.spec_name, lib_name
                        )
                    })
                    .and_then(|artifacts| {
                        if !export_references_any_const_from_roots(
                            &artifacts.solution_export,
                            thm_names,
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

        if let Some(ref existing) = existing_prooflib {
            let exports_vec = collected_exports
                .into_inner()
                .unwrap_or_else(|p| p.into_inner());
            let mut verified_exports = Vec::with_capacity(exports_vec.len());
            for (vb, exp_opt) in verified_baselines.iter().zip(exports_vec) {
                let exp = exp_opt.ok_or_else(|| {
                    "internal error: missing verified solution_export for refactored proof"
                        .to_string()
                })?;
                verified_exports.push((vb.receipt.body.stdlib_digest.map(to_spec_digest), exp));
            }
            let _ = charge_unpaid_parent_stdlib_modules(
                &cas,
                existing,
                &verified_exports,
                &mut mdl_report,
            )?;
        }

        verify_kernel_id_unchanged(&root, kernel_id)?;

        let admit_behavior_ids: Vec<wrela_admit::sha256::BehaviorId> =
            behavior_ids.into_iter().map(to_admit_behavior_id).collect();
        let (rec_dig, rcpt_id, mod_count) = install_prooflib_via_admit(
            &root,
            cas.root(),
            &lib_name,
            &lib_bytes,
            &admit_behavior_ids,
            &mdl_report.lib_name,
            mdl_report.lib_size as u64,
            mdl_report.before_total as u64,
            mdl_report.after_total as u64,
            mdl_report.saved_units as u64,
            append,
            expected_parent_record,
        )?;
        Some((rec_dig, rcpt_id, mod_count))
    };

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("accepted", JsonValue::Bool(!dry_run)),
            ("verified", JsonValue::Bool(!dry_run)),
            ("mdl_gate_passed", JsonValue::Bool(true)),
            ("dry_run", JsonValue::Bool(dry_run)),
            ("append", JsonValue::Bool(append)),
            ("jobs", JsonValue::from(jobs)),
            ("head_slot", JsonValue::from("prooflib")),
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
                "prooflib_module_count",
                match installed_rec {
                    Some((_, _, n)) => JsonValue::from(n),
                    None => JsonValue::Null,
                },
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else if dry_run {
        println!(
            "MDL distill '{}' DRY-RUN (UNVERIFIED; MDL gate passed only): {} -> {} (lib={}, saved={} across {} specs, append={append}, jobs={jobs})",
            mdl_report.lib_name,
            mdl_report.before_total,
            mdl_report.after_total,
            mdl_report.lib_size,
            mdl_report.saved_units,
            mdl_report.spec_count
        );
    } else {
        println!(
            "MDL distill '{}' ACCEPTED (6-kernel verified): {} -> {} (lib={}, saved={} across {} specs, append={append}, jobs={jobs})",
            mdl_report.lib_name,
            mdl_report.before_total,
            mdl_report.after_total,
            mdl_report.lib_size,
            mdl_report.saved_units,
            mdl_report.spec_count
        );
    }
    Ok(())
}

pub fn cmd_prooflib(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas", "--root"], &["--json"])?;
    f.ensure_no_positionals("prooflib")?;
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let explicit_root = f.flag_str("--root");
    let current_kid = match explicit_root {
        Some(r) => Some(core_kernel_identity_digest(Path::new(r)).map_err(|e| e.to_string())?),
        None => core_kernel_identity_digest(&resolve_repo_root(None)).ok(),
    };

    if let (Some(r), Some(expected)) = (explicit_root, current_kid) {
        let _ = cas
            .verify_verified_prooflib(expected, Some(Path::new(r)))
            .map_err(|e| e.to_string())?;
    }
    let active = cas.read_verified_prooflib().map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = match active {
            Some(rec) => {
                let kid_matches = current_kid.map(|c| c == rec.core_kernel_id);
                let total_source_bytes: usize =
                    rec.modules.iter().map(|m| m.source_bytes.len()).sum();
                let migrated = rec
                    .manifest
                    .provenance
                    .migrated_from_legacy_receipt
                    .is_some();
                JsonValue::object(vec![
                    ("installed", JsonValue::Bool(true)),
                    ("head_slot", JsonValue::from("prooflib")),
                    (
                        "schema_kind",
                        JsonValue::from(PROOFLIB_MANIFEST_SCHEMA_KIND),
                    ),
                    ("record_digest", JsonValue::Str(rec.record_digest.to_hex())),
                    ("receipt_id", JsonValue::Str(rec.receipt_id.to_hex())),
                    (
                        "manifest_digest",
                        JsonValue::Str(rec.manifest_digest.to_hex()),
                    ),
                    ("lineage_len", JsonValue::from(rec.lineage_len)),
                    (
                        "core_kernel_id",
                        JsonValue::Str(rec.core_kernel_id.to_hex()),
                    ),
                    ("kernel_id", JsonValue::Str(rec.core_kernel_id.to_hex())),
                    (
                        "target_cone_id",
                        JsonValue::Str(rec.target_cone_id.to_hex()),
                    ),
                    (
                        "target_modules",
                        JsonValue::Array(
                            rec.target_modules
                                .iter()
                                .cloned()
                                .map(JsonValue::Str)
                                .collect(),
                        ),
                    ),
                    (
                        "kernel_id_matches",
                        match kid_matches {
                            Some(b) => JsonValue::Bool(b),
                            None => JsonValue::Null,
                        },
                    ),
                    ("module_count", JsonValue::from(rec.modules.len())),
                    ("total_source_bytes", JsonValue::from(total_source_bytes)),
                    ("migrated_from_legacy", JsonValue::Bool(migrated)),
                    ("manifest", rec.manifest.to_json()),
                ])
            }
            None => JsonValue::object(vec![
                ("installed", JsonValue::Bool(false)),
                ("head_slot", JsonValue::from("prooflib")),
                (
                    "schema_kind",
                    JsonValue::from(PROOFLIB_MANIFEST_SCHEMA_KIND),
                ),
            ]),
        };
        println!("{}", out.to_pretty_string());
    } else {
        match active {
            Some(rec) => {
                let status = match current_kid {
                    Some(c) if c == rec.core_kernel_id => "current core_kernel_id",
                    Some(_) => "STALE core_kernel_id",
                    None => "core_kernel_id unchecked",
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
                    "Verified prooflib DAG ({} module(s), lineage={}): {mod_summary} (saved={} units across {} specs, record={}, core_kernel_id={} [{}])",
                    rec.manifest.modules.len(),
                    rec.lineage_len,
                    rec.manifest.provenance.mdl_saved_units,
                    rec.manifest.provenance.spec_behavior_ids.len(),
                    rec.record_digest,
                    rec.core_kernel_id,
                    status
                );
            }
            None => println!("No verified prooflib installed at .cas/heads/prooflib."),
        }
    }
    Ok(())
}

pub fn cmd_stdlib(args: &[String]) -> Result<(), String> {
    match args.first().map(String::as_str) {
        Some("install") => cmd_stdlib_install(&args[1..]),
        Some("resolve") => cmd_stdlib_resolve(&args[1..]),
        Some("show") => cmd_stdlib_show(&args[1..]),
        _ => cmd_stdlib_show(args),
    }
}

fn cmd_stdlib_show(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas", "--root"], &["--json"])?;
    f.ensure_no_positionals("stdlib")?;
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let explicit_root = f.flag_str("--root");
    let current_kid = match explicit_root {
        Some(r) => Some(core_kernel_identity_digest(Path::new(r)).map_err(|e| e.to_string())?),
        None => core_kernel_identity_digest(&resolve_repo_root(None)).ok(),
    };

    if let (Some(_), Some(expected)) = (explicit_root, current_kid) {
        let _ = cas
            .verify_verified_spec_stdlib(expected)
            .map_err(|e| e.to_string())?;
    }
    let active = cas.read_verified_spec_stdlib().map_err(|e| e.to_string())?;

    if f.flag_bool("--json") {
        let out = match active {
            Some(rec) => {
                let kid_matches = current_kid.map(|c| c == rec.core_kernel_id);
                let total_source_bytes: usize =
                    rec.packages.iter().map(|p| p.raw_source_bytes.len()).sum();
                JsonValue::object(vec![
                    ("installed", JsonValue::Bool(true)),
                    ("head_slot", JsonValue::from("stdlib")),
                    (
                        "schema_kind",
                        JsonValue::from(SPEC_STDLIB_MANIFEST_SCHEMA_KIND),
                    ),
                    ("record_digest", JsonValue::Str(rec.record_digest.to_hex())),
                    ("receipt_id", JsonValue::Str(rec.receipt_id.to_hex())),
                    (
                        "manifest_digest",
                        JsonValue::Str(rec.manifest_digest.to_hex()),
                    ),
                    ("lineage_len", JsonValue::from(rec.lineage_len)),
                    (
                        "core_kernel_id",
                        JsonValue::Str(rec.core_kernel_id.to_hex()),
                    ),
                    ("kernel_id", JsonValue::Str(rec.core_kernel_id.to_hex())),
                    (
                        "kernel_id_matches",
                        match kid_matches {
                            Some(b) => JsonValue::Bool(b),
                            None => JsonValue::Null,
                        },
                    ),
                    ("package_count", JsonValue::from(rec.packages.len())),
                    ("total_source_bytes", JsonValue::from(total_source_bytes)),
                    ("manifest", rec.manifest.to_json()),
                ])
            }
            None => JsonValue::object(vec![
                ("installed", JsonValue::Bool(false)),
                ("head_slot", JsonValue::from("stdlib")),
                (
                    "schema_kind",
                    JsonValue::from(SPEC_STDLIB_MANIFEST_SCHEMA_KIND),
                ),
            ]),
        };
        println!("{}", out.to_pretty_string());
    } else {
        match active {
            Some(rec) => {
                let names = rec
                    .manifest
                    .packages
                    .iter()
                    .map(|p| format!("{}@{}", p.package_name, p.version))
                    .collect::<Vec<_>>()
                    .join(", ");
                println!(
                    "Verified curated spec stdlib ({} package(s), lineage={}): {names} (record={}, core_kernel_id={})",
                    rec.manifest.packages.len(),
                    rec.lineage_len,
                    rec.record_digest,
                    rec.core_kernel_id
                );
            }
            None => println!("No curated spec stdlib installed at .cas/heads/stdlib."),
        }
    }
    Ok(())
}

fn cmd_stdlib_install(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--from-dir",
            "--package",
            "--version",
            "--source",
            "--dep",
            "--author",
            "--origin",
            "--official-policy",
            "--official-publisher-key",
            "--expected-parent-record",
            "--cas",
            "--root",
        ],
        &["--append", "--claim-official-namespace", "--json"],
    )?;
    f.ensure_no_positionals("stdlib install")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));

    let mut admit_args = vec![
        "install-spec-stdlib".to_string(),
        "--cas".to_string(),
        cas.root().display().to_string(),
        "--root".to_string(),
        root.display().to_string(),
        "--json".to_string(),
    ];
    if let Some(d) = f.flag_str("--from-dir") {
        admit_args.push("--manifest-dir".to_string());
        admit_args.push(d.to_string());
    }
    if let Some(p) = f.flag_str("--package") {
        admit_args.push("--package".to_string());
        admit_args.push(p.to_string());
    }
    if let Some(v) = f.flag_str("--version") {
        admit_args.push("--version".to_string());
        admit_args.push(v.to_string());
    }
    if let Some(s) = f.flag_str("--source") {
        admit_args.push("--source".to_string());
        admit_args.push(s.to_string());
    }
    for dep in f.flag_strs("--dep") {
        admit_args.push("--dep".to_string());
        admit_args.push(dep.clone());
    }
    if let Some(a) = f.flag_str("--author") {
        admit_args.push("--author".to_string());
        admit_args.push(a.to_string());
    }
    if let Some(o) = f.flag_str("--origin") {
        admit_args.push("--origin".to_string());
        admit_args.push(o.to_string());
    }
    if let Some(pol) = f.flag_str("--official-policy") {
        admit_args.push("--official-policy".to_string());
        admit_args.push(pol.to_string());
    }
    if let Some(key) = f.flag_str("--official-publisher-key") {
        admit_args.push("--official-publisher-key".to_string());
        admit_args.push(key.to_string());
    }
    if let Some(par) = f.flag_str("--expected-parent-record") {
        admit_args.push("--expected-parent-record".to_string());
        admit_args.push(par.to_string());
    }
    if f.flag_bool("--append") {
        admit_args.push("--append".to_string());
    }
    if f.flag_bool("--claim-official-namespace") {
        admit_args.push("--claim-official-namespace".to_string());
    }

    let out = run_wrela_admit_json(&admit_args)?;
    if f.flag_bool("--json") {
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "Installed curated spec stdlib ({} package(s), record={}, manifest={})",
            out.req_u64("package_count")?,
            out.req_str("install_record_digest")?,
            out.req_str("manifest_digest")?
        );
    }
    Ok(())
}

fn cmd_stdlib_resolve(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--package", "--cas", "--root"], &["--json"])?;
    f.ensure_no_positionals("stdlib resolve")?;
    let pkgs = f.flag_strs("--package");
    if pkgs.is_empty() {
        return Err(
            "usage: wrela stdlib resolve --package <name> [--package <name>]... [--cas <dir>] [--root <dir>] [--json]"
                .into(),
        );
    }
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let explicit_kid = match f.flag_str("--root") {
        Some(r) => Some(core_kernel_identity_digest(Path::new(r)).map_err(|e| e.to_string())?),
        None => None,
    };
    let req_refs: Vec<&str> = pkgs.iter().map(String::as_str).collect();
    let closure = cas
        .resolve_spec_stdlib_import_closure(&req_refs, explicit_kid)
        .map_err(|e| e.to_string())?;
    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            (
                "head_record_digest",
                JsonValue::Str(closure.head_record_digest.to_hex()),
            ),
            (
                "manifest_digest",
                JsonValue::Str(closure.manifest_digest.to_hex()),
            ),
            (
                "closure_semantic_digest",
                JsonValue::Str(closure.closure_semantic_digest.to_hex()),
            ),
            ("package_count", JsonValue::from(closure.packages.len())),
            ("elapsed_us", JsonValue::Uint(closure.elapsed_us)),
            (
                "packages",
                JsonValue::Array(
                    closure
                        .packages
                        .iter()
                        .map(|p| {
                            JsonValue::object(vec![
                                (
                                    "package_name",
                                    JsonValue::from(p.entry.package_name.as_str()),
                                ),
                                ("version", JsonValue::from(p.entry.version.as_str())),
                                (
                                    "official_namespace",
                                    JsonValue::Bool(p.entry.official_namespace),
                                ),
                                (
                                    "raw_source_digest",
                                    JsonValue::Str(p.entry.raw_source_digest.to_hex()),
                                ),
                                (
                                    "semantic_digest",
                                    JsonValue::Str(p.entry.semantic_digest.to_hex()),
                                ),
                                ("bytes", JsonValue::from(p.raw_source_bytes.len())),
                            ])
                        })
                        .collect(),
                ),
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        let names = closure
            .packages
            .iter()
            .map(|p| format!("{}@{}", p.entry.package_name, p.entry.version))
            .collect::<Vec<_>>()
            .join(" -> ");
        println!(
            "Resolved {} spec package(s) in {}us: {names} (closure_semantic_digest={})",
            closure.packages.len(),
            closure.elapsed_us,
            closure.closure_semantic_digest
        );
    }
    Ok(())
}

pub fn cmd_migrate_stdlib_heads(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--cas", "--root"], &["--json"])?;
    f.ensure_no_positionals("migrate-stdlib-heads")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let out = migrate_stdlib_heads_via_admit(&root, cas.root())?;
    if f.flag_bool("--json") {
        println!("{}", out.to_pretty_string());
    } else {
        let status = out.req_str("status").unwrap_or("unknown");
        let mods = out.req_u64("module_count").unwrap_or(0);
        let lin = out.req_u64("lineage_len").unwrap_or(0);
        println!(
            "migrate-stdlib-heads: status={status} modules={mods} lineage_len={lin} prooflib_record={}",
            out.get("prooflib_record_digest")
                .and_then(JsonValue::as_str)
                .unwrap_or("none")
        );
    }
    Ok(())
}
