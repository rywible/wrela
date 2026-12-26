#![forbid(unsafe_code)]

//! Standalone Tier 0A Wrela Admission Binary (`wrela-admit`).
//!
//! Keeps `cas_write`, `challenge`, and `comparator` strictly private to this binary so Tier 2
//! tooling (`wrela-cli`, `wrela-policy`, etc.) can only mutate `.cas/`, admit, refute, lift,
//! promote, recover, try-proof, or verify/install stdlib modules through this audited boundary.

mod cas_write;
mod challenge;
mod comparator;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, ControlStyle, CostBound, IsaProfile,
    LiftReceipt, NicheKey, ReceiptBody, ReceiptKind, ReceiptTelemetry, ReuseBucket, SizeBucket,
    classify_rv64_niche, validate_stdlib_module_name,
};
use wrela_admit::elf::{
    MAX_INPUT_WORDS, decode_program_bytes, encode_program_bytes, read_program_file,
    read_program_file_with_zkr, run_compiler_qemu, run_pure_qemu,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, compute_core_kernel_identity, compute_target_cone_identity,
    core_kernel_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

use crate::cas_write::StdlibModulePayload;
use crate::challenge::{
    ALLOWED_REFUTE_CONSTS, CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CHECKER_DEF_NAMES,
    CHECKER_THEOREM_NAMES, COMPILER_DEF_NAMES, COMPILER_THEOREM_NAMES, LIFT_DEF_NAMES,
    LIFT_THEOREM_NAMES, REFUTE_DEF_NAMES, REFUTE_THEOREM_NAMES, decode_compiler_out_wire,
    emit_checker_challenge_lean, emit_compiler_challenge_lean, skip_spec_wire_prefix,
    validate_k1_checker_wire, validate_stage2_cost_ceiling,
};
use crate::comparator::{
    ComparatorVerdict, OleanTarget, StdlibMount, TempWorkspace,
    export_references_any_const_from_roots, resolve_trusted_lean_env, run_try_proof,
    sync_trusted_oleans, validate_admit_challenge_source, validate_lift_challenge_source,
    validate_refute_challenge_source, verify_app_challenge_export,
    verify_challenge_and_solution_impl, verify_lift_challenge_export,
    verify_refute_challenge_export, verify_stdlib_module,
};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => { eprintln!("error: {msg}"); ExitCode::FAILURE }
    }
}

struct Flags { values: BTreeMap<String, Vec<String>>, bools: BTreeSet<String> }
impl Flags {
    fn parse(args: &[String], vflags: &[&str], bflags: &[&str]) -> Result<Self, String> {
        let (mut values, mut bools, mut i) = (BTreeMap::<String, Vec<String>>::new(), BTreeSet::new(), 0usize);
        while i < args.len() {
            let a = args[i].as_str();
            if let Some((k, v)) = a.split_once('=') && k.starts_with("--") {
                if !vflags.contains(&k) { return Err(format!("unknown flag '{k}'")); }
                values.entry(k.into()).or_default().push(v.into()); i += 1;
            } else if bflags.contains(&a) { bools.insert(a.into()); i += 1; }
            else if vflags.contains(&a) {
                let v = args.get(i + 1).ok_or_else(|| format!("flag '{a}' requires a value"))?;
                values.entry(a.into()).or_default().push(v.clone()); i += 2;
            } else { return Err(format!("unexpected argument '{a}'")); }
        }
        Ok(Self { values, bools })
    }
    fn has(&self, k: &str) -> bool { self.bools.contains(k) }
    fn get(&self, k: &str) -> Option<&str> { self.values.get(k).and_then(|v| v.last()).map(String::as_str) }
    fn all(&self, k: &str) -> &[String] { self.values.get(k).map_or(&[], Vec::as_slice) }
    fn req(&self, k: &str) -> Result<&str, String> { self.get(k).ok_or_else(|| format!("missing required option '{k}'")) }
}

fn parse_u64(s: &str, label: &str) -> Result<u64, String> {
    let t = s.trim();
    if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) { u64::from_str_radix(h, 16) } else { t.parse::<u64>() }
        .map_err(|e| format!("invalid {label} '{s}': {e}"))
}

fn read_u64_wire_file(path: &str, label: &str) -> Result<Vec<u64>, String> {
    let raw = fs::read(path).map_err(|e| format!("read {label}: {e}"))?;
    if !raw.len().is_multiple_of(8) { return Err(format!("{label} must be 8-byte aligned")); }
    Ok(raw.as_chunks::<8>().0.iter().map(|&c| u64::from_le_bytes(c)).collect())
}

fn resolve_root(flag: Option<&str>) -> PathBuf {
    if let Some(r) = flag { return PathBuf::from(r); }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut cur = Some(cwd.as_path());
    while let Some(d) = cur { if d.join("wrela").join("defaults.wrela").is_file() { return d.to_path_buf(); } cur = d.parent(); }
    cwd
}

fn resolve_cas(cas: Option<&str>, root: &Path) -> CasStore { cas.map_or_else(|| CasStore::new(root.join(".cas")), CasStore::new) }

fn check_kid_unchanged(root: &Path, expected: CoreKernelId) -> Result<(), String> {
    let actual = core_kernel_identity_digest(root).map_err(|e| e.to_string())?;
    if actual != expected { return Err(format!("TCB core_kernel_id drifted during verification ({expected} -> {actual})")); }
    Ok(())
}

fn parse_stdlib_mounts(olean_flags: &[String], source_flags: &[String]) -> Result<Vec<StdlibMount>, String> {
    let (mut srcs, mut oleans, mut order) = (BTreeMap::new(), BTreeMap::new(), Vec::new());
    for entry in source_flags {
        let (n, p) = entry.split_once('=').ok_or_else(|| format!("expected <name>=<path>, got '{entry}'"))?;
        let b = fs::read(p).map_err(|e| format!("failed to read stdlib source '{p}': {e}"))?;
        if !srcs.contains_key(n) { order.push(n.to_string()); }
        srcs.insert(n.to_string(), b);
    }
    for entry in olean_flags {
        let (n, p) = entry.split_once('=').ok_or_else(|| format!("expected <name>=<path>, got '{entry}'"))?;
        if !oleans.contains_key(n) && !order.iter().any(|x| x == n) { order.push(n.to_string()); }
        oleans.insert(n.to_string(), PathBuf::from(p));
    }
    Ok(order.into_iter().map(|n| StdlibMount { olean_path: oleans.remove(&n), source_bytes: srcs.remove(&n), module_name: n }).collect())
}

#[allow(clippy::too_many_arguments)]
fn verdict_receipt(
    kind: ReceiptKind, behavior_id: Option<BehaviorId>, deploy_id: Option<DeployId>,
    kid: CoreKernelId, cone: TargetConeId, tmods: Vec<String>, checker_mode: String,
    spec_digest: Option<Digest>, bin_digest: Digest, ch_exp: Option<Digest>, sol_exp: Option<Digest>,
    sol_src: Option<Digest>, stdlib_digest: Option<Digest>, cost_bound: CostBound,
    min_n: u64, rep_n: u64, code_bytes: u64, comp_style: CompositionStyle, niche: NicheKey,
    v: &ComparatorVerdict, wall_ms: u64,
) -> AdmissionReceipt {
    AdmissionReceipt::new(ReceiptBody {
        schema_version: 3, kind, behavior_id, deploy_id, core_kernel_id: kid, target_cone_id: cone, target_modules: tmods,
        checker_mode, sandboxed: v.sandboxed, spec_digest, bin_digest, challenge_export_digest: ch_exp,
        proof_export_digest: sol_exp, solution_source_digest: sol_src, stdlib_digest, cost_bound, min_n,
        representative_n: rep_n, representative_cost: cost_bound.eval(rep_n), code_bytes, composition_style: comp_style, niche,
        kernels_ok: v.kernels_ok as u64, kernels_total: v.kernels_total as u64,
        kernel_names: v.kernel_details.iter().map(|k| k.name.clone()).collect(),
    }, ReceiptTelemetry::now(wall_ms))
}

fn run(args: &[String]) -> Result<(), String> {
    let Some(first) = args.first().map(String::as_str) else {
        return Err("usage: wrela-admit <admit|admit-stage2-app|admit-checker|admit-compiler|refute|lift|install-stdlib|promote|recover|recover-stdlib|verify-stdlib|verify-challenge|sync-oleans|try-proof|resolve-env|kernel-id> [OPTIONS]".into());
    };
    if first.starts_with("--") { return cmd_admit(args); }
    let rest = &args[1..];
    match first {
        "admit" => cmd_admit(rest), "admit-stage2-app" => cmd_admit_stage2_app(rest),
        "admit-checker" => cmd_admit_checker(rest), "admit-compiler" => cmd_admit_compiler(rest),
        "refute" => cmd_refute(rest), "lift" => cmd_lift(rest), "install-stdlib" => cmd_install_stdlib(rest),
        "promote" => cmd_promote(rest), "recover" => cmd_recover(rest, false), "recover-stdlib" => cmd_recover(rest, true),
        "verify-stdlib" => cmd_verify_stdlib(rest), "verify-challenge" => cmd_verify_challenge(rest),
        "sync-oleans" => cmd_sync_oleans(rest), "try-proof" => cmd_try_proof(rest),
        "resolve-env" => cmd_resolve_env(rest), "kernel-id" => cmd_kernel_id(rest),
        other => Err(format!("unknown wrela-admit subcommand '{other}'")),
    }
}

fn cmd_kernel_id(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--root"], &["--json"])?;
    let id = compute_core_kernel_identity(&resolve_root(f.get("--root"))).map_err(|e| e.to_string())?;
    if f.has("--json") {
        println!("{}", JsonValue::object(vec![("core_kernel_id", JsonValue::Str(id.core_kernel_id.to_hex())), ("file_count", JsonValue::from(id.files.len()))]).to_pretty_string());
    } else { println!("{}", id.core_kernel_id); }
    Ok(())
}

fn cmd_resolve_env(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--root"], &["--json"])?;
    let env = resolve_trusted_lean_env(&resolve_root(f.get("--root"))).map_err(|e| e.to_string())?;
    let lake = env.lean_sysroot.as_ref().map(|sr| sr.join("bin").join("lake")).filter(|p| p.is_file());
    let opt = |p: Option<&Path>| p.map_or(JsonValue::Null, |v| JsonValue::Str(v.display().to_string()));
    println!("{}", JsonValue::object(vec![("lean", JsonValue::Str(env.lean_bin.display().to_string())), ("lake", opt(lake.as_deref())), ("leanexport", opt(env.leanexport_bin.as_deref()))]).to_pretty_string());
    Ok(())
}

fn cmd_sync_oleans(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--target", "--root"], &[])?;
    let target = match f.get("--target").unwrap_or("wrela") {
        "wrela" => OleanTarget::Wrela, "lift" => OleanTarget::Lift, "v3" => OleanTarget::V3Semantics, "full" => OleanTarget::FullCore,
        other => return Err(format!("invalid --target '{other}'")),
    };
    sync_trusted_oleans(&resolve_root(f.get("--root")), &target).map_err(|e| e.to_string())
}

fn cmd_try_proof(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--challenge-lean", "--solution-lean", "--stdlib-olean", "--stdlib-source", "--root"], &["--json"])?;
    let ch = fs::read_to_string(f.req("--challenge-lean")?).map_err(|e| format!("read --challenge-lean: {e}"))?;
    let sol = fs::read_to_string(f.req("--solution-lean")?).map_err(|e| format!("read --solution-lean: {e}"))?;
    let mounts = parse_stdlib_mounts(f.all("--stdlib-olean"), f.all("--stdlib-source"))?;
    let rep = run_try_proof(&resolve_root(f.get("--root")), &ch, &sol, &mounts).map_err(|e| e.to_string())?;
    println!("{}", JsonValue::object(vec![("ok", JsonValue::Bool(rep.ok)), ("stdout", JsonValue::Str(rep.stdout)), ("stderr", JsonValue::Str(rep.stderr))]).to_pretty_string());
    Ok(())
}

fn cmd_verify_stdlib(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--name", "--source", "--parent-olean", "--parent-source", "--out-olean", "--out-export", "--root"], &["--json"])?;
    let src = fs::read_to_string(f.req("--source")?).map_err(|e| format!("read --source: {e}"))?;
    let parents = parse_stdlib_mounts(f.all("--parent-olean"), f.all("--parent-source"))?;
    let art = verify_stdlib_module(&resolve_root(f.get("--root")), f.req("--name")?, &src, &parents).map_err(|e| e.to_string())?;
    if let Some(p) = f.get("--out-olean") { fs::write(p, &art.olean_bytes).map_err(|e| format!("write --out-olean: {e}"))?; }
    if let Some(p) = f.get("--out-export") { fs::write(p, &art.export_bytes).map_err(|e| format!("write --out-export: {e}"))?; }
    println!("{}", JsonValue::object(vec![
        ("const_names", JsonValue::Array(art.const_names.into_iter().map(JsonValue::Str).collect())),
        ("deps", JsonValue::Array(art.deps.into_iter().map(JsonValue::Str).collect())),
        ("target_cone_id", JsonValue::Str(art.target_cone_id.to_hex())),
        ("target_modules", JsonValue::Array(art.target_modules.into_iter().map(JsonValue::Str).collect())),
        ("verdict", art.verdict.to_json()),
    ]).to_pretty_string());
    Ok(())
}

fn cmd_verify_challenge(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &["--challenge-lean", "--solution-lean", "--solution-export", "--defs", "--theorems", "--required-const", "--stdlib-olean", "--stdlib-source", "--out-export", "--root"],
        &["--presynced", "--json"],
    )?;
    let ch = fs::read_to_string(f.req("--challenge-lean")?).map_err(|e| format!("read --challenge-lean: {e}"))?;
    let sol = f.get("--solution-lean").map(fs::read_to_string).transpose().map_err(|e| format!("read --solution-lean: {e}"))?;
    let exp = f.get("--solution-export").map(fs::read).transpose().map_err(|e| format!("read --solution-export: {e}"))?;
    let mounts = parse_stdlib_mounts(f.all("--stdlib-olean"), f.all("--stdlib-source"))?;
    let defs: Vec<&str> = f.get("--defs").map(|s| s.split(',').map(str::trim).filter(|x| !x.is_empty()).collect()).unwrap_or_else(|| CHALLENGE_DEF_NAMES.to_vec());
    let thms: Vec<&str> = f.get("--theorems").map(|s| s.split(',').map(str::trim).filter(|x| !x.is_empty()).collect()).unwrap_or_else(|| CHALLENGE_THEOREM_NAMES.to_vec());
    let req_refs: Vec<&str> = f.all("--required-const").iter().map(String::as_str).collect();
    let art = verify_challenge_and_solution_impl(
        &resolve_root(f.get("--root")), &ch, sol.as_deref(), exp.as_deref(), &mounts, &defs, &thms, !f.has("--presynced"), (!req_refs.is_empty()).then_some(req_refs.as_slice()),
    ).map_err(|e| e.to_string())?;
    if let Some(p) = f.get("--out-export") { fs::write(p, &art.solution_export).map_err(|e| format!("write --out-export: {e}"))?; }
    println!("{}", JsonValue::object(vec![
        ("target_cone_id", JsonValue::Str(art.target_cone_id.to_hex())),
        ("target_modules", JsonValue::Array(art.target_modules.into_iter().map(JsonValue::Str).collect())),
        ("verdict", art.verdict.to_json()),
    ]).to_pretty_string());
    Ok(())
}

fn emit_app_json(
    out: &cas_write::AppAdmissionOutcome, bid: BehaviorId, bin_d: Digest, kid: CoreKernelId,
    style: CompositionStyle, niche: NicheKey, mut extra: Vec<(&'static str, JsonValue)>,
) {
    let mut fields = vec![
        ("receipt_id", JsonValue::Str(out.receipt_id.to_hex())), ("behavior_id", JsonValue::Str(bid.to_hex())),
        ("bin_digest", JsonValue::Str(bin_d.to_hex())), ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())), ("was_genesis", JsonValue::Bool(out.was_genesis)),
        ("promoted_head_record", out.promoted_head_record.map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex()))),
        ("archive_outcome", JsonValue::from(format!("{:?}", out.archive_outcome))),
        ("composition_style", JsonValue::from(style.as_str())), ("niche", niche.to_json()),
    ];
    fields.append(&mut extra);
    println!("{}", JsonValue::object(fields).to_pretty_string());
}

fn cmd_admit(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &["--spec", "--bin", "--cost", "--challenge-lean", "--solution-lean", "--solution-export", "--behavior-id", "--deploy-id", "--min-n", "--rep-n", "--composition-style", "--checker", "--checker-wire-file", "--stdlib-olean", "--stdlib-source", "--stdlib-digest", "--stdlib-oob-blob", "--stdlib-const-name", "--stdlib-target-module", "--cas", "--root"],
        &["--promote", "--strict-5d", "--allow-zkr", "--json"],
    )?;
    let (root, spec_bytes) = (resolve_root(f.get("--root")), fs::read(f.req("--spec")?).map_err(|e| format!("read --spec: {e}"))?);
    let (cas, kid) = (resolve_cas(f.get("--cas"), &root), core_kernel_identity_digest(&root).map_err(|e| e.to_string())?);
    let cost = CostBound::parse(f.req("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    let bid = BehaviorId::from_hex(f.req("--behavior-id")?).map_err(|e| format!("invalid --behavior-id: {e}"))?;
    let did = DeployId::from_hex(f.req("--deploy-id")?).map_err(|e| format!("invalid --deploy-id: {e}"))?;
    let (min_n, rep_n) = (parse_u64(f.get("--min-n").unwrap_or("1"), "--min-n")?, parse_u64(f.get("--rep-n").unwrap_or("1"), "--rep-n")?);
    let (style, spec_d) = (CompositionStyle::parse(f.get("--composition-style").unwrap_or("standalone"))?, sha256(&spec_bytes));
    let checker_raw = f.get("--checker").unwrap_or("root").trim();
    if !checker_raw.eq_ignore_ascii_case("root") {
        if f.has("--allow-zkr") { return Err("--allow-zkr is forbidden in K1 checker mode".into()); }
        if style == CompositionStyle::Modular { return Err("--composition-style 'modular' is forbidden in K1 checker mode (requires root 6-kernel verification)".into()); }
        let (bin_bytes, words) = read_program_file_with_zkr(Path::new(f.req("--bin")?), false).map_err(|e| e.to_string())?;
        let bin_d = sha256(&bin_bytes);
        let k1 = Digest::from_hex(checker_raw).map_err(|e| format!("invalid --checker '{checker_raw}': {e}"))?;
        let crcpt = cas.verify_checker_head(k1, kid).map_err(|e| e.to_string())?;
        let k1_words = decode_program_bytes(&cas.get_verified_object(k1).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        let wire = read_u64_wire_file(f.req("--checker-wire-file")?, "--checker-wire-file")?;
        validate_k1_checker_wire(&wire, &words, &cost)?;
        let t0 = Instant::now();
        let rc = run_pure_qemu(&k1_words, &wire, 0).map_err(|e| format!("K1 checker {k1} failed: {e}"))?;
        if rc != 0 { return Err(format!("verified Stage-2 K1 checker {k1} REJECTED candidate (x10={rc})")); }
        check_kid_unchanged(&root, kid)?;
        let niche = classify_rv64_niche(&words, false, style);
        let receipt = AdmissionReceipt::new(ReceiptBody {
            schema_version: 3, kind: ReceiptKind::AppAdmission, behavior_id: Some(bid), deploy_id: Some(did),
            core_kernel_id: kid, target_cone_id: TargetConeId::empty(), target_modules: Vec::new(),
            checker_mode: format!("k1:{k1}"), sandboxed: true, spec_digest: Some(spec_d), bin_digest: bin_d,
            challenge_export_digest: None, proof_export_digest: None, solution_source_digest: None, stdlib_digest: None,
            cost_bound: cost, min_n, representative_n: rep_n, representative_cost: cost.eval(rep_n), code_bytes: bin_bytes.len() as u64,
            composition_style: style, niche, kernels_ok: crcpt.body.kernels_ok, kernels_total: crcpt.body.kernels_total, kernel_names: crcpt.body.kernel_names,
        }, ReceiptTelemetry::now(t0.elapsed().as_millis() as u64));
        let out = cas_write::admit_verified_app_with_repo_root(&cas, &receipt, &[&spec_bytes, &bin_bytes], f.has("--promote"), f.has("--strict-5d"), Some(&root)).map_err(|e| e.to_string())?;
        emit_app_json(&out, bid, bin_d, kid, style, niche, vec![("checker_mode", JsonValue::Str(format!("k1:{k1}"))), ("checker_return_code", JsonValue::Uint(rc)), ("sandboxed", JsonValue::Bool(true))]);
        return Ok(());
    }
    let (bin_bytes, words) = read_program_file_with_zkr(Path::new(f.req("--bin")?), f.has("--allow-zkr")).map_err(|e| e.to_string())?;
    let bin_d = sha256(&bin_bytes);
    let ch = fs::read_to_string(f.req("--challenge-lean")?).map_err(|e| format!("read --challenge-lean: {e}"))?;
    let is_ext = validate_admit_challenge_source(&ch, &words, &cost).map_err(|e| e.to_string())?;
    let sol = f.get("--solution-lean").map(fs::read_to_string).transpose().map_err(|e| format!("read --solution-lean: {e}"))?;
    let exp = f.get("--solution-export").map(fs::read).transpose().map_err(|e| format!("read --solution-export: {e}"))?;
    let mounts = parse_stdlib_mounts(f.all("--stdlib-olean"), f.all("--stdlib-source"))?;
    let std_d = f.get("--stdlib-digest").map(Digest::from_hex).transpose().map_err(|e| format!("invalid --stdlib-digest: {e}"))?;
    let std_oob = f.get("--stdlib-oob-blob").map(fs::read).transpose().map_err(|e| format!("read --stdlib-oob-blob: {e}"))?;
    let mod_req: Option<&[&str]> = (style == CompositionStyle::Modular).then_some(&["WrelaCore.Constitution.RelocatableContract", "WrelaCore.Constitution.relocatable_call_lemma", "WrelaCore.Constitution.relocatable_call_lemma_getReg"]);
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(&root, &ch, sol.as_deref(), exp.as_deref(), &mounts, CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, true, mod_req).map_err(|e| e.to_string())?;
    let wall_ms = t0.elapsed().as_millis() as u64;
    verify_app_challenge_export(&art.challenge_export, is_ext).map_err(|e| e.to_string())?;
    check_kid_unchanged(&root, kid)?;
    let uses_std = !f.all("--stdlib-const-name").is_empty() && export_references_any_const_from_roots(&art.solution_export, CHALLENGE_THEOREM_NAMES, f.all("--stdlib-const-name"));
    let niche = classify_rv64_niche(&words, uses_std, style);
    let (cone_id, tmods) = if uses_std && !f.all("--stdlib-target-module").is_empty() {
        let mut merged: BTreeSet<String> = art.target_modules.iter().cloned().collect();
        merged.extend(f.all("--stdlib-target-module").iter().cloned());
        let cone = compute_target_cone_identity(&root, &merged.into_iter().collect::<Vec<_>>()).map_err(|e| e.to_string())?;
        (cone.target_cone_id, cone.modules)
    } else { (art.target_cone_id, art.target_modules.clone()) };
    let receipt = verdict_receipt(
        ReceiptKind::AppAdmission, Some(bid), Some(did), kid, cone_id, tmods.clone(), "root".into(),
        Some(spec_d), bin_d, Some(sha256(&art.challenge_export)), Some(sha256(&art.solution_export)),
        sol.as_ref().map(|s| sha256(s.as_bytes())), std_d, cost, min_n, rep_n, bin_bytes.len() as u64, style, niche, &art.verdict, wall_ms,
    );
    let mut blobs: Vec<&[u8]> = vec![&spec_bytes, &bin_bytes, &art.challenge_export, &art.solution_export];
    if let Some(ref s) = sol { blobs.push(s.as_bytes()); }
    if let Some(ref b) = std_oob { blobs.push(b.as_slice()); }
    let out = cas_write::admit_verified_app_with_repo_root(&cas, &receipt, &blobs, f.has("--promote"), f.has("--strict-5d"), Some(&root)).map_err(|e| e.to_string())?;
    emit_app_json(&out, bid, bin_d, kid, style, niche, vec![("target_cone_id", JsonValue::Str(cone_id.to_hex())), ("target_modules", JsonValue::Array(tmods.into_iter().map(JsonValue::Str).collect())), ("verdict", art.verdict.to_json())]);
    Ok(())
}

fn cmd_admit_stage2_app(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--spec", "--spec-wire-file", "--behavior-id", "--deploy-id", "--min-n", "--rep-n", "--composition-style", "--cas", "--root"], &["--promote", "--strict-5d", "--json"])?;
    let (root, spec_bytes) = (resolve_root(f.get("--root")), fs::read(f.req("--spec")?).map_err(|e| format!("read --spec: {e}"))?);
    let (cas, kid) = (resolve_cas(f.get("--cas"), &root), core_kernel_identity_digest(&root).map_err(|e| e.to_string())?);
    let spec_wire = read_u64_wire_file(f.req("--spec-wire-file")?, "--spec-wire-file")?;
    if spec_wire.is_empty() || spec_wire.len() > MAX_INPUT_WORDS || skip_spec_wire_prefix(&spec_wire) != Some(spec_wire.len()) {
        return Err("invalid or truncated WrelaSpec wire payload for Stage-2 compiler".into());
    }
    let bid = BehaviorId::from_hex(f.req("--behavior-id")?).map_err(|e| format!("invalid --behavior-id: {e}"))?;
    let did = DeployId::from_hex(f.req("--deploy-id")?).map_err(|e| format!("invalid --deploy-id: {e}"))?;
    let (min_n, rep_n) = (parse_u64(f.get("--min-n").unwrap_or("1"), "--min-n")?, parse_u64(f.get("--rep-n").unwrap_or("1"), "--rep-n")?);
    let style = CompositionStyle::parse(f.get("--composition-style").unwrap_or("standalone"))?;
    if style == CompositionStyle::Modular { return Err("--composition-style 'modular' is forbidden in Stage-2 compiler mode".into()); }
    let (comp_rcpt, comp_words) = cas.verify_compiler_head_for_admit(kid).map_err(|e| e.to_string())?;
    let t0 = Instant::now();
    let run_out = run_compiler_qemu(&comp_words, &spec_wire).map_err(|e| format!("verified Stage-2 compiler QEMU failed: {e}"))?;
    let wall_ms = t0.elapsed().as_millis() as u64;
    if run_out.status != 0 { return Err(format!("verified Stage-2 compiler rejected spec (x10={})", run_out.status)); }
    let out_len = usize::try_from(run_out.out_len).map_err(|_| "Stage-2 compiler out_len overflow")?;
    if out_len > run_out.out_words.len() { return Err(format!("Stage-2 compiler out_len {out_len} exceeds OUT_BASE")); }
    let (out_words, out_bound) = decode_compiler_out_wire(&run_out.out_words[..out_len])?;
    check_kid_unchanged(&root, kid)?;
    let out_bin = encode_program_bytes(&out_words);
    let (spec_d, bin_d, niche, checker_mode) = (sha256(&spec_bytes), sha256(&out_bin), classify_rv64_niche(&out_words, false, style), format!("compiler:{}", comp_rcpt.body.bin_digest));
    let receipt = AdmissionReceipt::new(ReceiptBody {
        schema_version: 3, kind: ReceiptKind::AppAdmission, behavior_id: Some(bid), deploy_id: Some(did),
        core_kernel_id: kid, target_cone_id: TargetConeId::empty(), target_modules: Vec::new(),
        checker_mode: checker_mode.clone(), sandboxed: true, spec_digest: Some(spec_d), bin_digest: bin_d,
        challenge_export_digest: None, proof_export_digest: None, solution_source_digest: None, stdlib_digest: None,
        cost_bound: out_bound, min_n, representative_n: rep_n, representative_cost: out_bound.eval(rep_n), code_bytes: out_bin.len() as u64,
        composition_style: style, niche, kernels_ok: comp_rcpt.body.kernels_ok, kernels_total: comp_rcpt.body.kernels_total, kernel_names: comp_rcpt.body.kernel_names,
    }, ReceiptTelemetry::now(wall_ms));
    let out = cas_write::admit_verified_app_with_repo_root(&cas, &receipt, &[&spec_bytes, &out_bin], f.has("--promote"), f.has("--strict-5d"), Some(&root)).map_err(|e| e.to_string())?;
    emit_app_json(&out, bid, bin_d, kid, style, niche, vec![("cost_bound", JsonValue::Str(out_bound.to_csv())), ("word_count", JsonValue::from(out_words.len())), ("wall_time_ms", JsonValue::Uint(wall_ms)), ("checker_mode", JsonValue::Str(checker_mode))]);
    Ok(())
}

fn cmd_admit_checker(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--bin", "--cost", "--solution-lean", "--cas", "--root"], &["--json"])?;
    let root = resolve_root(f.get("--root"));
    let cas = resolve_cas(f.get("--cas"), &root);
    let kid = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (bin_bytes, words) = read_program_file(Path::new(f.req("--bin")?)).map_err(|e| e.to_string())?;
    let cost = CostBound::parse(f.req("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    validate_stage2_cost_ceiling(&cost, "checker")?;
    let sol = fs::read_to_string(f.req("--solution-lean")?).map_err(|e| format!("read --solution-lean: {e}"))?;
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(&root, &emit_checker_challenge_lean(&words, &cost)?, Some(&sol), None, &[], CHECKER_DEF_NAMES, CHECKER_THEOREM_NAMES, true, None).map_err(|e| e.to_string())?;
    check_kid_unchanged(&root, kid)?;
    let bin_d = sha256(&bin_bytes);
    let receipt = verdict_receipt(
        ReceiptKind::CheckerAdmission, None, None, kid, art.target_cone_id, art.target_modules.clone(), "root".into(),
        None, bin_d, Some(sha256(&art.challenge_export)), Some(sha256(&art.solution_export)), Some(sha256(sol.as_bytes())),
        None, cost, 1, 1, bin_bytes.len() as u64, CompositionStyle::Standalone, classify_rv64_niche(&words, false, CompositionStyle::Standalone),
        &art.verdict, t0.elapsed().as_millis() as u64,
    );
    let rec = cas_write::admit_verified_checker(&cas, &receipt, &[&bin_bytes, &art.challenge_export, &art.solution_export, sol.as_bytes()]).map_err(|e| e.to_string())?;
    println!("{}", JsonValue::object(vec![
        ("checker_bin_digest", JsonValue::Str(bin_d.to_hex())), ("receipt_id", JsonValue::Str(receipt.receipt_id.to_hex())),
        ("install_record_digest", JsonValue::Str(rec.to_hex())), ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())), ("target_cone_id", JsonValue::Str(art.target_cone_id.to_hex())), ("verdict", art.verdict.to_json()),
    ]).to_pretty_string());
    Ok(())
}

fn cmd_admit_compiler(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--bin", "--cost", "--solution-lean", "--name", "--cas", "--root"], &["--json"])?;
    let root = resolve_root(f.get("--root"));
    let cas = resolve_cas(f.get("--cas"), &root);
    let kid = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let bin_p = Path::new(f.req("--bin")?);
    let (bin_bytes, words) = read_program_file(bin_p).map_err(|e| e.to_string())?;
    let cost = CostBound::parse(f.req("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?;
    validate_stage2_cost_ceiling(&cost, "compiler")?;
    let sol = fs::read_to_string(f.req("--solution-lean")?).map_err(|e| format!("read --solution-lean: {e}"))?;
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(&root, &emit_compiler_challenge_lean(&words, &cost)?, Some(&sol), None, &[], COMPILER_DEF_NAMES, COMPILER_THEOREM_NAMES, true, None).map_err(|e| e.to_string())?;
    let wall_ms = t0.elapsed().as_millis() as u64;
    check_kid_unchanged(&root, kid)?;
    let (bin_d, ch_d, sol_d) = (sha256(&bin_bytes), sha256(&art.challenge_export), sha256(&art.solution_export));
    let cname = f.get("--name").map(ToOwned::to_owned).or_else(|| bin_p.file_stem().map(|s| s.to_string_lossy().into_owned())).unwrap_or_else(|| "stage2_compiler".into());
    let receipt = verdict_receipt(
        ReceiptKind::CompilerAdmission, None, None, kid, art.target_cone_id, art.target_modules.clone(), "root".into(),
        None, bin_d, Some(ch_d), Some(sol_d), Some(sha256(sol.as_bytes())), None, cost, 1, 1, bin_bytes.len() as u64,
        CompositionStyle::Standalone, classify_rv64_niche(&words, false, CompositionStyle::Standalone), &art.verdict, wall_ms,
    );
    let reason = format!("verified Stage-2 CompilerSound admission '{cname}' ({}/{} kernels, wall_ms={wall_ms}, receipt={}, bin={bin_d})", art.verdict.kernels_ok, art.verdict.kernels_total, receipt.receipt_id);
    let rec = cas_write::admit_verified_compiler(&cas, &receipt, &[&bin_bytes, &art.challenge_export, &art.solution_export, sol.as_bytes()], reason).map_err(|e| e.to_string())?;
    println!("{}", JsonValue::object(vec![
        ("compiler_name", JsonValue::Str(cname)), ("receipt_id", JsonValue::Str(receipt.receipt_id.to_hex())),
        ("compiler_bin_digest", JsonValue::Str(bin_d.to_hex())), ("challenge_export_digest", JsonValue::Str(ch_d.to_hex())),
        ("proof_export_digest", JsonValue::Str(sol_d.to_hex())), ("install_record_digest", JsonValue::Str(rec.to_hex())),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())), ("kernel_id", JsonValue::Str(kid.to_hex())),
        ("target_cone_id", JsonValue::Str(art.target_cone_id.to_hex())), ("cost_bound", JsonValue::Str(cost.to_csv())),
        ("word_count", JsonValue::from(words.len())), ("wall_time_ms", JsonValue::Uint(wall_ms)), ("verdict", art.verdict.to_json()),
    ]).to_pretty_string());
    Ok(())
}

fn cmd_refute(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &["--spec", "--behavior-id", "--challenge-lean", "--required-const", "--solution-lean", "--solution-export", "--stdlib-olean", "--stdlib-source", "--stdlib-digest", "--stdlib-oob-blob", "--cas", "--root"],
        &["--json"],
    )?;
    let root = resolve_root(f.get("--root"));
    let cas = resolve_cas(f.get("--cas"), &root);
    let kid = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let spec_bytes = fs::read(f.req("--spec")?).map_err(|e| format!("read --spec: {e}"))?;
    let bid = BehaviorId::from_hex(f.req("--behavior-id")?).map_err(|e| format!("invalid --behavior-id: {e}"))?;
    let ch = fs::read_to_string(f.req("--challenge-lean")?).map_err(|e| format!("read --challenge-lean: {e}"))?;
    let req_const = f.get("--required-const").unwrap_or(ALLOWED_REFUTE_CONSTS[0]);
    if !ALLOWED_REFUTE_CONSTS.contains(&req_const) {
        return Err(format!("forbidden --required-const '{req_const}' for refute (allowed: {})", ALLOWED_REFUTE_CONSTS.join(", ")));
    }
    validate_refute_challenge_source(&ch, req_const).map_err(|e| e.to_string())?;
    let sol = f.get("--solution-lean").map(fs::read_to_string).transpose().map_err(|e| format!("read --solution-lean: {e}"))?;
    let exp = f.get("--solution-export").map(fs::read).transpose().map_err(|e| format!("read --solution-export: {e}"))?;
    let mounts = parse_stdlib_mounts(f.all("--stdlib-olean"), f.all("--stdlib-source"))?;
    let std_d = f.get("--stdlib-digest").map(Digest::from_hex).transpose().map_err(|e| format!("invalid --stdlib-digest: {e}"))?;
    let std_oob = f.get("--stdlib-oob-blob").map(fs::read).transpose().map_err(|e| format!("read --stdlib-oob-blob: {e}"))?;
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(&root, &ch, sol.as_deref(), exp.as_deref(), &mounts, REFUTE_DEF_NAMES, REFUTE_THEOREM_NAMES, true, Some(&[req_const])).map_err(|e| e.to_string())?;
    verify_refute_challenge_export(&art.challenge_export, req_const).map_err(|e| e.to_string())?;
    check_kid_unchanged(&root, kid)?;
    let spec_d = sha256(&spec_bytes);
    let niche = NicheKey { control_style: ControlStyle::Branchless, isa_profile: IsaProfile::Rv64I, size_bucket: SizeBucket::Tiny, reuse_bucket: ReuseBucket::Standalone, composition_style: CompositionStyle::Standalone };
    let receipt = verdict_receipt(
        ReceiptKind::RefutationAdmission, Some(bid), None, kid, art.target_cone_id, art.target_modules.clone(), "root".into(),
        Some(spec_d), spec_d, Some(sha256(&art.challenge_export)), Some(sha256(&art.solution_export)),
        sol.as_ref().map(|s| sha256(s.as_bytes())), std_d, CostBound::zero(), 1, 1, spec_bytes.len() as u64,
        CompositionStyle::Standalone, niche, &art.verdict, t0.elapsed().as_millis() as u64,
    );
    let mut blobs: Vec<&[u8]> = vec![&spec_bytes, &art.challenge_export, &art.solution_export];
    if let Some(ref s) = sol { blobs.push(s.as_bytes()); }
    if let Some(ref b) = std_oob { blobs.push(b.as_slice()); }
    let out = cas_write::admit_verified_refutation(&cas, &receipt, &blobs, format!("verified {req_const} refutation for {bid} (receipt {})", receipt.receipt_id)).map_err(|e| e.to_string())?;
    println!("{}", JsonValue::object(vec![
        ("receipt_id", JsonValue::Str(out.receipt_id.to_hex())), ("record_digest", JsonValue::Str(out.record_digest.to_hex())),
        ("behavior_id", JsonValue::Str(bid.to_hex())), ("core_kernel_id", JsonValue::Str(kid.to_hex())), ("kernel_id", JsonValue::Str(kid.to_hex())),
        ("target_cone_id", JsonValue::Str(art.target_cone_id.to_hex())), ("target_modules", JsonValue::Array(art.target_modules.into_iter().map(JsonValue::Str).collect())),
        ("stdlib_digest", std_d.map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex()))), ("slot", JsonValue::Str(format!("refutation/{bid}"))), ("verdict", art.verdict.to_json()),
    ]).to_pretty_string());
    Ok(())
}

fn cmd_lift(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--v2-receipt", "--behavior-id", "--deploy-id", "--challenge-lean", "--solution-lean", "--trusted-source-kernel-id", "--cas", "--root"], &["--json"])?;
    let root = resolve_root(f.get("--root"));
    let cas = resolve_cas(f.get("--cas"), &root);
    let kid = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let src_id = Digest::from_hex(f.req("--v2-receipt")?).map_err(|e| format!("invalid --v2-receipt: {e}"))?;
    let bid = BehaviorId::from_hex(f.req("--behavior-id")?).map_err(|e| format!("invalid --behavior-id: {e}"))?;
    let did = DeployId::from_hex(f.req("--deploy-id")?).map_err(|e| format!("invalid --deploy-id: {e}"))?;
    let ch = fs::read_to_string(f.req("--challenge-lean")?).map_err(|e| format!("read --challenge-lean: {e}"))?;
    let sol = fs::read_to_string(f.req("--solution-lean")?).map_err(|e| format!("read --solution-lean: {e}"))?;
    let trusted: Vec<CoreKernelId> = if f.all("--trusted-source-kernel-id").is_empty() { vec![kid] } else {
        f.all("--trusted-source-kernel-id").iter().map(|s| CoreKernelId::from_hex(s).map_err(|e| e.to_string())).collect::<Result<_, _>>()?
    };
    let src = cas.verify_source_app_receipt_for_lift(bid, src_id).map_err(|e| e.to_string())?;
    if !trusted.contains(&src.body.core_kernel_id) { return Err(format!("source receipt {src_id} core_kernel_id {} not in trusted epochs", src.body.core_kernel_id)); }
    if src.body.deploy_id != Some(did) { return Err(format!("source receipt {src_id} deploy_id {:?} != --deploy-id {did}", src.body.deploy_id)); }
    let words = decode_program_bytes(&cas.get_verified_object(src.body.bin_digest).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
    validate_lift_challenge_source(&ch, &words, &src.body.cost_bound).map_err(|e| e.to_string())?;
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(&root, &ch, Some(&sol), None, &[], LIFT_DEF_NAMES, LIFT_THEOREM_NAMES, true, Some(&["WrelaCore.Constitution.Lift.totalCorrect_lift"])).map_err(|e| e.to_string())?;
    verify_lift_challenge_export(&art.challenge_export).map_err(|e| e.to_string())?;
    check_kid_unchanged(&root, kid)?;
    let (ch_d, sol_d, src_d) = (sha256(&art.challenge_export), sha256(&art.solution_export), sha256(sol.as_bytes()));
    let manifest = LiftReceipt {
        schema_version: 2, behavior_id: bid, source_receipt_id: src_id, source_core_kernel_id: src.body.core_kernel_id,
        source_target_cone_id: src.body.target_cone_id, target_core_kernel_id: kid, target_cone_id: art.target_cone_id,
        bin_digest: src.body.bin_digest, cost_bound: src.body.cost_bound, lift_challenge_export_digest: ch_d,
        lift_proof_export_digest: sol_d, lift_solution_source_digest: src_d,
    };
    let receipt = verdict_receipt(
        ReceiptKind::LiftAdmission, Some(bid), src.body.deploy_id, kid, art.target_cone_id, art.target_modules.clone(),
        src.body.checker_mode.clone(), src.body.spec_digest, src.body.bin_digest, Some(ch_d), Some(sol_d),
        Some(manifest.digest()), None, src.body.cost_bound, src.body.min_n, src.body.representative_n,
        src.body.code_bytes, src.body.composition_style, src.body.niche, &art.verdict, t0.elapsed().as_millis() as u64,
    );
    let out = cas_write::admit_verified_lift(&cas, &receipt, &manifest, &[&art.challenge_export, &art.solution_export, sol.as_bytes()], format!("lifted v2 receipt {src_id} (epoch {}) to epoch {kid} via totalCorrect_lift", src.body.core_kernel_id)).map_err(|e| e.to_string())?;
    println!("{}", JsonValue::object(vec![
        ("receipt_id", JsonValue::Str(out.receipt_id.to_hex())), ("lift_manifest_digest", JsonValue::Str(out.lift_manifest_digest.to_hex())),
        ("record_digest", JsonValue::Str(out.record_digest.to_hex())), ("behavior_id", JsonValue::Str(bid.to_hex())),
        ("source_receipt_id", JsonValue::Str(src_id.to_hex())), ("source_core_kernel_id", JsonValue::Str(src.body.core_kernel_id.to_hex())),
        ("source_kernel_id", JsonValue::Str(src.body.core_kernel_id.to_hex())), ("target_core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("target_kernel_id", JsonValue::Str(kid.to_hex())), ("target_cone_id", JsonValue::Str(art.target_cone_id.to_hex())),
        ("slot", JsonValue::Str(format!("lift/{bid}"))), ("verdict", art.verdict.to_json()),
    ]).to_pretty_string());
    Ok(())
}

fn cmd_install_stdlib(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &["--name", "--source", "--spec-behavior-id", "--lib-label", "--library-size", "--mdl-before", "--mdl-after", "--mdl-saved", "--expected-parent-record", "--cas", "--root"],
        &["--append", "--json"],
    )?;
    let root = resolve_root(f.get("--root"));
    let cas = resolve_cas(f.get("--cas"), &root);
    let kid = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let name = f.req("--name")?;
    validate_stdlib_module_name(name)?;
    let src = fs::read_to_string(f.req("--source")?).map_err(|e| format!("read --source: {e}"))?;
    let bids: Vec<BehaviorId> = f.all("--spec-behavior-id").iter().map(|s| BehaviorId::from_hex(s).map_err(|e| format!("invalid --spec-behavior-id: {e}"))).collect::<Result<_, _>>()?;
    let label = f.get("--lib-label").unwrap_or(name);
    let lib_sz = parse_u64(f.get("--library-size").unwrap_or("0"), "--library-size")?;
    let mdl_b = parse_u64(f.get("--mdl-before").unwrap_or("0"), "--mdl-before")?;
    let mdl_a = parse_u64(f.get("--mdl-after").unwrap_or("0"), "--mdl-after")?;
    let mdl_s = parse_u64(f.get("--mdl-saved").unwrap_or("0"), "--mdl-saved")?;
    let append = f.has("--append");
    let exp_parent = f.get("--expected-parent-record").map(Digest::from_hex).transpose().map_err(|e| format!("invalid --expected-parent-record: {e}"))?;

    let (parent_ws, mut parent_mounts, mut parent_tmods) = (TempWorkspace::create("inst_stdlib_par").map_err(|e| e.to_string())?, Vec::new(), Vec::new());
    if append {
        let l = cas.lock_exclusive().map_err(|e| e.to_string())?;
        let parent = cas_write::verify_parent_stdlib_locked(&cas, &l, kid, Some(&root)).map_err(|e| e.to_string())?;
        if parent.as_ref().map(|(rd, _, _)| *rd) != exp_parent {
            return Err("concurrent modification on heads/stdlib during --append".into());
        }
        if let Some((_, pr, man)) = parent {
            parent_tmods = pr.body.target_modules;
            for pm in &man.modules {
                let op = parent_ws.path().join(format!("{}.olean", pm.module_name));
                fs::write(&op, cas.get_verified_object(pm.olean_digest).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
                parent_mounts.push(StdlibMount { module_name: pm.module_name.clone(), olean_path: Some(op), source_bytes: Some(cas.get_verified_object(pm.source_digest).map_err(|e| e.to_string())?) });
            }
        }
    }

    let art = verify_stdlib_module(&root, name, &src, &parent_mounts).map_err(|e| e.to_string())?;
    check_kid_unchanged(&root, kid)?;
    let mut merged: BTreeSet<String> = art.target_modules.into_iter().collect();
    merged.extend(parent_tmods);
    let cone = compute_target_cone_identity(&root, &merged.into_iter().collect::<Vec<_>>()).map_err(|e| e.to_string())?;
    let k_names: Vec<String> = art.verdict.kernel_details.iter().map(|k| k.name.clone()).collect();
    let (rd, rid, man) = cas_write::install_verified_stdlib(
        &cas, StdlibModulePayload { module_name: name, source_bytes: src.as_bytes(), olean_bytes: &art.olean_bytes, export_bytes: &art.export_bytes, const_names: art.const_names, deps: art.deps, library_size: lib_sz },
        bids, label, mdl_b, mdl_a, mdl_s, k_names, kid, cone.target_cone_id, cone.modules.clone(), Some(&root), append, exp_parent,
    ).map_err(|e| e.to_string())?;
    println!("{}", JsonValue::object(vec![
        ("install_record_digest", JsonValue::Str(rd.to_hex())), ("receipt_id", JsonValue::Str(rid.to_hex())),
        ("module_count", JsonValue::from(man.modules.len())), ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("target_cone_id", JsonValue::Str(cone.target_cone_id.to_hex())), ("target_modules", JsonValue::Array(cone.modules.into_iter().map(JsonValue::Str).collect())),
        ("verdict", art.verdict.to_json()),
    ]).to_pretty_string());
    Ok(())
}

fn cmd_promote(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--behavior-id", "--receipt", "--cas", "--root"], &["--strict-5d", "--json"])?;
    let root = resolve_root(f.get("--root"));
    let cas = resolve_cas(f.get("--cas"), &root);
    let kid = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let bid = BehaviorId::from_hex(f.req("--behavior-id")?).map_err(|e| format!("invalid --behavior-id: {e}"))?;
    let rid = Digest::from_hex(f.req("--receipt")?).map_err(|e| format!("invalid --receipt: {e}"))?;
    let rec = cas_write::promote_verified_app(&cas, bid, rid, kid, Some(&root), f.has("--strict-5d")).map_err(|e| e.to_string())?;
    println!("{}", JsonValue::object(vec![("behavior_id", JsonValue::Str(bid.to_hex())), ("receipt_id", JsonValue::Str(rid.to_hex())), ("install_record_digest", JsonValue::Str(rec.to_hex()))]).to_pretty_string());
    Ok(())
}

fn cmd_recover(args: &[String], force_stdlib: bool) -> Result<(), String> {
    let f = Flags::parse(args, &["--receipt", "--behavior-id", "--refutation-behavior-id", "--lift-behavior-id", "--reason", "--cas", "--root"], &["--compiler", "--stdlib", "--force-rollback", "--json"])?;
    let root = resolve_root(f.get("--root"));
    let cas = resolve_cas(f.get("--cas"), &root);
    let kid = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let rid = Digest::from_hex(f.req("--receipt")?).map_err(|e| format!("invalid --receipt: {e}"))?;
    let force = f.has("--force-rollback");
    let (slot, rec) = if force_stdlib || f.has("--stdlib") {
        let r = f.get("--reason").unwrap_or("explicit operator stdlib recovery");
        ("stdlib".into(), cas_write::recover_stdlib_head(&cas, rid, kid, Some(&root), r, force).map_err(|e| e.to_string())?)
    } else if f.has("--compiler") {
        let r = f.get("--reason").unwrap_or("explicit operator Stage-2 compiler recovery");
        ("compiler".into(), cas_write::recover_compiler_head(&cas, rid, kid, r, force).map_err(|e| e.to_string())?)
    } else if let Some(b) = f.get("--refutation-behavior-id") {
        let bid = BehaviorId::from_hex(b).map_err(|e| format!("invalid --refutation-behavior-id: {e}"))?;
        let r = f.get("--reason").unwrap_or("explicit operator refutation recovery");
        (format!("refutation/{bid}"), cas_write::recover_refutation_head(&cas, bid, rid, kid, Some(&root), r, force).map_err(|e| e.to_string())?)
    } else if let Some(b) = f.get("--lift-behavior-id") {
        let bid = BehaviorId::from_hex(b).map_err(|e| format!("invalid --lift-behavior-id: {e}"))?;
        let r = f.get("--reason").unwrap_or("explicit operator lift recovery");
        (format!("lift/{bid}"), cas_write::recover_lift_head(&cas, bid, rid, kid, Some(&root), r, force).map_err(|e| e.to_string())?)
    } else {
        let bid = BehaviorId::from_hex(f.req("--behavior-id")?).map_err(|e| format!("invalid --behavior-id: {e}"))?;
        let r = f.get("--reason").unwrap_or("explicit operator recovery");
        (format!("app/{bid}"), cas_write::recover_app_head(&cas, bid, rid, kid, Some(&root), r, force).map_err(|e| e.to_string())?)
    };
    println!("{}", JsonValue::object(vec![("slot", JsonValue::Str(slot)), ("receipt_id", JsonValue::Str(rid.to_hex())), ("install_record_digest", JsonValue::Str(rec.to_hex()))]).to_pretty_string());
    Ok(())
}
