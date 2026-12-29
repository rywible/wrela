#![forbid(unsafe_code)]
//! Standalone Tier 0A Wrela Admission Binary (`wrela-admit`).
//! Keeps `cas_write`, `challenge`, `comparator`, and `spec_bind` strictly private to this binary.

mod cas_write;
mod challenge;
mod comparator;
mod spec_bind;
use crate::cas_write::{ProoflibModulePayload, SpecStdlibPackagePayload};
use crate::challenge::{
    ADAPTER_DEF_NAMES, ADAPTER_THEOREM_NAMES, AUTHORED_DEF_NAMES, AUTHORED_THEOREM_NAMES,
    CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CHECKER_DEF_NAMES, CHECKER_THEOREM_NAMES,
    COMPILER_DEF_NAMES, COMPILER_THEOREM_NAMES, REFUTE_DEF_NAMES, REFUTE_THEOREM_NAMES,
    WASM_CHALLENGE_DEF_NAMES, WASM_CHALLENGE_THEOREM_NAMES, emit_adapter_challenge_lean,
    emit_checker_challenge_lean, emit_compiler_challenge_lean, validate_stage2_cost_ceiling,
};
use crate::comparator::{
    AuthoredBinding, ChallengeCheck, ComparatorVerdict, OleanTarget, StdlibMount, TempWorkspace,
    export_references_any_const_from_roots, resolve_trusted_lean_env, run_try_proof,
    sync_trusted_oleans, validate_admit_challenge_source, validate_authored_admit_challenge_source,
    validate_refute_challenge_source, validate_wasm_admit_challenge_source,
    validate_wasm_shared_regions_admit_challenge_source, validate_wasm_simd_admit_challenge_source,
    verify_challenge_and_solution_impl, verify_stdlib_module,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;
use std::{env, fs};
use wrela_admit::cas::{
    AdmissionReceipt, AuthoredProvenance, CasStore, ComponentBinding, ComponentRole,
    CompositionStyle, ControlStyle, CostBound, ExecutionPlanDescriptor, ExecutionPlanId,
    ExecutionPlanMode, IsaProfile, MemoryMode, NicheKey, OfficialPublisherPolicy,
    PROOFLIB_MANIFEST_SCHEMA_KIND, ParallelBudgetBounds, ReceiptBody, ReceiptKind,
    ReceiptTelemetry, ReuseBucket, SPEC_STDLIB_MANIFEST_SCHEMA_KIND, SelectionConstraints,
    SharedRegionsContract, SizeBucket, SpecStdlibDepPin, TargetDescriptor, TargetId,
    WASM_SHARED_REGIONS_DEFAULT_PAGES, classify_rv64_niche, classify_wasm_adapter_niche,
    classify_wasm_niche, classify_wasm_shared_regions_niche, classify_wasm_simd_niche,
    compute_spec_package_semantic_digest, reject_path_overlapping_cas, validate_spec_package_name,
    validate_spec_version, validate_stdlib_module_name,
};
use wrela_admit::elf::{
    max_program_words_for_target, read_program_file, read_program_file_for_limit,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, compute_core_kernel_identity, compute_target_cone_identity,
    core_kernel_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
fn main() -> ExitCode {
    match run(&env::args().skip(1).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}
fn print_json(fields: Vec<(&'static str, JsonValue)>) {
    println!("{}", JsonValue::object(fields).to_pretty_string());
}
fn jstrs(xs: Vec<String>) -> JsonValue {
    JsonValue::Array(xs.into_iter().map(JsonValue::Str).collect())
}
struct Flags {
    values: BTreeMap<String, Vec<String>>,
    bools: BTreeSet<String>,
}
impl Flags {
    fn parse(args: &[String], vflags: &[&str], bflags: &[&str]) -> Result<Self, String> {
        let (mut values, mut bools, mut i) = (
            BTreeMap::<String, Vec<String>>::new(),
            BTreeSet::new(),
            0usize,
        );
        while i < args.len() {
            let a = args[i].as_str();
            if let Some((k, v)) = a.split_once('=')
                && k.starts_with("--")
            {
                if !vflags.contains(&k) {
                    return Err(format!("unknown flag '{k}'"));
                }
                values.entry(k.into()).or_default().push(v.into());
                i += 1;
            } else if bflags.contains(&a) {
                bools.insert(a.into());
                i += 1;
            } else if vflags.contains(&a) {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| format!("flag '{a}' requires a value"))?;
                values.entry(a.into()).or_default().push(v.clone());
                i += 2;
            } else {
                return Err(format!("unexpected argument '{a}'"));
            }
        }
        Ok(Self { values, bools })
    }
    fn has(&self, k: &str) -> bool {
        self.bools.contains(k)
    }
    fn get(&self, k: &str) -> Option<&str> {
        self.values
            .get(k)
            .and_then(|v| v.last())
            .map(String::as_str)
    }
    fn all(&self, k: &str) -> &[String] {
        self.values.get(k).map_or(&[], Vec::as_slice)
    }
    fn req(&self, k: &str) -> Result<&str, String> {
        self.get(k)
            .ok_or_else(|| format!("missing required option '{k}'"))
    }
    fn read_str(&self, k: &str) -> Result<String, String> {
        fs::read_to_string(self.req(k)?).map_err(|e| format!("read {k}: {e}"))
    }
    fn read_bytes(&self, k: &str) -> Result<Vec<u8>, String> {
        fs::read(self.req(k)?).map_err(|e| format!("read {k}: {e}"))
    }
    fn opt_str(&self, k: &str) -> Result<Option<String>, String> {
        self.get(k)
            .map(fs::read_to_string)
            .transpose()
            .map_err(|e| format!("read {k}: {e}"))
    }
    fn opt_bytes(&self, k: &str) -> Result<Option<Vec<u8>>, String> {
        self.get(k)
            .map(fs::read)
            .transpose()
            .map_err(|e| format!("read {k}: {e}"))
    }
    fn req_digest(&self, k: &str) -> Result<Digest, String> {
        Digest::from_hex(self.req(k)?).map_err(|e| format!("invalid {k}: {e}"))
    }
    fn opt_digest(&self, k: &str) -> Result<Option<Digest>, String> {
        self.get(k)
            .map(Digest::from_hex)
            .transpose()
            .map_err(|e| format!("invalid {k}: {e}"))
    }
    fn req_bid(&self, k: &str) -> Result<BehaviorId, String> {
        BehaviorId::from_hex(self.req(k)?).map_err(|e| format!("invalid {k}: {e}"))
    }
    fn req_did(&self, k: &str) -> Result<DeployId, String> {
        DeployId::from_hex(self.req(k)?).map_err(|e| format!("invalid {k}: {e}"))
    }
    fn cas_env(&self) -> Result<(PathBuf, CasStore, CoreKernelId), String> {
        let root = resolve_root(self.get("--root"));
        Ok((
            root.clone(),
            resolve_cas(self.get("--cas"), &root),
            core_kernel_identity_digest(&root).map_err(|e| e.to_string())?,
        ))
    }
}
fn parse_u64(s: &str, label: &str) -> Result<u64, String> {
    let t = s.trim();
    if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(h, 16)
    } else {
        t.parse::<u64>()
    }
    .map_err(|e| format!("invalid {label} '{s}': {e}"))
}
fn resolve_root(flag: Option<&str>) -> PathBuf {
    if let Some(r) = flag {
        return PathBuf::from(r);
    }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut cur = Some(cwd.as_path());
    while let Some(d) = cur {
        if d.join("wrela").join("defaults.wrela").is_file() {
            return d.to_path_buf();
        }
        cur = d.parent();
    }
    cwd
}
fn resolve_cas(cas: Option<&str>, root: &Path) -> CasStore {
    cas.map_or_else(|| CasStore::new(root.join(".cas")), CasStore::new)
}
fn check_size_range(min_n: u64, rep_n: u64) -> Result<(), String> {
    if min_n > rep_n {
        Err(format!(
            "invalid size range: --min-n ({min_n}) > --rep-n ({rep_n})"
        ))
    } else {
        Ok(())
    }
}
fn check_stdlib_oob(std_d: Option<Digest>, std_oob: Option<&[u8]>) -> Result<(), String> {
    if let Some(oob) = std_oob {
        let Some(d) = std_d else {
            return Err("--stdlib-oob-blob requires --stdlib-digest".into());
        };
        if sha256(oob) != d {
            return Err(format!(
                "--stdlib-oob-blob sha256 ({}) != --stdlib-digest ({d})",
                sha256(oob)
            ));
        }
    }
    Ok(())
}
fn check_kid_unchanged(root: &Path, expected: CoreKernelId) -> Result<(), String> {
    let actual = core_kernel_identity_digest(root).map_err(|e| e.to_string())?;
    if actual != expected {
        Err(format!(
            "TCB core_kernel_id drifted during verification ({expected} -> {actual})"
        ))
    } else {
        Ok(())
    }
}
fn parse_stdlib_mounts(
    olean_flags: &[String],
    source_flags: &[String],
) -> Result<Vec<StdlibMount>, String> {
    let (mut srcs, mut oleans, mut order) = (BTreeMap::new(), BTreeMap::new(), Vec::new());
    for e in source_flags {
        let (n, p) = e
            .split_once('=')
            .ok_or_else(|| format!("expected <name>=<path>, got '{e}'"))?;
        let b = fs::read(p).map_err(|err| format!("read stdlib source '{p}': {err}"))?;
        if !srcs.contains_key(n) {
            order.push(n.to_string());
        }
        srcs.insert(n.to_string(), b);
    }
    for e in olean_flags {
        let (n, p) = e
            .split_once('=')
            .ok_or_else(|| format!("expected <name>=<path>, got '{e}'"))?;
        if !oleans.contains_key(n) && !order.iter().any(|x| x == n) {
            order.push(n.to_string());
        }
        oleans.insert(n.to_string(), PathBuf::from(p));
    }
    Ok(order
        .into_iter()
        .map(|n| StdlibMount {
            olean_path: oleans.remove(&n),
            source_bytes: srcs.remove(&n),
            module_name: n,
        })
        .collect())
}
#[allow(clippy::too_many_arguments)]
fn verdict_receipt(
    kind: ReceiptKind,
    behavior_id: Option<BehaviorId>,
    deploy_id: Option<DeployId>,
    kid: CoreKernelId,
    cone: TargetConeId,
    tmods: Vec<String>,
    checker_mode: String,
    spec_digest: Option<Digest>,
    artifact_sha256: Digest,
    ch_exp: Option<Digest>,
    sol_exp: Option<Digest>,
    sol_src: Option<Digest>,
    prooflib_deps: Vec<Digest>,
    cost_bound: CostBound,
    min_n: u64,
    rep_n: u64,
    artifact_len: u64,
    comp_style: CompositionStyle,
    niche: NicheKey,
    v: &ComparatorVerdict,
    wall_ms: u64,
) -> AdmissionReceipt {
    AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            kind,
            behavior_id,
            deploy_id,
            TargetDescriptor::rv64im_default(),
            artifact_sha256,
            artifact_len,
            0,
            kid,
            cone,
            tmods,
            checker_mode,
            v.sandboxed,
            spec_digest,
            ch_exp,
            sol_exp,
            sol_src,
            prooflib_deps,
            cost_bound,
            min_n,
            rep_n,
            comp_style,
            niche,
            v.kernels_ok as u64,
            v.kernels_total as u64,
            v.kernel_details.iter().map(|k| k.name.clone()).collect(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(wall_ms),
    )
}
fn cmd_verify_canonical(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--spec",
            "--behavior-tlv",
            "--deploy-tlv",
            "--defaults",
            "--import-digest",
            "--behavior-id",
            "--deploy-id",
            "--root",
        ],
        &["--json"],
    )?;
    let root = resolve_root(f.get("--root"));
    let spec_bytes = f.read_bytes("--spec")?;
    let beh_tlv = f.read_bytes("--behavior-tlv")?;
    let dep_tlv = match f.get("--deploy-tlv") {
        Some(p) => fs::read(p).map_err(|e| format!("read --deploy-tlv: {e}"))?,
        None => Vec::new(),
    };
    let defaults = match f.get("--defaults") {
        Some(p) => fs::read(p).map_err(|e| format!("read --defaults: {e}"))?,
        None => fs::read(root.join("wrela").join("defaults.wrela"))
            .map_err(|e| format!("read wrela/defaults.wrela: {e}"))?,
    };
    let imports: Vec<Digest> = f
        .all("--import-digest")
        .iter()
        .map(|s| Digest::from_hex(s).map_err(|e| format!("invalid --import-digest '{s}': {e}")))
        .collect::<Result<_, _>>()?;
    let exp_bid = f
        .get("--behavior-id")
        .map(BehaviorId::from_hex)
        .transpose()
        .map_err(|e| format!("invalid --behavior-id: {e}"))?;
    let exp_did = f
        .get("--deploy-id")
        .map(DeployId::from_hex)
        .transpose()
        .map_err(|e| format!("invalid --deploy-id: {e}"))?;
    let t0 = Instant::now();
    let verified = wrela_admit::canon_roundtrip::verify_canonical_bundle(
        &spec_bytes,
        &beh_tlv,
        &dep_tlv,
        &defaults,
        &imports,
    )
    .map_err(|e| e.to_string())?;
    let elapsed_us = t0.elapsed().as_micros() as u64;
    if let Some(bid) = exp_bid
        && verified.behavior_id != bid
    {
        return Err(format!(
            "canonical BehaviorId ({}) != --behavior-id ({bid})",
            verified.behavior_id
        ));
    }
    if let Some(did) = exp_did
        && verified.deploy_id != did
    {
        return Err(format!(
            "canonical DeployId ({}) != --deploy-id ({did})",
            verified.deploy_id
        ));
    }
    if f.has("--json") {
        print_json(vec![
            ("spec_sha256", JsonValue::Str(verified.spec_sha256.to_hex())),
            ("behavior_id", JsonValue::Str(verified.behavior_id.to_hex())),
            ("deploy_id", JsonValue::Str(verified.deploy_id.to_hex())),
            (
                "behavior_tlv_sha256",
                JsonValue::Str(verified.behavior_tlv_sha256.to_hex()),
            ),
            (
                "deploy_tlv_sha256",
                JsonValue::Str(verified.deploy_tlv_sha256.to_hex()),
            ),
            (
                "source_authority",
                JsonValue::Str(verified.source_authority.into()),
            ),
            (
                "checker_version",
                JsonValue::Uint(wrela_admit::canon_roundtrip::CANON_CHECKER_VERSION),
            ),
            (
                "tlv_version",
                JsonValue::Uint(wrela_admit::canon_roundtrip::CANON_TLV_VERSION),
            ),
            ("elapsed_us", JsonValue::Uint(elapsed_us)),
        ]);
    } else {
        println!("{} {}", verified.behavior_id, verified.deploy_id);
    }
    Ok(())
}
fn parse_prooflib_mounts(f: &Flags) -> Result<Vec<StdlibMount>, String> {
    let mut oleans = Vec::new();
    oleans.extend_from_slice(f.all("--prooflib-olean"));
    oleans.extend_from_slice(f.all("--stdlib-olean"));
    let mut sources = Vec::new();
    sources.extend_from_slice(f.all("--prooflib-source"));
    sources.extend_from_slice(f.all("--stdlib-source"));
    parse_stdlib_mounts(&oleans, &sources)
}
fn resolve_prooflib_digest_and_oob(f: &Flags) -> Result<(Option<Digest>, Option<Vec<u8>>), String> {
    let (p_dig, s_dig) = (
        f.opt_digest("--prooflib-digest")?,
        f.opt_digest("--stdlib-digest")?,
    );
    let dig = match (p_dig, s_dig) {
        (Some(a), Some(b)) if a != b => {
            return Err(format!(
                "conflicting --prooflib-digest ({a}) and --stdlib-digest ({b})"
            ));
        }
        (Some(a), _) => Some(a),
        (None, b) => b,
    };
    let (p_oob, s_oob) = (
        f.opt_bytes("--prooflib-oob-blob")?,
        f.opt_bytes("--stdlib-oob-blob")?,
    );
    let oob = match (p_oob, s_oob) {
        (Some(_), Some(_)) => {
            return Err("cannot specify both --prooflib-oob-blob and --stdlib-oob-blob".into());
        }
        (Some(a), None) => Some(a),
        (None, b) => b,
    };
    check_stdlib_oob(dig, oob.as_deref())?;
    Ok((dig, oob))
}
fn merged_flags(f: &Flags, primary: &str, legacy: &str) -> Vec<String> {
    let mut out = Vec::new();
    out.extend_from_slice(f.all(primary));
    out.extend_from_slice(f.all(legacy));
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RecoverTarget {
    Auto,
    SpecStdlib,
    Prooflib,
}

fn run(args: &[String]) -> Result<(), String> {
    let Some(first) = args.first().map(String::as_str) else {
        return Err("usage: wrela-admit <admit|admit-adapter|refute|admit-checker|admit-compiler|install-prooflib|install-spec-stdlib|promote|select|rollback|recover|recover-stdlib|recover-prooflib|verify-prooflib|verify-stdlib|verify-challenge|verify-canonical|sync-oleans|try-proof|resolve-env|kernel-id> [OPTIONS]".into());
    };
    if first.starts_with("--") {
        return cmd_admit(args);
    }
    let r = &args[1..];
    match first {
        "admit" => cmd_admit(r),
        "admit-adapter" => cmd_admit_adapter(r),
        "refute" => cmd_refute(r),
        "admit-checker" => cmd_admit_checker(r),
        "admit-compiler" => cmd_admit_compiler(r),
        "install-prooflib" => cmd_install_prooflib(r),
        "install-spec-stdlib" => cmd_install_spec_stdlib(r),
        "promote" => cmd_promote(r),
        "select" => cmd_select(r),
        "rollback" => cmd_rollback(r),
        "recover" => cmd_recover(r, RecoverTarget::Auto),
        "recover-stdlib" => cmd_recover(r, RecoverTarget::SpecStdlib),
        "recover-prooflib" => cmd_recover(r, RecoverTarget::Prooflib),
        "verify-prooflib" | "verify-stdlib" => cmd_verify_stdlib(r),
        "verify-challenge" => cmd_verify_challenge(r),
        "verify-canonical" => cmd_verify_canonical(r),
        "sync-oleans" => cmd_sync_oleans(r),
        "try-proof" => cmd_try_proof(r),
        "resolve-env" => cmd_resolve_env(r),
        "kernel-id" => cmd_kernel_id(r),
        other => Err(format!("unknown wrela-admit subcommand '{other}'")),
    }
}
fn cmd_kernel_id(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--root"], &["--json"])?;
    let id =
        compute_core_kernel_identity(&resolve_root(f.get("--root"))).map_err(|e| e.to_string())?;
    if f.has("--json") {
        print_json(vec![
            ("core_kernel_id", JsonValue::Str(id.core_kernel_id.to_hex())),
            ("file_count", JsonValue::from(id.files.len())),
        ]);
    } else {
        println!("{}", id.core_kernel_id);
    }
    Ok(())
}
fn cmd_resolve_env(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--root"], &["--json"])?;
    let env =
        resolve_trusted_lean_env(&resolve_root(f.get("--root"))).map_err(|e| e.to_string())?;
    let lake = env
        .lean_sysroot
        .as_ref()
        .map(|sr| sr.join("bin").join("lake"))
        .filter(|p| p.is_file());
    let opt =
        |p: Option<&Path>| p.map_or(JsonValue::Null, |v| JsonValue::Str(v.display().to_string()));
    print_json(vec![
        ("lean", JsonValue::Str(env.lean_bin.display().to_string())),
        ("lake", opt(lake.as_deref())),
        ("leanexport", opt(env.leanexport_bin.as_deref())),
    ]);
    Ok(())
}
fn cmd_sync_oleans(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(args, &["--target", "--root"], &[])?;
    let target = match f.get("--target").unwrap_or("core") {
        "core" | "wrela" => OleanTarget::Core,
        o => return Err(format!("invalid --target '{o}'")),
    };
    sync_trusted_oleans(&resolve_root(f.get("--root")), &target).map_err(|e| e.to_string())
}
fn cmd_try_proof(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--challenge-lean",
            "--solution-lean",
            "--prooflib-olean",
            "--prooflib-source",
            "--stdlib-olean",
            "--stdlib-source",
            "--root",
        ],
        &["--json"],
    )?;
    let rep = run_try_proof(
        &resolve_root(f.get("--root")),
        &f.read_str("--challenge-lean")?,
        &f.read_str("--solution-lean")?,
        &parse_prooflib_mounts(&f)?,
    )
    .map_err(|e| e.to_string())?;
    print_json(vec![
        ("ok", JsonValue::Bool(rep.ok)),
        ("stdout", JsonValue::Str(rep.stdout)),
        ("stderr", JsonValue::Str(rep.stderr)),
    ]);
    Ok(())
}
fn cmd_verify_stdlib(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--name",
            "--source",
            "--parent-olean",
            "--parent-source",
            "--out-olean",
            "--out-export",
            "--root",
        ],
        &["--json"],
    )?;
    let art = verify_stdlib_module(
        &resolve_root(f.get("--root")),
        f.req("--name")?,
        &f.read_str("--source")?,
        &parse_stdlib_mounts(f.all("--parent-olean"), f.all("--parent-source"))?,
    )
    .map_err(|e| e.to_string())?;
    if let Some(p) = f.get("--out-olean") {
        fs::write(p, &art.olean_bytes).map_err(|e| format!("write --out-olean: {e}"))?;
    }
    if let Some(p) = f.get("--out-export") {
        fs::write(p, &art.export_bytes).map_err(|e| format!("write --out-export: {e}"))?;
    }
    print_json(vec![
        ("const_names", jstrs(art.const_names)),
        ("deps", jstrs(art.deps)),
        (
            "target_cone_id",
            JsonValue::Str(art.target_cone_id.to_hex()),
        ),
        ("target_modules", jstrs(art.target_modules)),
        ("verdict", art.verdict.to_json()),
    ]);
    Ok(())
}
fn cmd_verify_challenge(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--challenge-lean",
            "--solution-lean",
            "--solution-export",
            "--defs",
            "--theorems",
            "--required-const",
            "--prooflib-olean",
            "--prooflib-source",
            "--stdlib-olean",
            "--stdlib-source",
            "--out-export",
            "--root",
        ],
        &["--presynced", "--json"],
    )?;
    let (ch, sol, exp, mounts) = (
        f.read_str("--challenge-lean")?,
        f.opt_str("--solution-lean")?,
        f.opt_bytes("--solution-export")?,
        parse_prooflib_mounts(&f)?,
    );
    let defs: Vec<&str> = f
        .get("--defs")
        .map(|s| {
            s.split(',')
                .map(str::trim)
                .filter(|x| !x.is_empty())
                .collect()
        })
        .unwrap_or_else(|| CHALLENGE_DEF_NAMES.to_vec());
    let thms: Vec<&str> = f
        .get("--theorems")
        .map(|s| {
            s.split(',')
                .map(str::trim)
                .filter(|x| !x.is_empty())
                .collect()
        })
        .unwrap_or_else(|| CHALLENGE_THEOREM_NAMES.to_vec());
    let req_refs: Vec<&str> = f
        .all("--required-const")
        .iter()
        .map(String::as_str)
        .collect();
    let art = verify_challenge_and_solution_impl(
        &resolve_root(f.get("--root")),
        &ch,
        sol.as_deref(),
        exp.as_deref(),
        &mounts,
        &defs,
        &thms,
        !f.has("--presynced"),
        (!req_refs.is_empty()).then_some(req_refs.as_slice()),
        ChallengeCheck::None,
    )
    .map_err(|e| e.to_string())?;
    if let Some(p) = f.get("--out-export") {
        fs::write(p, &art.solution_export).map_err(|e| format!("write --out-export: {e}"))?;
    }
    print_json(vec![
        (
            "target_cone_id",
            JsonValue::Str(art.target_cone_id.to_hex()),
        ),
        ("target_modules", jstrs(art.target_modules)),
        ("verdict", art.verdict.to_json()),
    ]);
    Ok(())
}
#[allow(clippy::too_many_arguments)]
fn emit_app_json(
    out: &cas_write::AppAdmissionOutcome,
    bid: BehaviorId,
    receipt: &AdmissionReceipt,
    kid: CoreKernelId,
    style: CompositionStyle,
    niche: NicheKey,
    mut extra: Vec<(&'static str, JsonValue)>,
) {
    let mut fields = vec![
        ("receipt_id", JsonValue::Str(out.receipt_id.to_hex())),
        ("behavior_id", JsonValue::Str(bid.to_hex())),
        (
            "artifact_sha256",
            JsonValue::Str(receipt.body.artifact_sha256.to_hex()),
        ),
        ("artifact_len", JsonValue::Uint(receipt.body.artifact_len)),
        (
            "target_id",
            receipt
                .body
                .target_id
                .map_or(JsonValue::Null, |t| JsonValue::Str(t.to_hex())),
        ),
        (
            "execution_plan_id",
            receipt
                .body
                .execution_plan_id
                .map_or(JsonValue::Null, |e| JsonValue::Str(e.to_hex())),
        ),
        (
            "memory_mode",
            JsonValue::from(receipt.body.memory_mode.as_str()),
        ),
        (
            "target_arch",
            JsonValue::from(receipt.body.target_arch.as_str()),
        ),
        (
            "isa_profile",
            JsonValue::from(receipt.body.isa_profile.as_str()),
        ),
        (
            "mem_profile",
            JsonValue::from(receipt.body.mem_profile.as_str()),
        ),
        (
            "artifact_format",
            JsonValue::from(receipt.body.artifact_format.as_str()),
        ),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        ("was_genesis", JsonValue::Bool(out.was_genesis)),
        (
            "index_record_digest",
            JsonValue::Str(out.index_record_digest.to_hex()),
        ),
        (
            "promoted_head_record",
            out.promoted_head_record
                .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
        ),
        (
            "archive_outcome",
            JsonValue::from(format!("{:?}", out.archive_outcome)),
        ),
        ("composition_style", JsonValue::from(style.as_str())),
        ("niche", niche.to_json()),
    ];
    fields.append(&mut extra);
    print_json(fields);
}
struct AuthenticatedOfficialStdlib {
    packages: BTreeMap<String, (Digest, Vec<String>)>,
    source: &'static str,
}

fn load_authenticated_official_stdlib(
    root: &Path,
    cas: &CasStore,
    kid: CoreKernelId,
) -> Result<AuthenticatedOfficialStdlib, String> {
    if let Some(verified) = cas
        .verify_spec_stdlib_head(Some(kid))
        .map_err(|e| format!("failed to verify CAS spec stdlib head: {e}"))?
    {
        let mut out = BTreeMap::new();
        for entry in &verified.manifest.packages {
            if validate_spec_package_name(&entry.package_name)? {
                let mut deps: Vec<String> =
                    entry.deps.iter().map(|d| d.package_name.clone()).collect();
                deps.sort();
                out.insert(entry.package_name.clone(), (entry.semantic_digest, deps));
            }
        }
        return Ok(AuthenticatedOfficialStdlib {
            packages: out,
            source: "verified .cas/heads/stdlib",
        });
    }

    let stdlib_dir = root.join("stdlib");
    let man_path = stdlib_dir.join("manifest.json");
    reject_path_overlapping_cas(
        &man_path,
        "official stdlib manifest.json",
        cas.root(),
        false,
    )?;
    let raw_man = fs::read_to_string(&man_path).map_err(|e| {
        format!(
            "cannot authenticate official stdlib: .cas/heads/stdlib absent and failed to read {}: {e}",
            man_path.display()
        )
    })?;
    let val = parse_json(&raw_man)
        .map_err(|e| format!("parse official stdlib manifest {}: {e}", man_path.display()))?;
    struct RawOfficialPkg {
        version: String,
        source_bytes: Vec<u8>,
        deps: Vec<String>,
        is_official: bool,
    }
    let mut raw_pkgs: BTreeMap<String, RawOfficialPkg> = BTreeMap::new();
    for item in val.req_array("packages")? {
        let pkg_name = item.req_str("package_name")?.to_string();
        let is_official = validate_spec_package_name(&pkg_name)?;
        let version = item.req_str("version")?.to_string();
        validate_spec_version(&version)?;
        let rel = item.req_str("source_path")?;
        if rel.starts_with('/') || rel.contains("..") || rel.contains('\\') {
            return Err(format!(
                "unsafe source_path '{rel}' in official stdlib manifest.json"
            ));
        }
        let src_path = stdlib_dir.join(rel);
        reject_path_overlapping_cas(&src_path, "official stdlib source", cas.root(), false)?;
        let source_bytes = fs::read(&src_path).map_err(|e| {
            format!(
                "read official stdlib source '{}' for '{pkg_name}': {e}",
                src_path.display()
            )
        })?;
        let deps = item
            .req_array("deps")?
            .iter()
            .map(|d| {
                d.as_str()
                    .map(ToOwned::to_owned)
                    .ok_or_else(|| format!("non-string dep in official manifest for '{pkg_name}'"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        if raw_pkgs
            .insert(
                pkg_name.clone(),
                RawOfficialPkg {
                    version,
                    source_bytes,
                    deps,
                    is_official,
                },
            )
            .is_some()
        {
            return Err(format!(
                "duplicate package '{pkg_name}' in official stdlib manifest.json"
            ));
        }
    }

    // Resolve topological semantic digests fail-closed (detect missing deps and cycles).
    let mut resolved: BTreeMap<String, (String, Digest, Vec<String>)> = BTreeMap::new();
    let total = raw_pkgs.len();
    for _ in 0..=total {
        if resolved.len() == total {
            break;
        }
        let mut progressed = false;
        for (pkg_name, info) in &raw_pkgs {
            if resolved.contains_key(pkg_name) {
                continue;
            }
            if info.deps.iter().all(|d| resolved.contains_key(d)) {
                let mut dep_pins = Vec::with_capacity(info.deps.len());
                let mut sorted_deps = info.deps.clone();
                sorted_deps.sort();
                for d in &info.deps {
                    let (dv, dd, _) = resolved.get(d).unwrap();
                    dep_pins.push(SpecStdlibDepPin {
                        package_name: d.clone(),
                        version: dv.clone(),
                        semantic_digest: *dd,
                    });
                }
                let sem = compute_spec_package_semantic_digest(&info.source_bytes, &dep_pins)?;
                resolved.insert(pkg_name.clone(), (info.version.clone(), sem, sorted_deps));
                progressed = true;
            }
        }
        if !progressed {
            return Err(
                "official stdlib manifest.json contains cyclic or unresolved package dependencies"
                    .into(),
            );
        }
    }

    let mut out = BTreeMap::new();
    for (pkg_name, info) in &raw_pkgs {
        if info.is_official {
            let (_, sem, sorted_deps) = resolved.get(pkg_name).unwrap();
            out.insert(pkg_name.clone(), (*sem, sorted_deps.clone()));
        }
    }
    Ok(AuthenticatedOfficialStdlib {
        packages: out,
        source: "curated root/stdlib/manifest.json",
    })
}

#[allow(clippy::too_many_arguments)]
fn recompute_elab_witness_digest(
    schema_ver: &str,
    authored_sha256: Digest,
    authored_len: usize,
    verified_lock: &[(String, String, String, Digest, Digest)],
    deriv_json: &JsonValue,
    canon_sha: Digest,
    beh_sha: Digest,
    dep_sha: Digest,
) -> Result<Digest, String> {
    let mut h = wrela_admit::sha256::Hasher::new();
    h.update_domain("wrela.elab_witness_digest");
    h.update_len_prefixed(schema_ver.as_bytes());
    h.update_len_prefixed(authored_sha256.as_bytes());
    h.update(&(authored_len as u64).to_le_bytes());
    h.update(&(verified_lock.len() as u64).to_le_bytes());
    for (req_name, pkg_name, ver, raw_sha, sem_dig) in verified_lock {
        h.update_len_prefixed(req_name.as_bytes());
        h.update_len_prefixed(pkg_name.as_bytes());
        h.update_len_prefixed(ver.as_bytes());
        h.update_len_prefixed(raw_sha.as_bytes());
        h.update_len_prefixed(sem_dig.as_bytes());
    }
    let insts = deriv_json.req_array("instantiations")?;
    h.update(&(insts.len() as u64).to_le_bytes());
    for inst in insts {
        h.update_len_prefixed(inst.req_str("template_name")?.as_bytes());
        h.update_len_prefixed(inst.req_str("alias_name")?.as_bytes());
        let args = inst.req_array("args")?;
        h.update(&(args.len() as u64).to_le_bytes());
        for a in args {
            let s = a
                .as_str()
                .ok_or_else(|| "non-string arg in derivation instantiations".to_string())?;
            h.update_len_prefixed(s.as_bytes());
        }
        h.update(&inst.req_u64("depth")?.to_le_bytes());
    }
    let steps = deriv_json.req_array("steps")?;
    h.update(&(steps.len() as u64).to_le_bytes());
    for st in steps {
        h.update(&st.req_u64("step_index")?.to_le_bytes());
        h.update_len_prefixed(st.req_str("rule")?.as_bytes());
        h.update_len_prefixed(st.req_str("detail")?.as_bytes());
        h.update_len_prefixed(st.req_str("before_fragment")?.as_bytes());
        h.update_len_prefixed(st.req_str("after_fragment")?.as_bytes());
    }
    h.update_len_prefixed(canon_sha.as_bytes());
    h.update_len_prefixed(beh_sha.as_bytes());
    h.update_len_prefixed(dep_sha.as_bytes());
    Ok(h.finalize())
}

fn resolve_target_for_admission(
    target: &str,
    canon_mode: wrela_admit::canon_roundtrip::CanonMemoryMode,
) -> Result<(TargetDescriptor, MemoryMode), String> {
    let memory_mode = MemoryMode::from_canon(canon_mode)?;
    let target_desc = TargetDescriptor::for_registered_target(target)?;
    if target_desc.memory_mode != memory_mode {
        return Err(format!(
            "target '{target}' memory_mode '{}' != deploy memory_mode '{memory_mode}'",
            target_desc.memory_mode
        ));
    }
    Ok((target_desc, memory_mode))
}

fn cmd_admit(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--spec",
            "--authored-spec",
            "--derivation",
            "--import-src",
            "--behavior-tlv",
            "--deploy-tlv",
            "--import-digest",
            "--bin",
            "--target",
            "--cost",
            "--challenge-lean",
            "--solution-lean",
            "--solution-export",
            "--behavior-id",
            "--deploy-id",
            "--min-n",
            "--rep-n",
            "--composition-style",
            "--plan-kind",
            "--worker-min",
            "--worker-max",
            "--component-receipt",
            "--component-role",
            "--shared-pages",
            "--prooflib-olean",
            "--prooflib-source",
            "--prooflib-digest",
            "--prooflib-oob-blob",
            "--prooflib-const-name",
            "--prooflib-target-module",
            "--stdlib-olean",
            "--stdlib-source",
            "--stdlib-digest",
            "--stdlib-oob-blob",
            "--stdlib-const-name",
            "--stdlib-target-module",
            "--cas",
            "--root",
        ],
        &["--promote", "--strict-5d", "--allow-zkr", "--json"],
    )?;
    let (root, cas, kid) = f.cas_env()?;
    let authored_spec_arg = f.get("--authored-spec");
    let derivation_arg = f.get("--derivation");
    let import_src_args = f.all("--import-src");
    match (authored_spec_arg, derivation_arg) {
        (Some(_), None) => {
            return Err(
                "omitted derivation: --authored-spec requires --derivation <derivation.json> (fail-closed; no silent fallback to canonical_only)".into(),
            );
        }
        (None, Some(_)) => {
            return Err(
                "--derivation requires --authored-spec <authored.wrela> (fail-closed)".into(),
            );
        }
        (None, None) if !import_src_args.is_empty() => {
            return Err(
                "--import-src requires both --authored-spec and --derivation (fail-closed)".into(),
            );
        }
        _ => {}
    }

    let spec_bytes = f.read_bytes("--spec")?;
    let beh_tlv = f.read_bytes("--behavior-tlv")?;
    let dep_tlv = f.read_bytes("--deploy-tlv")?;
    if dep_tlv.is_empty() {
        return Err("canonical RV64 admission requires a non-empty --deploy-tlv".into());
    }
    // Always read canonical wrela/defaults.wrela from repo root (never caller --defaults override!).
    let defaults = fs::read(root.join("wrela").join("defaults.wrela"))
        .map_err(|e| format!("read wrela/defaults.wrela: {e}"))?;
    let cli_imports: Vec<Digest> = f
        .all("--import-digest")
        .iter()
        .map(|s| Digest::from_hex(s).map_err(|e| format!("invalid --import-digest '{s}': {e}")))
        .collect::<Result<_, _>>()?;

    struct ParsedAuthoredInputs {
        authored_bytes: Vec<u8>,
        import_pins: Vec<(String, Vec<u8>)>,
        import_semantic_digests: Vec<Digest>,
        provenance: AuthoredProvenance,
    }
    let authored_inputs: Option<ParsedAuthoredInputs> = if let (Some(auth_p), Some(deriv_p)) =
        (authored_spec_arg, derivation_arg)
    {
        let auth_path = Path::new(auth_p);
        let deriv_path = Path::new(deriv_p);
        reject_path_overlapping_cas(auth_path, "--authored-spec", cas.root(), false)?;
        reject_path_overlapping_cas(deriv_path, "--derivation", cas.root(), false)?;
        let authored_bytes =
            fs::read(auth_path).map_err(|e| format!("read --authored-spec '{auth_p}': {e}"))?;
        let deriv_raw = fs::read_to_string(deriv_path)
            .map_err(|e| format!("read --derivation '{deriv_p}': {e}"))?;
        let deriv_json =
            parse_json(&deriv_raw).map_err(|e| format!("parse --derivation '{deriv_p}': {e}"))?;
        let schema_ver = deriv_json.req_str("schema_version")?;
        if schema_ver != "wrela.elab_witness" {
            return Err(format!(
                "unsupported --derivation schema_version '{schema_ver}' (expected 'wrela.elab_witness')"
            ));
        }
        let authored_sha256 = sha256(&authored_bytes);
        let claimed_auth_sha = Digest::from_hex(deriv_json.req_str("authored_source_sha256")?)
            .map_err(|e| format!("invalid derivation authored_source_sha256: {e}"))?;
        if claimed_auth_sha != authored_sha256 {
            return Err(format!(
                "derivation authored_source_sha256 ({claimed_auth_sha}) != --authored-spec SHA-256 ({authored_sha256})"
            ));
        }
        let claimed_len = deriv_json.req_u64("authored_source_bytes_len")?;
        if claimed_len != authored_bytes.len() as u64 {
            return Err(format!(
                "derivation authored_source_bytes_len ({claimed_len}) != --authored-spec length ({})",
                authored_bytes.len()
            ));
        }
        let actual_canon_sha = sha256(&spec_bytes);
        let claimed_canon_sha = Digest::from_hex(deriv_json.req_str("canonical_source_sha256")?)
            .map_err(|e| format!("invalid derivation canonical_source_sha256: {e}"))?;
        if claimed_canon_sha != actual_canon_sha {
            return Err(
                "derivation canonical_source_sha256 does not match --spec canonical bytes".into(),
            );
        }
        let actual_beh_sha = sha256(&beh_tlv);
        let claimed_beh_sha = Digest::from_hex(deriv_json.req_str("behavior_tlv_sha256")?)
            .map_err(|e| format!("invalid derivation behavior_tlv_sha256: {e}"))?;
        if claimed_beh_sha != actual_beh_sha {
            return Err(
                "derivation behavior_tlv_sha256 does not match --behavior-tlv bytes".into(),
            );
        }
        let actual_dep_sha = sha256(&dep_tlv);
        let claimed_dep_sha = Digest::from_hex(deriv_json.req_str("deploy_tlv_sha256")?)
            .map_err(|e| format!("invalid derivation deploy_tlv_sha256: {e}"))?;
        if claimed_dep_sha != actual_dep_sha {
            return Err("derivation deploy_tlv_sha256 does not match --deploy-tlv bytes".into());
        }
        let claimed_witness_digest = Digest::from_hex(deriv_json.req_str("witness_digest")?)
            .map_err(|e| format!("invalid derivation witness_digest: {e}"))?;

        let mut cli_pin_map: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        for spec in import_src_args {
            let (pkg, path_s) = spec.split_once('=').ok_or_else(|| {
                format!("invalid --import-src '{spec}' (expected '<pkg>=<file>')")
            })?;
            let _ = validate_spec_package_name(pkg)?;
            let p = Path::new(path_s);
            reject_path_overlapping_cas(p, "--import-src", cas.root(), false)?;
            let raw =
                fs::read(p).map_err(|e| format!("read --import-src '{pkg}={path_s}': {e}"))?;
            if cli_pin_map.insert(pkg.to_string(), raw).is_some() {
                return Err(format!("duplicate --import-src for package '{pkg}'"));
            }
        }

        let lock_arr = deriv_json.req_array("import_lock")?;
        let mut import_pins: Vec<(String, Vec<u8>)> = Vec::with_capacity(lock_arr.len());
        let mut import_semantic_digests: Vec<Digest> = Vec::with_capacity(lock_arr.len());
        let mut sem_by_pkg: BTreeMap<String, (String, Digest)> = BTreeMap::new();
        let mut lock_hash_entries: Vec<(String, Digest, Digest)> =
            Vec::with_capacity(lock_arr.len());
        let mut verified_lock_for_digest: Vec<(String, String, String, Digest, Digest)> =
            Vec::with_capacity(lock_arr.len());
        let mut official_stdlib: Option<AuthenticatedOfficialStdlib> = None;

        for item in lock_arr {
            let requested_name = item.req_str("requested_name")?.to_string();
            let pkg = item.req_str("package_name")?;
            let is_official = validate_spec_package_name(pkg)?;
            let ver = item.req_str("version")?.to_string();
            validate_spec_version(&ver)?;
            let raw = cli_pin_map.remove(pkg).ok_or_else(|| {
                    format!(
                        "derivation import_lock requires pinned package '{pkg}', but no --import-src {pkg}=<file> was provided"
                    )
                })?;
            let raw_sha = sha256(&raw);
            let claimed_raw_sha = Digest::from_hex(item.req_str("raw_source_sha256")?)
                .map_err(|e| format!("invalid import_lock raw_source_sha256 for '{pkg}': {e}"))?;
            if raw_sha != claimed_raw_sha {
                return Err(format!(
                    "pinned import '{pkg}' raw SHA-256 ({raw_sha}) != derivation import_lock raw_source_sha256 ({claimed_raw_sha})"
                ));
            }
            let dep_pins: Vec<SpecStdlibDepPin> = match item.get("deps") {
                None | Some(JsonValue::Null) => Vec::new(),
                Some(arr) => arr
                    .as_array()
                    .ok_or_else(|| format!("import_lock '{pkg}' deps must be array"))?
                    .iter()
                    .map(|d| {
                        let dn = d
                            .as_str()
                            .ok_or_else(|| format!("non-string dep in import_lock '{pkg}'"))?;
                        let (dv, dd) = sem_by_pkg.get(dn).cloned().ok_or_else(|| {
                            format!("import_lock '{pkg}' references unresolved/cyclic dep '{dn}'")
                        })?;
                        Ok(SpecStdlibDepPin {
                            package_name: dn.to_string(),
                            version: dv,
                            semantic_digest: dd,
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()?,
            };
            let computed_sem = compute_spec_package_semantic_digest(&raw, &dep_pins)?;
            let claimed_sem = Digest::from_hex(item.req_str("semantic_digest")?)
                .map_err(|e| format!("invalid import_lock semantic_digest for '{pkg}': {e}"))?;
            if computed_sem != claimed_sem {
                return Err(format!(
                    "pinned import '{pkg}' semantic digest ({computed_sem}) != derivation import_lock semantic_digest ({claimed_sem})"
                ));
            }
            if is_official {
                if official_stdlib.is_none() {
                    official_stdlib = Some(load_authenticated_official_stdlib(&root, &cas, kid)?);
                }
                let auth_std = official_stdlib.as_ref().unwrap();
                let auth_src = auth_std.source;
                let Some((auth_sem, auth_deps)) = auth_std.packages.get(pkg) else {
                    return Err(format!(
                        "official package '{pkg}' is not present in authenticated {auth_src} (fail-closed)"
                    ));
                };
                if computed_sem != *auth_sem {
                    return Err(format!(
                        "official package '{pkg}' semantic digest ({computed_sem}) does not match authenticated {auth_src} ({auth_sem}); spoofed stdlib rejected fail-closed"
                    ));
                }
                let mut actual_deps: Vec<String> =
                    dep_pins.iter().map(|d| d.package_name.clone()).collect();
                actual_deps.sort();
                if actual_deps != *auth_deps {
                    return Err(format!(
                        "official package '{pkg}' dependencies ({actual_deps:?}) do not match authenticated {auth_src} ({auth_deps:?}); spoofed stdlib rejected fail-closed"
                    ));
                }
            }
            sem_by_pkg.insert(pkg.to_string(), (ver.clone(), computed_sem));
            import_semantic_digests.push(computed_sem);
            lock_hash_entries.push((pkg.to_string(), raw_sha, computed_sem));
            verified_lock_for_digest.push((
                requested_name,
                pkg.to_string(),
                ver,
                raw_sha,
                computed_sem,
            ));
            import_pins.push((pkg.to_string(), raw));
        }
        if !cli_pin_map.is_empty() {
            let extra: Vec<String> = cli_pin_map.keys().cloned().collect();
            return Err(format!(
                "unexpected --import-src package(s) not present in derivation import_lock: {}",
                extra.join(", ")
            ));
        }

        let computed_witness_digest = recompute_elab_witness_digest(
            schema_ver,
            authored_sha256,
            authored_bytes.len(),
            &verified_lock_for_digest,
            &deriv_json,
            actual_canon_sha,
            actual_beh_sha,
            actual_dep_sha,
        )?;
        if claimed_witness_digest != computed_witness_digest {
            return Err(format!(
                "derivation witness_digest ({claimed_witness_digest}) != Tier-0A recomputed witness_digest ({computed_witness_digest})"
            ));
        }

        lock_hash_entries.sort_by(|a, b| a.0.cmp(&b.0));
        let mut lh = wrela_admit::sha256::Hasher::new();
        lh.update_domain("wrela.import_lock");
        lh.update(&(lock_hash_entries.len() as u64).to_le_bytes());
        for (pkg, raw_d, sem_d) in &lock_hash_entries {
            lh.update_len_prefixed(pkg.as_bytes());
            lh.update_len_prefixed(raw_d.as_bytes());
            lh.update_len_prefixed(sem_d.as_bytes());
        }
        let import_lock_digest = lh.finalize();

        if !cli_imports.is_empty() {
            let mut a = cli_imports.clone();
            let mut b = import_semantic_digests.clone();
            a.sort();
            b.sort();
            if a != b {
                return Err(
                    "--import-digest values do not match Tier-0A computed semantic digests of --import-src pins".into(),
                );
            }
        }

        Some(ParsedAuthoredInputs {
            authored_bytes,
            import_pins,
            import_semantic_digests,
            provenance: AuthoredProvenance {
                authored_sha256,
                import_lock_digest,
                witness_digest: computed_witness_digest,
            },
        })
    } else {
        None
    };

    let imports: Vec<Digest> = match &authored_inputs {
        Some(ai) => ai.import_semantic_digests.clone(),
        None => cli_imports,
    };
    let (cost, bid, did) = (
        CostBound::parse(f.req("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?,
        f.req_bid("--behavior-id")?,
        f.req_did("--deploy-id")?,
    );
    let verified = wrela_admit::canon_roundtrip::verify_canonical_bundle(
        &spec_bytes,
        &beh_tlv,
        &dep_tlv,
        &defaults,
        &imports,
    )
    .map_err(|e| e.to_string())?;
    if verified.behavior_id != bid {
        return Err(format!(
            "canonical BehaviorId ({}) != --behavior-id ({bid})",
            verified.behavior_id
        ));
    }
    if verified.deploy_id != did {
        return Err(format!(
            "canonical DeployId ({}) != --deploy-id ({did})",
            verified.deploy_id
        ));
    }
    let Some(ref dep) = verified.deploy else {
        return Err("canonical RV64 admission requires a verified CanonDeploy".into());
    };
    let (req_min, req_max) = verified.behavior.required_size_range();
    let (min_n, rep_n) = (
        match f.get("--min-n") {
            Some(s) => parse_u64(s, "--min-n")?,
            None => req_min,
        },
        match f.get("--rep-n") {
            Some(s) => parse_u64(s, "--rep-n")?,
            None => req_max,
        },
    );
    check_size_range(min_n, rep_n)?;
    if min_n > req_min || rep_n < req_max {
        return Err(format!(
            "canonical size range ({min_n}..={rep_n}) does not cover required behavior size range ({req_min}..={req_max})"
        ));
    }
    let style = CompositionStyle::parse(f.get("--composition-style").unwrap_or("standalone"))?;
    if let Some(req_target) = f.get("--target") {
        let req = req_target.trim();
        let _ = TargetDescriptor::for_registered_target(req)?;
        if req != dep.target {
            return Err(format!(
                "--target '{req}' does not match canonical deploy target '{}' (fail-closed)",
                dep.target
            ));
        }
    }
    let (target_desc, _memory_mode) = resolve_target_for_admission(&dep.target, dep.memory_mode)?;
    let target_allows_zkr = target_desc.allows_zkr();
    if f.has("--allow-zkr") && !target_allows_zkr {
        return Err(format!(
            "--allow-zkr is forbidden because deploy target '{}' does not authorize Zkr; use target rv64ima_zkr",
            dep.target
        ));
    }
    let (sol, exp, mounts) = (
        f.opt_str("--solution-lean")?,
        f.opt_bytes("--solution-export")?,
        parse_prooflib_mounts(&f)?,
    );
    let (std_d, std_oob) = resolve_prooflib_digest_and_oob(&f)?;
    let lib_const_names = merged_flags(&f, "--prooflib-const-name", "--stdlib-const-name");
    let lib_target_mods = merged_flags(&f, "--prooflib-target-module", "--stdlib-target-module");
    let ch = f.read_str("--challenge-lean")?;

    let (bin_bytes, bin_d, thm_names, art, wall_ms, niche) = if target_desc.is_wasm_shared_regions()
    {
        if authored_inputs.is_some() {
            return Err(
                    "authored elaboration witness admission for wasm_shared_regions is not yet enabled; submit normalized canonical source"
                        .into(),
                );
        }
        let _ = target_desc.validate_requested_plan_kind(f.get("--plan-kind"))?;
        let wmin = f
            .get("--worker-min")
            .map(|s| {
                s.parse::<u32>()
                    .map_err(|e| format!("invalid --worker-min: {e}"))
            })
            .transpose()?
            .unwrap_or(1);
        let wmax = f
            .get("--worker-max")
            .map(|s| {
                s.parse::<u32>()
                    .map_err(|e| format!("invalid --worker-max: {e}"))
            })
            .transpose()?
            .unwrap_or(4);
        let shared_pages = f
            .get("--shared-pages")
            .map(|s| {
                s.parse::<u32>()
                    .map_err(|e| format!("invalid --shared-pages: {e}"))
            })
            .transpose()?
            .unwrap_or(WASM_SHARED_REGIONS_DEFAULT_PAGES);
        let bin_bytes = f.read_bytes("--bin")?;
        let _ = target_desc.validate_raw_artifact(&bin_bytes)?;
        wrela_admit::cas::validate_shared_regions_wasm_binary_pages(&bin_bytes, shared_pages)?;
        let bin_d = sha256(&bin_bytes);
        validate_wasm_shared_regions_admit_challenge_source(&ch, &cost)
            .map_err(|e| e.to_string())?;
        let t0 = Instant::now();
        let art = verify_challenge_and_solution_impl(
            &root,
            &ch,
            sol.as_deref(),
            exp.as_deref(),
            &mounts,
            WASM_CHALLENGE_DEF_NAMES,
            WASM_CHALLENGE_THEOREM_NAMES,
            true,
            Some(&["WrelaTargets.Isa.WasmSharedRegionsTarget.TotalCorrectWasmSharedRegionsCanon"]),
            ChallengeCheck::WasmSharedRegionsApp {
                beh: &verified.behavior,
                dep,
                raw_bytes: &bin_bytes,
                artifact_sha256: bin_d.as_bytes(),
                cost: &cost,
                min_n,
                max_n: rep_n,
                expected_pages: shared_pages,
                expected_min_workers: wmin,
                expected_max_workers: wmax,
            },
        )
        .map_err(|e| e.to_string())?;
        let wall_ms = t0.elapsed().as_millis() as u64;
        if art.target_cone_id.is_empty()
            || !wrela_admit::cas::has_required_wasm_shared_regions_target_modules(
                &art.target_modules,
            )
        {
            return Err(
                    "wasm_shared_regions admission must bind non-empty target_cone_id covering WrelaTargets.Isa.Wasm, WasmTarget, WasmSeqTarget, WasmSimd, WasmSimdTarget, WasmSharedRegions, and WasmSharedRegionsTarget"
                        .into(),
                );
        }
        let uses_std = !lib_const_names.is_empty()
            && export_references_any_const_from_roots(
                &art.solution_export,
                WASM_CHALLENGE_THEOREM_NAMES,
                &lib_const_names,
            );
        let niche = classify_wasm_shared_regions_niche(
            &bin_bytes,
            target_desc.is_wasm_shared_regions_simd(),
            uses_std,
            style,
        );
        (
            bin_bytes,
            bin_d,
            WASM_CHALLENGE_THEOREM_NAMES,
            art,
            wall_ms,
            niche,
        )
    } else if target_desc.is_wasm_simd() {
        if authored_inputs.is_some() {
            return Err(
                "authored elaboration witness admission for wasm_simd128 is not yet enabled; submit normalized canonical source"
                    .into(),
            );
        }
        let bin_bytes = f.read_bytes("--bin")?;
        let _ = target_desc.validate_raw_artifact(&bin_bytes)?;
        let bin_d = sha256(&bin_bytes);
        validate_wasm_simd_admit_challenge_source(&ch, &cost).map_err(|e| e.to_string())?;
        let t0 = Instant::now();
        let art = verify_challenge_and_solution_impl(
            &root,
            &ch,
            sol.as_deref(),
            exp.as_deref(),
            &mounts,
            WASM_CHALLENGE_DEF_NAMES,
            WASM_CHALLENGE_THEOREM_NAMES,
            true,
            Some(&["WrelaTargets.Isa.WasmSimdTarget.TotalCorrectWasmSimdCanon"]),
            ChallengeCheck::WasmSimdApp {
                beh: &verified.behavior,
                dep,
                raw_bytes: &bin_bytes,
                artifact_sha256: bin_d.as_bytes(),
                cost: &cost,
                min_n,
                max_n: rep_n,
            },
        )
        .map_err(|e| e.to_string())?;
        let wall_ms = t0.elapsed().as_millis() as u64;
        if art.target_cone_id.is_empty()
            || !wrela_admit::cas::has_required_wasm_simd_target_modules(&art.target_modules)
        {
            return Err(
                "wasm_simd128 admission must bind non-empty target_cone_id covering WrelaTargets.Isa.Wasm, WrelaTargets.Isa.WasmTarget, WrelaTargets.Isa.WasmSeqTarget, WrelaTargets.Isa.WasmSimd, and WrelaTargets.Isa.WasmSimdTarget"
                    .into(),
            );
        }
        let uses_std = !lib_const_names.is_empty()
            && export_references_any_const_from_roots(
                &art.solution_export,
                WASM_CHALLENGE_THEOREM_NAMES,
                &lib_const_names,
            );
        let niche = classify_wasm_simd_niche(&bin_bytes, uses_std, style);
        (
            bin_bytes,
            bin_d,
            WASM_CHALLENGE_THEOREM_NAMES,
            art,
            wall_ms,
            niche,
        )
    } else if target_desc.is_wasm() {
        if authored_inputs.is_some() {
            return Err(
                "authored elaboration witness admission for wasm_int is not yet enabled; submit normalized canonical source"
                    .into(),
            );
        }
        let bin_bytes = f.read_bytes("--bin")?;
        let _ = target_desc.validate_raw_artifact(&bin_bytes)?;
        let bin_d = sha256(&bin_bytes);
        validate_wasm_admit_challenge_source(&ch, &cost).map_err(|e| e.to_string())?;
        let t0 = Instant::now();
        let art = verify_challenge_and_solution_impl(
            &root,
            &ch,
            sol.as_deref(),
            exp.as_deref(),
            &mounts,
            WASM_CHALLENGE_DEF_NAMES,
            WASM_CHALLENGE_THEOREM_NAMES,
            true,
            None,
            ChallengeCheck::WasmApp {
                beh: &verified.behavior,
                dep,
                raw_bytes: &bin_bytes,
                artifact_sha256: bin_d.as_bytes(),
                cost: &cost,
                min_n,
                max_n: rep_n,
            },
        )
        .map_err(|e| e.to_string())?;
        let wall_ms = t0.elapsed().as_millis() as u64;
        if art.target_cone_id.is_empty()
            || !wrela_admit::cas::has_required_wasm_target_modules(&art.target_modules)
        {
            return Err(
                "wasm_int admission must bind non-empty target_cone_id covering WrelaTargets.Isa.Wasm and WrelaTargets.Isa.WasmTarget"
                    .into(),
            );
        }
        let uses_std = !lib_const_names.is_empty()
            && export_references_any_const_from_roots(
                &art.solution_export,
                WASM_CHALLENGE_THEOREM_NAMES,
                &lib_const_names,
            );
        let niche = classify_wasm_niche(&bin_bytes, uses_std, style);
        (
            bin_bytes,
            bin_d,
            WASM_CHALLENGE_THEOREM_NAMES,
            art,
            wall_ms,
            niche,
        )
    } else {
        let max_words = max_program_words_for_target(&dep.target).map_err(|e| e.to_string())?;
        let (bin_bytes, words) =
            read_program_file_for_limit(Path::new(f.req("--bin")?), target_allows_zkr, max_words)
                .map_err(|e| e.to_string())?;
        let bin_d = sha256(&bin_bytes);
        let (def_names, thm_names) = if authored_inputs.is_some() {
            validate_authored_admit_challenge_source(&ch, &words, &cost)
                .map_err(|e| e.to_string())?;
            (AUTHORED_DEF_NAMES, AUTHORED_THEOREM_NAMES)
        } else {
            validate_admit_challenge_source(&ch, &words, &cost).map_err(|e| e.to_string())?;
            (CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES)
        };
        let auth_binding = authored_inputs.as_ref().map(|ai| AuthoredBinding {
            authored_bytes: &ai.authored_bytes,
            import_pins: &ai.import_pins,
            canon_bytes: &spec_bytes,
            beh_tlv: &beh_tlv,
            dep_tlv: &dep_tlv,
        });
        let t0 = Instant::now();
        let art = verify_challenge_and_solution_impl(
            &root,
            &ch,
            sol.as_deref(),
            exp.as_deref(),
            &mounts,
            def_names,
            thm_names,
            true,
            None,
            ChallengeCheck::App {
                beh: &verified.behavior,
                dep,
                words: &words,
                cost: &cost,
                min_n,
                max_n: rep_n,
                authored: auth_binding.as_ref(),
            },
        )
        .map_err(|e| e.to_string())?;
        let wall_ms = t0.elapsed().as_millis() as u64;
        let uses_std = !lib_const_names.is_empty()
            && export_references_any_const_from_roots(
                &art.solution_export,
                thm_names,
                &lib_const_names,
            );
        let niche = classify_rv64_niche(&words, uses_std, style);
        (bin_bytes, bin_d, thm_names, art, wall_ms, niche)
    };
    let _ = thm_names;
    check_kid_unchanged(&root, kid)?;
    let (cone_id, tmods) = if !lib_target_mods.is_empty() {
        let mut merged: BTreeSet<String> = art.target_modules.iter().cloned().collect();
        merged.extend(lib_target_mods.iter().cloned());
        let cone = compute_target_cone_identity(&root, &merged.into_iter().collect::<Vec<_>>())
            .map_err(|e| e.to_string())?;
        (cone.target_cone_id, cone.modules)
    } else {
        (art.target_cone_id, art.target_modules.clone())
    };
    let (source_authority, authored_certified, authored_provenance) = match &authored_inputs {
        Some(ai) => (
            wrela_admit::canon_roundtrip::AUTHORED_CERTIFIED_AUTHORITY,
            true,
            Some(ai.provenance.clone()),
        ),
        None => (verified.source_authority, false, None),
    };
    let prooflib_deps: Vec<Digest> = std_d.into_iter().collect();
    let custom_plan = if target_desc.is_wasm_shared_regions() {
        let _ = target_desc.validate_requested_plan_kind(f.get("--plan-kind"))?;
        let wmin = f
            .get("--worker-min")
            .map(|s| {
                s.parse::<u32>()
                    .map_err(|e| format!("invalid --worker-min: {e}"))
            })
            .transpose()?
            .unwrap_or(1);
        let wmax = f
            .get("--worker-max")
            .map(|s| {
                s.parse::<u32>()
                    .map_err(|e| format!("invalid --worker-max: {e}"))
            })
            .transpose()?
            .unwrap_or(4);
        let shared_pages = f
            .get("--shared-pages")
            .map(|s| {
                s.parse::<u32>()
                    .map_err(|e| format!("invalid --shared-pages: {e}"))
            })
            .transpose()?
            .unwrap_or(WASM_SHARED_REGIONS_DEFAULT_PAGES);
        let contract = SharedRegionsContract::canonical(shared_pages);
        contract.validate()?;
        let max_total_work = cost.eval(rep_n).total().max(1);
        let budget = ParallelBudgetBounds {
            max_total_work,
            max_span: max_total_work,
            max_aggregate_memory_bytes: contract.shared_mem_bytes(),
            max_total_messages: (wmax as u64).saturating_mul(2).max(1),
            max_cross_partition_effects: 0,
        };
        let plan = ExecutionPlanDescriptor::shared_regions_for_target(
            &target_desc,
            bin_d,
            Vec::new(),
            wmin,
            wmax,
            0,
            dep.max_effects,
            budget,
            contract,
        );
        plan.validate_checked(target_desc.target_id(), bin_d, &target_desc)?;
        Some(plan)
    } else if let Some(pk) = f.get("--plan-kind") {
        let mode = ExecutionPlanMode::parse(pk)?;
        match mode {
            ExecutionPlanMode::Serial => None,
            ExecutionPlanMode::SplitJoin => {
                let wmin = f
                    .get("--worker-min")
                    .map(|s| {
                        s.parse::<u32>()
                            .map_err(|e| format!("invalid --worker-min: {e}"))
                    })
                    .transpose()?
                    .unwrap_or(1);
                let wmax = f
                    .get("--worker-max")
                    .map(|s| {
                        s.parse::<u32>()
                            .map_err(|e| format!("invalid --worker-max: {e}"))
                    })
                    .transpose()?
                    .unwrap_or(4);
                let comp_rids = f.all("--component-receipt");
                let comp_roles = f.all("--component-role");
                if comp_rids.is_empty() {
                    return Err(
                        "--plan-kind split_join requires at least one --component-receipt <digest>"
                            .into(),
                    );
                }
                let mut components = Vec::with_capacity(comp_rids.len());
                for (idx, rid_hex) in comp_rids.iter().enumerate() {
                    let rid = Digest::from_hex(rid_hex)
                        .map_err(|e| format!("invalid --component-receipt '{rid_hex}': {e}"))?;
                    let role = match comp_roles.get(idx) {
                        Some(r) => ComponentRole::parse(r)?,
                        None => ComponentRole::Worker,
                    };
                    components.push(ComponentBinding {
                        receipt_id: rid,
                        role,
                    });
                }
                let max_total_work = cost.eval(rep_n).total().saturating_mul(wmax as u64).max(1);
                let budget = ParallelBudgetBounds {
                    max_total_work,
                    max_span: cost.eval(rep_n).total().max(1),
                    max_aggregate_memory_bytes: target_desc
                        .max_mem_bytes
                        .saturating_mul(wmax as u64),
                    max_total_messages: (wmax as u64).saturating_mul(4).max(1),
                    max_cross_partition_effects: 0,
                };
                let plan = ExecutionPlanDescriptor::split_join_for_target(
                    &target_desc,
                    bin_d,
                    components,
                    wmin,
                    wmax,
                    0,
                    dep.max_effects,
                    budget,
                );
                plan.validate_checked(target_desc.target_id(), bin_d, &target_desc)?;
                match cas
                    .verify_execution_plan_dag(&plan, None, kid, None, Some(wmax), Some(&root))
                    .map_err(|e| e.to_string())?
                {
                    Ok(_) => Some(plan),
                    Err(reason) => {
                        return Err(format!("split_join execution plan DAG rejected: {reason}"));
                    }
                }
            }
            other => {
                return Err(format!(
                    "--plan-kind '{}' is not supported directly via cmd_admit (use serial, split_join, or target wasm_shared_regions*)",
                    other.as_str()
                ));
            }
        }
    } else {
        None
    };
    let mut receipt_body = ReceiptBody::executable(
        ReceiptKind::AppAdmission,
        Some(bid),
        Some(did),
        target_desc,
        bin_d,
        bin_bytes.len() as u64,
        dep.max_effects,
        kid,
        cone_id,
        tmods.clone(),
        "root".into(),
        art.verdict.sandboxed,
        Some(verified.spec_sha256),
        Some(sha256(&art.challenge_export)),
        Some(sha256(&art.solution_export)),
        sol.as_ref().map(|s| sha256(s.as_bytes())),
        prooflib_deps,
        cost,
        min_n,
        rep_n,
        style,
        niche,
        art.verdict.kernels_ok as u64,
        art.verdict.kernels_total as u64,
        art.verdict
            .kernel_details
            .iter()
            .map(|k| k.name.clone())
            .collect(),
        Some(source_authority.into()),
        Some(wrela_admit::canon_roundtrip::CANON_CHECKER_VERSION),
        authored_provenance.clone(),
    );
    if let Some(plan) = custom_plan {
        receipt_body = receipt_body.with_execution_plan(plan);
    }
    let receipt = AdmissionReceipt::new(receipt_body, ReceiptTelemetry::now(wall_ms));
    let mut blobs: Vec<&[u8]> = vec![
        &spec_bytes,
        &bin_bytes,
        &art.challenge_export,
        &art.solution_export,
    ];
    if let Some(ref s) = sol {
        blobs.push(s.as_bytes());
    }
    if let Some(ref b) = std_oob {
        blobs.push(b.as_slice());
    }
    let out = cas_write::admit_verified_app_with_repo_root(
        &cas,
        &receipt,
        &blobs,
        f.has("--promote"),
        f.has("--strict-5d"),
        Some(&root),
    )
    .map_err(|e| e.to_string())?;
    let mut extra_fields = vec![
        ("deploy_id", JsonValue::Str(did.to_hex())),
        ("spec_version", JsonValue::from("canonical")),
        ("source_authority", JsonValue::Str(source_authority.into())),
        (
            "checker_version",
            JsonValue::Uint(wrela_admit::canon_roundtrip::CANON_CHECKER_VERSION),
        ),
        (
            "tlv_version",
            JsonValue::Uint(wrela_admit::canon_roundtrip::CANON_TLV_VERSION),
        ),
        ("wall_time_ms", JsonValue::Uint(wall_ms)),
        ("target_cone_id", JsonValue::Str(cone_id.to_hex())),
        ("target_modules", jstrs(tmods)),
        ("verdict", art.verdict.to_json()),
    ];
    if authored_certified {
        extra_fields.push(("authored_certified", JsonValue::Bool(true)));
    }
    if let Some(ref prov) = authored_provenance {
        extra_fields.push(("provenance", prov.to_json()));
    }
    emit_app_json(&out, bid, &receipt, kid, style, niche, extra_fields);
    Ok(())
}
fn cmd_refute(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--spec",
            "--behavior-tlv",
            "--deploy-tlv",
            "--import-digest",
            "--behavior-id",
            "--challenge-lean",
            "--solution-lean",
            "--solution-export",
            "--prooflib-olean",
            "--prooflib-source",
            "--prooflib-digest",
            "--prooflib-oob-blob",
            "--stdlib-olean",
            "--stdlib-source",
            "--stdlib-digest",
            "--stdlib-oob-blob",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    let (root, cas, kid) = f.cas_env()?;
    let spec_bytes = f.read_bytes("--spec")?;
    let beh_tlv = f.read_bytes("--behavior-tlv")?;
    let dep_tlv = match f.get("--deploy-tlv") {
        Some(p) => fs::read(p).map_err(|e| format!("read --deploy-tlv: {e}"))?,
        None => Vec::new(),
    };
    let defaults = fs::read(root.join("wrela").join("defaults.wrela"))
        .map_err(|e| format!("read wrela/defaults.wrela: {e}"))?;
    let imports: Vec<Digest> = f
        .all("--import-digest")
        .iter()
        .map(|s| Digest::from_hex(s).map_err(|e| format!("invalid --import-digest '{s}': {e}")))
        .collect::<Result<_, _>>()?;
    let bid = f.req_bid("--behavior-id")?;
    let verified = wrela_admit::canon_roundtrip::verify_canonical_bundle(
        &spec_bytes,
        &beh_tlv,
        &dep_tlv,
        &defaults,
        &imports,
    )
    .map_err(|e| e.to_string())?;
    if verified.behavior_id != bid {
        return Err(format!(
            "canonical BehaviorId ({}) != --behavior-id ({bid})",
            verified.behavior_id
        ));
    }
    let ch = f.read_str("--challenge-lean")?;
    validate_refute_challenge_source(&ch).map_err(|e| e.to_string())?;
    let (sol, exp, mounts) = (
        f.opt_str("--solution-lean")?,
        f.opt_bytes("--solution-export")?,
        parse_prooflib_mounts(&f)?,
    );
    let (std_d, std_oob) = resolve_prooflib_digest_and_oob(&f)?;
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(
        &root,
        &ch,
        sol.as_deref(),
        exp.as_deref(),
        &mounts,
        REFUTE_DEF_NAMES,
        REFUTE_THEOREM_NAMES,
        true,
        Some(&["WrelaCore.Core.Canonical.SpecImpossibleRv64"]),
        ChallengeCheck::Refute {
            beh: &verified.behavior,
        },
    )
    .map_err(|e| e.to_string())?;
    let wall_ms = t0.elapsed().as_millis() as u64;
    check_kid_unchanged(&root, kid)?;
    let niche = NicheKey {
        control_style: ControlStyle::Branchless,
        isa_profile: IsaProfile::Rv64I,
        size_bucket: SizeBucket::Tiny,
        reuse_bucket: ReuseBucket::Standalone,
        composition_style: CompositionStyle::Standalone,
    };
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::RefutationAdmission,
            behavior_id: Some(bid),
            deploy_id: None,
            target_id: None,
            target_descriptor: None,
            execution_plan_id: None,
            execution_plan: None,
            memory_mode: MemoryMode::Private,
            target_arch: String::new(),
            isa_profile: String::new(),
            mem_profile: String::new(),
            artifact_format: "spec_source".into(),
            artifact_sha256: verified.spec_sha256,
            artifact_len: spec_bytes.len() as u64,
            core_kernel_id: kid,
            target_cone_id: art.target_cone_id,
            target_modules: art.target_modules.clone(),
            checker_mode: "root".into(),
            sandboxed: art.verdict.sandboxed,
            spec_digest: Some(verified.spec_sha256),
            challenge_export_digest: Some(sha256(&art.challenge_export)),
            proof_export_digest: Some(sha256(&art.solution_export)),
            solution_source_digest: sol.as_ref().map(|s| sha256(s.as_bytes())),
            stdlib_digest: None,
            prooflib_deps: std_d.into_iter().collect(),
            cost_bound: CostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostBound::zero().eval(1),
            composition_style: CompositionStyle::Standalone,
            niche,
            kernels_ok: art.verdict.kernels_ok as u64,
            kernels_total: art.verdict.kernels_total as u64,
            kernel_names: art
                .verdict
                .kernel_details
                .iter()
                .map(|k| k.name.clone())
                .collect(),
            source_authority: Some(verified.source_authority.into()),
            checker_version: Some(wrela_admit::canon_roundtrip::CANON_CHECKER_VERSION),
            authored_provenance: None,
        },
        ReceiptTelemetry::now(wall_ms),
    );
    let mut blobs: Vec<&[u8]> = vec![&spec_bytes, &art.challenge_export, &art.solution_export];
    if let Some(ref s) = sol {
        blobs.push(s.as_bytes());
    }
    if let Some(ref b) = std_oob {
        blobs.push(b.as_slice());
    }
    let out = cas_write::admit_verified_refutation(
        &cas,
        &receipt,
        &blobs,
        format!(
            "verified WrelaCore.Core.Canonical.SpecImpossibleRv64 refutation for {bid} (receipt {})",
            receipt.receipt_id
        ),
    )
    .map_err(|e| e.to_string())?;
    print_json(vec![
        ("receipt_id", JsonValue::Str(out.receipt_id.to_hex())),
        ("record_digest", JsonValue::Str(out.record_digest.to_hex())),
        ("behavior_id", JsonValue::Str(bid.to_hex())),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        (
            "target_cone_id",
            JsonValue::Str(art.target_cone_id.to_hex()),
        ),
        ("target_modules", jstrs(art.target_modules)),
        (
            "source_authority",
            JsonValue::Str(verified.source_authority.into()),
        ),
        (
            "checker_version",
            JsonValue::Uint(wrela_admit::canon_roundtrip::CANON_CHECKER_VERSION),
        ),
        (
            "stdlib_digest",
            std_d.map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
        ),
        ("slot", JsonValue::Str(format!("refutation/{bid}"))),
        ("wall_time_ms", JsonValue::Uint(wall_ms)),
        ("verdict", art.verdict.to_json()),
    ]);
    Ok(())
}

fn cmd_admit_adapter(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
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
    let (root, cas, kid) = f.cas_env()?;
    let bin_bytes = f.read_bytes("--bin")?;
    let adapter_target = TargetDescriptor::wasm_frame_adapter();
    adapter_target.validate_adapter_artifact(&bin_bytes)?;
    let bin_d = sha256(&bin_bytes);
    let (sol, exp) = (
        f.opt_str("--solution-lean")?,
        f.opt_bytes("--solution-export")?,
    );
    let ch = emit_adapter_challenge_lean(&bin_bytes, bin_d.as_bytes())?;
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(
        &root,
        &ch,
        sol.as_deref(),
        exp.as_deref(),
        &[],
        ADAPTER_DEF_NAMES,
        ADAPTER_THEOREM_NAMES,
        true,
        Some(&["WrelaTargets.Isa.WasmTarget.validateFixedAdapter"]),
        ChallengeCheck::WasmAdapter {
            raw_bytes: &bin_bytes,
            artifact_sha256: bin_d.as_bytes(),
        },
    )
    .map_err(|e| e.to_string())?;
    let wall_ms = t0.elapsed().as_millis() as u64;
    check_kid_unchanged(&root, kid)?;
    if art.target_cone_id.is_empty()
        || !wrela_admit::cas::has_required_wasm_target_modules(&art.target_modules)
    {
        return Err(
            "adapter admission must bind non-empty target_cone_id covering WrelaTargets.Isa.Wasm and WrelaTargets.Isa.WasmTarget"
                .into(),
        );
    }
    let ch_d = sha256(&art.challenge_export);
    let sol_d = sha256(&art.solution_export);
    let niche = classify_wasm_adapter_niche(&bin_bytes);
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AdapterAdmission,
            None,
            None,
            adapter_target.clone(),
            bin_d,
            bin_bytes.len() as u64,
            0,
            kid,
            art.target_cone_id,
            art.target_modules.clone(),
            "root".into(),
            art.verdict.sandboxed,
            None,
            Some(ch_d),
            Some(sol_d),
            sol.as_ref().map(|s| sha256(s.as_bytes())),
            Vec::new(),
            CostBound::zero(),
            1,
            1,
            CompositionStyle::Standalone,
            niche,
            art.verdict.kernels_ok as u64,
            art.verdict.kernels_total as u64,
            art.verdict
                .kernel_details
                .iter()
                .map(|k| k.name.clone())
                .collect(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(wall_ms),
    );
    let mut blobs: Vec<&[u8]> = vec![&bin_bytes, &art.challenge_export, &art.solution_export];
    if let Some(ref s) = sol {
        blobs.push(s.as_bytes());
    }
    let reason = format!(
        "verified fixed wasm_frame_adapter admission ({}/{} kernels, wall_ms={wall_ms}, receipt={}, adapter={bin_d})",
        art.verdict.kernels_ok, art.verdict.kernels_total, receipt.receipt_id
    );
    let rec = cas_write::admit_verified_adapter(&cas, &receipt, &blobs, reason)
        .map_err(|e| e.to_string())?;
    print_json(vec![
        ("receipt_id", JsonValue::Str(receipt.receipt_id.to_hex())),
        ("adapter_sha256", JsonValue::Str(bin_d.to_hex())),
        ("artifact_sha256", JsonValue::Str(bin_d.to_hex())),
        ("artifact_len", JsonValue::Uint(bin_bytes.len() as u64)),
        (
            "target_id",
            JsonValue::Str(adapter_target.target_id().to_hex()),
        ),
        (
            "execution_plan_id",
            receipt
                .body
                .execution_plan_id
                .map_or(JsonValue::Null, |e| JsonValue::Str(e.to_hex())),
        ),
        ("isa_profile", JsonValue::from("wasm_frame_adapter")),
        ("install_record_digest", JsonValue::Str(rec.to_hex())),
        ("slot", JsonValue::Str(format!("adapter/{bin_d}"))),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        (
            "target_cone_id",
            JsonValue::Str(art.target_cone_id.to_hex()),
        ),
        ("target_modules", jstrs(art.target_modules)),
        ("wall_time_ms", JsonValue::Uint(wall_ms)),
        ("verdict", art.verdict.to_json()),
    ]);
    Ok(())
}

fn cmd_admit_checker(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &["--bin", "--cost", "--solution-lean", "--cas", "--root"],
        &["--json"],
    )?;
    let ((root, cas, kid), (bin_bytes, words)) = (
        f.cas_env()?,
        read_program_file(Path::new(f.req("--bin")?)).map_err(|e| e.to_string())?,
    );
    let (cost, sol) = (
        CostBound::parse(f.req("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?,
        f.read_str("--solution-lean")?,
    );
    validate_stage2_cost_ceiling(&cost, "checker")?;
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(
        &root,
        &emit_checker_challenge_lean(&words, &cost)?,
        Some(&sol),
        None,
        &[],
        CHECKER_DEF_NAMES,
        CHECKER_THEOREM_NAMES,
        true,
        None,
        ChallengeCheck::None,
    )
    .map_err(|e| e.to_string())?;
    check_kid_unchanged(&root, kid)?;
    let bin_d = sha256(&bin_bytes);
    let receipt = verdict_receipt(
        ReceiptKind::CheckerAdmission,
        None,
        None,
        kid,
        art.target_cone_id,
        art.target_modules.clone(),
        "root".into(),
        None,
        bin_d,
        Some(sha256(&art.challenge_export)),
        Some(sha256(&art.solution_export)),
        Some(sha256(sol.as_bytes())),
        Vec::new(),
        cost,
        1,
        1,
        bin_bytes.len() as u64,
        CompositionStyle::Standalone,
        classify_rv64_niche(&words, false, CompositionStyle::Standalone),
        &art.verdict,
        t0.elapsed().as_millis() as u64,
    );
    let rec = cas_write::admit_verified_checker(
        &cas,
        &receipt,
        &[
            &bin_bytes,
            &art.challenge_export,
            &art.solution_export,
            sol.as_bytes(),
        ],
    )
    .map_err(|e| e.to_string())?;
    print_json(vec![
        ("checker_bin_digest", JsonValue::Str(bin_d.to_hex())),
        ("receipt_id", JsonValue::Str(receipt.receipt_id.to_hex())),
        ("install_record_digest", JsonValue::Str(rec.to_hex())),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        (
            "target_cone_id",
            JsonValue::Str(art.target_cone_id.to_hex()),
        ),
        ("verdict", art.verdict.to_json()),
    ]);
    Ok(())
}
fn cmd_admit_compiler(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--bin",
            "--target",
            "--cost",
            "--solution-lean",
            "--name",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    let ((root, cas, kid), bin_p) = (f.cas_env()?, Path::new(f.req("--bin")?));
    let ((bin_bytes, words), cost, sol) = (
        read_program_file(bin_p).map_err(|e| e.to_string())?,
        CostBound::parse(f.req("--cost")?).map_err(|e| format!("invalid --cost: {e}"))?,
        f.read_str("--solution-lean")?,
    );
    validate_stage2_cost_ceiling(&cost, "compiler")?;
    let t0 = Instant::now();
    let art = verify_challenge_and_solution_impl(
        &root,
        &emit_compiler_challenge_lean(&words, &cost)?,
        Some(&sol),
        None,
        &[],
        COMPILER_DEF_NAMES,
        COMPILER_THEOREM_NAMES,
        true,
        None,
        ChallengeCheck::None,
    )
    .map_err(|e| e.to_string())?;
    let wall_ms = t0.elapsed().as_millis() as u64;
    check_kid_unchanged(&root, kid)?;
    let (bin_d, ch_d, sol_d) = (
        sha256(&bin_bytes),
        sha256(&art.challenge_export),
        sha256(&art.solution_export),
    );
    let cname = f
        .get("--name")
        .map(ToOwned::to_owned)
        .or_else(|| bin_p.file_stem().map(|s| s.to_string_lossy().into_owned()))
        .unwrap_or_else(|| "stage2_compiler".into());
    let receipt = verdict_receipt(
        ReceiptKind::CompilerAdmission,
        None,
        None,
        kid,
        art.target_cone_id,
        art.target_modules.clone(),
        "root".into(),
        None,
        bin_d,
        Some(ch_d),
        Some(sol_d),
        Some(sha256(sol.as_bytes())),
        Vec::new(),
        cost,
        1,
        1,
        bin_bytes.len() as u64,
        CompositionStyle::Standalone,
        classify_rv64_niche(&words, false, CompositionStyle::Standalone),
        &art.verdict,
        wall_ms,
    );
    let reason = format!(
        "verified Stage-2 CompilerSound admission '{cname}' ({}/{} kernels, wall_ms={wall_ms}, receipt={}, bin={bin_d})",
        art.verdict.kernels_ok, art.verdict.kernels_total, receipt.receipt_id
    );
    let rec = cas_write::admit_verified_compiler(
        &cas,
        &receipt,
        &[
            &bin_bytes,
            &art.challenge_export,
            &art.solution_export,
            sol.as_bytes(),
        ],
        reason,
    )
    .map_err(|e| e.to_string())?;
    print_json(vec![
        ("compiler_name", JsonValue::Str(cname)),
        ("receipt_id", JsonValue::Str(receipt.receipt_id.to_hex())),
        ("compiler_bin_digest", JsonValue::Str(bin_d.to_hex())),
        ("challenge_export_digest", JsonValue::Str(ch_d.to_hex())),
        ("proof_export_digest", JsonValue::Str(sol_d.to_hex())),
        ("install_record_digest", JsonValue::Str(rec.to_hex())),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("kernel_id", JsonValue::Str(kid.to_hex())),
        (
            "target_cone_id",
            JsonValue::Str(art.target_cone_id.to_hex()),
        ),
        ("cost_bound", JsonValue::Str(cost.to_csv())),
        ("word_count", JsonValue::from(words.len())),
        ("wall_time_ms", JsonValue::Uint(wall_ms)),
        ("verdict", art.verdict.to_json()),
    ]);
    Ok(())
}
fn cmd_install_prooflib(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--name",
            "--source",
            "--spec-behavior-id",
            "--lib-label",
            "--library-size",
            "--mdl-before",
            "--mdl-after",
            "--mdl-saved",
            "--expected-parent-record",
            "--cas",
            "--root",
        ],
        &["--append", "--json"],
    )?;
    let ((root, cas, kid), name) = (f.cas_env()?, f.req("--name")?);
    validate_stdlib_module_name(name)?;
    let (src, label, append, exp_parent) = (
        f.read_str("--source")?,
        f.get("--lib-label").unwrap_or(name),
        f.has("--append"),
        f.opt_digest("--expected-parent-record")?,
    );
    let bids: Vec<BehaviorId> = f
        .all("--spec-behavior-id")
        .iter()
        .map(|s| BehaviorId::from_hex(s).map_err(|e| format!("invalid --spec-behavior-id: {e}")))
        .collect::<Result<_, _>>()?;
    let (lib_sz, mdl_b, mdl_a, mdl_s) = (
        parse_u64(f.get("--library-size").unwrap_or("0"), "--library-size")?,
        parse_u64(f.get("--mdl-before").unwrap_or("0"), "--mdl-before")?,
        parse_u64(f.get("--mdl-after").unwrap_or("0"), "--mdl-after")?,
        parse_u64(f.get("--mdl-saved").unwrap_or("0"), "--mdl-saved")?,
    );
    let (parent_ws, mut parent_mounts, mut parent_tmods) = (
        TempWorkspace::create("inst_prooflib_par").map_err(|e| e.to_string())?,
        Vec::new(),
        Vec::new(),
    );
    if append {
        let l = cas.lock_exclusive().map_err(|e| e.to_string())?;
        let parent = cas_write::verify_parent_prooflib_locked(&cas, &l, kid, Some(&root))
            .map_err(|e| e.to_string())?;
        if parent.as_ref().map(|(rd, _, _)| *rd) != exp_parent {
            return Err("concurrent modification on heads/prooflib during --append".into());
        }
        if let Some((_, pr, man)) = parent {
            parent_tmods = pr.body.target_modules;
            for pm in &man.modules {
                let op = parent_ws.path().join(format!("{}.olean", pm.module_name));
                fs::write(
                    &op,
                    cas.get_verified_object(pm.olean_digest)
                        .map_err(|e| e.to_string())?,
                )
                .map_err(|e| e.to_string())?;
                parent_mounts.push(StdlibMount {
                    module_name: pm.module_name.clone(),
                    olean_path: Some(op),
                    source_bytes: Some(
                        cas.get_verified_object(pm.source_digest)
                            .map_err(|e| e.to_string())?,
                    ),
                });
            }
        }
    }
    let art = verify_stdlib_module(&root, name, &src, &parent_mounts).map_err(|e| e.to_string())?;
    check_kid_unchanged(&root, kid)?;
    let mut merged: BTreeSet<String> = art.target_modules.into_iter().collect();
    merged.extend(parent_tmods);
    let cone = compute_target_cone_identity(&root, &merged.into_iter().collect::<Vec<_>>())
        .map_err(|e| e.to_string())?;
    let k_names: Vec<String> = art
        .verdict
        .kernel_details
        .iter()
        .map(|k| k.name.clone())
        .collect();
    let (rd, rid, man) = cas_write::install_verified_prooflib(
        &cas,
        ProoflibModulePayload {
            module_name: name,
            source_bytes: src.as_bytes(),
            olean_bytes: &art.olean_bytes,
            export_bytes: &art.export_bytes,
            const_names: art.const_names,
            deps: art.deps,
            library_size: lib_sz,
        },
        bids,
        label,
        mdl_b,
        mdl_a,
        mdl_s,
        k_names,
        kid,
        cone.target_cone_id,
        cone.modules.clone(),
        Some(&root),
        append,
        exp_parent,
    )
    .map_err(|e| e.to_string())?;
    print_json(vec![
        ("head_slot", JsonValue::from("prooflib")),
        (
            "schema_kind",
            JsonValue::from(PROOFLIB_MANIFEST_SCHEMA_KIND),
        ),
        ("install_record_digest", JsonValue::Str(rd.to_hex())),
        ("receipt_id", JsonValue::Str(rid.to_hex())),
        ("module_count", JsonValue::from(man.modules.len())),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        (
            "target_cone_id",
            JsonValue::Str(cone.target_cone_id.to_hex()),
        ),
        ("target_modules", jstrs(cone.modules)),
        ("verdict", art.verdict.to_json()),
    ]);
    Ok(())
}

fn cmd_install_spec_stdlib(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--package",
            "--version",
            "--source",
            "--dep",
            "--author",
            "--origin",
            "--manifest-dir",
            "--official-policy",
            "--official-publisher-key",
            "--expected-parent-record",
            "--cas",
            "--root",
        ],
        &["--append", "--claim-official-namespace", "--json"],
    )?;
    let (root, cas, kid) = f.cas_env()?;
    let append = f.has("--append");
    let exp_parent = f.opt_digest("--expected-parent-record")?;

    let official_policy: Option<OfficialPublisherPolicy> = if let Some(pp) =
        f.get("--official-policy")
    {
        let p = Path::new(pp);
        reject_path_overlapping_cas(p, "--official-policy", cas.root(), false)?;
        let raw =
            fs::read_to_string(p).map_err(|e| format!("read --official-policy '{pp}': {e}"))?;
        let val = parse_json(&raw).map_err(|e| format!("parse --official-policy '{pp}': {e}"))?;
        Some(OfficialPublisherPolicy::from_json(&val)?)
    } else {
        None
    };
    let official_key_bytes: Option<Vec<u8>> = if let Some(kp) = f.get("--official-publisher-key") {
        let p = Path::new(kp);
        reject_path_overlapping_cas(p, "--official-publisher-key", cas.root(), false)?;
        Some(fs::read(p).map_err(|e| format!("read --official-publisher-key '{kp}': {e}"))?)
    } else {
        None
    };

    struct OwnedSpecPkg {
        package_name: String,
        version: String,
        source_bytes: Vec<u8>,
        deps: Vec<String>,
        author: String,
        origin: String,
        claim_official_namespace: bool,
    }
    let mut owned: Vec<OwnedSpecPkg> = Vec::new();
    if let Some(dir_s) = f.get("--manifest-dir") {
        if f.get("--package").is_some() || f.get("--source").is_some() {
            return Err(
                "cannot combine --manifest-dir with single-package --package/--source flags".into(),
            );
        }
        let dir = Path::new(dir_s);
        reject_path_overlapping_cas(dir, "--manifest-dir", cas.root(), true)?;
        let man_path = dir.join("manifest.json");
        let raw = fs::read_to_string(&man_path)
            .map_err(|e| format!("read {}: {e}", man_path.display()))?;
        let val = parse_json(&raw).map_err(|e| format!("parse {}: {e}", man_path.display()))?;
        let default_author = f
            .get("--author")
            .or_else(|| val.get("author").and_then(JsonValue::as_str))
            .unwrap_or("wrela-official")
            .to_string();
        let default_origin = f
            .get("--origin")
            .or_else(|| val.get("origin").and_then(JsonValue::as_str))
            .unwrap_or("stdlib/")
            .to_string();
        for item in val.req_array("packages")? {
            let pkg_name = item.req_str("package_name")?.to_string();
            let _ = validate_spec_package_name(&pkg_name)?;
            let version = item.req_str("version")?.to_string();
            validate_spec_version(&version)?;
            let rel = item.req_str("source_path")?;
            if rel.starts_with('/') || rel.contains("..") || rel.contains('\\') {
                return Err(format!("unsafe source_path '{rel}' in manifest.json"));
            }
            let src_path = dir.join(rel);
            reject_path_overlapping_cas(&src_path, "spec package source", cas.root(), false)?;
            let source_bytes = fs::read(&src_path)
                .map_err(|e| format!("read spec source {}: {e}", src_path.display()))?;
            let deps = item
                .req_array("deps")?
                .iter()
                .map(|d| {
                    d.as_str()
                        .map(ToOwned::to_owned)
                        .ok_or_else(|| "dep entry must be string".to_string())
                })
                .collect::<Result<Vec<_>, _>>()?;
            let claim_official = item
                .get("official_namespace")
                .and_then(JsonValue::as_bool)
                .unwrap_or(false);
            owned.push(OwnedSpecPkg {
                package_name: pkg_name,
                version,
                source_bytes,
                deps,
                author: item
                    .get("author")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned)
                    .unwrap_or_else(|| default_author.clone()),
                origin: item
                    .get("origin")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned)
                    .unwrap_or_else(|| default_origin.clone()),
                claim_official_namespace: claim_official,
            });
        }
    } else {
        let pkg_name = f.req("--package")?.to_string();
        let _ = validate_spec_package_name(&pkg_name)?;
        let version = f.get("--version").unwrap_or("1.0.0").to_string();
        validate_spec_version(&version)?;
        let src_p = Path::new(f.req("--source")?);
        reject_path_overlapping_cas(src_p, "--source", cas.root(), false)?;
        let source_bytes =
            fs::read(src_p).map_err(|e| format!("read --source {}: {e}", src_p.display()))?;
        owned.push(OwnedSpecPkg {
            package_name: pkg_name,
            version,
            source_bytes,
            deps: f.all("--dep").to_vec(),
            author: f.get("--author").unwrap_or("user").to_string(),
            origin: f.get("--origin").unwrap_or("local").to_string(),
            claim_official_namespace: f.has("--claim-official-namespace"),
        });
    }

    let payloads: Vec<SpecStdlibPackagePayload<'_>> = owned
        .iter()
        .map(|o| SpecStdlibPackagePayload {
            package_name: &o.package_name,
            version: &o.version,
            source_bytes: &o.source_bytes,
            deps: o.deps.clone(),
            author: &o.author,
            origin: &o.origin,
            claim_official_namespace: o.claim_official_namespace,
        })
        .collect();

    check_kid_unchanged(&root, kid)?;
    let (rd, rid, md, man) = cas_write::install_verified_spec_stdlib(
        &cas,
        &payloads,
        official_policy.as_ref(),
        official_key_bytes.as_deref(),
        kid,
        append,
        exp_parent,
    )
    .map_err(|e| e.to_string())?;
    print_json(vec![
        ("head_slot", JsonValue::from("stdlib")),
        (
            "schema_kind",
            JsonValue::from(SPEC_STDLIB_MANIFEST_SCHEMA_KIND),
        ),
        ("install_record_digest", JsonValue::Str(rd.to_hex())),
        ("receipt_id", JsonValue::Str(rid.to_hex())),
        ("manifest_digest", JsonValue::Str(md.to_hex())),
        ("package_count", JsonValue::from(man.packages.len())),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("manifest", man.to_json()),
    ]);
    Ok(())
}

fn cmd_promote(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &["--behavior-id", "--receipt", "--cas", "--root"],
        &["--strict-5d", "--json"],
    )?;
    let ((root, cas, kid), bid, rid) = (
        f.cas_env()?,
        f.req_bid("--behavior-id")?,
        f.req_digest("--receipt")?,
    );
    let rec =
        cas_write::promote_verified_app(&cas, bid, rid, kid, Some(&root), f.has("--strict-5d"))
            .map_err(|e| e.to_string())?;
    print_json(vec![
        ("behavior_id", JsonValue::Str(bid.to_hex())),
        ("receipt_id", JsonValue::Str(rid.to_hex())),
        ("install_record_digest", JsonValue::Str(rec.to_hex())),
    ]);
    Ok(())
}

fn cmd_select(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--behavior-id",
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
            "--deploy-id",
            "--max-budget",
            "--max-total-steps",
            "--max-mem-bytes",
            "--max-code-bytes",
            "--supported-features",
            "--receipt",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    let (root, cas, kid) = f.cas_env()?;
    let bid = f.req_bid("--behavior-id")?;
    let mut constraints = SelectionConstraints::default();
    let mut resolved_from_target: Option<TargetId> = None;
    if let Some(t) = f.get("--target") {
        if let Ok(tid) = TargetId::from_hex(t) {
            resolved_from_target = Some(tid);
            constraints.target_id = Some(tid);
        } else {
            resolved_from_target = TargetDescriptor::for_registered_target(t)
                .ok()
                .map(|td| td.target_id());
            constraints.target_name = Some(t.to_string());
        }
    }
    if let Some(tid_s) = f.get("--target-id") {
        let tid = TargetId::from_hex(tid_s).map_err(|e| format!("invalid --target-id: {e}"))?;
        if let Some(t_arg) = f.get("--target") {
            match resolved_from_target {
                Some(other_tid) if other_tid != tid => {
                    return Err(format!(
                        "conflicting --target '{t_arg}' ({other_tid}) and --target-id ({tid})"
                    ));
                }
                None => {
                    return Err(format!(
                        "conflicting --target '{t_arg}' (unrecognized target) and --target-id ({tid})"
                    ));
                }
                Some(_) => {}
            }
        }
        constraints.target_id = Some(tid);
    }
    constraints.target_arch = f.get("--target-arch").map(ToOwned::to_owned);
    constraints.isa_profile = f.get("--isa-profile").map(ToOwned::to_owned);
    constraints.mem_profile = f.get("--mem-profile").map(ToOwned::to_owned);
    constraints.guest_abi = f.get("--guest-abi").map(ToOwned::to_owned);
    constraints.obs_model = f.get("--obs-model").map(ToOwned::to_owned);
    constraints.memory_mode = f.get("--memory-mode").map(ToOwned::to_owned);
    if let Some(ep) = f.get("--execution-plan-id") {
        constraints.execution_plan_id = Some(
            ExecutionPlanId::from_hex(ep)
                .map_err(|e| format!("invalid --execution-plan-id: {e}"))?,
        );
    }
    constraints.execution_plan_kind = f.get("--execution-plan-kind").map(ToOwned::to_owned);
    if let Some(did) = f.get("--deploy-id") {
        constraints.deploy_id =
            Some(DeployId::from_hex(did).map_err(|e| format!("invalid --deploy-id: {e}"))?);
    }
    if let Some(cb) = f.get("--max-budget") {
        constraints.max_budget =
            Some(CostBound::parse(cb).map_err(|e| format!("invalid --max-budget: {e}"))?);
    }
    if let Some(ms) = f.get("--max-total-steps") {
        constraints.max_total_steps = Some(parse_u64(ms, "--max-total-steps")?);
    }
    if let Some(mm) = f.get("--max-mem-bytes") {
        constraints.max_mem_bytes = Some(parse_u64(mm, "--max-mem-bytes")?);
    }
    if let Some(mc) = f.get("--max-code-bytes") {
        constraints.max_code_bytes = Some(parse_u64(mc, "--max-code-bytes")?);
    }
    if let Some(sf) = f.get("--supported-features") {
        let set: BTreeSet<String> = sf
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        constraints.supported_features = Some(set);
    }
    constraints.pinned_receipt_id = f.opt_digest("--receipt")?;

    let sel = cas
        .select_candidate(bid, &constraints, None, kid, Some(&root))
        .map_err(|e| e.to_string())?;
    println!("{}", sel.to_json().to_pretty_string());
    Ok(())
}

fn cmd_rollback(args: &[String]) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--behavior-id",
            "--target",
            "--target-id",
            "--receipt",
            "--reason",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    let (root, cas, kid) = f.cas_env()?;
    let bid = f.req_bid("--behavior-id")?;
    let from_target = match f.get("--target") {
        Some(t) => {
            if let Ok(tid) = TargetId::from_hex(t) {
                Some((t, tid))
            } else {
                Some((t, TargetDescriptor::for_registered_target(t)?.target_id()))
            }
        }
        None => None,
    };
    let from_target_id = f
        .get("--target-id")
        .map(|tid_s| TargetId::from_hex(tid_s).map_err(|e| format!("invalid --target-id: {e}")))
        .transpose()?;
    let target_id = match (from_target, from_target_id) {
        (Some((t_arg, t_tid)), Some(tid)) if t_tid != tid => {
            return Err(format!(
                "conflicting --target '{t_arg}' ({t_tid}) and --target-id ({tid})"
            ));
        }
        (Some((_, tid)), _) | (None, Some(tid)) => Some(tid),
        (None, None) => None,
    };
    let receipt_id = f.opt_digest("--receipt")?;
    let reason = f.get("--reason").unwrap_or("explicit operator rollback");
    let out = cas_write::rollback_verified_app(
        &cas,
        bid,
        target_id,
        receipt_id,
        kid,
        Some(&root),
        reason,
    )
    .map_err(|e| e.to_string())?;
    print_json(vec![
        ("behavior_id", JsonValue::Str(out.behavior_id.to_hex())),
        ("target_id", JsonValue::Str(out.target_id.to_hex())),
        (
            "active_receipt_id",
            JsonValue::Str(out.active_receipt_id.to_hex()),
        ),
        (
            "previous_receipt_id",
            JsonValue::Str(out.previous_receipt_id.to_hex()),
        ),
        (
            "install_record_digest",
            JsonValue::Str(out.install_record_digest.to_hex()),
        ),
        ("lineage_len", JsonValue::from(out.lineage_len)),
    ]);
    Ok(())
}
fn cmd_recover(args: &[String], target: RecoverTarget) -> Result<(), String> {
    let f = Flags::parse(
        args,
        &[
            "--receipt",
            "--behavior-id",
            "--refutation-behavior-id",
            "--adapter",
            "--reason",
            "--cas",
            "--root",
        ],
        &[
            "--compiler",
            "--stdlib",
            "--prooflib",
            "--force-rollback",
            "--json",
        ],
    )?;
    let ((root, cas, kid), rid, force) = (
        f.cas_env()?,
        f.req_digest("--receipt")?,
        f.has("--force-rollback"),
    );
    let (slot, rec) = if target == RecoverTarget::Prooflib || f.has("--prooflib") {
        (
            "prooflib".into(),
            cas_write::recover_prooflib_head(
                &cas,
                rid,
                kid,
                Some(&root),
                f.get("--reason")
                    .unwrap_or("explicit operator prooflib recovery"),
                force,
            )
            .map_err(|e| e.to_string())?,
        )
    } else if target == RecoverTarget::SpecStdlib || f.has("--stdlib") {
        (
            "stdlib".into(),
            cas_write::recover_stdlib_head(
                &cas,
                rid,
                kid,
                Some(&root),
                f.get("--reason")
                    .unwrap_or("explicit operator spec stdlib recovery"),
                force,
            )
            .map_err(|e| e.to_string())?,
        )
    } else if f.has("--compiler") {
        (
            "compiler".into(),
            cas_write::recover_compiler_head(
                &cas,
                rid,
                kid,
                f.get("--reason")
                    .unwrap_or("explicit operator Stage-2 compiler recovery"),
                force,
            )
            .map_err(|e| e.to_string())?,
        )
    } else if let Some(a) = f.get("--adapter") {
        let ad = Digest::from_hex(a).map_err(|e| format!("invalid --adapter digest: {e}"))?;
        (
            format!("adapter/{ad}"),
            cas_write::recover_adapter_head(
                &cas,
                ad,
                rid,
                kid,
                Some(&root),
                f.get("--reason")
                    .unwrap_or("explicit operator adapter recovery"),
                force,
            )
            .map_err(|e| e.to_string())?,
        )
    } else if let Some(b) = f.get("--refutation-behavior-id") {
        let bid = BehaviorId::from_hex(b)
            .map_err(|e| format!("invalid --refutation-behavior-id: {e}"))?;
        (
            format!("refutation/{bid}"),
            cas_write::recover_refutation_head(
                &cas,
                bid,
                rid,
                kid,
                Some(&root),
                f.get("--reason")
                    .unwrap_or("explicit operator refutation recovery"),
                force,
            )
            .map_err(|e| e.to_string())?,
        )
    } else {
        let bid = f.req_bid("--behavior-id")?;
        (
            format!("candidates/{bid}"),
            cas_write::recover_app_head(
                &cas,
                bid,
                rid,
                kid,
                Some(&root),
                f.get("--reason").unwrap_or("explicit operator recovery"),
                force,
            )
            .map_err(|e| e.to_string())?,
        )
    };
    print_json(vec![
        ("slot", JsonValue::Str(slot)),
        ("receipt_id", JsonValue::Str(rid.to_hex())),
        ("install_record_digest", JsonValue::Str(rec.to_hex())),
    ]);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    use wrela_admit::canon_roundtrip::{
        CANON_CHECKER_VERSION, CanonBehavior, CanonBinOp, CanonDeploy, CanonExpr, CanonMemoryMode,
        CanonParam, CanonPure, CanonStepBudget, CanonTiePolicy, CanonType, compute_behavior_id,
        compute_deploy_id, encode_beh_tlv, encode_dep_tlv,
    };

    static MAIN_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn fresh_temp_dir(tag: &str) -> PathBuf {
        let seq = MAIN_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!(
            "wrela_admit_main_{tag}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn resolve_target_for_admission_accepts_registered_profiles_and_rejects_unregistered_or_shared()
    {
        for ok_target in [
            "rv64im",
            "rv64im_zbb",
            "rv64imv",
            "rv64ima_zkr",
            "rv64im_standard_16m",
            "rv64im_bulk_64m",
            "wasm_int",
            "wasm_simd128",
        ] {
            let (td, mode) = resolve_target_for_admission(ok_target, CanonMemoryMode::Private)
                .unwrap_or_else(|e| panic!("target '{ok_target}' must be registered: {e}"));
            assert_eq!(mode, MemoryMode::Private);
            assert!(td.validate_registered_target().is_ok());
            assert!(
                resolve_target_for_admission(ok_target, CanonMemoryMode::SharedRegions).is_err(),
                "shared_regions memory_mode must fail closed for '{ok_target}'"
            );
        }
        for bad_target in ["wasm_frame_adapter", "x86_64", "unknown_isa"] {
            let err = resolve_target_for_admission(bad_target, CanonMemoryMode::Private)
                .expect_err("unrecognized or restricted target must fail closed");
            assert!(
                (err.contains("unrecognized") || err.contains("restricted"))
                    && err.contains(bad_target),
                "unexpected diagnostic for '{bad_target}': {err}"
            );
        }
    }

    #[test]
    fn cmd_admit_fails_closed_before_cas_write_for_unregistered_targets_and_shared_regions() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();

        let beh = CanonBehavior::Pure(CanonPure {
            name: "id_u64".into(),
            params: vec![CanonParam {
                name: "x".into(),
                ty: CanonType::U64,
            }],
            ret_ty: CanonType::U64,
            dom: CanonExpr::BoolLit(true),
            accept: CanonExpr::BoolLit(true),
            ensure: CanonExpr::BinOp {
                op: CanonBinOp::Eq,
                lhs: Box::new(CanonExpr::Var("result".into())),
                rhs: Box::new(CanonExpr::Var("x".into())),
            },
            tie: CanonTiePolicy::Any,
        });
        let beh_tlv = encode_beh_tlv(&beh);
        let bid = compute_behavior_id(&defaults, &beh_tlv, &[]);

        for (tag, target, mode_kw, mode_enum) in [
            (
                "restricted_adapter_profile",
                "wasm_frame_adapter",
                "private",
                CanonMemoryMode::Private,
            ),
            (
                "shared_mem_wasm_simd",
                "wasm_simd128",
                "shared_regions",
                CanonMemoryMode::SharedRegions,
            ),
            (
                "unreg_isa",
                "unknown_isa",
                "private",
                CanonMemoryMode::Private,
            ),
            (
                "shared_mem",
                "rv64im",
                "shared_regions",
                CanonMemoryMode::SharedRegions,
            ),
            (
                "shared_mem_wasm",
                "wasm_int",
                "shared_regions",
                CanonMemoryMode::SharedRegions,
            ),
        ] {
            let tmp = fresh_temp_dir(tag);
            let cas_dir = tmp.join("cas");
            let spec_src = format!(
                concat!(
                    "canonical pure id_u64(x: U64) -> U64 {{\n",
                    "  dom true;\n",
                    "  accept iff true;\n",
                    "  ensure (result == x);\n",
                    "  tie any;\n",
                    "}}\n",
                    "deploy {{\n",
                    "  checker_version 1;\n",
                    "  target {target};\n",
                    "  budget steps <= 0 / 1 * n + 0 * log2(n) + 0 * n ^ 2 + 100;\n",
                    "  max_effects <= 0;\n",
                    "  max_mem_bytes <= 65536;\n",
                    "  memory_mode {mode_kw};\n",
                    "}}\n"
                ),
                target = target,
                mode_kw = mode_kw
            );
            let dep = CanonDeploy {
                checker_version: CANON_CHECKER_VERSION,
                target: target.into(),
                step_budget: CanonStepBudget {
                    lin_num: 0,
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: 100,
                },
                max_effects: 0,
                max_mem_bytes: 65_536,
                memory_mode: mode_enum,
                extra_constraints: Vec::new(),
            };
            let dep_tlv = encode_dep_tlv(&dep);
            let did = compute_deploy_id(bid, &dep_tlv);

            let spec_p = tmp.join("spec.wrela");
            let beh_p = tmp.join("beh.tlv");
            let dep_p = tmp.join("dep.tlv");
            let bin_p = tmp.join("cand.bin");
            let ch_p = tmp.join("Challenge.lean");
            fs::write(&spec_p, spec_src.as_bytes()).unwrap();
            fs::write(&beh_p, &beh_tlv).unwrap();
            fs::write(&dep_p, &dep_tlv).unwrap();
            fs::write(&bin_p, 0x0000_8067u32.to_le_bytes()).unwrap();
            fs::write(&ch_p, "-- placeholder\n").unwrap();

            let args: Vec<String> = vec![
                "--spec".into(),
                spec_p.display().to_string(),
                "--behavior-tlv".into(),
                beh_p.display().to_string(),
                "--deploy-tlv".into(),
                dep_p.display().to_string(),
                "--bin".into(),
                bin_p.display().to_string(),
                "--cost".into(),
                CostBound::zero().to_csv(),
                "--challenge-lean".into(),
                ch_p.display().to_string(),
                "--behavior-id".into(),
                bid.to_hex(),
                "--deploy-id".into(),
                did.to_hex(),
                "--cas".into(),
                cas_dir.display().to_string(),
                "--root".into(),
                root.display().to_string(),
            ];
            let err = cmd_admit(&args).expect_err(
                "cmd_admit MUST fail closed on unrecognized targets and shared_regions",
            );
            assert!(
                err.contains("fail-closed")
                    || err.contains("unsupported")
                    || err.contains("unrecognized")
                    || err.contains("memory_mode 'private' != deploy memory_mode 'shared_regions'"),
                "unexpected cmd_admit error for '{tag}': {err}"
            );
            assert!(
                !cas_dir.exists(),
                "cmd_admit must NOT create or write into .cas/ when failing closed on '{tag}'"
            );
            let _ = fs::remove_dir_all(&tmp);
        }
    }
}
