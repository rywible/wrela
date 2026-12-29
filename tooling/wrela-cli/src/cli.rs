//! CLI flag parsing, usage text, path/spec resolution, and shared CLI helpers.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    CasStore, CompositionStyle, IsaProfile, VerifiedProoflibRecord, classify_rv64_niche,
};
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_policy::challenge::StdlibMount;
use wrela_policy::scratch::{TempDirGuard, reject_path_overlapping_cas};
use wrela_spec::{CheckedSpec, check_bytes};

static CLI_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub fn next_tmp_seq() -> u64 {
    CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
}

pub fn print_help() {
    println!(
        "\
wrela — Verified RV64IM gatekeeper and CLI (v3/v4/v5 pure-verified .cas/)

USAGE:
  wrela <SUBCOMMAND> [OPTIONS]

SUBCOMMANDS:
  check-spec <spec.wrela> [--zoom summary|full] [--json] [--root <dir>]
      Parse, typecheck, and render Zoomable Controlled-English audit ([PROVED]/[ASSUMED]/[CRITIC]) or Canonical v4 metadata.
  expand <spec.wrela> [--out-dir <dir>] [--stdlib-dir <dir>] [--root <dir>] [--json]
      Deterministically expand Wrela v4 authoring syntax into Canonical v4 source, TLVs, source map, import lock, elaboration witness, and obligations.
  emit-challenge (--spec <spec.wrela> | --authored <spec.wrela>) --bin <prog.bin> --cost <bound> [--stdlib-dir <dir>] [--out <Challenge.lean>] [--canonical-out <file>] [--derivation-out <file>] [--min-n <u64>] [--max-n <u64>] [--root <dir>] [--json]
      Emit deterministic Challenge.lean for an authored v4 (with ElabWitness), Canonical v4, or legacy v2/v3 specification.
  probe <spec.wrela> [--emit-lean] [--max-steps <k>] [--scratch-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Run Z3 adversarial edge-case prober in ephemeral .scratch/ (zero leftover files).
  imply <spec.wrela> [--emit-lean] [--scratch-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Derive Z3 consequences, distributed topology checks, impossibilities, and guarantee costs.
  lint-spec <spec.wrela> [--emit-lean] [--max-steps <k>] [--scratch-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Extract minimal Z3 unsat cores, Garden-of-Eden unreachable handlers, and anti-vacuity issues.
  compare-specs (--spec-a <a.wrela> --spec-b <b.wrela> | --bin-a <a.bin> --bin-b <b.bin> [--mode machine|pure])
        [--seed <u64>] [--steps <n>] [--init-state <csv>] [--max-diffs <n>]
        [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Compare two verified specs or RV64 binaries side-by-side over identical seeded traces.
  kernel-id [--root <dir>] [--json]
      Compute domain-separated SHA-256 core_kernel_identity_digest (wrela.kernel_id.v4) over the Tier 0A TCB.
  capabilities [--warm-cache] [--cas <dir>] [--root <dir>] [--json]
      Report toolchain availability, binary SHA-256 digests, kernel_id, verified Stage-2 compiler, spec stdlib, prooflib, and checkers.
  compile (<spec.wrela> | --spec <spec.wrela>) [--compiler <cmd>] [--admit] [--promote] [--strict-5d]
        [--out <dir>] [--scratch-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Compile via verified Stage-2 C.bin in .cas/heads/compiler (admitting directly without per-program Lean)
      or invoke an external Stage-1 compiler via --compiler into --out or ephemeral .scratch/.
  admit (--spec <spec.wrela> [--canonical-only] | --authored <spec.wrela> --derivation <derivation.json> [--spec <canonical.wrela>] [--stdlib-dir <dir>] [--import-src <pkg=file>]...)
        --bin <prog.bin> --cost <bound>
        [--solution-lean <file> | --solution-export <file>]
        [--checker root|<k1_hash>] [--proof-payload <csv>]
        [--composition-style <standalone|modular|fused>] [--promote] [--strict-5d]
        [--prooflib <file_or_dir>] [--cas <dir>] [--root <dir>] [--json]
      Verify candidate via parallel 6-kernel comparator (or verified K1 checker) and admit into .cas/ (authored_certified when --authored + --derivation pass 6-kernel witness verification).
  admit-checker --bin <k1.bin> --cost <bound> --solution-lean <file>
        [--cas <dir>] [--root <dir>] [--json]
      Verify a Stage-2 fast checker (CheckerSound) across 6/6 kernels and admit into .cas/heads/checker/.
  admit-compiler --bin <C.bin> --cost <bound> --solution-lean <file>
        [--name <name>] [--cas <dir>] [--root <dir>] [--json]
      Verify a Stage-2 self-hosted compiler (CompilerSound) across 6/6 kernels and admit into .cas/heads/compiler.
  refute --spec <spec.wrela> (--solution-lean <file> | --solution-export <file>)
        [--prooflib <file_or_dir>] [--cas <dir>] [--root <dir>] [--json]
      Verify a SpecImpossible refutation proof across 6/6 kernels and admit into .cas/heads/refutation/.
  lift-receipt (--v2-receipt <digest> | --receipt <digest>) --spec <spec.wrela>
        [--trusted-source-kernel-id <64-hex>]... [--cas <dir>] [--root <dir>] [--json]
      Lift an attested prior-epoch verified v2 receipt to v3 via 6/6-kernel totalCorrect_v2_to_v3 into .cas/heads/lift/.
  promote --spec <spec.wrela> --receipt <digest> [--critic-eval <eval.json>] [--strict-5d] [--cas <dir>] [--root <dir>] [--json]
      Promote a verified receipt to .cas/heads/app/<behavior_id> under monotone dominance (and optional statistical critic gate).
  run --spec <spec.wrela> [--receipt <digest>] [--allow-lifted]
      (--input <csv> [--input2 <csv>] | --inputs <a;b;...> | --state <csv>)
      [--arg <u64> | --args <csv> | --a0 <u64> --a1 <u64> --a2 <u64>]
      [--cmd <u64|handler>] [--out-words <n>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Execute ONLY verified binaries from .cas/ (including lifted heads) on qemu-riscv64.
  serve --spec <spec.wrela> --caps <caps.json>
      [--receipt <digest>] [--shadow <spec>[@<receipt_id>]]... [--secret-fields <idx_csv>]
      [--state-file <state.json>] [--init-state <csv>] [--out-log <effects.ndjson>]
      [--telemetry-dir <dir>] [--telemetry-max-bytes <n>] [--telemetry-retention-secs <n>]
      [--replay-capture <policy>] [--telemetry-sink <sink>] [--topology <file.json>]
      [--sidecar-tcp <127.0.0.1:port>]... [--sidecar-unix <path>]... [--sidecar-pipe <path>]...
      (--events <events.ndjson> | --tcp <127.0.0.1:port>) [--max-events <n>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Audited host runtime with verified-only loading, CAPTURE_ONLY shadows, secret scrubbing, and durable_on_ack.
  dst (--spec <spec.wrela> [--seed <u64>] [--steps <n>] [--init-state <csv>]
       [--drop-rate <0..100>] [--dup-rate <0..100>] [--reorder-rate <0..100>] [--crash-rate <0..100>]
       | --cluster --nodes <N> --faulty <f> --ticks <T> [--seed <u64>] [--consistency <model>] [--spec <file> | --bin <file>]
       | --extern-sim --bin <worker.bin> [--seed <u64>] [--steps <n>])
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Deterministic simulation tester (single-node, v4 multi-node BFT/causal cluster, or v3 Postgres/RabbitMQ fault sim).
  diff-shadow [--telemetry-dir <dir>] [--shadow <id>]
      [--primary-run <dir|file> --shadow-run <dir|file>]
      [--primary-spec <spec.wrela> --shadow-spec <spec.wrela> --events <events.ndjson>]
      [--init-state <csv>] [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Build a structured Primary vs. Shadow scorecard across decisions, replies, effects, state, latency, and cost.
  obs <top|diffs|diff-shadow|replay|feed|prune> [--telemetry-dir <dir>] [--cas <dir>] [--root <dir>] [--json]
      Inspect, replay, export, and prune bounded content-addressed telemetry (runs/, metrics.zst, shadow_diffs.zst, replays/).
  eval-bin --bin <prog.bin> --mode <pure|machine> --input <csv> [--input2 <csv> | --inputs <a;b;...>]
      [--arg <u64> | --args <csv> | --a0 <u64> --a1 <u64> --a2 <u64>]
      [--cmd <u64>] [--out-words <n>] [--out-is-array] [--max-effects <n>]
      [--require-isa-oracle] [--allow-zkr] [--root <dir>] [--json]
      Execute an untrusted local RV64IM binary via Lean rv64_diff_runner (when built) + qemu-riscv64.
  try-proof --spec <spec.wrela> --bin <prog.bin> --cost <bound> --solution-lean <file>
      [--prooflib <file_or_dir>] [--cas <dir>] [--root <dir>] [--json]
      Run fast single-kernel Lean statement + axiom verification against Challenge.lean (< 2.5s).
  ls [--cas <dir>] [--spec <spec.wrela>] [--root <dir>] [--json]
      List verified heads (app, archive, refutation, lift, checker, compiler, stdlib, prooflib) and Pareto frontiers.
  inspect <digest_or_slot> [--cas <dir>] [--root <dir>] [--json]
      Verify and display a head slot (app/<id>, archive/<id>, refutation/<id>, lift/<id>, checker/<id>, compiler, stdlib, prooflib) or digest.
  distill --lib <Lib.lean> --baseline <s1:p1,s2:p2,...>
      --refactored <s1:p1[,s2:p2] | s1:b1:cost1:p1,...>
      [--append] [--jobs <n>] [--dry-run] [--cas <dir>] [--root <dir>] [--json]
      Verify refactored proofs via parallel 6-kernel comparator, check MDL compression, and admit prooflib DAG (.cas/heads/prooflib).
  prooflib [--cas <dir>] [--root <dir>] [--json]
      Display active verified Lean proof library DAG (.cas/heads/prooflib).
  stdlib [show|install|resolve] [--cas <dir>] [--root <dir>] [--json]
      Inspect, install, or resolve transitive import closures over curated .wrela spec packages (.cas/heads/stdlib).
  migrate-stdlib-heads [--cas <dir>] [--root <dir>] [--json]
      Run locked, crash-recoverable migration of legacy proof library .cas/heads/stdlib -> .cas/heads/prooflib.
  eval-compiler --compiler <cmd> [--seed <u64>] [--count <n>] [--suite core|full|v1|v2] [--scratch-dir <dir>]
      [--admit] [--deterministic-tests] [--cas <dir>] [--root <dir>] [--json]
      Evaluate a compiler in ephemeral .scratch/ on fresh held-out procedurally generated .wrela specs.
  gc [--cas <dir>] [--root <dir>] [--dry-run] [--json]
      Run canonical blob-traced GC on .cas/objects/ (with RecoveryRequired guard) and prune stale .wrela-runtime/cache/.
  recover (--spec <spec.wrela> | --stdlib | --prooflib | --compiler) --receipt <digest> [--reason <text>]
      [--force-rollback] [--cas <dir>] [--root <dir>] [--json]
      Explicitly restore a missing verified app, curated spec stdlib, prooflib, or Stage-2 compiler head from an existing verified receipt.
  recover-prooflib --receipt <digest> [--reason <text>] [--force-rollback] [--cas <dir>] [--root <dir>] [--json]
      Explicitly restore a missing verified prooflib head (.cas/heads/prooflib) from an existing ProoflibAdmission receipt.
  recover-stdlib --receipt <digest> [--reason <text>] [--force-rollback] [--cas <dir>] [--root <dir>] [--json]
      Explicitly restore a missing verified curated spec stdlib head (.cas/heads/stdlib) from an existing SpecStdlibAdmission receipt."
    );
}

// ---------------------------------------------------------------------------
// Boundary parsing helpers
// ---------------------------------------------------------------------------

pub struct ParsedFlags {
    pub positionals: Vec<String>,
    values: BTreeMap<String, String>,
    multi_values: BTreeMap<String, Vec<String>>,
    bools: BTreeMap<String, bool>,
}

impl ParsedFlags {
    pub fn parse(
        args: &[String],
        value_flags: &[&str],
        bool_flags: &[&str],
    ) -> Result<Self, String> {
        let mut positionals = Vec::new();
        let mut values = BTreeMap::new();
        let mut multi_values: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut bools = BTreeMap::new();
        let mut after_double_dash = false;
        let mut i = 0usize;
        while i < args.len() {
            let arg = &args[i];
            if !after_double_dash && arg == "--" {
                after_double_dash = true;
                i += 1;
                continue;
            }
            if !after_double_dash {
                if let Some(eq_idx) = arg.find('=')
                    && arg.starts_with("--")
                {
                    let flag = &arg[..eq_idx];
                    let val = &arg[eq_idx + 1..];
                    if value_flags.contains(&flag) {
                        values.insert(flag.to_string(), val.to_string());
                        multi_values
                            .entry(flag.to_string())
                            .or_default()
                            .push(val.to_string());
                        i += 1;
                        continue;
                    }
                    return Err(format!("unknown flag '{flag}'"));
                }
                if bool_flags.contains(&arg.as_str()) {
                    bools.insert(arg.clone(), true);
                    i += 1;
                    continue;
                }
                if value_flags.contains(&arg.as_str()) {
                    let Some(val) = args.get(i + 1) else {
                        return Err(format!("flag '{arg}' requires a value"));
                    };
                    values.insert(arg.clone(), val.clone());
                    multi_values
                        .entry(arg.clone())
                        .or_default()
                        .push(val.clone());
                    i += 2;
                    continue;
                }
                if arg.starts_with("--") || (arg.starts_with('-') && arg.len() > 1) {
                    return Err(format!("unknown flag '{arg}'"));
                }
            }
            positionals.push(arg.clone());
            i += 1;
        }
        Ok(Self {
            positionals,
            values,
            multi_values,
            bools,
        })
    }

    pub fn flag_bool(&self, flag: &str) -> bool {
        self.bools.get(flag).copied().unwrap_or(false)
    }

    pub fn flag_str(&self, flag: &str) -> Option<&str> {
        self.values.get(flag).map(String::as_str)
    }

    pub fn flag_strs(&self, flag: &str) -> &[String] {
        self.multi_values.get(flag).map_or(&[], Vec::as_slice)
    }

    pub fn req_str(&self, flag: &str) -> Result<&str, String> {
        self.flag_str(flag)
            .ok_or_else(|| format!("missing required option '{flag}'"))
    }

    pub fn ensure_no_positionals(&self, subcommand: &str) -> Result<(), String> {
        if let Some(extra) = self.positionals.first() {
            return Err(format!(
                "wrela {subcommand}: unexpected positional argument '{extra}'"
            ));
        }
        Ok(())
    }

    pub fn ensure_max_positionals(&self, max: usize, subcommand: &str) -> Result<(), String> {
        if self.positionals.len() > max {
            return Err(format!(
                "wrela {subcommand}: unexpected extra positional argument '{}'",
                self.positionals[max]
            ));
        }
        Ok(())
    }
}

pub fn resolve_repo_root(flag: Option<&str>) -> PathBuf {
    if let Some(r) = flag {
        return PathBuf::from(r);
    }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut cur = Some(cwd.as_path());
    while let Some(dir) = cur {
        if dir.join("wrela").join("defaults.wrela").is_file() {
            return dir.to_path_buf();
        }
        cur = dir.parent();
    }
    cwd
}

pub fn resolve_cas_store(cas_flag: Option<&str>, root_flag: Option<&str>) -> CasStore {
    if let Some(c) = cas_flag {
        return CasStore::new(c);
    }
    if let Some(r) = root_flag {
        return CasStore::new(PathBuf::from(r).join(".cas"));
    }
    CasStore::new(PathBuf::from(".cas"))
}

pub fn read_defaults_bytes(root: &Path) -> Result<Vec<u8>, String> {
    let defaults_path = root.join("wrela").join("defaults.wrela");
    fs::read(&defaults_path).map_err(|e| {
        format!(
            "failed to read ambient defaults at {}: {e}",
            defaults_path.display()
        )
    })
}

pub fn load_and_check_spec(
    spec_path: &Path,
    root: &Path,
) -> Result<(Vec<u8>, CheckedSpec), String> {
    let defaults_bytes = read_defaults_bytes(root)?;
    let spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    if wrela_spec::canonical_v4::is_canonical_v4_source(&spec_bytes) {
        return Err(format!(
            "spec {} uses canonical_v4 syntax and cannot be loaded through legacy v2/v3 parser",
            spec_path.display()
        ));
    }
    let checked = check_bytes(&spec_bytes, &defaults_bytes)
        .map_err(|e| format!("spec check failed for {}: {e}", spec_path.display()))?;
    Ok((spec_bytes, checked))
}

pub fn parse_u64_token(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex U64 '{s}': {e}"))
    } else {
        s.parse::<u64>()
            .map_err(|e| format!("invalid decimal U64 '{s}': {e}"))
    }
}

pub fn parse_u64_csv(raw: &str) -> Result<Vec<u64>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    trimmed.split(',').map(parse_u64_token).collect()
}

pub fn parse_three_args(f: &ParsedFlags) -> Result<[u64; 3], String> {
    let has_individual = f.flag_str("--a0").is_some()
        || f.flag_str("--a1").is_some()
        || f.flag_str("--a2").is_some();
    let modes = usize::from(f.flag_str("--arg").is_some())
        + usize::from(f.flag_str("--args").is_some())
        + usize::from(has_individual);
    if modes > 1 {
        return Err("specify at most one of --arg, --args, or --a0/--a1/--a2".to_string());
    }
    if let Some(s) = f.flag_str("--arg") {
        return Ok([parse_u64_token(s)?, 0, 0]);
    }
    if let Some(s) = f.flag_str("--args") {
        let vals = parse_u64_csv(s)?;
        if vals.len() > 3 {
            return Err(format!(
                "--args accepts at most 3 U64 values, got {}",
                vals.len()
            ));
        }
        let mut out = [0u64; 3];
        for (i, v) in vals.into_iter().enumerate() {
            out[i] = v;
        }
        return Ok(out);
    }
    let mut out = [0u64; 3];
    for (idx, flag) in ["--a0", "--a1", "--a2"].iter().enumerate() {
        if let Some(s) = f.flag_str(flag) {
            out[idx] = parse_u64_token(s)?;
        }
    }
    Ok(out)
}

pub fn parse_pure_arrays_from_flags(f: &ParsedFlags) -> Result<Vec<Vec<u64>>, String> {
    if let Some(raw_multi) = f.flag_str("--inputs") {
        if f.flag_str("--input").is_some() || f.flag_str("--input2").is_some() {
            return Err(
                "specify either --inputs <a;b;...> or --input/--input2, not both".to_string(),
            );
        }
        if raw_multi.trim().is_empty() {
            return Ok(Vec::new());
        }
        let mut arrays = Vec::new();
        for part in raw_multi.split(';') {
            arrays.push(parse_u64_csv(part)?);
        }
        return Ok(arrays);
    }
    let mut arrays = Vec::new();
    if let Some(raw1) = f.flag_str("--input") {
        arrays.push(parse_u64_csv(raw1)?);
    }
    if let Some(raw2) = f.flag_str("--input2") {
        if arrays.is_empty() {
            return Err("--input2 requires --input".to_string());
        }
        arrays.push(parse_u64_csv(raw2)?);
    }
    Ok(arrays)
}

pub fn parse_pure_scalars_from_flags(f: &ParsedFlags) -> Result<Vec<u64>, String> {
    let has_individual = f.flag_str("--a0").is_some()
        || f.flag_str("--a1").is_some()
        || f.flag_str("--a2").is_some();
    let modes = usize::from(f.flag_str("--arg").is_some())
        + usize::from(f.flag_str("--args").is_some())
        + usize::from(has_individual);
    if modes > 1 {
        return Err("specify at most one of --arg, --args, or --a0/--a1/--a2".to_string());
    }
    if let Some(s) = f.flag_str("--arg") {
        return Ok(vec![parse_u64_token(s)?]);
    }
    if let Some(s) = f.flag_str("--args") {
        return parse_u64_csv(s);
    }
    if has_individual {
        let mut out = Vec::new();
        let highest = if f.flag_str("--a2").is_some() {
            3
        } else if f.flag_str("--a1").is_some() {
            2
        } else {
            1
        };
        for flag in ["--a0", "--a1", "--a2"].iter().take(highest) {
            out.push(match f.flag_str(flag) {
                Some(s) => parse_u64_token(s)?,
                None => 0,
            });
        }
        return Ok(out);
    }
    Ok(Vec::new())
}

pub fn find_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

pub fn representative_n_for_spec(spec: &CheckedSpec) -> u64 {
    spec.representative_n()
}

pub fn min_n_for_spec(spec: &CheckedSpec) -> u64 {
    spec.size_range().0
}

pub fn materialize_verified_prooflib_mounts(
    rec: &VerifiedProoflibRecord,
) -> Result<(Vec<StdlibMount>, TempDirGuard), String> {
    let dir = TempDirGuard::create("prooflib_mounts")?;
    let mut mounts = Vec::with_capacity(rec.modules.len());
    for m in &rec.modules {
        let olean_path = dir.path().join(format!("{}.olean", m.entry.module_name));
        fs::write(&olean_path, &m.olean_bytes).map_err(|e| {
            format!(
                "failed to materialize verified prooflib .olean '{}': {e}",
                m.entry.module_name
            )
        })?;
        mounts.push(StdlibMount::from_olean_with_source(
            &m.entry.module_name,
            olean_path,
            m.source_bytes.clone(),
        ));
    }
    Ok((mounts, dir))
}

pub fn verify_kernel_id_unchanged(root: &Path, expected: CoreKernelId) -> Result<(), String> {
    let actual = core_kernel_identity_digest(root).map_err(|e| e.to_string())?;
    if actual != expected {
        return Err(format!(
            "TCB core_kernel_id drifted during verification (before={expected}, after={actual}); aborting admission"
        ));
    }
    Ok(())
}

/// Fails closed when a v3+ behavioral spec has no lossless executable `LoweredExtendedSpec` /
/// `DeployBudgetV3Spec` lowering (e.g., vocab-only library specs such as `vocab_postgres.wrela`).
/// Pure v2 specs, v2 specs with v3 `deploy` blocks, and executable v3/v4/v5 specs pass cleanly.
pub fn reject_unlowered_v3_behavior(checked: &CheckedSpec, subcommand: &str) -> Result<(), String> {
    if checked.v3_meta.has_v3_plus_behavior
        && (checked.lowered_v3.is_none() || checked.deploy_budget_v3.is_none())
    {
        return Err(format!(
            "`wrela {subcommand}` cannot verify unlowered/vocab-only v3+ behavioral specification '{}' (kind={}): \
             specification has no executable LoweredExtendedSpec / DeployBudgetV3Spec lowering",
            checked.name(),
            crate::cmd_lifecycle::extended_spec_kind_str(checked.v3_meta.spec_kind)
        ));
    }
    Ok(())
}

/// Fails closed on v3+ behavioral specs for paths strictly bound to v2 `encode_spec_wire`
/// or v2 -> v3 `totalCorrect_v2_to_v3` lifting (`admit --checker <k1_hash>`, Stage-2 `compile`,
/// and `lift-receipt`). Pure v2 specs and v2 specs with v3 `deploy` blocks pass cleanly.
pub fn reject_v3_behavior_for_v2_only_path(
    checked: &CheckedSpec,
    subcommand: &str,
) -> Result<(), String> {
    if checked.v3_meta.has_v3_plus_behavior {
        return Err(format!(
            "`wrela {subcommand}` only supports v2 behavioral specifications (including v2 specs with v3 `deploy` blocks): \
             v3+ behavioral specification '{}' (kind={}) uses native WrelaCore.Constitution.ExtendedSpec and cannot use v2-only wire/lift paths",
            checked.name(),
            crate::cmd_lifecycle::extended_spec_kind_str(checked.v3_meta.spec_kind)
        ));
    }
    Ok(())
}

/// Returns `true` iff `checked` is a v3+ behavioral specification that explicitly authorizes
/// RISC-V Zkr (`seed` CSR) hardware entropy instructions via a Zkr ISA profile (`target_isa`
/// containing `"zkr"`).
///
/// Both deterministic v2 specs and v3+ specs declaring memory-mapped `entropy` tapes
/// (`ENTROPY_BASE = 0x4001_4000`) return `false`, ensuring hardware Zkr `csrrw seed` is
/// rejected both statically and at QEMU execution time (`zkr=false`) unless explicitly
/// targeted.
pub fn spec_allows_zkr(checked: &CheckedSpec) -> bool {
    if !checked.v3_meta.has_v3_plus_behavior {
        return false;
    }
    checked
        .v3_meta
        .target_isa
        .as_deref()
        .is_some_and(|isa| isa.to_ascii_lowercase().contains("zkr"))
}

/// Fails closed when a v2 behavioral specification (`!has_v3_plus_behavior`) attaches v3
/// `deploy` resource/optimization/topology clauses (`erased_bits`, `queries`, `delta_len`,
/// `deadline_ns`, `jitter_ns`, `optimize`, `topology`, `expected_steps`) that v2
/// `WrelaCore.Constitution.WithinBudget` does NOT prove or enforce!
pub fn reject_unverified_v3_deploy_clauses_on_v2(
    checked: &CheckedSpec,
    subcommand: &str,
) -> Result<(), String> {
    if checked.v3_meta.has_v3_plus_behavior {
        return Ok(());
    }
    let mut unverified = Vec::new();
    if checked.v3_meta.erased_bits_budget.is_some() {
        unverified.push("erased_bits");
    }
    if checked.v3_meta.queries_budget.is_some() {
        unverified.push("queries");
    }
    if checked.v3_meta.delta_len_budget.is_some() {
        unverified.push("delta_len");
    }
    if checked.v3_meta.deadline_ns.is_some() {
        unverified.push("deadline_ns");
    }
    if checked.v3_meta.jitter_ns.is_some() {
        unverified.push("jitter_ns");
    }
    if checked.v3_meta.deploy_optimize.is_some() {
        unverified.push("optimize");
    }
    if checked.v3_meta.deploy_topology.is_some() {
        unverified.push("topology");
    }
    if checked.v3_meta.expected_steps_budget.is_some() {
        unverified.push("expected_steps");
    }
    if !unverified.is_empty() {
        return Err(format!(
            "`wrela {subcommand}` refuses to accept v2 specification '{}' with unverified v3 deploy resource clause(s) [{}]: \
             v2 WithinBudget does not verify these deploy constraints (migrate spec to native ExtendedSpec or remove unverified clauses)",
            checked.name(),
            unverified.join(", ")
        ));
    }
    Ok(())
}

/// Enforces `deploy { target(<isa>) }` against `classify_rv64_niche` for v2 behavioral
/// specifications (`!has_v3_plus_behavior`) so a scalar RV64I/RV64IM binary cannot be admitted
/// under a `target(rv64im_zbb)` / `target(rv64imv)` / `target(rv64ima_zkr)` / non-RV64 hardware
/// target declaration!
pub fn enforce_target_isa_on_v2(
    checked: &CheckedSpec,
    words: &[u32],
    composition_style: CompositionStyle,
    subcommand: &str,
) -> Result<(), String> {
    if checked.v3_meta.has_v3_plus_behavior {
        return Ok(());
    }
    let Some(raw_target) = checked.v3_meta.target_isa.as_deref() else {
        return Ok(());
    };
    let niche = classify_rv64_niche(words, false, composition_style);
    let actual = niche.isa_profile;
    let target = raw_target.trim().to_ascii_lowercase();
    let ok = match target.as_str() {
        "rv64i" => matches!(actual, IsaProfile::Rv64I),
        "rv64im" => matches!(actual, IsaProfile::Rv64I | IsaProfile::Rv64IM),
        "rv64i_zbb" => matches!(actual, IsaProfile::Rv64IZbb),
        "rv64im_zbb" => matches!(actual, IsaProfile::Rv64IZbb | IsaProfile::Rv64IMZbb),
        "rv64imv" | "rvv" => matches!(actual, IsaProfile::Rv64IMV),
        "rv64ima" => matches!(actual, IsaProfile::Rv64Ima | IsaProfile::Rv64ImaZkr),
        "rv64ima_zkr" => matches!(actual, IsaProfile::Rv64ImaZkr),
        _ => false,
    };
    if !ok {
        return Err(format!(
            "`wrela {subcommand}` refuses binary for v2 specification '{}': declared target_isa '{}' is not satisfied by candidate ISA profile '{}' (classify_rv64_niche)",
            checked.name(),
            raw_target,
            actual.as_str()
        ));
    }
    Ok(())
}

/// Rejects any writable runtime/scratch path overlapping EITHER the active `cas_root` OR
/// the default `<repo_root>/.cas` directory.
pub fn reject_path_overlapping_any_cas(
    path: &Path,
    label: &str,
    cas_root: &Path,
    repo_root: &Path,
    is_directory: bool,
) -> Result<PathBuf, String> {
    let canon = reject_path_overlapping_cas(path, label, cas_root, is_directory)?;
    let default_repo_cas = repo_root.join(".cas");
    let _ = reject_path_overlapping_cas(path, label, &default_repo_cas, is_directory)?;
    Ok(canon)
}
