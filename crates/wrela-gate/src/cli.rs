//! CLI flag parsing, usage text, path/spec resolution, and shared CLI helpers.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_spec::{CheckedSpec, check_bytes};

use crate::cas::{CasStore, VerifiedStdlibRecord};
use crate::comparator::StdlibMount;
use crate::kernel_id::{KernelId, kernel_identity_digest};

static CLI_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub(crate) fn next_tmp_seq() -> u64 {
    CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
}

pub(crate) fn print_help() {
    println!(
        "\
wrela — Verified RV64IM gatekeeper and CLI

USAGE:
  wrela <SUBCOMMAND> [OPTIONS]

SUBCOMMANDS:
  check-spec <spec.wrela> [--json] [--root <dir>]
      Parse, typecheck, and audit a Wrela specification.
  kernel-id [--root <dir>] [--json]
      Compute domain-separated SHA-256 kernel_identity_digest over the Git TCB.
  capabilities [--cas <dir>] [--root <dir>] [--json]
      Report toolchain availability, kernel_id, active compilers, stdlib, and checkers.
  install-compiler <executable> [--name <name>] [--cas <dir>] [--root <dir>] [--json]
      Install a Stage-1 untrusted compiler under .cas/unverified/compilers/.
  compile <spec.wrela> [--out <dir>] [--cas <dir>] [--compiler <path>] [--root <dir>] [--json]
      Invoke active compiler (Stage-2 verified if present, else Stage-1 unverified) into staging.
  admit --spec <spec.wrela> --bin <prog.bin> --cost <bound>
        [--solution-lean <file> | --solution-export <file>]
        [--checker root|<k1_hash>] [--proof-payload <csv>]
        [--composition-style <standalone|modular|fused>] [--promote] [--strict-5d]
        [--stdlib <file_or_dir>] [--cas <dir>] [--root <dir>] [--json]
      Verify candidate via 6-kernel --paranoid comparator (or verified K1 checker) and admit into .cas/verified/.
  admit-checker --bin <k1.bin> --cost <bound> --solution-lean <file>
        [--cas <dir>] [--root <dir>] [--json]
      Verify a Stage-2 fast checker (CheckerSound) and admit into .cas/verified/heads/checker/.
  promote --spec <spec.wrela> --receipt <digest> [--strict-5d] [--cas <dir>] [--root <dir>] [--json]
      Promote a verified receipt to .cas/verified/heads/app/<behavior_id> under monotone dominance.
  run --spec <spec.wrela> [--receipt <digest>]
      (--input <csv> [--input2 <csv>] | --inputs <a;b;...> | --state <csv>)
      [--arg <u64> | --args <csv> | --a0 <u64> --a1 <u64> --a2 <u64>]
      [--cmd <u64|handler>] [--out-words <n>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Execute ONLY verified binaries from .cas/verified/ on qemu-riscv64.
  serve --spec <spec.wrela> --caps <caps.json>
      [--state-file <state.json>] [--init-state <csv>] [--out-log <effects.ndjson>]
      (--events <events.ndjson> | --tcp <127.0.0.1:port>) [--max-events <n>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Audited host runtime with verified-only loading, capability gating, and atomic durable_on_ack.
  dst --spec <spec.wrela> [--seed <u64>] [--steps <n>] [--init-state <csv>]
      [--drop-rate <0..100>] [--dup-rate <0..100>] [--reorder-rate <0..100>] [--crash-rate <0..100>]
      [--allow-budget-mismatch] [--cas <dir>] [--root <dir>] [--json]
      Deterministic simulation tester running the real verified binary under seeded faults and crashes.
  eval-bin --bin <prog.bin> --mode <pure|machine> --input <csv> [--input2 <csv> | --inputs <a;b;...>]
      [--arg <u64> | --args <csv> | --a0 <u64> --a1 <u64> --a2 <u64>]
      [--cmd <u64>] [--out-words <n>] [--out-is-array] [--max-effects <n>] [--root <dir>] [--json]
      Execute an untrusted local RV64IM binary via Lean rv64_diff_runner (when built) + qemu-riscv64.
  try-proof --spec <spec.wrela> --bin <prog.bin> --cost <bound> --solution-lean <file>
      [--stdlib <file_or_dir>] [--root <dir>] [--json]
      Run fast single-kernel Lean elaboration feedback on a candidate proof.
  ls [--cas <dir>] [--spec <spec.wrela>] [--root <dir>] [--json]
      List verified heads, MAP-Elites archives, Pareto frontiers, and Stage-1 compiler.
  inspect <digest_or_slot> [--cas <dir>] [--json]
      Verify and display a head slot (app/<id>, archive/<id>, checker/<id>, compiler, stdlib) or digest.
  distill --lib <Lib.lean> --baseline <s1:p1,s2:p2,...>
      --refactored <s1:p1[,s2:p2] | s1:b1:cost1:p1,...>
      [--append] [--jobs <n>] [--dry-run] [--cas <dir>] [--root <dir>] [--json]
      Verify refactored proofs via 6-kernel --paranoid comparator, check MDL compression, and admit stdlib DAG.
  stdlib [--cas <dir>] [--root <dir>] [--json]
      Display active verified distilled stdlib metadata.
  eval-compiler [--compiler <path>] [--seed <u64>] [--count <n>] [--admit] [--deterministic-tests]
      [--cas <dir>] [--root <dir>] [--json]
      Evaluate a compiler on fresh held-out procedurally generated .wrela specs.
  gc [--cas <dir>] [--dry-run] [--prune-unverified] [--json]
      Run canonical blob-traced GC on .cas/verified/objects/ (with RecoveryRequired guard).
  recover (--spec <spec.wrela> | --stdlib) --receipt <digest> [--reason <text>]
      [--force-rollback] [--cas <dir>] [--root <dir>] [--json]
      Explicitly restore a missing verified app or stdlib head from an existing verified receipt.
  recover-stdlib --receipt <digest> [--reason <text>] [--force-rollback] [--cas <dir>] [--root <dir>] [--json]
      Explicitly restore a missing verified stdlib head from an existing StdlibAdmission receipt."
    );
}

// ---------------------------------------------------------------------------
// Boundary parsing helpers
// ---------------------------------------------------------------------------

pub(crate) struct ParsedFlags {
    pub(crate) positionals: Vec<String>,
    values: BTreeMap<String, String>,
    bools: BTreeMap<String, bool>,
}

impl ParsedFlags {
    pub(crate) fn parse(
        args: &[String],
        value_flags: &[&str],
        bool_flags: &[&str],
    ) -> Result<Self, String> {
        let mut positionals = Vec::new();
        let mut values = BTreeMap::new();
        let mut bools = BTreeMap::new();
        let mut i = 0usize;
        while i < args.len() {
            let arg = &args[i];
            if let Some(eq_idx) = arg.find('=')
                && arg.starts_with("--")
            {
                let flag = &arg[..eq_idx];
                let val = &arg[eq_idx + 1..];
                if value_flags.contains(&flag) {
                    values.insert(flag.to_string(), val.to_string());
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
                i += 2;
                continue;
            }
            if arg.starts_with("--") {
                return Err(format!("unknown flag '{arg}'"));
            }
            positionals.push(arg.clone());
            i += 1;
        }
        Ok(Self {
            positionals,
            values,
            bools,
        })
    }

    pub(crate) fn flag_bool(&self, flag: &str) -> bool {
        self.bools.get(flag).copied().unwrap_or(false)
    }

    pub(crate) fn flag_str(&self, flag: &str) -> Option<&str> {
        self.values.get(flag).map(String::as_str)
    }

    pub(crate) fn req_str(&self, flag: &str) -> Result<&str, String> {
        self.flag_str(flag)
            .ok_or_else(|| format!("missing required option '{flag}'"))
    }
}

pub(crate) fn resolve_repo_root(flag: Option<&str>) -> PathBuf {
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

pub(crate) fn resolve_cas_store(cas_flag: Option<&str>, root_flag: Option<&str>) -> CasStore {
    if let Some(c) = cas_flag {
        return CasStore::new(c);
    }
    if let Some(r) = root_flag {
        return CasStore::new(PathBuf::from(r).join(".cas"));
    }
    CasStore::new(PathBuf::from(".cas"))
}

pub(crate) fn load_and_check_spec(spec_path: &Path, root: &Path) -> Result<(Vec<u8>, CheckedSpec), String> {
    let defaults_path = root.join("wrela").join("defaults.wrela");
    let defaults_bytes = fs::read(&defaults_path).map_err(|e| {
        format!(
            "failed to read ambient defaults at {}: {e}",
            defaults_path.display()
        )
    })?;
    let spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    let checked = check_bytes(&spec_bytes, &defaults_bytes)
        .map_err(|e| format!("spec check failed for {}: {e}", spec_path.display()))?;
    Ok((spec_bytes, checked))
}

pub(crate) fn parse_u64_token(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map_err(|e| format!("invalid hex U64 '{s}': {e}"))
    } else {
        s.parse::<u64>()
            .map_err(|e| format!("invalid decimal U64 '{s}': {e}"))
    }
}

pub(crate) fn parse_u64_csv(raw: &str) -> Result<Vec<u64>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    trimmed.split(',').map(parse_u64_token).collect()
}

pub(crate) fn parse_three_args(f: &ParsedFlags) -> Result<[u64; 3], String> {
    let has_individual =
        f.flag_str("--a0").is_some() || f.flag_str("--a1").is_some() || f.flag_str("--a2").is_some();
    if f.flag_str("--args").is_some() && has_individual {
        return Err("specify either --args <a0,a1,a2> or --a0/--a1/--a2, not both".to_string());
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

pub(crate) fn parse_pure_arrays_from_flags(f: &ParsedFlags) -> Result<Vec<Vec<u64>>, String> {
    if let Some(raw_multi) = f.flag_str("--inputs") {
        if f.flag_str("--input").is_some() || f.flag_str("--input2").is_some() {
            return Err("specify either --inputs <a;b;...> or --input/--input2, not both".to_string());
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

pub(crate) fn parse_pure_scalars_from_flags(f: &ParsedFlags) -> Result<Vec<u64>, String> {
    let has_individual =
        f.flag_str("--a0").is_some() || f.flag_str("--a1").is_some() || f.flag_str("--a2").is_some();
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

pub(crate) fn find_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

pub(crate) fn representative_n_for_spec(spec: &CheckedSpec) -> u64 {
    spec.representative_n()
}

pub(crate) fn min_n_for_spec(spec: &CheckedSpec) -> u64 {
    spec.size_range().0
}

pub(crate) struct TempDirGuard {
    dir: PathBuf,
}

impl TempDirGuard {
    pub(crate) fn create(prefix: &str) -> Result<Self, String> {
        let base = env::temp_dir();
        for _ in 0..64 {
            let seq = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("wrela_{prefix}_{}_{seq}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self { dir }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("failed to create temp dir {}: {e}", dir.display())),
            }
        }
        Err(format!("failed to allocate unique temp dir for '{prefix}'"))
    }

    pub(crate) fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

pub(crate) fn materialize_verified_stdlib_mounts(
    rec: &VerifiedStdlibRecord,
) -> Result<(Vec<StdlibMount>, TempDirGuard), String> {
    let dir = TempDirGuard::create("stdlib_mounts")?;
    let mut mounts = Vec::with_capacity(rec.modules.len());
    for m in &rec.modules {
        let olean_path = dir.path().join(format!("{}.olean", m.entry.module_name));
        fs::write(&olean_path, &m.olean_bytes).map_err(|e| {
            format!(
                "failed to materialize verified stdlib .olean '{}': {e}",
                m.entry.module_name
            )
        })?;
        mounts.push(StdlibMount::from_olean(&m.entry.module_name, olean_path));
    }
    Ok((mounts, dir))
}

pub(crate) fn verify_kernel_id_unchanged(root: &Path, expected: KernelId) -> Result<(), String> {
    let actual = kernel_identity_digest(root).map_err(|e| e.to_string())?;
    if actual != expected {
        return Err(format!(
            "TCB kernel_id drifted during verification (before={expected}, after={actual}); aborting admission"
        ));
    }
    Ok(())
}
