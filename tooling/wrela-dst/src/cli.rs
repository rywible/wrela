//! Zero-dependency CLI flag parser and path/spec helpers shared by `cmd_dst` and `cmd_compare_specs`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use wrela_admit::cas::CasStore;
use wrela_spec::{CheckedSpec, check_bytes};

/// Deterministic zero-dependency CLI flag parser supporting both `--flag value` and `--flag=value`.
#[derive(Debug, Clone)]
pub struct DstFlags {
    pub values: BTreeMap<String, String>,
    pub bools: BTreeSet<String>,
    pub positionals: Vec<String>,
}

impl DstFlags {
    pub fn parse(
        args: &[String],
        value_flags: &[&str],
        bool_flags: &[&str],
    ) -> Result<Self, String> {
        let mut values = BTreeMap::new();
        let mut bools = BTreeSet::new();
        let mut positionals = Vec::new();
        let is_cluster_cli = bool_flags.contains(&"--cluster");
        let is_bool_flag = |flag: &str| {
            bool_flags.contains(&flag)
                || (is_cluster_cli && flag == "--require-verified-binary")
        };

        let mut i = 0usize;
        while i < args.len() {
            let arg = &args[i];
            if let Some((flag, val)) = arg.split_once('=') {
                if value_flags.contains(&flag) {
                    values.insert(flag.to_string(), val.to_string());
                    i += 1;
                    continue;
                }
                if is_bool_flag(flag) {
                    return Err(format!("flag '{flag}' does not take a value"));
                }
                return Err(format!("unknown flag '{flag}'"));
            }

            if is_bool_flag(arg.as_str()) {
                bools.insert(arg.clone());
                i += 1;
                continue;
            }

            if value_flags.contains(&arg.as_str()) {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| format!("missing value for flag '{arg}'"))?;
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

        if is_cluster_cli && bools.contains("--require-verified-binary") {
            if values.contains_key("--bin") {
                return Err(
                    "--require-verified-binary refuses raw unverified --bin; supply a .cas/-verified RV64 binary via --spec <file.wrela>"
                        .to_string(),
                );
            }
            if values.get("--spec").is_none_or(|s| s.trim().is_empty()) {
                return Err(
                    "--require-verified-binary requires a .cas/-verified RV64 binary via --spec <file.wrela> (refusing fallback to built-in BftPaymentLedger)"
                        .to_string(),
                );
            }
        }

        Ok(Self {
            values,
            bools,
            positionals,
        })
    }

    pub fn flag_str(&self, name: &str) -> Option<&str> {
        self.values.get(name).map(String::as_str)
    }

    pub fn req_str(&self, name: &str) -> Result<&str, String> {
        self.flag_str(name)
            .ok_or_else(|| format!("missing required flag '{name}'"))
    }

    pub fn flag_bool(&self, name: &str) -> bool {
        self.bools.contains(name)
    }

    pub fn parse_pct(&self, name: &str, default: u8) -> Result<u8, String> {
        match self.flag_str(name) {
            Some(raw) => {
                let v = parse_u64_token(raw)?;
                if v > 100 {
                    return Err(format!("{name} ({v}) must be in 0..=100"));
                }
                Ok(v as u8)
            }
            None => Ok(default),
        }
    }

    pub fn parse_u64_opt(&self, name: &str, default: u64) -> Result<u64, String> {
        match self.flag_str(name) {
            Some(raw) => parse_u64_token(raw),
            None => Ok(default),
        }
    }

    pub fn parse_usize_opt(&self, name: &str, default: usize) -> Result<usize, String> {
        match self.flag_str(name) {
            Some(raw) => {
                let v = parse_u64_token(raw)?;
                usize::try_from(v).map_err(|_| format!("{name} ({v}) exceeds platform usize"))
            }
            None => Ok(default),
        }
    }
}

/// Parses a decimal or `0x`-prefixed hexadecimal `u64` token (allowing `_` separators).
pub fn parse_u64_token(raw: &str) -> Result<u64, String> {
    let trimmed = raw.trim().replace('_', "");
    if trimmed.is_empty() {
        return Err("empty u64 value".to_string());
    }
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16)
            .map_err(|e| format!("invalid hex u64 '{raw}': {e}"))
    } else {
        trimmed
            .parse::<u64>()
            .map_err(|e| format!("invalid u64 '{raw}': {e}"))
    }
}

/// Parses a comma-separated list of `u64` tokens (e.g. `100,100,100,100`).
pub fn parse_u64_csv(raw: &str) -> Result<Vec<u64>, String> {
    if raw.trim().is_empty() {
        return Ok(Vec::new());
    }
    raw.split(',').map(parse_u64_token).collect()
}

/// Resolves the Wrela repository root (honoring `--root`, else walking up for `wrela/defaults.wrela`).
pub fn resolve_repo_root(root_flag: Option<&str>) -> PathBuf {
    if let Some(r) = root_flag {
        return PathBuf::from(r);
    }
    if let Ok(mut cur) = std::env::current_dir() {
        loop {
            if cur.join("wrela").join("defaults.wrela").is_file() {
                return cur;
            }
            if !cur.pop() {
                break;
            }
        }
    }
    PathBuf::from(".")
}

/// Resolves the `.cas` store location from `--cas` or `<root>/.cas`.
pub fn resolve_cas_store(cas_flag: Option<&str>, root: &Path) -> CasStore {
    match cas_flag {
        Some(c) => CasStore::new(PathBuf::from(c)),
        None => CasStore::new(root.join(".cas")),
    }
}

/// Loads and typechecks a `.wrela` specification against `<root>/wrela/defaults.wrela`.
pub fn load_and_check_spec(spec_path: &Path, root: &Path) -> Result<(Vec<u8>, CheckedSpec), String> {
    let defaults_path = root.join("wrela").join("defaults.wrela");
    let defaults_bytes = fs::read(&defaults_path).map_err(|e| {
        format!(
            "failed to read defaults at {}: {e}",
            defaults_path.display()
        )
    })?;
    let spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    let checked = check_bytes(&spec_bytes, &defaults_bytes)
        .map_err(|e| format!("spec check failed for {}: {e}", spec_path.display()))?;
    Ok((spec_bytes, checked))
}
