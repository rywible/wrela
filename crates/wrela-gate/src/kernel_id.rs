use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use wrela_spec::{Digest, DigestParseError, Hasher, sha256};

/// Domain separator for the Wrela trusted computing base identity digest.
pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id.v2";

/// Fixed audited Git TCB files outside dynamically walked Lean/Rust trees (relative to repository root).
pub const FIXED_TCB_FILES: &[&str] = &[
    "Cargo.lock",
    "Cargo.toml",
    "Wrela.lean",
    "crates/wrela-gate/Cargo.toml",
    "crates/wrela-spec/Cargo.toml",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "wrela/GRAMMAR.md",
    "wrela/defaults.wrela",
];

/// Relative paths explicitly excluded from `kernel_id`: tuning anti-goodharting
/// promotion policy (`policy.rs`), held-out eval generation (`procgen.rs`),
/// deterministic simulation testing (`dst.rs`), offline ISA differential test
/// runner (`Wrela/Isa/DiffRunner.lean`), and extracted Rust unit test directories
/// (`crates/wrela-gate/src/tests/`, `crates/wrela-spec/src/tests/`) must never
/// invalidate verified proofs or alter `kernel_id`. Note:
/// `crates/wrela-gate/src/serve.rs` and `crates/wrela-gate/src/cli.rs` ARE
/// included in `kernel_id` because they are part of the audited host TCB.
pub const EXCLUDED_POLICY_PATH: &str = "crates/wrela-gate/src/policy.rs";
pub const EXCLUDED_PROCGEN_PATH: &str = "crates/wrela-gate/src/procgen.rs";
pub const EXCLUDED_DST_PATH: &str = "crates/wrela-gate/src/dst.rs";
pub const EXCLUDED_DIFF_RUNNER_PATH: &str = "Wrela/Isa/DiffRunner.lean";
pub const EXCLUDED_NON_TCB_PATHS: &[&str] = &[
    EXCLUDED_POLICY_PATH,
    EXCLUDED_PROCGEN_PATH,
    EXCLUDED_DST_PATH,
    EXCLUDED_DIFF_RUNNER_PATH,
];
pub const EXCLUDED_GATE_TESTS_PREFIX: &str = "crates/wrela-gate/src/tests/";
pub const EXCLUDED_SPEC_TESTS_PREFIX: &str = "crates/wrela-spec/src/tests/";
pub const EXCLUDED_NON_TCB_PREFIXES: &[&str] = &[
    EXCLUDED_GATE_TESTS_PREFIX,
    EXCLUDED_SPEC_TESTS_PREFIX,
];

/// Returns `true` when `rel_path` (normalized with forward slashes relative to
/// repository root) is explicitly excluded from the audited `kernel_id` TCB.
pub fn is_excluded_non_tcb_path(rel_path: &str) -> bool {
    EXCLUDED_NON_TCB_PATHS.contains(&rel_path)
        || EXCLUDED_NON_TCB_PREFIXES
            .iter()
            .any(|prefix| rel_path.starts_with(prefix))
}

/// Branded digest identifying the exact audited Wrela trusted computing base.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct KernelId(pub Digest);

impl KernelId {
    pub const fn new(digest: Digest) -> Self {
        Self(digest)
    }

    pub fn to_hex(self) -> String {
        self.0.to_hex()
    }

    pub fn from_hex(hex: &str) -> Result<Self, DigestParseError> {
        Digest::from_hex(hex).map(Self)
    }
}

impl fmt::Display for KernelId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for KernelId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "KernelId({})", self.0.to_hex())
    }
}

impl FromStr for KernelId {
    type Err = DigestParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_hex(s)
    }
}

/// One audited file included in `kernel_identity_digest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TcbFileEntry {
    pub rel_path: String,
    pub sha256: Digest,
    pub bytes: usize,
}

/// Complete computed kernel identity together with its sorted audited file manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelIdentity {
    pub kernel_id: KernelId,
    pub files: Vec<TcbFileEntry>,
}

/// Error returned while computing `kernel_identity_digest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KernelIdError {
    MissingTcbFile { rel_path: String, full_path: PathBuf },
    EmptyCrateSrc { rel_dir: String },
    Io { path: PathBuf, message: String },
}

impl fmt::Display for KernelIdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingTcbFile {
                rel_path,
                full_path,
            } => write!(
                f,
                "missing required TCB file '{rel_path}' (expected at {})",
                full_path.display()
            ),
            Self::EmptyCrateSrc { rel_dir } => {
                write!(f, "no source files found under TCB directory '{rel_dir}'")
            }
            Self::Io { path, message } => {
                write!(f, "I/O error reading TCB path {}: {message}", path.display())
            }
        }
    }
}

impl std::error::Error for KernelIdError {}

/// Computes the domain-separated length-prefixed SHA-256 `KernelId` over the exact
/// audited Git TCB file set relative to `repo_root`.
///
/// Included files (canonically sorted by forward-slash relative path):
/// - `Cargo.toml`, `Cargo.lock`, `crates/wrela-spec/Cargo.toml`, `crates/wrela-gate/Cargo.toml`
/// - `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Wrela.lean`
/// - `wrela/GRAMMAR.md`, `wrela/defaults.wrela`
/// - All `.lean` files in `Wrela/` EXCEPT `Wrela/Isa/DiffRunner.lean`
/// - All `.rs` files in `crates/wrela-spec/src/` EXCEPT `crates/wrela-spec/src/tests/`
/// - All `.rs` files in `crates/wrela-gate/src/` EXCEPT `policy.rs`, `procgen.rs`, `dst.rs`,
///   and `crates/wrela-gate/src/tests/` (`serve.rs` and `cli.rs` are INCLUDED as part of the
///   audited host TCB)
pub fn compute_kernel_identity(repo_root: &Path) -> Result<KernelIdentity, KernelIdError> {
    let mut rel_paths: Vec<String> = FIXED_TCB_FILES.iter().map(|s| (*s).to_string()).collect();

    collect_ext_files(repo_root, "Wrela", ".lean", &mut rel_paths)?;
    collect_ext_files(repo_root, "crates/wrela-spec/src", ".rs", &mut rel_paths)?;
    collect_ext_files(repo_root, "crates/wrela-gate/src", ".rs", &mut rel_paths)?;

    rel_paths.sort();
    rel_paths.dedup();

    let mut hasher = Hasher::new();
    hasher.update_domain(KERNEL_ID_DOMAIN);

    let mut files = Vec::with_capacity(rel_paths.len());
    for rel_path in rel_paths {
        let full_path = repo_root.join(&rel_path);
        if !full_path.is_file() {
            return Err(KernelIdError::MissingTcbFile {
                rel_path,
                full_path,
            });
        }
        let bytes = fs::read(&full_path).map_err(|e| KernelIdError::Io {
            path: full_path.clone(),
            message: e.to_string(),
        })?;
        let file_digest = sha256(&bytes);
        hasher.update_len_prefixed(rel_path.as_bytes());
        hasher.update_len_prefixed(&bytes);
        files.push(TcbFileEntry {
            rel_path,
            sha256: file_digest,
            bytes: bytes.len(),
        });
    }

    Ok(KernelIdentity {
        kernel_id: KernelId::new(hasher.finalize()),
        files,
    })
}

/// Convenience helper returning only the computed `KernelId`.
pub fn kernel_identity_digest(repo_root: &Path) -> Result<KernelId, KernelIdError> {
    compute_kernel_identity(repo_root).map(|id| id.kernel_id)
}

fn collect_ext_files(
    repo_root: &Path,
    rel_dir: &str,
    ext: &str,
    out: &mut Vec<String>,
) -> Result<(), KernelIdError> {
    let dir_path = repo_root.join(rel_dir);
    if !dir_path.is_dir() {
        return Err(KernelIdError::MissingTcbFile {
            rel_path: rel_dir.to_string(),
            full_path: dir_path,
        });
    }
    let before = out.len();
    walk_ext_dir(&dir_path, rel_dir, ext, out)?;
    if out.len() == before {
        return Err(KernelIdError::EmptyCrateSrc {
            rel_dir: rel_dir.to_string(),
        });
    }
    Ok(())
}

fn walk_ext_dir(
    dir: &Path,
    rel_prefix: &str,
    ext: &str,
    out: &mut Vec<String>,
) -> Result<(), KernelIdError> {
    let entries = fs::read_dir(dir).map_err(|e| KernelIdError::Io {
        path: dir.to_path_buf(),
        message: e.to_string(),
    })?;
    let mut children: Vec<(String, PathBuf)> = Vec::new();
    for entry_res in entries {
        let entry = entry_res.map_err(|e| KernelIdError::Io {
            path: dir.to_path_buf(),
            message: e.to_string(),
        })?;
        let name = entry.file_name().to_string_lossy().into_owned();
        children.push((name, entry.path()));
    }
    children.sort_by(|a, b| a.0.cmp(&b.0));

    for (name, path) in children {
        let rel = format!("{rel_prefix}/{name}");
        if path.is_dir() {
            let dir_rel_slash = format!("{rel}/");
            if is_excluded_non_tcb_path(&dir_rel_slash) {
                continue;
            }
            walk_ext_dir(&path, &rel, ext, out)?;
        } else if path.is_file() && name.ends_with(ext) {
            if is_excluded_non_tcb_path(&rel) {
                continue;
            }
            out.push(rel);
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "tests/kernel_id_tests.rs"]
mod tests;
