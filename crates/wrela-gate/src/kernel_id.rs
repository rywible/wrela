use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use wrela_spec::{Digest, DigestParseError, Hasher, sha256};

/// Domain separator for the Wrela trusted computing base identity digest.
pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id.v1";

/// Fixed audited Git TCB files outside Rust crates (relative to repository root).
pub const FIXED_TCB_FILES: &[&str] = &[
    "wrela/GRAMMAR.md",
    "wrela/defaults.wrela",
    "Wrela/Isa/Rv64.lean",
    "Wrela/Semantics.lean",
    "Wrela/Constitution/Defaults.lean",
    "Wrela/Constitution/Bridge.lean",
];

/// Relative path explicitly excluded from `kernel_id`: tuning anti-goodharting
/// promotion policy must never invalidate verified proofs or alter `kernel_id`.
pub const EXCLUDED_POLICY_PATH: &str = "crates/wrela-gate/src/policy.rs";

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
                write!(f, "no .rs source files found under TCB directory '{rel_dir}'")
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
/// - `wrela/GRAMMAR.md`
/// - `wrela/defaults.wrela`
/// - `Wrela/Isa/Rv64.lean`
/// - `Wrela/Semantics.lean`
/// - `Wrela/Constitution/Defaults.lean`
/// - `Wrela/Constitution/Bridge.lean`
/// - All `.rs` files in `crates/wrela-spec/src/`
/// - All `.rs` files in `crates/wrela-gate/src/` EXCEPT `crates/wrela-gate/src/policy.rs`
pub fn compute_kernel_identity(repo_root: &Path) -> Result<KernelIdentity, KernelIdError> {
    let mut rel_paths: Vec<String> = FIXED_TCB_FILES.iter().map(|s| (*s).to_string()).collect();

    collect_rs_files(repo_root, "crates/wrela-spec/src", &mut rel_paths, None)?;
    collect_rs_files(
        repo_root,
        "crates/wrela-gate/src",
        &mut rel_paths,
        Some(EXCLUDED_POLICY_PATH),
    )?;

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

fn collect_rs_files(
    repo_root: &Path,
    rel_dir: &str,
    out: &mut Vec<String>,
    exclude_rel_path: Option<&str>,
) -> Result<(), KernelIdError> {
    let dir_path = repo_root.join(rel_dir);
    if !dir_path.is_dir() {
        return Err(KernelIdError::MissingTcbFile {
            rel_path: rel_dir.to_string(),
            full_path: dir_path,
        });
    }
    let before = out.len();
    walk_rs_dir(&dir_path, rel_dir, out, exclude_rel_path)?;
    if out.len() == before {
        return Err(KernelIdError::EmptyCrateSrc {
            rel_dir: rel_dir.to_string(),
        });
    }
    Ok(())
}

fn walk_rs_dir(
    dir: &Path,
    rel_prefix: &str,
    out: &mut Vec<String>,
    exclude_rel_path: Option<&str>,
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
            walk_rs_dir(&path, &rel, out, exclude_rel_path)?;
        } else if path.is_file() && name.ends_with(".rs") {
            if exclude_rel_path == Some(rel.as_str()) {
                continue;
            }
            out.push(rel);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn make_fake_tcb_repo() -> PathBuf {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_kernel_id_test_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        let files = [
            ("wrela/GRAMMAR.md", "# grammar v1\n"),
            ("wrela/defaults.wrela", "defaults wrela_v1 {}\n"),
            ("Wrela/Isa/Rv64.lean", "-- rv64 isa\n"),
            ("Wrela/Semantics.lean", "-- semantics\n"),
            ("Wrela/Constitution/Defaults.lean", "-- defaults\n"),
            ("Wrela/Constitution/Bridge.lean", "-- bridge\n"),
            ("crates/wrela-spec/src/lib.rs", "pub fn spec() {}\n"),
            ("crates/wrela-gate/src/main.rs", "fn main() {}\n"),
            ("crates/wrela-gate/src/json.rs", "pub struct J;\n"),
            ("crates/wrela-gate/src/kernel_id.rs", "pub struct K;\n"),
            ("crates/wrela-gate/src/cas.rs", "pub struct C;\n"),
            ("crates/wrela-gate/src/elf.rs", "pub struct E;\n"),
            ("crates/wrela-gate/src/comparator.rs", "pub struct B;\n"),
            ("crates/wrela-gate/src/policy.rs", "pub fn policy_v1() {}\n"),
        ];
        for (rel, content) in files {
            let full = dir.join(rel);
            fs::create_dir_all(full.parent().unwrap()).unwrap();
            fs::write(&full, content).unwrap();
        }
        dir
    }

    #[test]
    fn deterministic_and_invariant_to_policy_but_sensitive_to_tcb() {
        let repo = make_fake_tcb_repo();

        let id1 = compute_kernel_identity(&repo).expect("initial kernel_id");
        let id2 = compute_kernel_identity(&repo).expect("repeat kernel_id");
        assert_eq!(id1.kernel_id, id2.kernel_id);
        assert!(
            !id1.files.iter().any(|f| f.rel_path == EXCLUDED_POLICY_PATH),
            "policy.rs must be excluded from TCB file list"
        );
        assert!(
            id1.files
                .iter()
                .any(|f| f.rel_path == "crates/wrela-gate/src/comparator.rs")
        );

        // Editing policy.rs MUST NOT change kernel_id.
        fs::write(
            repo.join(EXCLUDED_POLICY_PATH),
            "pub fn policy_v2_completely_rewritten() { let _ = 42; }\n",
        )
        .unwrap();
        let id_after_policy = compute_kernel_identity(&repo).unwrap();
        assert_eq!(
            id1.kernel_id, id_after_policy.kernel_id,
            "editing policy.rs must not alter kernel_id"
        );

        // Editing Wrela/Isa/Rv64.lean MUST change kernel_id.
        fs::write(repo.join("Wrela/Isa/Rv64.lean"), "-- rv64 isa modified\n").unwrap();
        let id_after_rv64 = compute_kernel_identity(&repo).unwrap();
        assert_ne!(
            id1.kernel_id, id_after_rv64.kernel_id,
            "editing Wrela/Isa/Rv64.lean must alter kernel_id"
        );

        // Editing comparator.rs MUST change kernel_id.
        fs::write(
            repo.join("crates/wrela-gate/src/comparator.rs"),
            "pub struct B2;\n",
        )
        .unwrap();
        let id_after_comp = compute_kernel_identity(&repo).unwrap();
        assert_ne!(
            id_after_rv64.kernel_id, id_after_comp.kernel_id,
            "editing comparator.rs must alter kernel_id"
        );

        // Deleting a required TCB file MUST fail closed.
        fs::remove_file(repo.join("Wrela/Constitution/Bridge.lean")).unwrap();
        let err = compute_kernel_identity(&repo).expect_err("missing TCB file must fail");
        assert!(matches!(err, KernelIdError::MissingTcbFile { .. }));

        let _ = fs::remove_dir_all(&repo);
    }
}
