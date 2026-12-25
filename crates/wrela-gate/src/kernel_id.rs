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
/// deterministic simulation testing (`dst.rs`), or the offline ISA differential
/// test runner (`Wrela/Isa/DiffRunner.lean`) must never invalidate verified proofs
/// or alter `kernel_id`. Note: `crates/wrela-gate/src/serve.rs` IS included in
/// `kernel_id` because it is the audited host runtime enforcing `durable_on_ack`
/// and capability allowlists.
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
/// - All `.rs` files in `crates/wrela-spec/src/`
/// - All `.rs` files in `crates/wrela-gate/src/` EXCEPT `policy.rs`, `procgen.rs`, and `dst.rs`
///   (`serve.rs` is INCLUDED as part of the audited host TCB)
pub fn compute_kernel_identity(repo_root: &Path) -> Result<KernelIdentity, KernelIdError> {
    let mut rel_paths: Vec<String> = FIXED_TCB_FILES.iter().map(|s| (*s).to_string()).collect();

    collect_ext_files(
        repo_root,
        "Wrela",
        ".lean",
        &mut rel_paths,
        EXCLUDED_NON_TCB_PATHS,
    )?;
    collect_ext_files(repo_root, "crates/wrela-spec/src", ".rs", &mut rel_paths, &[])?;
    collect_ext_files(
        repo_root,
        "crates/wrela-gate/src",
        ".rs",
        &mut rel_paths,
        EXCLUDED_NON_TCB_PATHS,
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

fn collect_ext_files(
    repo_root: &Path,
    rel_dir: &str,
    ext: &str,
    out: &mut Vec<String>,
    excluded_rel_paths: &[&str],
) -> Result<(), KernelIdError> {
    let dir_path = repo_root.join(rel_dir);
    if !dir_path.is_dir() {
        return Err(KernelIdError::MissingTcbFile {
            rel_path: rel_dir.to_string(),
            full_path: dir_path,
        });
    }
    let before = out.len();
    walk_ext_dir(&dir_path, rel_dir, ext, out, excluded_rel_paths)?;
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
    excluded_rel_paths: &[&str],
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
            walk_ext_dir(&path, &rel, ext, out, excluded_rel_paths)?;
        } else if path.is_file() && name.ends_with(ext) {
            if excluded_rel_paths.contains(&rel.as_str()) {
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
            ("lean-toolchain", "leanprover/lean4:v4.37.1\n"),
            ("lakefile.toml", "name = \"wrela\"\n"),
            ("lake-manifest.json", "{\"version\": \"1.1.0\"}\n"),
            ("Wrela.lean", "import Wrela.Constitution.Bridge\n"),
            ("Cargo.toml", "[workspace]\nmembers = [\"crates/wrela-spec\", \"crates/wrela-gate\"]\n"),
            ("Cargo.lock", "version = 4\n"),
            ("crates/wrela-spec/Cargo.toml", "[package]\nname = \"wrela-spec\"\n"),
            ("crates/wrela-gate/Cargo.toml", "[package]\nname = \"wrela-gate\"\n"),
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
            ("crates/wrela-gate/src/serve.rs", "pub struct S;\n"),
            ("crates/wrela-gate/src/dst.rs", "pub fn dst_v1() {}\n"),
            ("crates/wrela-gate/src/policy.rs", "pub fn policy_v1() {}\n"),
            ("crates/wrela-gate/src/procgen.rs", "pub fn procgen_v1() {}\n"),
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
            !id1.files.iter().any(|f| f.rel_path == EXCLUDED_PROCGEN_PATH),
            "procgen.rs must be excluded from TCB file list"
        );
        assert!(
            !id1.files.iter().any(|f| f.rel_path == EXCLUDED_DST_PATH),
            "dst.rs must be excluded from TCB file list"
        );
        assert!(
            id1.files
                .iter()
                .any(|f| f.rel_path == "crates/wrela-gate/src/serve.rs"),
            "serve.rs MUST be included in TCB file list"
        );
        assert!(
            id1.files
                .iter()
                .any(|f| f.rel_path == "crates/wrela-gate/src/comparator.rs")
        );
        assert!(id1.files.iter().any(|f| f.rel_path == "lean-toolchain"));
        assert!(id1.files.iter().any(|f| f.rel_path == "Cargo.toml"));

        // Editing policy.rs, procgen.rs, and dst.rs MUST NOT change kernel_id.
        fs::write(
            repo.join(EXCLUDED_POLICY_PATH),
            "pub fn policy_v2_completely_rewritten() { let _ = 42; }\n",
        )
        .unwrap();
        fs::write(
            repo.join(EXCLUDED_PROCGEN_PATH),
            "pub fn procgen_v2_rewritten() { let _ = 99; }\n",
        )
        .unwrap();
        fs::write(
            repo.join(EXCLUDED_DST_PATH),
            "pub fn dst_v2_rewritten() { let _ = 123; }\n",
        )
        .unwrap();
        let id_after_non_tcb = compute_kernel_identity(&repo).unwrap();
        assert_eq!(
            id1.kernel_id, id_after_non_tcb.kernel_id,
            "editing policy.rs, procgen.rs, or dst.rs must not alter kernel_id"
        );

        // Editing serve.rs MUST change kernel_id (audited host runtime).
        fs::write(
            repo.join("crates/wrela-gate/src/serve.rs"),
            "pub struct S2;\n",
        )
        .unwrap();
        let id_after_serve = compute_kernel_identity(&repo).unwrap();
        assert_ne!(
            id1.kernel_id, id_after_serve.kernel_id,
            "editing serve.rs must alter kernel_id"
        );
        fs::write(repo.join("crates/wrela-gate/src/serve.rs"), "pub struct S;\n").unwrap();

        // Editing lean-toolchain MUST change kernel_id.
        fs::write(repo.join("lean-toolchain"), "leanprover/lean4:v4.99.0\n").unwrap();
        let id_after_toolchain = compute_kernel_identity(&repo).unwrap();
        assert_ne!(
            id1.kernel_id, id_after_toolchain.kernel_id,
            "editing lean-toolchain must alter kernel_id"
        );

        // Editing Cargo.toml MUST change kernel_id.
        fs::write(
            repo.join("Cargo.toml"),
            "[workspace]\n# modified\nmembers = [\"crates/wrela-spec\", \"crates/wrela-gate\"]\n",
        )
        .unwrap();
        let id_after_cargo = compute_kernel_identity(&repo).unwrap();
        assert_ne!(
            id_after_toolchain.kernel_id, id_after_cargo.kernel_id,
            "editing Cargo.toml must alter kernel_id"
        );

        // Editing Wrela/Isa/Rv64.lean MUST change kernel_id.
        fs::write(repo.join("Wrela/Isa/Rv64.lean"), "-- rv64 isa modified\n").unwrap();
        let id_after_rv64 = compute_kernel_identity(&repo).unwrap();
        assert_ne!(
            id_after_cargo.kernel_id, id_after_rv64.kernel_id,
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

        // Adding/editing Wrela/Isa/DiffRunner.lean MUST NOT alter kernel_id.
        fs::write(
            repo.join(EXCLUDED_DIFF_RUNNER_PATH),
            "-- offline diff runner\n",
        )
        .unwrap();
        let id_after_diff_runner = compute_kernel_identity(&repo).unwrap();
        assert_eq!(
            id_after_comp.kernel_id, id_after_diff_runner.kernel_id,
            "adding or editing Wrela/Isa/DiffRunner.lean must not alter kernel_id"
        );
        assert!(
            !id_after_diff_runner
                .files
                .iter()
                .any(|f| f.rel_path == EXCLUDED_DIFF_RUNNER_PATH),
            "Wrela/Isa/DiffRunner.lean must be excluded from TCB file list"
        );

        // Adding a new Lean module under Wrela/ MUST automatically alter kernel_id!
        fs::write(repo.join("Wrela/Extra.lean"), "-- new TCB module\n").unwrap();
        let id_after_extra = compute_kernel_identity(&repo).unwrap();
        assert_ne!(
            id_after_comp.kernel_id, id_after_extra.kernel_id,
            "adding Wrela/Extra.lean must automatically alter kernel_id"
        );
        assert!(
            id_after_extra
                .files
                .iter()
                .any(|f| f.rel_path == "Wrela/Extra.lean"),
            "Wrela/Extra.lean must be picked up dynamically"
        );

        // Deleting a required fixed TCB file MUST fail closed.
        fs::remove_file(repo.join("Wrela.lean")).unwrap();
        let err = compute_kernel_identity(&repo).expect_err("missing TCB file must fail");
        assert!(matches!(err, KernelIdError::MissingTcbFile { .. }));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn real_repo_computes_kernel_identity_cleanly() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let id = compute_kernel_identity(repo_root).expect("real repo TCB must be complete");
        for &fixed in FIXED_TCB_FILES {
            assert!(
                id.files.iter().any(|f| f.rel_path == fixed),
                "missing fixed TCB file {fixed}"
            );
        }
        for lean_tcb in [
            "Wrela/Constitution/Bridge.lean",
            "Wrela/Constitution/Defaults.lean",
            "Wrela/Isa/Rv64.lean",
            "Wrela/Semantics.lean",
        ] {
            assert!(
                id.files.iter().any(|f| f.rel_path == lean_tcb),
                "missing dynamically walked Lean TCB file {lean_tcb}"
            );
        }
        assert!(
            id.files
                .iter()
                .any(|f| f.rel_path == "crates/wrela-gate/src/serve.rs"),
            "missing audited host runtime crates/wrela-gate/src/serve.rs in TCB"
        );
        for &excluded in EXCLUDED_NON_TCB_PATHS {
            assert!(
                !id.files.iter().any(|f| f.rel_path == excluded),
                "non-TCB file {excluded} must be excluded"
            );
        }
    }
}
