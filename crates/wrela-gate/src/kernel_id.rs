use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use wrela_spec::{Digest, DigestParseError, Hasher, sha256};

/// Domain separator for the Wrela v4 cone-scoped Tier 0A admission core identity digest.
pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id.v4";

/// Domain separator for per-receipt Tier 0B `WrelaTargets` transitive cone identity digests.
pub const TARGET_CONE_DOMAIN: &str = "wrela.target_cone.v1";

/// Domain separator for the separate Tier 1 execution runtime identity digest (`wrela-serve`).
pub const RUNTIME_ID_DOMAIN: &str = "wrela.runtime_id.v1";

/// Fixed audited Git Tier 0A TCB files outside dynamically walked Lean/Rust trees
/// (relative to repository root).
///
/// Includes workspace build config (`.cargo/config.toml`), workspace & crate `Cargo.toml`
/// manifests (preventing unhashed manifest tampering that could lift `#![forbid(unsafe_code)]`
/// or inject external crates), `lean/core/WrelaCore.lean`, and BOTH frozen grammar specs.
pub const FIXED_TCB_FILES: &[&str] = &[
    ".cargo/config.toml",
    "Cargo.lock",
    "Cargo.toml",
    "crates/wrela-cli/Cargo.toml",
    "crates/wrela-dst/Cargo.toml",
    "crates/wrela-gate/Cargo.toml",
    "crates/wrela-obs/Cargo.toml",
    "crates/wrela-serve/Cargo.toml",
    "crates/wrela-spec/Cargo.toml",
    "docs/V3_V4_GRAMMAR_SPEC.md",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "lean/core/WrelaCore.lean",
    "wrela/GRAMMAR.md",
    "wrela/defaults.wrela",
];

/// Relative paths explicitly excluded from `CoreKernelId`:
/// - non-TCB promotion/archive/MDL/statistical heuristics (`policy.rs` — only minimal receipt
///   data structs live in `tcb_policy.rs`),
/// - held-out eval generation (`procgen.rs`),
/// - Z3 Intent Engine heuristic bridge (`intent.rs`, `cmd_intent.rs`),
/// - offline ISA differential test runner (`lean/ci/WrelaCI/DiffRunner.lean`),
/// - Tier 0B pluggable target & domain Lean modules (`lean/targets/` — cone-hashed per receipt
///   into `TargetConeId`),
/// - Tier 1 execution runtime sources (`crates/wrela-serve/src/` — hashed separately into
///   `RuntimeId`),
/// - Tier 2A/2B non-TCB crate sources (`crates/wrela-dst/src/`, `crates/wrela-obs/src/`, `lean/ci/`),
/// - strictly top-level crate integration test directories (`crates/<crate>/tests/`).
pub const EXCLUDED_POLICY_PATH: &str = "crates/wrela-gate/src/policy.rs";
pub const EXCLUDED_PROCGEN_PATH: &str = "crates/wrela-gate/src/procgen.rs";
pub const EXCLUDED_INTENT_PATH: &str = "crates/wrela-gate/src/intent.rs";
pub const EXCLUDED_CLI_INTENT_PATH: &str = "crates/wrela-cli/src/cmd_intent.rs";
pub const EXCLUDED_DIFF_RUNNER_PATH: &str = "lean/ci/WrelaCI/DiffRunner.lean";
pub const EXCLUDED_NON_TCB_PATHS: &[&str] = &[
    EXCLUDED_POLICY_PATH,
    EXCLUDED_PROCGEN_PATH,
    EXCLUDED_INTENT_PATH,
    EXCLUDED_CLI_INTENT_PATH,
    EXCLUDED_DIFF_RUNNER_PATH,
];

pub const EXCLUDED_SERVE_CRATE_PREFIX: &str = "crates/wrela-serve/src/";
pub const EXCLUDED_DST_CRATE_PREFIX: &str = "crates/wrela-dst/src/";
pub const EXCLUDED_OBS_CRATE_PREFIX: &str = "crates/wrela-obs/src/";
pub const EXCLUDED_LEAN_TARGETS_PREFIX: &str = "lean/targets/";
pub const EXCLUDED_LEAN_CI_PREFIX: &str = "lean/ci/";
pub const EXCLUDED_NON_TCB_PREFIXES: &[&str] = &[
    EXCLUDED_SERVE_CRATE_PREFIX,
    EXCLUDED_DST_CRATE_PREFIX,
    EXCLUDED_OBS_CRATE_PREFIX,
    EXCLUDED_LEAN_TARGETS_PREFIX,
    EXCLUDED_LEAN_CI_PREFIX,
    "crates/wrela-spec/tests/",
    "crates/wrela-gate/tests/",
    "crates/wrela-serve/tests/",
    "crates/wrela-dst/tests/",
    "crates/wrela-obs/tests/",
    "crates/wrela-cli/tests/",
];

const WORKSPACE_CRATES: &[&str] = &[
    "crates/wrela-spec",
    "crates/wrela-gate",
    "crates/wrela-serve",
    "crates/wrela-dst",
    "crates/wrela-obs",
    "crates/wrela-cli",
];

/// Shadowing build/toolchain configuration files that could silently override tracked
/// `lakefile.toml`, `.cargo/config.toml`, or host Rust toolchain selection if present at
/// repository root. Any presence (file, directory, or symlink) fails closed.
pub const SHADOWING_CONFIG_FILES: &[&str] = &[
    "lakefile.lean",
    ".cargo/config",
    "rust-toolchain",
    "rust-toolchain.toml",
];

/// Returns `true` when `rel_path` (normalized with forward slashes relative to
/// repository root) is explicitly excluded from the audited Tier 0A `CoreKernelId`.
///
/// Tightened: NEVER performs wildcard `/tests/` substring exclusions under `src/` or `lean/core/`;
/// only exact top-level `crates/<crate>/tests/` integration test directories and explicitly
/// documented non-TCB paths/prefixes are excluded.
pub fn is_excluded_non_tcb_path(rel_path: &str) -> bool {
    if FIXED_TCB_FILES.contains(&rel_path) {
        return false;
    }
    EXCLUDED_NON_TCB_PATHS.contains(&rel_path)
        || EXCLUDED_NON_TCB_PREFIXES.iter().any(|prefix| {
            rel_path.starts_with(prefix) || rel_path == prefix.trim_end_matches('/')
        })
}

/// Branded digest identifying the exact audited Tier 0A Wrela admission core (`WrelaCore` + Tier 0 Rust).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CoreKernelId(pub Digest);

impl CoreKernelId {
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

impl fmt::Display for CoreKernelId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for CoreKernelId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CoreKernelId({})", self.0.to_hex())
    }
}

impl FromStr for CoreKernelId {
    type Err = DigestParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_hex(s)
    }
}

/// Branded digest identifying the exact sorted transitive `WrelaTargets` `.lean` cone imported
/// by a proof receipt (`TargetConeId::empty()` for pure RV64IM / `WrelaCore`-only proofs).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TargetConeId(pub Digest);

impl TargetConeId {
    pub const fn new(digest: Digest) -> Self {
        Self(digest)
    }

    /// Canonical domain-separated empty target cone digest for pure `WrelaCore` proofs.
    pub fn empty() -> Self {
        let mut hasher = Hasher::new();
        hasher.update_domain(TARGET_CONE_DOMAIN);
        hasher.update(&0u64.to_le_bytes());
        Self(hasher.finalize())
    }

    pub fn is_empty(self) -> bool {
        self == Self::empty()
    }

    pub fn to_hex(self) -> String {
        self.0.to_hex()
    }

    pub fn from_hex(hex: &str) -> Result<Self, DigestParseError> {
        Digest::from_hex(hex).map(Self)
    }
}

impl fmt::Display for TargetConeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for TargetConeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TargetConeId({})", self.0.to_hex())
    }
}

impl FromStr for TargetConeId {
    type Err = DigestParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_hex(s)
    }
}

/// Branded digest identifying the separate Tier 1 execution runtime (`crates/wrela-serve`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuntimeId(pub Digest);

impl RuntimeId {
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

impl fmt::Display for RuntimeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for RuntimeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RuntimeId({})", self.0.to_hex())
    }
}

impl FromStr for RuntimeId {
    type Err = DigestParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_hex(s)
    }
}

/// One audited file included in a `CoreKernelId`, `TargetConeId`, or `RuntimeId` manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TcbFileEntry {
    pub rel_path: String,
    pub sha256: Digest,
    pub bytes: usize,
}

/// Complete computed Tier 0A core kernel identity together with its sorted audited file manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreKernelIdentity {
    pub core_kernel_id: CoreKernelId,
    pub files: Vec<TcbFileEntry>,
}

/// Complete computed Tier 0B target cone identity together with its sorted transitive
/// `WrelaTargets` modules and audited file manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetConeIdentity {
    pub target_cone_id: TargetConeId,
    pub modules: Vec<String>,
    pub files: Vec<TcbFileEntry>,
}

/// Complete computed Tier 1 execution runtime identity together with its sorted file manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeIdentity {
    pub runtime_id: RuntimeId,
    pub files: Vec<TcbFileEntry>,
}

/// Error returned while computing `CoreKernelId`, `TargetConeId`, or `RuntimeId`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KernelIdError {
    MissingTcbFile { rel_path: String, full_path: PathBuf },
    EmptyCrateSrc { rel_dir: String },
    UnexpectedBuildScript { rel_path: String, full_path: PathBuf },
    ShadowingConfigRejected { rel_path: String, full_path: PathBuf },
    SymlinkRejected { rel_path: String, full_path: PathBuf },
    InvalidTargetModule { module: String, reason: String },
    PathTraversalRejected { rel_path: String, full_path: PathBuf },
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
            Self::UnexpectedBuildScript {
                rel_path,
                full_path,
            } => write!(
                f,
                "unexpected Cargo build script '{rel_path}' at {} (build.rs scripts are forbidden in audited workspace crates)",
                full_path.display()
            ),
            Self::ShadowingConfigRejected {
                rel_path,
                full_path,
            } => write!(
                f,
                "shadowing build/toolchain config '{rel_path}' at {} is forbidden (would shadow tracked config)",
                full_path.display()
            ),
            Self::SymlinkRejected {
                rel_path,
                full_path,
            } => write!(
                f,
                "refusing symlink in TCB path '{rel_path}' at {}",
                full_path.display()
            ),
            Self::InvalidTargetModule { module, reason } => {
                write!(f, "invalid WrelaTargets module '{module}': {reason}")
            }
            Self::PathTraversalRejected {
                rel_path,
                full_path,
            } => write!(
                f,
                "path traversal rejected for '{rel_path}' ({})",
                full_path.display()
            ),
            Self::Io { path, message } => {
                write!(f, "I/O error reading TCB path {}: {message}", path.display())
            }
        }
    }
}

impl std::error::Error for KernelIdError {}

fn validate_rel_components(rel_path: &str) -> Result<Vec<&str>, KernelIdError> {
    if rel_path.is_empty() || rel_path.starts_with('/') || rel_path.contains('\\') {
        return Err(KernelIdError::PathTraversalRejected {
            rel_path: rel_path.to_string(),
            full_path: PathBuf::from(rel_path),
        });
    }
    let mut parts = Vec::new();
    for seg in rel_path.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(KernelIdError::PathTraversalRejected {
                rel_path: rel_path.to_string(),
                full_path: PathBuf::from(rel_path),
            });
        }
        parts.push(seg);
    }
    Ok(parts)
}

/// Verifies via `fs::symlink_metadata` that NO path component from `repo_root` down to
/// `rel_path` is a symlink, and that the final entry is a regular file (when `!expect_dir`)
/// or regular directory (when `expect_dir`).
fn verify_no_symlink_components(
    repo_root: &Path,
    rel_path: &str,
    expect_dir: bool,
    verified_dirs: &mut BTreeSet<PathBuf>,
) -> Result<PathBuf, KernelIdError> {
    let parts = validate_rel_components(rel_path)?;
    let mut cur = repo_root.to_path_buf();
    let last_idx = parts.len() - 1;

    for (idx, seg) in parts.iter().enumerate() {
        cur.push(seg);
        let is_last = idx == last_idx;
        if !is_last && verified_dirs.contains(&cur) {
            continue;
        }
        let meta = match fs::symlink_metadata(&cur) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Err(KernelIdError::MissingTcbFile {
                    rel_path: rel_path.to_string(),
                    full_path: cur,
                });
            }
            Err(e) => {
                return Err(KernelIdError::Io {
                    path: cur,
                    message: e.to_string(),
                });
            }
        };
        let ft = meta.file_type();
        if ft.is_symlink() {
            return Err(KernelIdError::SymlinkRejected {
                rel_path: rel_path.to_string(),
                full_path: cur,
            });
        }
        if is_last {
            if expect_dir {
                if !ft.is_dir() {
                    return Err(KernelIdError::MissingTcbFile {
                        rel_path: rel_path.to_string(),
                        full_path: cur,
                    });
                }
                verified_dirs.insert(cur.clone());
            } else if !ft.is_file() {
                return Err(KernelIdError::MissingTcbFile {
                    rel_path: rel_path.to_string(),
                    full_path: cur,
                });
            }
        } else {
            if !ft.is_dir() {
                return Err(KernelIdError::MissingTcbFile {
                    rel_path: rel_path.to_string(),
                    full_path: cur,
                });
            }
            verified_dirs.insert(cur.clone());
        }
    }
    Ok(cur)
}

fn read_verified_tcb_file(
    repo_root: &Path,
    rel_path: &str,
    verified_dirs: &mut BTreeSet<PathBuf>,
) -> Result<(PathBuf, Vec<u8>), KernelIdError> {
    let full_path = verify_no_symlink_components(repo_root, rel_path, false, verified_dirs)?;
    let bytes = fs::read(&full_path).map_err(|e| KernelIdError::Io {
        path: full_path.clone(),
        message: e.to_string(),
    })?;
    Ok((full_path, bytes))
}

/// Rejects any shadowing build or toolchain config file (`lakefile.lean`, `.cargo/config`,
/// `rust-toolchain`, `rust-toolchain.toml`) at `repo_root` via `fs::symlink_metadata`.
pub fn reject_shadowing_configs(repo_root: &Path) -> Result<(), KernelIdError> {
    for &rel in SHADOWING_CONFIG_FILES {
        let full = repo_root.join(rel);
        if fs::symlink_metadata(&full).is_ok() {
            return Err(KernelIdError::ShadowingConfigRejected {
                rel_path: rel.to_string(),
                full_path: full,
            });
        }
    }
    Ok(())
}

/// Rejects any stray `build.rs` script under workspace crate roots (`crates/`, `tcb/`, `runtime/`,
/// `tooling/`) using `fs::symlink_metadata` (zero symlink trust; fail closed so unhashed
/// build-time codegen cannot alter the `wrela` binary without changing `core_kernel_id`).
fn reject_unexpected_build_scripts(repo_root: &Path) -> Result<(), KernelIdError> {
    for &crate_rel in WORKSPACE_CRATES {
        let rel = format!("{crate_rel}/build.rs");
        let full = repo_root.join(&rel);
        if fs::symlink_metadata(&full).is_ok() {
            return Err(KernelIdError::UnexpectedBuildScript {
                rel_path: rel,
                full_path: full,
            });
        }
    }

    for tree in ["crates", "tcb", "runtime", "tooling"] {
        let tree_dir = repo_root.join(tree);
        let Ok(tree_meta) = fs::symlink_metadata(&tree_dir) else {
            continue;
        };
        if tree_meta.file_type().is_symlink() {
            return Err(KernelIdError::SymlinkRejected {
                rel_path: tree.to_string(),
                full_path: tree_dir,
            });
        }
        if !tree_meta.file_type().is_dir() {
            continue;
        }
        let entries = fs::read_dir(&tree_dir).map_err(|e| KernelIdError::Io {
            path: tree_dir.clone(),
            message: e.to_string(),
        })?;
        for entry_res in entries {
            let entry = entry_res.map_err(|e| KernelIdError::Io {
                path: tree_dir.clone(),
                message: e.to_string(),
            })?;
            let p = entry.path();
            let name = entry.file_name().to_string_lossy().into_owned();
            let meta = fs::symlink_metadata(&p).map_err(|e| KernelIdError::Io {
                path: p.clone(),
                message: e.to_string(),
            })?;
            if meta.file_type().is_symlink() {
                if name == "build.rs" {
                    return Err(KernelIdError::UnexpectedBuildScript {
                        rel_path: format!("{tree}/build.rs"),
                        full_path: p,
                    });
                }
                return Err(KernelIdError::SymlinkRejected {
                    rel_path: format!("{tree}/{name}"),
                    full_path: p,
                });
            }
            if meta.file_type().is_dir() {
                let build_rs = p.join("build.rs");
                if fs::symlink_metadata(&build_rs).is_ok() {
                    return Err(KernelIdError::UnexpectedBuildScript {
                        rel_path: format!("{tree}/{name}/build.rs"),
                        full_path: build_rs,
                    });
                }
            } else if name == "build.rs" {
                return Err(KernelIdError::UnexpectedBuildScript {
                    rel_path: format!("{tree}/build.rs"),
                    full_path: p,
                });
            }
        }
    }
    Ok(())
}

/// Validates a `WrelaTargets.*` module name and maps it to its repository-relative `.lean`
/// source path under `lean/targets/`. Rejects non-`WrelaTargets` prefixes, malformed segments,
/// empty segments, path separators, and traversal characters.
pub fn validate_target_module_name(mod_name: &str) -> Result<String, KernelIdError> {
    if !mod_name.starts_with("WrelaTargets.") {
        return Err(KernelIdError::InvalidTargetModule {
            module: mod_name.to_string(),
            reason: "target module must start with 'WrelaTargets.'".to_string(),
        });
    }
    let rest = &mod_name["WrelaTargets.".len()..];
    if rest.is_empty() {
        return Err(KernelIdError::InvalidTargetModule {
            module: mod_name.to_string(),
            reason: "empty module path after 'WrelaTargets.'".to_string(),
        });
    }
    for seg in mod_name.split('.') {
        if seg.is_empty()
            || !seg.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
            || !seg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return Err(KernelIdError::InvalidTargetModule {
                module: mod_name.to_string(),
                reason: format!("invalid Lean identifier segment '{seg}'"),
            });
        }
    }
    Ok(format!("lean/targets/{}.lean", mod_name.replace('.', "/")))
}

/// One `import` statement parsed from a Lean 4 module header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedLeanImport {
    /// Canonical dot-separated module name with any French guillemet delimiters (`«...»`) unwrapped.
    pub module: String,
    /// `true` iff any segment of the imported module identifier used guillemet quoting (`«...»`).
    pub has_guillemet: bool,
}

fn is_lean_ident_start(ch: char) -> bool {
    ch.is_alphabetic() || ch == '_'
}

fn is_lean_ident_continue(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '\''
}

fn skip_lean_ws_and_comments(src: &str, mut i: usize) -> Result<usize, KernelIdError> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    while i < len {
        // Line comment `-- ... \n`
        if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Arbitrarily nested block comment `/- ... -/` (also covers `/--` and `/-!`)
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            let mut depth = 1usize;
            i += 2;
            while i < len && depth > 0 {
                if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    let ch = src[i..].chars().next().unwrap();
                    i += ch.len_utf8();
                }
            }
            if depth > 0 {
                return Err(KernelIdError::InvalidTargetModule {
                    module: "<header>".to_string(),
                    reason: "unclosed Lean block comment in module header".to_string(),
                });
            }
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        break;
    }
    Ok(i)
}

/// Reads one Lean 4 dotted identifier / keyword token (supporting unquoted and `«...»`
/// guillemet-quoted segments) starting at `start`. Returns `Ok(None)` when `src[start..]`
/// does not begin with an identifier/keyword token.
fn read_lean_header_ident(
    src: &str,
    start: usize,
) -> Result<Option<(String, bool, usize)>, KernelIdError> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    if start >= len {
        return Ok(None);
    }
    let first_ch = src[start..].chars().next().unwrap();
    if first_ch != '«' && !is_lean_ident_start(first_ch) {
        return Ok(None);
    }

    let mut out = String::new();
    let mut has_guillemet = false;
    let mut i = start;

    loop {
        if src[i..].starts_with('«') {
            has_guillemet = true;
            let open_len = '«'.len_utf8();
            let rest = &src[i + open_len..];
            let Some(close_rel) = rest.find('»') else {
                return Err(KernelIdError::InvalidTargetModule {
                    module: src[start..].chars().take(48).collect(),
                    reason: "unclosed Lean guillemet identifier in module header".to_string(),
                });
            };
            out.push_str(&rest[..close_rel]);
            i += open_len + close_rel + '»'.len_utf8();
        } else if let Some(ch) = src[i..].chars().next()
            && is_lean_ident_continue(ch)
        {
            while i < len {
                let c = src[i..].chars().next().unwrap();
                if is_lean_ident_continue(c) {
                    out.push(c);
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
        } else {
            return Err(KernelIdError::InvalidTargetModule {
                module: out,
                reason: "empty or malformed segment after '.' in Lean module header".to_string(),
            });
        }

        if i < len && bytes[i] == b'.' {
            let after_dot = i + 1;
            if after_dot < len {
                let next_ch = src[after_dot..].chars().next().unwrap();
                if next_ch == '«' || is_lean_ident_continue(next_ch) {
                    out.push('.');
                    i = after_dot;
                    continue;
                }
            }
        }
        break;
    }

    Ok(Some((out, has_guillemet, i)))
}

fn is_lean_import_boundary(src: &str, pos: usize) -> bool {
    if pos >= src.len() {
        return true;
    }
    let rest = &src[pos..];
    if rest.starts_with("--") || rest.starts_with("/-") {
        return true;
    }
    rest.chars().next().is_some_and(char::is_whitespace)
}

/// Token-level Lean 4 module header import parser.
///
/// Accurately lexes:
/// - `-- ...` line comments and arbitrarily nested `/- ... -/` block comments
/// - Multi-line `import\n  Module.Name` and multiple `import` statements on one line
/// - Comments between `import` and the module name (`import -- c\n Mod`, `import /- c -/ Mod`)
/// - Lean 4 header keywords and modifiers (`module`, `prelude`, `public`, `private`, `meta`, `all`)
/// - French guillemet identifiers (`«WrelaTargets».Isa.Simt`, `WrelaTargets.«Isa».Simt`,
///   `«WrelaCI».DiffRunner`), unwrapping every segment and flagging `has_guillemet = true`
///
/// Fails closed on unclosed block comments, unclosed guillemets, unexpected characters attached
/// to an imported module name (e.g. `?`, `!`, or Unicode letter-like symbols), or malformed
/// `import` syntax so subsequent `import` lines can never be silently dropped.
pub fn parse_lean_header_imports(src: &str) -> Result<Vec<ParsedLeanImport>, KernelIdError> {
    let src = src.strip_prefix('\u{FEFF}').unwrap_or(src);
    let len = src.len();
    let mut i = 0usize;
    let mut imports = Vec::new();

    loop {
        i = skip_lean_ws_and_comments(src, i)?;
        if i >= len {
            break;
        }
        let Some((tok, tok_guil, next_i)) = read_lean_header_ident(src, i)? else {
            break;
        };
        if !tok_guil
            && matches!(
                tok.as_str(),
                "module" | "prelude" | "public" | "private" | "meta"
            )
            && is_lean_import_boundary(src, next_i)
        {
            i = next_i;
            continue;
        }
        if !tok_guil && tok == "import" {
            i = next_i;
            loop {
                i = skip_lean_ws_and_comments(src, i)?;
                let Some((mod_tok, mod_guil, mod_next)) = read_lean_header_ident(src, i)? else {
                    return Err(KernelIdError::InvalidTargetModule {
                        module: "<missing>".to_string(),
                        reason: "expected module name after 'import' in Lean header".to_string(),
                    });
                };
                if !mod_guil && matches!(mod_tok.as_str(), "all" | "public" | "private" | "meta") {
                    if !is_lean_import_boundary(src, mod_next) {
                        let bad = src[mod_next..].chars().next().unwrap_or('\0');
                        return Err(KernelIdError::InvalidTargetModule {
                            module: format!("{mod_tok}{bad}"),
                            reason: format!(
                                "unexpected character '{bad}' immediately following Lean import modifier '{mod_tok}'"
                            ),
                        });
                    }
                    i = mod_next;
                    continue;
                }
                if mod_next < len && src.as_bytes()[mod_next] == b'.' {
                    return Err(KernelIdError::InvalidTargetModule {
                        module: format!("{mod_tok}."),
                        reason: "malformed trailing '.' in Lean import module name".to_string(),
                    });
                }
                if !is_lean_import_boundary(src, mod_next) {
                    let bad = src[mod_next..].chars().next().unwrap_or('\0');
                    return Err(KernelIdError::InvalidTargetModule {
                        module: format!("{mod_tok}{bad}"),
                        reason: format!(
                            "unexpected character '{bad}' immediately following Lean import module name '{mod_tok}'"
                        ),
                    });
                }
                imports.push(ParsedLeanImport {
                    module: mod_tok,
                    has_guillemet: mod_guil,
                });
                i = mod_next;
                break;
            }
            continue;
        }
        // First non-header declaration/command token reached.
        break;
    }

    Ok(imports)
}

fn is_wrela_namespace_module(mod_name: &str) -> bool {
    mod_name == "WrelaCore"
        || mod_name.starts_with("WrelaCore.")
        || mod_name == "WrelaTargets"
        || mod_name.starts_with("WrelaTargets.")
        || mod_name == "WrelaCI"
        || mod_name.starts_with("WrelaCI.")
}

/// Parses Lean 4 module header imports strictly, failing closed on:
/// - malformed header syntax (unclosed comments/guillemets, missing module name),
/// - any guillemet-obfuscated import (`«...»`), and
/// - any forbidden `WrelaCI` / `WrelaCI.*` import.
///
/// Returns all imported `WrelaCore*` and `WrelaTargets*` module names in source order.
pub fn parse_wrela_lean_imports_strict(src: &str) -> Result<Vec<String>, KernelIdError> {
    let parsed = parse_lean_header_imports(src)?;
    let mut out = Vec::new();
    for imp in parsed {
        if imp.module == "WrelaCI" || imp.module.starts_with("WrelaCI.") {
            return Err(KernelIdError::InvalidTargetModule {
                module: imp.module,
                reason: "Tier 2B WrelaCI modules may never be imported by proofs".to_string(),
            });
        }
        if imp.has_guillemet {
            return Err(KernelIdError::InvalidTargetModule {
                module: imp.module,
                reason: "guillemet-obfuscated Lean module imports («...») are forbidden"
                    .to_string(),
            });
        }
        if is_wrela_namespace_module(&imp.module) {
            out.push(imp.module);
        }
    }
    Ok(out)
}

/// Token-level parser returning all imported `WrelaCore*`, `WrelaTargets*`, and `WrelaCI*`
/// module names (with any `«...»` guillemets unwrapped) in source order.
pub fn parse_wrela_lean_imports(src: &str) -> Vec<String> {
    match parse_lean_header_imports(src) {
        Ok(parsed) => parsed
            .into_iter()
            .filter(|imp| is_wrela_namespace_module(&imp.module))
            .map(|imp| imp.module)
            .collect(),
        Err(_) => Vec::new(),
    }
}

/// Collects sorted, deduplicated `WrelaTargets.*` imports referenced by `challenge_lean`,
/// optional `solution_lean`, and any extra Lean sources (e.g. mounted stdlib sources).
///
/// Fails closed if any source has malformed header syntax, uses guillemet-obfuscated imports,
/// imports `WrelaCI` / `WrelaCI.*`, or imports bare `WrelaTargets`.
pub fn collect_target_imports_from_sources(
    challenge_lean: &str,
    solution_lean: Option<&str>,
) -> Result<Vec<String>, KernelIdError> {
    let mut set: BTreeSet<String> = BTreeSet::new();
    for src in std::iter::once(challenge_lean).chain(solution_lean) {
        for imp in parse_wrela_lean_imports_strict(src)? {
            if imp == "WrelaTargets" || imp.starts_with("WrelaTargets.") {
                let _ = validate_target_module_name(&imp)?;
                set.insert(imp);
            }
        }
    }
    Ok(set.into_iter().collect())
}

fn hash_file_entries(domain: &str, entries: &[TcbFileEntry]) -> Digest {
    let mut hasher = Hasher::new();
    hasher.update_domain(domain);
    hasher.update(&(entries.len() as u64).to_le_bytes());
    for entry in entries {
        hasher.update_len_prefixed(entry.rel_path.as_bytes());
        hasher.update(&(entry.bytes as u64).to_le_bytes());
        hasher.update(entry.sha256.as_bytes());
    }
    hasher.finalize()
}

/// Computes the domain-separated SHA-256 `CoreKernelId` (`wrela.kernel_id.v4`) over the exact
/// audited Tier 0A Git TCB file set relative to `repo_root`:
/// - `FIXED_TCB_FILES`
/// - `lean/core/WrelaCore/**/*.lean` (strictly excluding `lean/targets/` and `lean/ci/`)
/// - Tier 0 Rust (`crates/wrela-spec/src`, `crates/wrela-gate/src` excluding `policy.rs`,
///   `procgen.rs`, `intent.rs`, and `crates/wrela-cli/src` excluding `cmd_intent.rs`),
///   strictly excluding `crates/wrela-serve/src/`.
///
/// Fails closed if any required TCB file is missing, any symlink is encountered, or any
/// unexpected `build.rs` exists under workspace crate directories.
pub fn compute_core_kernel_identity(repo_root: &Path) -> Result<CoreKernelIdentity, KernelIdError> {
    reject_shadowing_configs(repo_root)?;
    reject_unexpected_build_scripts(repo_root)?;

    let mut verified_dirs = BTreeSet::new();
    let mut rel_paths: Vec<String> = FIXED_TCB_FILES.iter().map(|s| (*s).to_string()).collect();

    collect_ext_files(
        repo_root,
        "lean/core/WrelaCore",
        ".lean",
        &mut rel_paths,
        &mut verified_dirs,
    )?;
    collect_ext_files(
        repo_root,
        "crates/wrela-spec/src",
        ".rs",
        &mut rel_paths,
        &mut verified_dirs,
    )?;
    collect_ext_files(
        repo_root,
        "crates/wrela-gate/src",
        ".rs",
        &mut rel_paths,
        &mut verified_dirs,
    )?;
    collect_ext_files(
        repo_root,
        "crates/wrela-cli/src",
        ".rs",
        &mut rel_paths,
        &mut verified_dirs,
    )?;

    rel_paths.sort();
    rel_paths.dedup();

    let mut files = Vec::with_capacity(rel_paths.len());
    for rel_path in rel_paths {
        let (_, bytes) = read_verified_tcb_file(repo_root, &rel_path, &mut verified_dirs)?;
        let file_digest = sha256(&bytes);
        files.push(TcbFileEntry {
            rel_path,
            sha256: file_digest,
            bytes: bytes.len(),
        });
    }

    let digest = hash_file_entries(KERNEL_ID_DOMAIN, &files);
    Ok(CoreKernelIdentity {
        core_kernel_id: CoreKernelId::new(digest),
        files,
    })
}

/// Convenience helper returning only the computed `CoreKernelId`.
pub fn core_kernel_identity_digest(repo_root: &Path) -> Result<CoreKernelId, KernelIdError> {
    compute_core_kernel_identity(repo_root).map(|id| id.core_kernel_id)
}

/// Computes the deterministic domain-separated `TargetConeId` (`wrela.target_cone.v1`) over
/// the exact sorted transitive `WrelaTargets` `.lean` closure rooted at `root_target_modules`.
///
/// Pure RV64IM / `WrelaCore`-only proofs (`root_target_modules.is_empty()`) return
/// `TargetConeId::empty()` without touching `lean/targets/`.
///
/// Rejects symlinks, invalid module names, `WrelaCI` imports, and path traversal outside
/// `<repo_root>/lean/targets/`.
pub fn compute_target_cone_identity(
    repo_root: &Path,
    root_target_modules: &[String],
) -> Result<TargetConeIdentity, KernelIdError> {
    if root_target_modules.is_empty() {
        return Ok(TargetConeIdentity {
            target_cone_id: TargetConeId::empty(),
            modules: Vec::new(),
            files: Vec::new(),
        });
    }

    let mut verified_dirs = BTreeSet::new();
    let targets_root =
        verify_no_symlink_components(repo_root, "lean/targets", true, &mut verified_dirs)?;
    let canon_targets_root = fs::canonicalize(&targets_root).map_err(|e| KernelIdError::Io {
        path: targets_root.clone(),
        message: e.to_string(),
    })?;

    let mut visited_mods: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    for raw_mod in root_target_modules {
        let _ = validate_target_module_name(raw_mod)?;
        if visited_mods.insert(raw_mod.clone()) {
            queue.push_back(raw_mod.clone());
        }
    }

    let mut files_by_rel: BTreeMap<String, TcbFileEntry> = BTreeMap::new();
    while let Some(mod_name) = queue.pop_front() {
        let rel_path = validate_target_module_name(&mod_name)?;
        let (full_path, bytes) = read_verified_tcb_file(repo_root, &rel_path, &mut verified_dirs)?;
        let canon_full = fs::canonicalize(&full_path).map_err(|e| KernelIdError::Io {
            path: full_path.clone(),
            message: e.to_string(),
        })?;
        if !canon_full.starts_with(&canon_targets_root) {
            return Err(KernelIdError::PathTraversalRejected {
                rel_path,
                full_path,
            });
        }

        let src = std::str::from_utf8(&bytes).map_err(|e| KernelIdError::Io {
            path: full_path,
            message: format!("non-UTF-8 WrelaTargets source: {e}"),
        })?;
        for imp in parse_wrela_lean_imports_strict(src)? {
            if imp == "WrelaTargets" || imp.starts_with("WrelaTargets.") {
                let _ = validate_target_module_name(&imp)?;
                if visited_mods.insert(imp.clone()) {
                    queue.push_back(imp);
                }
            }
        }

        let file_digest = sha256(&bytes);
        files_by_rel.insert(
            rel_path.clone(),
            TcbFileEntry {
                rel_path,
                sha256: file_digest,
                bytes: bytes.len(),
            },
        );
    }

    let modules: Vec<String> = visited_mods.into_iter().collect();
    let files: Vec<TcbFileEntry> = files_by_rel.into_values().collect();
    let digest = hash_file_entries(TARGET_CONE_DOMAIN, &files);

    Ok(TargetConeIdentity {
        target_cone_id: TargetConeId::new(digest),
        modules,
        files,
    })
}

/// Convenience helper returning only the computed `TargetConeId`.
pub fn target_cone_identity_digest(
    repo_root: &Path,
    root_target_modules: &[String],
) -> Result<TargetConeId, KernelIdError> {
    compute_target_cone_identity(repo_root, root_target_modules).map(|id| id.target_cone_id)
}

/// Computes the transitive `TargetConeIdentity` directly from `Challenge.lean` and optional
/// `Solution.lean` source text.
pub fn compute_target_cone_from_sources(
    repo_root: &Path,
    challenge_lean: &str,
    solution_lean: Option<&str>,
) -> Result<TargetConeIdentity, KernelIdError> {
    let root_mods = collect_target_imports_from_sources(challenge_lean, solution_lean)?;
    compute_target_cone_identity(repo_root, &root_mods)
}

/// Computes the separate Tier 1 execution runtime identity digest (`wrela.runtime_id.v1`) over
/// `crates/wrela-serve/Cargo.toml` and `crates/wrela-serve/src/**/*.rs`.
///
/// Completely decoupled from `CoreKernelId` so editing telemetry, shadow runners, or adapters in
/// `crates/wrela-serve/src/` never invalidates `.cas/` admission proofs.
pub fn compute_runtime_identity(repo_root: &Path) -> Result<RuntimeIdentity, KernelIdError> {
    reject_shadowing_configs(repo_root)?;
    let build_rs = repo_root.join("crates/wrela-serve/build.rs");
    if fs::symlink_metadata(&build_rs).is_ok() {
        return Err(KernelIdError::UnexpectedBuildScript {
            rel_path: "crates/wrela-serve/build.rs".to_string(),
            full_path: build_rs,
        });
    }

    let mut verified_dirs = BTreeSet::new();
    let mut rel_paths = vec!["crates/wrela-serve/Cargo.toml".to_string()];
    collect_ext_files_unfiltered(
        repo_root,
        "crates/wrela-serve/src",
        ".rs",
        &mut rel_paths,
        &mut verified_dirs,
    )?;

    rel_paths.sort();
    rel_paths.dedup();

    let mut files = Vec::with_capacity(rel_paths.len());
    for rel_path in rel_paths {
        let (_, bytes) = read_verified_tcb_file(repo_root, &rel_path, &mut verified_dirs)?;
        let file_digest = sha256(&bytes);
        files.push(TcbFileEntry {
            rel_path,
            sha256: file_digest,
            bytes: bytes.len(),
        });
    }

    let digest = hash_file_entries(RUNTIME_ID_DOMAIN, &files);
    Ok(RuntimeIdentity {
        runtime_id: RuntimeId::new(digest),
        files,
    })
}

/// Convenience helper returning only the computed Tier 1 `RuntimeId`.
pub fn runtime_identity_digest(repo_root: &Path) -> Result<RuntimeId, KernelIdError> {
    compute_runtime_identity(repo_root).map(|id| id.runtime_id)
}

fn collect_ext_files(
    repo_root: &Path,
    rel_dir: &str,
    ext: &str,
    out: &mut Vec<String>,
    verified_dirs: &mut BTreeSet<PathBuf>,
) -> Result<(), KernelIdError> {
    let dir_path = verify_no_symlink_components(repo_root, rel_dir, true, verified_dirs)?;
    let before = out.len();
    walk_ext_dir(&dir_path, rel_dir, ext, true, out)?;
    if out.len() == before {
        return Err(KernelIdError::EmptyCrateSrc {
            rel_dir: rel_dir.to_string(),
        });
    }
    Ok(())
}

fn collect_ext_files_unfiltered(
    repo_root: &Path,
    rel_dir: &str,
    ext: &str,
    out: &mut Vec<String>,
    verified_dirs: &mut BTreeSet<PathBuf>,
) -> Result<(), KernelIdError> {
    let dir_path = verify_no_symlink_components(repo_root, rel_dir, true, verified_dirs)?;
    let before = out.len();
    walk_ext_dir(&dir_path, rel_dir, ext, false, out)?;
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
    apply_exclusions: bool,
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
        let meta = fs::symlink_metadata(&path).map_err(|e| KernelIdError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        let ft = meta.file_type();
        if ft.is_symlink() {
            return Err(KernelIdError::SymlinkRejected {
                rel_path: rel,
                full_path: path,
            });
        }
        if ft.is_dir() {
            let dir_rel_slash = format!("{rel}/");
            if apply_exclusions && is_excluded_non_tcb_path(&dir_rel_slash) {
                continue;
            }
            walk_ext_dir(&path, &rel, ext, apply_exclusions, out)?;
        } else if ft.is_file() && name.ends_with(ext) {
            if apply_exclusions && is_excluded_non_tcb_path(&rel) {
                continue;
            }
            out.push(rel);
        }
    }
    Ok(())
}
