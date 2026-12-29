//! Cone-scoped Tier 0A `CoreKernelId` (`wrela.kernel_id`), per-receipt Tier 0B
//! `TargetConeId` (`wrela.target_cone`), and separate Tier 1 `RuntimeId` (`wrela.runtime_id`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::{fmt, fs};

use crate::sha256::{Digest, DigestParseError, Hasher, sha256};

pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id";
pub const TARGET_CONE_DOMAIN: &str = "wrela.target_cone";
pub const RUNTIME_ID_DOMAIN: &str = "wrela.runtime_id";
pub const FIXED_TCB_FILES: &[&str] = &[
    ".cargo/config.toml",
    "Cargo.lock",
    "Cargo.toml",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "lean/core/WrelaCore.lean",
    "lean/core/WrelaCore/Core/ResidentDelta.lean",
    "lean/core/WrelaCore/TargetMachine.lean",
    "runtime/wrela-serve-core/Cargo.toml",
    "tcb/wrela-admit/Cargo.toml",
    "tooling/wrela-cli/Cargo.toml",
    "tooling/wrela-dst/Cargo.toml",
    "tooling/wrela-obs/Cargo.toml",
    "tooling/wrela-policy/Cargo.toml",
    "tooling/wrela-sidecars/Cargo.toml",
    "tooling/wrela-spec/Cargo.toml",
    "wrela/GRAMMAR.md",
    "wrela/defaults.wrela",
];
pub const EXCLUDED_POLICY_PATH: &str = "tooling/wrela-policy/src/policy.rs";
pub const EXCLUDED_PROCGEN_PATH: &str = "tooling/wrela-policy/src/procgen.rs";
pub const EXCLUDED_INTENT_PATH: &str = "tooling/wrela-policy/src/intent.rs";
pub const EXCLUDED_CLI_INTENT_PATH: &str = "tooling/wrela-cli/src/cmd_intent.rs";
pub const EXCLUDED_DIFF_RUNNER_PATH: &str = "lean/ci/WrelaCI/DiffRunner.lean";
pub const EXCLUDED_NON_TCB_PATHS: &[&str] = &[
    EXCLUDED_POLICY_PATH,
    EXCLUDED_PROCGEN_PATH,
    EXCLUDED_INTENT_PATH,
    EXCLUDED_CLI_INTENT_PATH,
    EXCLUDED_DIFF_RUNNER_PATH,
];
pub const EXCLUDED_SERVE_CRATE_PREFIX: &str = "runtime/wrela-serve-core/src/";
pub const EXCLUDED_SIDECARS_CRATE_PREFIX: &str = "tooling/wrela-sidecars/src/";
pub const EXCLUDED_SPEC_CRATE_PREFIX: &str = "tooling/wrela-spec/src/";
pub const EXCLUDED_CLI_CRATE_PREFIX: &str = "tooling/wrela-cli/src/";
pub const EXCLUDED_POLICY_CRATE_PREFIX: &str = "tooling/wrela-policy/src/";
pub const EXCLUDED_DST_CRATE_PREFIX: &str = "tooling/wrela-dst/src/";
pub const EXCLUDED_OBS_CRATE_PREFIX: &str = "tooling/wrela-obs/src/";
pub const EXCLUDED_LEAN_TARGETS_PREFIX: &str = "lean/targets/";
pub const EXCLUDED_LEAN_CI_PREFIX: &str = "lean/ci/";
pub const EXCLUDED_NON_TCB_PREFIXES: &[&str] = &[
    EXCLUDED_SERVE_CRATE_PREFIX,
    EXCLUDED_SIDECARS_CRATE_PREFIX,
    EXCLUDED_SPEC_CRATE_PREFIX,
    EXCLUDED_CLI_CRATE_PREFIX,
    EXCLUDED_POLICY_CRATE_PREFIX,
    EXCLUDED_DST_CRATE_PREFIX,
    EXCLUDED_OBS_CRATE_PREFIX,
    EXCLUDED_LEAN_TARGETS_PREFIX,
    EXCLUDED_LEAN_CI_PREFIX,
    "tcb/wrela-admit/tests/",
    "runtime/wrela-serve-core/tests/",
    "tooling/wrela-sidecars/tests/",
    "tooling/wrela-spec/tests/",
    "tooling/wrela-policy/tests/",
    "tooling/wrela-dst/tests/",
    "tooling/wrela-obs/tests/",
    "tooling/wrela-cli/tests/",
];
const WORKSPACE_CRATES: &[&str] = &[
    "tcb/wrela-admit",
    "runtime/wrela-serve-core",
    "tooling/wrela-spec",
    "tooling/wrela-sidecars",
    "tooling/wrela-policy",
    "tooling/wrela-dst",
    "tooling/wrela-obs",
    "tooling/wrela-cli",
];
pub const SHADOWING_CONFIG_FILES: &[&str] = &[
    "lakefile.lean",
    ".cargo/config",
    "rust-toolchain",
    "rust-toolchain.toml",
];
pub fn is_excluded_non_tcb_path(rel_path: &str) -> bool {
    !FIXED_TCB_FILES.contains(&rel_path)
        && (EXCLUDED_NON_TCB_PATHS.contains(&rel_path)
            || EXCLUDED_NON_TCB_PREFIXES
                .iter()
                .any(|p| rel_path.starts_with(p) || rel_path == p.trim_end_matches('/')))
}
macro_rules! impl_id_wrapper {
    ($name:ident) => {
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub Digest);
        impl $name {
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
        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.0.fmt(f)
            }
        }
        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}({})", stringify!($name), self.0.to_hex())
            }
        }
        impl FromStr for $name {
            type Err = DigestParseError;
            fn from_str(s: &str) -> Result<Self, Self::Err> {
                Self::from_hex(s)
            }
        }
    };
}
impl_id_wrapper!(CoreKernelId);
impl_id_wrapper!(TargetConeId);
impl_id_wrapper!(RuntimeId);
impl TargetConeId {
    pub fn empty() -> Self {
        let mut h = Hasher::new();
        h.update_domain(TARGET_CONE_DOMAIN);
        h.update(&0u64.to_le_bytes());
        Self(h.finalize())
    }
    pub fn is_empty(self) -> bool {
        self == Self::empty()
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TcbFileEntry {
    pub rel_path: String,
    pub sha256: Digest,
    pub bytes: usize,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreKernelIdentity {
    pub core_kernel_id: CoreKernelId,
    pub files: Vec<TcbFileEntry>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetConeIdentity {
    pub target_cone_id: TargetConeId,
    pub modules: Vec<String>,
    pub files: Vec<TcbFileEntry>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeIdentity {
    pub runtime_id: RuntimeId,
    pub files: Vec<TcbFileEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KernelIdError {
    MissingTcbFile {
        rel_path: String,
        full_path: PathBuf,
    },
    EmptyCrateSrc {
        rel_dir: String,
    },
    UnexpectedBuildScript {
        rel_path: String,
        full_path: PathBuf,
    },
    ShadowingConfigRejected {
        rel_path: String,
        full_path: PathBuf,
    },
    SymlinkRejected {
        rel_path: String,
        full_path: PathBuf,
    },
    InvalidTargetModule {
        module: String,
        reason: String,
    },
    PathTraversalRejected {
        rel_path: String,
        full_path: PathBuf,
    },
    Io {
        path: PathBuf,
        message: String,
    },
}
impl fmt::Display for KernelIdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingTcbFile {
                rel_path,
                full_path,
            } => write!(
                f,
                "missing required TCB file '{rel_path}' ({})",
                full_path.display()
            ),
            Self::EmptyCrateSrc { rel_dir } => {
                write!(f, "no source files under TCB dir '{rel_dir}'")
            }
            Self::UnexpectedBuildScript {
                rel_path,
                full_path,
            } => write!(
                f,
                "forbidden build.rs '{rel_path}' at {}",
                full_path.display()
            ),
            Self::ShadowingConfigRejected {
                rel_path,
                full_path,
            } => write!(
                f,
                "forbidden shadowing config '{rel_path}' at {}",
                full_path.display()
            ),
            Self::SymlinkRejected {
                rel_path,
                full_path,
            } => write!(
                f,
                "refusing symlink '{rel_path}' at {}",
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
                "path traversal rejected '{rel_path}' ({})",
                full_path.display()
            ),
            Self::Io { path, message } => write!(f, "I/O error at {}: {message}", path.display()),
        }
    }
}
impl std::error::Error for KernelIdError {}

fn verify_no_symlink_components(
    repo_root: &Path,
    rel_path: &str,
    expect_dir: bool,
    verified: &mut BTreeSet<PathBuf>,
) -> Result<PathBuf, KernelIdError> {
    if rel_path.is_empty() || rel_path.starts_with('/') || rel_path.contains('\\') {
        return Err(KernelIdError::PathTraversalRejected {
            rel_path: rel_path.into(),
            full_path: PathBuf::from(rel_path),
        });
    }
    let parts: Vec<&str> = rel_path.split('/').collect();
    if parts.iter().any(|&s| s.is_empty() || s == "." || s == "..") {
        return Err(KernelIdError::PathTraversalRejected {
            rel_path: rel_path.into(),
            full_path: PathBuf::from(rel_path),
        });
    }
    let mut cur = repo_root.to_path_buf();
    for (idx, seg) in parts.iter().enumerate() {
        cur.push(seg);
        let last = idx + 1 == parts.len();
        if !last && verified.contains(&cur) {
            continue;
        }
        let ft = match fs::symlink_metadata(&cur) {
            Ok(m) => m.file_type(),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Err(KernelIdError::MissingTcbFile {
                    rel_path: rel_path.into(),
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
        if ft.is_symlink() {
            return Err(KernelIdError::SymlinkRejected {
                rel_path: rel_path.into(),
                full_path: cur,
            });
        }
        let want_dir = !last || expect_dir;
        if (want_dir && !ft.is_dir()) || (!want_dir && !ft.is_file()) {
            return Err(KernelIdError::MissingTcbFile {
                rel_path: rel_path.into(),
                full_path: cur,
            });
        }
        if want_dir {
            verified.insert(cur.clone());
        }
    }
    Ok(cur)
}
fn read_verified_tcb_file(
    repo_root: &Path,
    rel_path: &str,
    verified: &mut BTreeSet<PathBuf>,
) -> Result<(PathBuf, Vec<u8>), KernelIdError> {
    let full = verify_no_symlink_components(repo_root, rel_path, false, verified)?;
    let bytes = fs::read(&full).map_err(|e| KernelIdError::Io {
        path: full.clone(),
        message: e.to_string(),
    })?;
    Ok((full, bytes))
}
pub fn reject_shadowing_configs(repo_root: &Path) -> Result<(), KernelIdError> {
    for &rel in SHADOWING_CONFIG_FILES {
        let full = repo_root.join(rel);
        if fs::symlink_metadata(&full).is_ok() {
            return Err(KernelIdError::ShadowingConfigRejected {
                rel_path: rel.into(),
                full_path: full,
            });
        }
    }
    Ok(())
}
fn reject_unexpected_build_scripts(repo_root: &Path) -> Result<(), KernelIdError> {
    for &c in WORKSPACE_CRATES {
        let rel = format!("{c}/build.rs");
        let full = repo_root.join(&rel);
        if fs::symlink_metadata(&full).is_ok() {
            return Err(KernelIdError::UnexpectedBuildScript {
                rel_path: rel,
                full_path: full,
            });
        }
    }
    for tree in ["crates", "tcb", "runtime", "tooling"] {
        let td = repo_root.join(tree);
        let Ok(tm) = fs::symlink_metadata(&td) else {
            continue;
        };
        if tm.file_type().is_symlink() {
            return Err(KernelIdError::SymlinkRejected {
                rel_path: tree.into(),
                full_path: td,
            });
        }
        if !tm.file_type().is_dir() {
            continue;
        }
        for e in fs::read_dir(&td).map_err(|e| KernelIdError::Io {
            path: td.clone(),
            message: e.to_string(),
        })? {
            let e = e.map_err(|e| KernelIdError::Io {
                path: td.clone(),
                message: e.to_string(),
            })?;
            let (p, name) = (e.path(), e.file_name().to_string_lossy().into_owned());
            let m = fs::symlink_metadata(&p).map_err(|e| KernelIdError::Io {
                path: p.clone(),
                message: e.to_string(),
            })?;
            if m.file_type().is_symlink() {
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
            if m.file_type().is_dir() && fs::symlink_metadata(p.join("build.rs")).is_ok() {
                return Err(KernelIdError::UnexpectedBuildScript {
                    rel_path: format!("{tree}/{name}/build.rs"),
                    full_path: p.join("build.rs"),
                });
            } else if !m.file_type().is_dir() && name == "build.rs" {
                return Err(KernelIdError::UnexpectedBuildScript {
                    rel_path: format!("{tree}/build.rs"),
                    full_path: p,
                });
            }
        }
    }
    Ok(())
}
pub fn validate_target_module_name(mod_name: &str) -> Result<String, KernelIdError> {
    if !mod_name.starts_with("WrelaTargets.") || mod_name.len() == "WrelaTargets.".len() {
        return Err(KernelIdError::InvalidTargetModule {
            module: mod_name.into(),
            reason: "must be 'WrelaTargets.<Submodule>'".into(),
        });
    }
    for seg in mod_name.split('.') {
        if seg.is_empty()
            || !seg.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
            || !seg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return Err(KernelIdError::InvalidTargetModule {
                module: mod_name.into(),
                reason: format!("invalid Lean segment '{seg}'"),
            });
        }
    }
    Ok(format!("lean/targets/{}.lean", mod_name.replace('.', "/")))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedLeanImport {
    pub module: String,
    pub has_guillemet: bool,
}
fn skip_lean_ws(src: &str, mut i: usize) -> Result<usize, KernelIdError> {
    let b = src.as_bytes();
    while i < b.len() {
        if b.get(i..i + 2) == Some(b"--") {
            i += 2;
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b.get(i..i + 2) == Some(b"/-") {
            let mut d = 1usize;
            i += 2;
            while i < b.len() && d > 0 {
                if b.get(i..i + 2) == Some(b"/-") {
                    d += 1;
                    i += 2;
                } else if b.get(i..i + 2) == Some(b"-/") {
                    d -= 1;
                    i += 2;
                } else {
                    i += src[i..].chars().next().unwrap().len_utf8();
                }
            }
            if d > 0 {
                return Err(KernelIdError::InvalidTargetModule {
                    module: "<header>".into(),
                    reason: "unclosed block comment".into(),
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
fn read_lean_ident(
    src: &str,
    start: usize,
) -> Result<Option<(String, bool, usize)>, KernelIdError> {
    let b = src.as_bytes();
    if start >= b.len() {
        return Ok(None);
    }
    let first = src[start..].chars().next().unwrap();
    let cont = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    if first != '«' && !(first.is_alphabetic() || first == '_') {
        return Ok(None);
    }
    let (mut out, mut guil, mut i) = (String::new(), false, start);
    loop {
        if src[i..].starts_with('«') {
            guil = true;
            let o = '«'.len_utf8();
            let rest = &src[i + o..];
            let Some(r) = rest.find('»') else {
                return Err(KernelIdError::InvalidTargetModule {
                    module: src[start..].chars().take(48).collect(),
                    reason: "unclosed guillemet".into(),
                });
            };
            out.push_str(&rest[..r]);
            i += o + r + '»'.len_utf8();
        } else if let Some(ch) = src[i..].chars().next()
            && cont(ch)
        {
            while i < b.len() {
                let c = src[i..].chars().next().unwrap();
                if cont(c) {
                    out.push(c);
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
        } else {
            return Err(KernelIdError::InvalidTargetModule {
                module: out,
                reason: "malformed segment after '.'".into(),
            });
        }
        if i + 1 < b.len()
            && b[i] == b'.'
            && src[i + 1..]
                .chars()
                .next()
                .is_some_and(|nc| nc == '«' || cont(nc))
        {
            out.push('.');
            i += 1;
            continue;
        }
        break;
    }
    Ok(Some((out, guil, i)))
}
fn is_imp_boundary(src: &str, pos: usize) -> bool {
    pos >= src.len()
        || src[pos..].starts_with("--")
        || src[pos..].starts_with("/-")
        || src[pos..].chars().next().is_some_and(char::is_whitespace)
}
pub fn parse_lean_header_imports(src: &str) -> Result<Vec<ParsedLeanImport>, KernelIdError> {
    let src = src.strip_prefix('\u{FEFF}').unwrap_or(src);
    let (mut i, mut imps) = (0usize, Vec::new());
    loop {
        i = skip_lean_ws(src, i)?;
        if i >= src.len() {
            break;
        }
        let Some((tok, guil, ni)) = read_lean_ident(src, i)? else {
            break;
        };
        if !guil
            && matches!(
                tok.as_str(),
                "module" | "prelude" | "public" | "private" | "meta"
            )
            && is_imp_boundary(src, ni)
        {
            i = ni;
            continue;
        }
        if !guil && tok == "import" {
            i = ni;
            loop {
                i = skip_lean_ws(src, i)?;
                let Some((mt, mg, mn)) = read_lean_ident(src, i)? else {
                    return Err(KernelIdError::InvalidTargetModule {
                        module: "<missing>".into(),
                        reason: "expected module name after 'import'".into(),
                    });
                };
                if !mg && matches!(mt.as_str(), "all" | "public" | "private" | "meta") {
                    if !is_imp_boundary(src, mn) {
                        return Err(KernelIdError::InvalidTargetModule {
                            module: mt,
                            reason: "unexpected char after import modifier".into(),
                        });
                    }
                    i = mn;
                    continue;
                }
                if mn < src.len() && src.as_bytes()[mn] == b'.' {
                    return Err(KernelIdError::InvalidTargetModule {
                        module: format!("{mt}."),
                        reason: "trailing '.' in import".into(),
                    });
                }
                if !is_imp_boundary(src, mn) {
                    return Err(KernelIdError::InvalidTargetModule {
                        module: mt,
                        reason: "unexpected char after import module".into(),
                    });
                }
                imps.push(ParsedLeanImport {
                    module: mt,
                    has_guillemet: mg,
                });
                i = mn;
                break;
            }
            continue;
        }
        break;
    }
    Ok(imps)
}
fn is_wrela_ns(m: &str) -> bool {
    matches!(m, "WrelaCore" | "WrelaTargets" | "WrelaCI")
        || m.starts_with("WrelaCore.")
        || m.starts_with("WrelaTargets.")
        || m.starts_with("WrelaCI.")
}
pub fn parse_wrela_lean_imports_strict(src: &str) -> Result<Vec<String>, KernelIdError> {
    let mut out = Vec::new();
    for imp in parse_lean_header_imports(src)? {
        if imp.module == "WrelaCI" || imp.module.starts_with("WrelaCI.") {
            return Err(KernelIdError::InvalidTargetModule {
                module: imp.module,
                reason: "Tier 2B WrelaCI modules may never be imported".into(),
            });
        }
        if imp.has_guillemet {
            return Err(KernelIdError::InvalidTargetModule {
                module: imp.module,
                reason: "guillemet-obfuscated imports are forbidden".into(),
            });
        }
        if is_wrela_ns(&imp.module) {
            out.push(imp.module);
        }
    }
    Ok(out)
}
pub fn parse_wrela_lean_imports(src: &str) -> Vec<String> {
    parse_lean_header_imports(src)
        .map(|v| {
            v.into_iter()
                .filter(|i| is_wrela_ns(&i.module))
                .map(|i| i.module)
                .collect()
        })
        .unwrap_or_default()
}
pub fn collect_target_imports_from_sources(
    challenge_lean: &str,
    solution_lean: Option<&str>,
) -> Result<Vec<String>, KernelIdError> {
    let mut set = BTreeSet::new();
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

fn hash_entries(domain: &str, entries: &[TcbFileEntry]) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(domain);
    h.update(&(entries.len() as u64).to_le_bytes());
    for e in entries {
        h.update_len_prefixed(e.rel_path.as_bytes());
        h.update(&(e.bytes as u64).to_le_bytes());
        h.update(e.sha256.as_bytes());
    }
    h.finalize()
}
pub fn compute_core_kernel_identity(repo_root: &Path) -> Result<CoreKernelIdentity, KernelIdError> {
    reject_shadowing_configs(repo_root)?;
    reject_unexpected_build_scripts(repo_root)?;
    let (mut verified, mut rels) = (
        BTreeSet::new(),
        FIXED_TCB_FILES
            .iter()
            .map(|s| (*s).to_string())
            .collect::<Vec<_>>(),
    );
    for (dir, ext) in [
        ("lean/core/WrelaCore", ".lean"),
        ("tcb/wrela-admit/src", ".rs"),
    ] {
        collect_ext_files(repo_root, dir, ext, true, &mut rels, &mut verified)?;
    }
    rels.sort();
    rels.dedup();
    let files: Vec<TcbFileEntry> = rels
        .into_iter()
        .map(|rel_path| {
            let (_, b) = read_verified_tcb_file(repo_root, &rel_path, &mut verified)?;
            Ok(TcbFileEntry {
                rel_path,
                sha256: sha256(&b),
                bytes: b.len(),
            })
        })
        .collect::<Result<_, _>>()?;
    Ok(CoreKernelIdentity {
        core_kernel_id: CoreKernelId::new(hash_entries(KERNEL_ID_DOMAIN, &files)),
        files,
    })
}
pub fn core_kernel_identity_digest(repo_root: &Path) -> Result<CoreKernelId, KernelIdError> {
    compute_core_kernel_identity(repo_root).map(|id| id.core_kernel_id)
}

pub fn compute_target_cone_identity(
    repo_root: &Path,
    root_mods: &[String],
) -> Result<TargetConeIdentity, KernelIdError> {
    if root_mods.is_empty() {
        return Ok(TargetConeIdentity {
            target_cone_id: TargetConeId::empty(),
            modules: Vec::new(),
            files: Vec::new(),
        });
    }
    let mut verified = BTreeSet::new();
    let tr = verify_no_symlink_components(repo_root, "lean/targets", true, &mut verified)?;
    let canon_tr = fs::canonicalize(&tr).map_err(|e| KernelIdError::Io {
        path: tr,
        message: e.to_string(),
    })?;
    let (mut vis, mut q, mut by_rel) = (BTreeSet::new(), VecDeque::new(), BTreeMap::new());
    for m in root_mods {
        let _ = validate_target_module_name(m)?;
        if vis.insert(m.clone()) {
            q.push_back(m.clone());
        }
    }
    while let Some(m) = q.pop_front() {
        let rel = validate_target_module_name(&m)?;
        let (full, bytes) = read_verified_tcb_file(repo_root, &rel, &mut verified)?;
        let cf = fs::canonicalize(&full).map_err(|e| KernelIdError::Io {
            path: full.clone(),
            message: e.to_string(),
        })?;
        if !cf.starts_with(&canon_tr) {
            return Err(KernelIdError::PathTraversalRejected {
                rel_path: rel,
                full_path: full,
            });
        }
        let src = std::str::from_utf8(&bytes).map_err(|e| KernelIdError::Io {
            path: full,
            message: e.to_string(),
        })?;
        for imp in parse_wrela_lean_imports_strict(src)? {
            if imp == "WrelaTargets" || imp.starts_with("WrelaTargets.") {
                let _ = validate_target_module_name(&imp)?;
                if vis.insert(imp.clone()) {
                    q.push_back(imp);
                }
            }
        }
        by_rel.insert(
            rel.clone(),
            TcbFileEntry {
                rel_path: rel,
                sha256: sha256(&bytes),
                bytes: bytes.len(),
            },
        );
    }
    let files: Vec<TcbFileEntry> = by_rel.into_values().collect();
    Ok(TargetConeIdentity {
        target_cone_id: TargetConeId::new(hash_entries(TARGET_CONE_DOMAIN, &files)),
        modules: vis.into_iter().collect(),
        files,
    })
}
pub fn target_cone_identity_digest(
    repo_root: &Path,
    root_mods: &[String],
) -> Result<TargetConeId, KernelIdError> {
    compute_target_cone_identity(repo_root, root_mods).map(|id| id.target_cone_id)
}
pub fn compute_target_cone_from_sources(
    repo_root: &Path,
    ch: &str,
    sol: Option<&str>,
) -> Result<TargetConeIdentity, KernelIdError> {
    compute_target_cone_identity(repo_root, &collect_target_imports_from_sources(ch, sol)?)
}

pub fn compute_runtime_identity(repo_root: &Path) -> Result<RuntimeIdentity, KernelIdError> {
    reject_shadowing_configs(repo_root)?;
    let brs = repo_root.join("runtime/wrela-serve-core/build.rs");
    if fs::symlink_metadata(&brs).is_ok() {
        return Err(KernelIdError::UnexpectedBuildScript {
            rel_path: "runtime/wrela-serve-core/build.rs".into(),
            full_path: brs,
        });
    }
    let (mut verified, mut rels) = (
        BTreeSet::new(),
        vec!["runtime/wrela-serve-core/Cargo.toml".into()],
    );
    collect_ext_files(
        repo_root,
        "runtime/wrela-serve-core/src",
        ".rs",
        false,
        &mut rels,
        &mut verified,
    )?;
    rels.sort();
    rels.dedup();
    let files: Vec<TcbFileEntry> = rels
        .into_iter()
        .map(|rel_path| {
            let (_, b) = read_verified_tcb_file(repo_root, &rel_path, &mut verified)?;
            Ok(TcbFileEntry {
                rel_path,
                sha256: sha256(&b),
                bytes: b.len(),
            })
        })
        .collect::<Result<_, _>>()?;
    Ok(RuntimeIdentity {
        runtime_id: RuntimeId::new(hash_entries(RUNTIME_ID_DOMAIN, &files)),
        files,
    })
}
pub fn runtime_identity_digest(repo_root: &Path) -> Result<RuntimeId, KernelIdError> {
    compute_runtime_identity(repo_root).map(|id| id.runtime_id)
}

fn collect_ext_files(
    repo_root: &Path,
    rel_dir: &str,
    ext: &str,
    apply_excl: bool,
    out: &mut Vec<String>,
    verified: &mut BTreeSet<PathBuf>,
) -> Result<(), KernelIdError> {
    let dir = verify_no_symlink_components(repo_root, rel_dir, true, verified)?;
    let before = out.len();
    walk_ext_dir(&dir, rel_dir, ext, apply_excl, out)?;
    if out.len() == before {
        return Err(KernelIdError::EmptyCrateSrc {
            rel_dir: rel_dir.into(),
        });
    }
    Ok(())
}
fn walk_ext_dir(
    dir: &Path,
    rel_prefix: &str,
    ext: &str,
    apply_excl: bool,
    out: &mut Vec<String>,
) -> Result<(), KernelIdError> {
    let mut kids: Vec<(String, PathBuf)> = fs::read_dir(dir)
        .map_err(|e| KernelIdError::Io {
            path: dir.to_path_buf(),
            message: e.to_string(),
        })?
        .map(|r| r.map(|e| (e.file_name().to_string_lossy().into_owned(), e.path())))
        .collect::<Result<_, _>>()
        .map_err(|e| KernelIdError::Io {
            path: dir.to_path_buf(),
            message: e.to_string(),
        })?;
    kids.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, path) in kids {
        let rel = format!("{rel_prefix}/{name}");
        let ft = fs::symlink_metadata(&path)
            .map_err(|e| KernelIdError::Io {
                path: path.clone(),
                message: e.to_string(),
            })?
            .file_type();
        if ft.is_symlink() {
            return Err(KernelIdError::SymlinkRejected {
                rel_path: rel,
                full_path: path,
            });
        }
        if ft.is_dir() {
            if !apply_excl || !is_excluded_non_tcb_path(&format!("{rel}/")) {
                walk_ext_dir(&path, &rel, ext, apply_excl, out)?;
            }
        } else if ft.is_file()
            && name.ends_with(ext)
            && (!apply_excl || !is_excluded_non_tcb_path(&rel))
        {
            out.push(rel);
        }
    }
    Ok(())
}
