//! Ephemeral `.scratch/` staging guard (`TempDirGuard`) and canonical `.cas/` path-overlap guards.
//!
//! Ensures all untrusted compilation/evaluation work happens strictly inside ephemeral
//! `.scratch/` (deleted cleanly on exit, removing `.scratch/` itself if empty) and that
//! NO untrusted/runtime output path (`--out`, `--state-file`, `--out-log`, `--telemetry-dir`,
//! `--scratch-dir`) may ever overlap the pure-verified `.cas/` directory.

use std::env;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

/// Returns a monotonic per-process sequence counter for unique temporary/scratch paths.
pub fn next_scratch_seq() -> u64 {
    SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed)
}

/// Resolves `path` to an absolute canonical path using the deepest existing ancestor.
/// Rejects dangling symlinks along non-existent path components.
pub fn canonicalize_with_existing_ancestor(path: &Path) -> Result<PathBuf, String> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        let cwd = env::current_dir()
            .map_err(|e| format!("failed to determine current directory: {e}"))?;
        cwd.join(path)
    };
    let mut existing = abs.as_path();
    let mut tail: Vec<Component<'_>> = Vec::new();
    while !existing.exists() {
        if let Ok(meta) = fs::symlink_metadata(existing)
            && meta.file_type().is_symlink()
        {
            return Err(format!(
                "refusing dangling symlink at {}",
                existing.display()
            ));
        }
        let Some(parent) = existing.parent() else {
            break;
        };
        if let Some(comp) = existing.components().next_back() {
            tail.push(comp);
        }
        existing = parent;
    }
    let mut resolved = if existing.exists() {
        fs::canonicalize(existing)
            .map_err(|e| format!("failed to canonicalize {}: {e}", existing.display()))?
    } else {
        existing.to_path_buf()
    };
    for comp in tail.into_iter().rev() {
        match comp {
            Component::Normal(s) => resolved.push(s),
            Component::CurDir => {}
            Component::ParentDir => {
                resolved.pop();
            }
            Component::RootDir | Component::Prefix(_) => {}
        }
    }
    Ok(resolved)
}

/// Rejects `path` if its canonicalized location equals, lies inside, or (for directories)
/// contains `cas_root` (the pure-verified `.cas/` store).
///
/// Set `is_directory = true` for directory targets (`--out`, `--telemetry-dir`, `--scratch-dir`)
/// and `is_directory = false` for regular file targets (`--state-file`, `--out-log`).
pub fn reject_path_overlapping_cas(
    path: &Path,
    label: &str,
    cas_root: &Path,
    is_directory: bool,
) -> Result<PathBuf, String> {
    let canon_path = canonicalize_with_existing_ancestor(path)?;
    let canon_cas = canonicalize_with_existing_ancestor(cas_root)?;
    let overlaps = canon_path == canon_cas
        || canon_path.starts_with(&canon_cas)
        || (is_directory && canon_cas.starts_with(&canon_path));
    if overlaps {
        return Err(format!(
            "refusing {label} '{}' overlapping pure-verified CAS directory '{}'",
            path.display(),
            cas_root.display()
        ));
    }
    Ok(canon_path)
}

/// RAII temporary/scratch directory guard that removes its allocated directory on drop.
/// When created inside a scratch root (e.g. `<repo_root>/.scratch/`), also removes the
/// scratch root via `fs::remove_dir` if it becomes empty.
pub struct TempDirGuard {
    dir: PathBuf,
    cleanup_parent_if_empty: Option<PathBuf>,
}

impl TempDirGuard {
    /// Creates a unique directory inside the OS temp directory.
    pub fn create(prefix: &str) -> Result<Self, String> {
        let base = env::temp_dir();
        for _ in 0..64 {
            let seq = next_scratch_seq();
            let dir = base.join(format!("wrela_{prefix}_{}_{seq}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => {
                    return Ok(Self {
                        dir,
                        cleanup_parent_if_empty: None,
                    });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("failed to create temp dir {}: {e}", dir.display())),
            }
        }
        Err(format!("failed to allocate unique temp dir for '{prefix}'"))
    }

    /// Creates a unique staging subdirectory strictly inside `scratch_root` (defaulting to
    /// `<repo_root>/.scratch/`), after verifying `scratch_root` does NOT overlap `cas_root`.
    /// On drop, removes the staging subdirectory AND removes `scratch_root` if it is now empty.
    pub fn create_in_scratch(
        scratch_root: &Path,
        prefix: &str,
        cas_root: &Path,
    ) -> Result<Self, String> {
        let _ = reject_path_overlapping_cas(scratch_root, "--scratch-dir", cas_root, true)?;
        fs::create_dir_all(scratch_root).map_err(|e| {
            format!(
                "failed to create scratch directory {}: {e}",
                scratch_root.display()
            )
        })?;
        for _ in 0..64 {
            let seq = next_scratch_seq();
            let dir = scratch_root.join(format!("{prefix}_{}_{seq}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => {
                    return Ok(Self {
                        dir,
                        cleanup_parent_if_empty: Some(scratch_root.to_path_buf()),
                    });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!(
                        "failed to create scratch subdir {}: {e}",
                        dir.display()
                    ));
                }
            }
        }
        Err(format!(
            "failed to allocate unique scratch subdir for '{prefix}' under {}",
            scratch_root.display()
        ))
    }

    pub fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
        if let Some(ref parent) = self.cleanup_parent_if_empty {
            // `remove_dir` succeeds ONLY when `parent` is completely empty.
            let _ = fs::remove_dir(parent);
        }
    }
}
