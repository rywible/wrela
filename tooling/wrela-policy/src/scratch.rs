//! Ephemeral `.scratch/` staging guard (`TempDirGuard`) and canonical `.cas/` path-overlap guards.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

pub use wrela_admit::cas::{canonicalize_with_existing_ancestor, reject_path_overlapping_cas};

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

/// Returns a monotonic per-process sequence counter for unique temporary/scratch paths.
pub fn next_scratch_seq() -> u64 {
    SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed)
}

/// RAII temporary/scratch directory guard that removes its allocated directory on drop.
/// When created inside a scratch root (e.g. `<repo_root>/.scratch/`), also removes the
/// scratch root via `fs::remove_dir` if it becomes empty.
pub struct TempDirGuard {
    dir: PathBuf,
    cleanup_parent_if_empty: Option<PathBuf>,
}

impl TempDirGuard {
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
            let _ = fs::remove_dir(parent);
        }
    }
}
