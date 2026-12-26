//! Pure-verified crash-safe Content-Addressed Store (`.cas/`) with OS advisory exclusive
//! locking (`File::lock()`), atomic fsync+rename writes, hash-linked `InstallRecord` lineage,
//! `RecoveryRequired` fail-closed guard, zstd-compressed export cone storage, and canonical
//! blob-traced garbage collection.
//!
//! Layout under `<cas_root>` (100% mathematically verified artifacts ONLY):
//! - `lock`
//! - `objects/<sha256>`
//! - `receipts/<sha256>.json`
//! - `heads/app/<behavior_id>`
//! - `heads/archive/<behavior_id>`
//! - `heads/refutation/<behavior_id>`
//! - `heads/lift/<behavior_id>`
//! - `heads/checker/<bin_sha256>`
//! - `heads/compiler`
//! - `heads/stdlib`

mod records;

pub use self::records::*;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{RwLock, RwLockReadGuard, RwLockWriteGuard};
use std::thread;
use std::time::{Duration, Instant};

use wrela_spec::{BehaviorId, CostBound, CostVec, Digest, Hasher, sha256};

use crate::comparator::{MIN_PARANOID_KERNELS, validate_stdlib_module_name};
use crate::elf::{decode_program_bytes, decode_program_bytes_with_zkr};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{CoreKernelId, TargetConeId, target_cone_identity_digest};
use crate::tcb_policy::{
    CompositionStyle, ControlStyle, DominanceVerdict, IsaProfile, MapElitesArchive, MdlReport,
    NicheKey, ReuseBucket, SizeBucket, compare_5d_cost_bound_range,
    compare_cost_bound_range_with_rep,
};
use crate::zstd_codec::{
    DEFAULT_ZSTD_TIMEOUT, MAX_ZSTD_OUTPUT_BYTES, find_zstd_bin, is_zstd_bytes, zstd_compress,
    zstd_decompress,
};

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Striped intra-process writer-fair `RwLock` array paired with OS `flock(2)` to prevent
/// Linux `flock(LOCK_SH)` writer starvation under heavy concurrent intra-process reads while
/// preserving full cross-process OS advisory locking.
static CAS_PROCESS_RWLOCKS: [RwLock<()>; 64] = [const { RwLock::new(()) }; 64];

fn cas_rwlock_stripe(root: &Path) -> &'static RwLock<()> {
    let key = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let digest = sha256(key.as_os_str().as_encoded_bytes());
    let idx = usize::from(digest.as_bytes()[0]) & 63;
    &CAS_PROCESS_RWLOCKS[idx]
}

/// RAII OS advisory lock guard on `<cas_root>/lock` paired with an intra-process writer-fair
/// `RwLock` guard (zero `unsafe`). `Drop` unlocks the OS file first, then releases the `RwLock`.
pub struct CasLockGuard {
    file: Option<File>,
    _rw_read: Option<RwLockReadGuard<'static, ()>>,
    _rw_write: Option<RwLockWriteGuard<'static, ()>>,
}

impl Drop for CasLockGuard {
    fn drop(&mut self) {
        if let Some(ref file) = self.file {
            let _ = file.unlock();
        }
    }
}

/// Crash-safe atomic write primitive:
/// writes to `<name>.<pid>.<seq>.tmp` in the same directory, calls `file.sync_all()`,
/// atomically renames into `path`, and fsyncs the parent directory.
pub fn atomic_write(path: &Path, bytes: &[u8]) -> Result<(), CasError> {
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        Some(_) => Path::new("."),
        None => {
            return Err(CasError::Io {
                path: path.to_path_buf(),
                message: "target path has no parent directory".to_string(),
            });
        }
    };
    fs::create_dir_all(parent).map_err(|e| CasError::Io {
        path: parent.to_path_buf(),
        message: e.to_string(),
    })?;

    let file_name = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "blob".to_string());
    let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = parent.join(format!("{file_name}.{}.{seq}.tmp", std::process::id()));

    let write_res = (|| -> Result<(), CasError> {
        let mut f = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&tmp_path)
            .map_err(|e| CasError::Io {
                path: tmp_path.clone(),
                message: e.to_string(),
            })?;
        f.write_all(bytes).map_err(|e| CasError::Io {
            path: tmp_path.clone(),
            message: e.to_string(),
        })?;
        f.sync_all().map_err(|e| CasError::Io {
            path: tmp_path.clone(),
            message: e.to_string(),
        })?;
        Ok(())
    })();

    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }

    if let Err(e) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(CasError::Io {
            path: path.to_path_buf(),
            message: format!("atomic rename failed: {e}"),
        });
    }

    sync_dir(parent)?;
    Ok(())
}

fn sync_dir(dir: &Path) -> Result<(), CasError> {
    let d = File::open(dir).map_err(|e| CasError::Io {
        path: dir.to_path_buf(),
        message: e.to_string(),
    })?;
    d.sync_all().map_err(|e| CasError::Io {
        path: dir.to_path_buf(),
        message: e.to_string(),
    })?;
    Ok(())
}

/// Pure-verified crash-safe Content-Addressed Store (`.cas/`).
#[derive(Debug, Clone)]
pub struct CasStore {
    root: PathBuf,
}

impl CasStore {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn lock_path(&self) -> PathBuf {
        self.root.join("lock")
    }

    // --- Pure-verified tree paths (Gatekeeper-only writes) ---
    pub fn objects_dir(&self) -> PathBuf {
        self.root.join("objects")
    }

    pub fn receipts_dir(&self) -> PathBuf {
        self.root.join("receipts")
    }

    pub fn heads_dir(&self) -> PathBuf {
        self.root.join("heads")
    }

    pub fn head_path(&self, slot: &HeadSlot) -> PathBuf {
        self.heads_dir().join(slot.rel_path())
    }

    pub fn object_path(&self, digest: Digest) -> PathBuf {
        self.objects_dir().join(digest.to_hex())
    }

    pub fn receipt_path(&self, receipt_id: Digest) -> PathBuf {
        self.receipts_dir()
            .join(format!("{}.json", receipt_id.to_hex()))
    }

    /// Ensures the pure-verified `.cas/` directory tree exists (used only for verified gatekeeper writes).
    pub fn ensure_verified_layout(&self) -> Result<(), CasError> {
        for dir in [
            self.objects_dir(),
            self.receipts_dir(),
            self.heads_dir().join("app"),
            self.heads_dir().join("archive"),
            self.heads_dir().join("refutation"),
            self.heads_dir().join("lift"),
            self.heads_dir().join("checker"),
        ] {
            fs::create_dir_all(&dir).map_err(|e| CasError::Io {
                path: dir,
                message: e.to_string(),
            })?;
        }
        Ok(())
    }

    /// Acquires an intra-process writer-fair write lock + OS advisory exclusive lock on
    /// `<cas_root>/lock` via `File::lock()`.
    pub fn lock_exclusive(&self) -> Result<CasLockGuard, CasError> {
        fs::create_dir_all(&self.root).map_err(|e| CasError::Io {
            path: self.root.clone(),
            message: e.to_string(),
        })?;
        let rw_write = cas_rwlock_stripe(&self.root)
            .write()
            .unwrap_or_else(|p| p.into_inner());
        let lp = self.lock_path();
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&lp)
            .map_err(|e| CasError::Io {
                path: lp.clone(),
                message: e.to_string(),
            })?;
        file.lock().map_err(|e| CasError::Io {
            path: lp,
            message: format!("failed to acquire exclusive CAS lock: {e}"),
        })?;
        Ok(CasLockGuard {
            file: Some(file),
            _rw_read: None,
            _rw_write: Some(rw_write),
        })
    }

    /// Acquires an intra-process shared read lock + OS advisory shared read lock on
    /// `<cas_root>/lock` via `File::lock_shared()` when `<cas_root>/lock` exists (preventing
    /// readers from observing mid-commit snapshots and spurious `RecoveryRequired` during
    /// concurrent `admit` / `promote` / `gc`). Returns `Ok(None)` when the lockfile does not
    /// exist yet so read-only / empty CAS dirs are never mutated by readers.
    pub fn lock_shared(&self) -> Result<Option<CasLockGuard>, CasError> {
        let rw_read = cas_rwlock_stripe(&self.root)
            .read()
            .unwrap_or_else(|p| p.into_inner());
        let lp = self.lock_path();
        let file = match OpenOptions::new().read(true).open(&lp) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                return Err(CasError::Io {
                    path: lp,
                    message: format!("failed to open CAS lockfile for shared read: {e}"),
                });
            }
        };
        file.lock_shared().map_err(|e| CasError::Io {
            path: lp,
            message: format!("failed to acquire shared CAS lock: {e}"),
        })?;
        Ok(Some(CasLockGuard {
            file: Some(file),
            _rw_read: Some(rw_read),
            _rw_write: None,
        }))
    }

    // -----------------------------------------------------------------------
    // Verified object store (`.cas/objects/<sha256>`)
    // -----------------------------------------------------------------------

    /// Compresses raw export cone bytes with `zstd -q -3` (unless already zstd-framed)
    /// for compact content-addressed storage in `.cas/objects/<uncompressed_sha256>`.
    pub fn encode_export_for_storage(raw_export: &[u8]) -> Result<Vec<u8>, CasError> {
        if is_zstd_bytes(raw_export) {
            Ok(raw_export.to_vec())
        } else {
            zstd_compress(raw_export).map_err(|e| CasError::InvalidInput(format!(
                "failed to zstd-compress export cone: {e}"
            )))
        }
    }

    /// Computes the canonical SHA-256 digest of the **uncompressed** export NDJSON bytes
    /// (transparently decompressing zstd-framed input first so the digest is strictly
    /// independent of zstd compression level or version).
    pub fn uncompressed_export_digest(export_bytes: &[u8]) -> Result<Digest, CasError> {
        if is_zstd_bytes(export_bytes) {
            let raw = zstd_decompress(export_bytes).map_err(|e| {
                CasError::InvalidInput(format!("invalid zstd export cone: {e}"))
            })?;
            Ok(sha256(&raw))
        } else {
            Ok(sha256(export_bytes))
        }
    }

    /// Atomically writes a verified content-addressed object into `.cas/objects/<sha256>`.
    pub fn put_verified_object(&self, bytes: &[u8]) -> Result<Digest, CasError> {
        let digest = sha256(bytes);
        let path = self.object_path(digest);
        if path.exists() {
            // Verify existing object on disk is intact (defense in depth).
            let existing = fs::read(&path).map_err(|e| CasError::Io {
                path: path.clone(),
                message: e.to_string(),
            })?;
            let actual = sha256(&existing);
            if actual != digest {
                return Err(CasError::CorruptObject {
                    expected: digest,
                    actual,
                    path,
                });
            }
            return Ok(digest);
        }
        atomic_write(&path, bytes)?;
        Ok(digest)
    }

    /// Compresses an export cone via `zstd -q -3` (preserving already-valid zstd frames) and
    /// stores it under `.cas/objects/<sha256(uncompressed_bytes)>`, returning
    /// `(uncompressed_digest, stored_bytes)`.
    ///
    /// Independent of zstd compression level: two zstd frames for the same NDJSON always
    /// produce the identical `uncompressed_digest`.
    pub fn put_verified_export_object(
        &self,
        export_bytes: &[u8],
    ) -> Result<(Digest, Vec<u8>), CasError> {
        let (raw_bytes, stored_bytes) = if is_zstd_bytes(export_bytes) {
            let raw = zstd_decompress(export_bytes).map_err(|e| {
                CasError::InvalidInput(format!("invalid zstd export cone: {e}"))
            })?;
            (raw, export_bytes.to_vec())
        } else {
            let stored = Self::encode_export_for_storage(export_bytes)?;
            (export_bytes.to_vec(), stored)
        };
        let raw_digest = sha256(&raw_bytes);
        let path = self.object_path(raw_digest);
        if path.exists() {
            // Verify existing object on disk decompresses to exact `raw_digest`.
            self.verify_export_object_integrity(raw_digest)?;
            return Ok((raw_digest, stored_bytes));
        }
        atomic_write(&path, &stored_bytes)?;
        Ok((raw_digest, stored_bytes))
    }

    /// Reads an object from `.cas/objects/<sha256>`, failing closed if tampered.
    pub fn get_verified_object(&self, digest: Digest) -> Result<Vec<u8>, CasError> {
        let path = self.object_path(digest);
        if !path.is_file() {
            return Err(CasError::NotFound {
                what: format!("verified object {digest}"),
            });
        }
        let bytes = fs::read(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        let actual = sha256(&bytes);
        if actual != digest {
            return Err(CasError::CorruptObject {
                expected: digest,
                actual,
                path,
            });
        }
        Ok(bytes)
    }

    /// Reads a verified export cone object from `.cas/objects/<uncompressed_sha256>`,
    /// transparently decompressing zstd frames (bounded against decompression bombs) and
    /// ALWAYS verifying `SHA256(uncompressed_bytes) == expected_raw_digest` (failing closed
    /// with `CasError::CorruptObject` on any zstd framing error or hash mismatch).
    pub fn get_verified_export_object(
        &self,
        expected_raw_digest: Digest,
    ) -> Result<Vec<u8>, CasError> {
        let path = self.object_path(expected_raw_digest);
        if !path.is_file() {
            return Err(CasError::NotFound {
                what: format!("verified export object {expected_raw_digest}"),
            });
        }
        let meta = fs::metadata(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        if meta.len() > MAX_ZSTD_OUTPUT_BYTES as u64 {
            return Err(CasError::CorruptRecord {
                digest: expected_raw_digest,
                reason: format!(
                    "stored export object size {} exceeds cap {MAX_ZSTD_OUTPUT_BYTES}",
                    meta.len()
                ),
            });
        }
        let disk_bytes = fs::read(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        let raw_bytes = if is_zstd_bytes(&disk_bytes) {
            zstd_decompress(&disk_bytes).map_err(|_| CasError::CorruptObject {
                expected: expected_raw_digest,
                actual: sha256(&disk_bytes),
                path: path.clone(),
            })?
        } else {
            disk_bytes
        };
        let actual = sha256(&raw_bytes);
        if actual != expected_raw_digest {
            return Err(CasError::CorruptObject {
                expected: expected_raw_digest,
                actual,
                path,
            });
        }
        Ok(raw_bytes)
    }

    /// Streams and verifies an export cone object at `.cas/objects/<uncompressed_sha256>`
    /// directly into `Hasher` without materializing the full uncompressed payload in memory,
    /// enforcing `MAX_ZSTD_OUTPUT_BYTES` and `DEFAULT_ZSTD_TIMEOUT` and failing closed with
    /// `CasError::CorruptObject` on any framing error or uncompressed digest mismatch.
    pub fn verify_export_object_integrity(
        &self,
        expected_raw_digest: Digest,
    ) -> Result<(), CasError> {
        let path = self.object_path(expected_raw_digest);
        let meta = match fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Err(CasError::NotFound {
                    what: format!("verified export object {expected_raw_digest}"),
                });
            }
            Err(e) => {
                return Err(CasError::Io {
                    path: path.clone(),
                    message: e.to_string(),
                });
            }
        };
        if !meta.file_type().is_file() {
            return Err(CasError::NotFound {
                what: format!("verified export object {expected_raw_digest}"),
            });
        }
        if meta.len() > MAX_ZSTD_OUTPUT_BYTES as u64 {
            return Err(CasError::CorruptRecord {
                digest: expected_raw_digest,
                reason: format!(
                    "stored export object size {} exceeds cap {MAX_ZSTD_OUTPUT_BYTES}",
                    meta.len()
                ),
            });
        }
        let mut file = File::open(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        let mut head = [0u8; 64 * 1024];
        let mut head_len = 0usize;
        while head_len < 4 {
            match file.read(&mut head[head_len..]) {
                Ok(0) => break,
                Ok(n) => head_len += n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => {
                    return Err(CasError::Io {
                        path: path.clone(),
                        message: e.to_string(),
                    });
                }
            }
        }
        if is_zstd_bytes(&head[..head_len]) {
            file.seek(SeekFrom::Start(0)).map_err(|e| CasError::Io {
                path: path.clone(),
                message: e.to_string(),
            })?;
            let bin = find_zstd_bin().map_err(|e| CasError::Io {
                path: path.clone(),
                message: e.to_string(),
            })?;
            let mut child = Command::new(&bin)
                .env_clear()
                .args(["-q", "-d", "-c"])
                .stdin(Stdio::from(file))
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .map_err(|e| CasError::Io {
                    path: path.clone(),
                    message: format!("failed to spawn '{}': {e}", bin.display()),
                })?;
            let mut stdout_pipe = child.stdout.take().ok_or_else(|| CasError::Io {
                path: path.clone(),
                message: "missing zstd stdout pipe".to_string(),
            })?;
            let mut stderr_pipe = child.stderr.take().ok_or_else(|| CasError::Io {
                path: path.clone(),
                message: "missing zstd stderr pipe".to_string(),
            })?;
            let limit_exceeded = AtomicBool::new(false);
            let (hash_res, status_ok) = thread::scope(|scope| {
                let lim_ref = &limit_exceeded;
                let reader = scope.spawn(move || -> std::io::Result<Digest> {
                    let mut hasher = Hasher::new();
                    let mut buf = [0u8; 64 * 1024];
                    let mut total = 0usize;
                    loop {
                        match stdout_pipe.read(&mut buf) {
                            Ok(0) => break,
                            Ok(n) => {
                                total = total.saturating_add(n);
                                if total > MAX_ZSTD_OUTPUT_BYTES {
                                    lim_ref.store(true, Ordering::Release);
                                    drop(stdout_pipe);
                                    return Ok(hasher.finalize());
                                }
                                hasher.update(&buf[..n]);
                            }
                            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                            Err(e) => return Err(e),
                        }
                    }
                    Ok(hasher.finalize())
                });
                let err_drainer = scope.spawn(move || {
                    let mut drain = [0u8; 4096];
                    let mut read_total = 0usize;
                    while read_total < 64 * 1024 {
                        match stderr_pipe.read(&mut drain) {
                            Ok(0) => break,
                            Ok(n) => read_total += n,
                            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                            Err(_) => break,
                        }
                    }
                });
                let started = Instant::now();
                let ok = loop {
                    if limit_exceeded.load(Ordering::Acquire) {
                        let _ = child.kill();
                        let _ = child.wait();
                        break false;
                    }
                    match child.try_wait() {
                        Ok(Some(st)) => break st.success(),
                        Ok(None) => {
                            if started.elapsed() >= DEFAULT_ZSTD_TIMEOUT {
                                let _ = child.kill();
                                let _ = child.wait();
                                break false;
                            }
                            thread::sleep(Duration::from_millis(2));
                        }
                        Err(_) => {
                            let _ = child.kill();
                            let _ = child.wait();
                            break false;
                        }
                    }
                };
                let _ = err_drainer.join();
                let h = reader
                    .join()
                    .unwrap_or_else(|_| Err(std::io::Error::other("zstd hash reader panicked")));
                (h, ok)
            });
            if limit_exceeded.load(Ordering::Acquire) || !status_ok {
                let actual = fs::read(&path)
                    .map(|b| sha256(&b))
                    .unwrap_or_else(|_| sha256(b""));
                return Err(CasError::CorruptObject {
                    expected: expected_raw_digest,
                    actual,
                    path,
                });
            }
            let actual = hash_res.map_err(|e| CasError::Io {
                path: path.clone(),
                message: e.to_string(),
            })?;
            if actual != expected_raw_digest {
                return Err(CasError::CorruptObject {
                    expected: expected_raw_digest,
                    actual,
                    path,
                });
            }
            Ok(())
        } else {
            let mut hasher = Hasher::new();
            hasher.update(&head[..head_len]);
            let mut total = head_len;
            loop {
                match file.read(&mut head) {
                    Ok(0) => break,
                    Ok(n) => {
                        total = total.saturating_add(n);
                        if total > MAX_ZSTD_OUTPUT_BYTES {
                            return Err(CasError::CorruptRecord {
                                digest: expected_raw_digest,
                                reason: format!(
                                    "stored export object size exceeds cap {MAX_ZSTD_OUTPUT_BYTES}"
                                ),
                            });
                        }
                        hasher.update(&head[..n]);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        return Err(CasError::Io {
                            path: path.clone(),
                            message: e.to_string(),
                        });
                    }
                }
            }
            let actual = hasher.finalize();
            if actual != expected_raw_digest {
                return Err(CasError::CorruptObject {
                    expected: expected_raw_digest,
                    actual,
                    path,
                });
            }
            Ok(())
        }
    }

    fn put_admission_blobs(
        &self,
        export_digests: &[Digest],
        blobs: &[&[u8]],
    ) -> Result<(), CasError> {
        for blob in blobs {
            if is_zstd_bytes(blob) || export_digests.contains(&sha256(blob)) {
                let _ = self.put_verified_export_object(blob)?;
            } else {
                let _ = self.put_verified_object(blob)?;
            }
        }
        Ok(())
    }

    fn verify_receipt_objects(&self, body: &ReceiptBody) -> Result<(), CasError> {
        for obj in body.non_export_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        let exports = body.export_object_digests();
        match exports.as_slice() {
            [] => Ok(()),
            [only] => self.verify_export_object_integrity(*only),
            many => thread::scope(|scope| {
                let handles: Vec<_> = many
                    .iter()
                    .map(|&exp| scope.spawn(move || self.verify_export_object_integrity(exp)))
                    .collect();
                for h in handles {
                    h.join().map_err(|_| {
                        CasError::InvalidInput("export verification worker thread panicked".into())
                    })??;
                }
                Ok(())
            }),
        }
    }

    fn verify_receipt_target_cone(
        &self,
        receipt: &AdmissionReceipt,
        repo_root: Option<&Path>,
        context: &str,
    ) -> Result<(), CasError> {
        receipt
            .body
            .validate_target_cone_fields()
            .map_err(|reason| CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason,
            })?;
        if receipt.body.target_cone_id.is_empty() {
            return Ok(());
        }
        let root = repo_root.ok_or_else(|| {
            CasError::InvalidInput(format!(
                "cannot verify non-empty target_cone_id {} ({context}, modules={:?}) without repo_root",
                receipt.body.target_cone_id, receipt.body.target_modules
            ))
        })?;
        let live_cone =
            target_cone_identity_digest(root, &receipt.body.target_modules).map_err(|e| {
                CasError::InvalidInput(format!(
                    "failed to recompute target_cone_id for {context}: {e}"
                ))
            })?;
        if live_cone != receipt.body.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: live_cone,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: context.to_string(),
            });
        }
        Ok(())
    }

    /// Reads and parses a verified JSON object from `.cas/verified/objects/<digest>`.
    pub fn get_verified_json_object(&self, digest: Digest) -> Result<JsonValue, CasError> {
        let bytes = self.get_verified_object(digest)?;
        let text = std::str::from_utf8(&bytes).map_err(|e| CasError::CorruptRecord {
            digest,
            reason: format!("non-UTF-8 JSON object: {e}"),
        })?;
        parse_json(text).map_err(|e| CasError::CorruptRecord {
            digest,
            reason: format!("malformed JSON object: {e}"),
        })
    }

    // -----------------------------------------------------------------------
    // Verified receipts (`.cas/verified/receipts/<sha256>.json`)
    // -----------------------------------------------------------------------

    /// Persists an immutable admission receipt in `.cas/verified/receipts/<id>.json` AND stores
    /// its canonical body bytes in `.cas/verified/objects/<id>` so lineage tracing is self-contained.
    pub fn put_verified_receipt(&self, receipt: &AdmissionReceipt) -> Result<Digest, CasError> {
        receipt
            .body
            .validate_target_cone_fields()
            .map_err(CasError::InvalidInput)?;
        let canonical_bytes = receipt.body.canonical_json_bytes();
        let computed = sha256(&canonical_bytes);
        if computed != receipt.receipt_id {
            return Err(CasError::InvalidInput(format!(
                "receipt_id {} does not match canonical body SHA-256 {computed}",
                receipt.receipt_id
            )));
        }
        self.put_verified_object(&canonical_bytes)?;
        let path = self.receipt_path(computed);
        if !path.exists() {
            let pretty = receipt.to_json().to_pretty_string();
            atomic_write(&path, pretty.as_bytes())?;
        } else {
            // Verify integrity of existing receipt on disk.
            let _ = self.get_verified_receipt(computed)?;
        }
        Ok(computed)
    }

    /// Reads and cryptographically verifies an admission receipt from `.cas/verified/receipts/`.
    pub fn get_verified_receipt(&self, receipt_id: Digest) -> Result<AdmissionReceipt, CasError> {
        let path = self.receipt_path(receipt_id);
        if !path.is_file() {
            return Err(CasError::NotFound {
                what: format!("verified receipt {receipt_id}"),
            });
        }
        let bytes = fs::read(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        AdmissionReceipt::parse_and_verify(receipt_id, &bytes, &path)
    }

    /// Lists and verifies all admission receipts in `.cas/receipts/` under a shared read lock.
    pub fn list_verified_receipts(&self) -> Result<Vec<AdmissionReceipt>, CasError> {
        let _lock = self.lock_shared()?;
        self.list_verified_receipts_unlocked()
    }

    fn list_verified_receipts_unlocked(&self) -> Result<Vec<AdmissionReceipt>, CasError> {
        let dir = self.receipts_dir();
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        let mut filenames = Vec::new();
        for entry_res in fs::read_dir(&dir).map_err(|e| CasError::Io {
            path: dir.clone(),
            message: e.to_string(),
        })? {
            let entry = entry_res.map_err(|e| CasError::Io {
                path: dir.clone(),
                message: e.to_string(),
            })?;
            let path = entry.path();
            if !path.is_file() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.ends_with(".tmp") {
                continue;
            }
            filenames.push((name, path));
        }
        filenames.sort_by(|a, b| a.0.cmp(&b.0));

        let mut receipts = Vec::with_capacity(filenames.len());
        for (name, path) in filenames {
            let hex = name
                .strip_suffix(".json")
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: path.clone(),
                    reason: format!("unexpected non-.json file '{name}' in receipts/"),
                })?;
            let id = Digest::from_hex(hex).map_err(|e| CasError::CorruptReceipt {
                path: path.clone(),
                reason: format!("invalid receipt filename digest: {e}"),
            })?;
            let bytes = fs::read(&path).map_err(|e| CasError::Io {
                path: path.clone(),
                message: e.to_string(),
            })?;
            receipts.push(AdmissionReceipt::parse_and_verify(id, &bytes, &path)?);
        }
        Ok(receipts)
    }

    // -----------------------------------------------------------------------
    // Checksummed verified heads & InstallRecord hash chains
    // -----------------------------------------------------------------------

    /// Reads and verifies a checksummed head under `.cas/verified/heads/<slot>`.
    pub fn read_head(&self, slot: &HeadSlot) -> Result<Option<ChecksummedHead>, CasError> {
        let path = self.head_path(slot);
        if !path.is_file() {
            return Ok(None);
        }
        let bytes = fs::read(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        let head = ChecksummedHead::parse_and_verify(&slot.canonical_slot_key(), &bytes, &path)?;
        Ok(Some(head))
    }

    /// Writes a new `InstallRecord` into `.cas/objects/` and atomically updates the
    /// checksummed head file `.cas/heads/<slot>`. Caller MUST hold `lock_exclusive()`.
    fn write_install_head_locked(
        &self,
        slot: &HeadSlot,
        target_digest: Digest,
        prev_record_digest: Option<Digest>,
        core_kernel_id: CoreKernelId,
        target_cone_id: TargetConeId,
        reason: impl Into<String>,
    ) -> Result<Digest, CasError> {
        self.ensure_verified_layout()?;
        let record = InstallRecord {
            schema_version: 2,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest,
            prev_record_digest,
            core_kernel_id,
            target_cone_id,
            reason: reason.into(),
        };
        let rec_bytes = record.to_json().to_canonical_string().into_bytes();
        let rec_digest = self.put_verified_object(&rec_bytes)?;
        let head = ChecksummedHead::new(&slot.canonical_slot_key(), rec_digest);
        let head_bytes = head.to_json().to_pretty_string().into_bytes();
        atomic_write(&self.head_path(slot), &head_bytes)?;
        Ok(rec_digest)
    }

    /// Reads and cryptographically verifies the entire hash-linked `InstallRecord` chain
    /// starting at `head_record_digest` down to genesis (`prev_record_digest == None`).
    pub fn verify_install_chain(
        &self,
        slot: &HeadSlot,
        head_record_digest: Digest,
    ) -> Result<Vec<(Digest, InstallRecord)>, CasError> {
        let expected_slot = slot.canonical_slot_key();
        let expected_kind = slot.kind();
        let mut chain = Vec::new();
        let mut visited = BTreeSet::new();
        let mut cur = Some(head_record_digest);

        while let Some(digest) = cur {
            if !visited.insert(digest) {
                return Err(CasError::CorruptRecord {
                    digest,
                    reason: "cycle detected in InstallRecord prev_record_digest chain".to_string(),
                });
            }
            let val = self.get_verified_json_object(digest)?;
            let rec = InstallRecord::from_json(&val).map_err(|reason| CasError::CorruptRecord {
                digest,
                reason,
            })?;
            if rec.slot != expected_slot {
                return Err(CasError::CorruptRecord {
                    digest,
                    reason: format!(
                        "InstallRecord slot mismatch: expected '{expected_slot}', found '{}'",
                        rec.slot
                    ),
                });
            }
            if rec.kind != expected_kind {
                return Err(CasError::CorruptRecord {
                    digest,
                    reason: format!(
                        "InstallRecord kind mismatch: expected '{}', found '{}'",
                        expected_kind.as_str(),
                        rec.kind.as_str()
                    ),
                });
            }
            cur = rec.prev_record_digest;
            chain.push((digest, rec));
        }
        Ok(chain)
    }

    /// Reads the active `MapElitesArchive` snapshot from `.cas/verified/heads/archive/<behavior_id>`
    /// under a shared read lock.
    pub fn read_archive(
        &self,
        behavior_id: BehaviorId,
    ) -> Result<Option<(Digest, MapElitesArchive)>, CasError> {
        let _lock = self.lock_shared()?;
        self.read_archive_unlocked(behavior_id)
    }

    fn read_archive_unlocked(
        &self,
        behavior_id: BehaviorId,
    ) -> Result<Option<(Digest, MapElitesArchive)>, CasError> {
        let slot = HeadSlot::Archive(behavior_id);
        let Some(head) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let target = chain[0].1.target_digest;
        let val = self.get_verified_json_object(target)?;
        let archive = MapElitesArchive::from_json(&val).map_err(|reason| CasError::CorruptRecord {
            digest: target,
            reason,
        })?;
        Ok(Some((head.record_digest, archive)))
    }

    // -----------------------------------------------------------------------
    // RecoveryRequired fail-closed guard
    // -----------------------------------------------------------------------

    /// Verifies that no verified receipt or authoritative head is missing its companion head.
    ///
    /// Fails closed with `CasError::RecoveryRequired` if:
    /// - any `AppAdmission` receipt's `behavior_id` lacks `.cas/verified/heads/app/<behavior_id>`
    ///   OR `.cas/verified/heads/archive/<behavior_id>`, OR
    /// - any existing `.cas/verified/heads/app/<behavior_id>` lacks `.cas/verified/heads/archive/<behavior_id>`, OR
    /// - any `CheckerAdmission` receipt's `bin_digest` lacks `.cas/verified/heads/checker/<bin_digest>`, OR
    /// - any `StdlibAdmission` receipt exists while `.cas/verified/heads/stdlib` is missing.
    pub fn check_recovery_invariant(&self) -> Result<(), CasError> {
        let _lock = self.lock_shared()?;
        self.check_recovery_invariant_unlocked()
    }

    fn check_recovery_invariant_unlocked(&self) -> Result<(), CasError> {
        let receipts = self.list_verified_receipts_unlocked()?;
        let mut missing_apps: BTreeMap<BehaviorId, Vec<Digest>> = BTreeMap::new();
        let mut missing_archives: BTreeMap<BehaviorId, Vec<Digest>> = BTreeMap::new();
        let mut missing_refutations: BTreeMap<BehaviorId, Vec<Digest>> = BTreeMap::new();
        let mut missing_lifts: BTreeMap<BehaviorId, Vec<Digest>> = BTreeMap::new();
        let mut missing_checkers: Vec<Digest> = Vec::new();
        let mut missing_compilers: Vec<Digest> = Vec::new();
        let mut missing_stdlibs: Vec<Digest> = Vec::new();

        for r in &receipts {
            match r.body.kind {
                ReceiptKind::AppAdmission => {
                    let bid = r.body.behavior_id.ok_or_else(|| CasError::CorruptReceipt {
                        path: self.receipt_path(r.receipt_id),
                        reason: "AppAdmission receipt missing behavior_id".to_string(),
                    })?;
                    if !self.head_path(&HeadSlot::App(bid)).is_file() {
                        missing_apps.entry(bid).or_default().push(r.receipt_id);
                    }
                    if !self.head_path(&HeadSlot::Archive(bid)).is_file() {
                        missing_archives.entry(bid).or_default().push(r.receipt_id);
                    }
                }
                ReceiptKind::RefutationAdmission => {
                    let bid = r.body.behavior_id.ok_or_else(|| CasError::CorruptReceipt {
                        path: self.receipt_path(r.receipt_id),
                        reason: "RefutationAdmission receipt missing behavior_id".to_string(),
                    })?;
                    if !self.head_path(&HeadSlot::Refutation(bid)).is_file() {
                        missing_refutations
                            .entry(bid)
                            .or_default()
                            .push(r.receipt_id);
                    }
                }
                ReceiptKind::LiftAdmission => {
                    let bid = r.body.behavior_id.ok_or_else(|| CasError::CorruptReceipt {
                        path: self.receipt_path(r.receipt_id),
                        reason: "LiftAdmission receipt missing behavior_id".to_string(),
                    })?;
                    if !self.head_path(&HeadSlot::Lift(bid)).is_file() {
                        missing_lifts.entry(bid).or_default().push(r.receipt_id);
                    }
                }
                ReceiptKind::CheckerAdmission => {
                    if !self
                        .head_path(&HeadSlot::Checker(r.body.bin_digest))
                        .is_file()
                    {
                        missing_checkers.push(r.receipt_id);
                    }
                }
                ReceiptKind::CompilerAdmission => {
                    if !self.head_path(&HeadSlot::Compiler).is_file() {
                        missing_compilers.push(r.receipt_id);
                    }
                }
                ReceiptKind::StdlibAdmission => {
                    if !self.head_path(&HeadSlot::Stdlib).is_file() {
                        missing_stdlibs.push(r.receipt_id);
                    }
                }
            }
        }

        // Also guard every existing `heads/app/<bid>` head against missing `heads/archive/<bid>`.
        let heads = self.list_verified_heads_unlocked()?;
        for (slot, _) in &heads {
            if let HeadSlot::App(bid) = slot
                && !self.head_path(&HeadSlot::Archive(*bid)).is_file()
            {
                missing_archives.entry(*bid).or_default();
            }
        }

        if let Some((bid, orphans)) = missing_apps.into_iter().next() {
            return Err(CasError::RecoveryRequired {
                reason: "verified receipts exist in .cas/receipts/ without an authoritative head in .cas/heads/app/".to_string(),
                behavior_id: Some(bid),
                orphan_receipts: orphans,
            });
        }
        if let Some((bid, orphans)) = missing_archives.into_iter().next() {
            return Err(CasError::RecoveryRequired {
                reason: "verified app head or receipts exist without an authoritative archive head in .cas/heads/archive/".to_string(),
                behavior_id: Some(bid),
                orphan_receipts: orphans,
            });
        }
        if let Some((bid, orphans)) = missing_refutations.into_iter().next() {
            return Err(CasError::RecoveryRequired {
                reason: "verified refutation receipts exist without an authoritative head in .cas/heads/refutation/".to_string(),
                behavior_id: Some(bid),
                orphan_receipts: orphans,
            });
        }
        if let Some((bid, orphans)) = missing_lifts.into_iter().next() {
            return Err(CasError::RecoveryRequired {
                reason: "verified lift receipts exist without an authoritative head in .cas/heads/lift/".to_string(),
                behavior_id: Some(bid),
                orphan_receipts: orphans,
            });
        }
        if !missing_checkers.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified checker receipts exist without an authoritative head in .cas/heads/checker/".to_string(),
                behavior_id: None,
                orphan_receipts: missing_checkers,
            });
        }
        if !missing_compilers.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified compiler receipts exist without an authoritative head in .cas/heads/compiler".to_string(),
                behavior_id: None,
                orphan_receipts: missing_compilers,
            });
        }
        if !missing_stdlibs.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified stdlib receipts exist without an authoritative head in .cas/heads/stdlib".to_string(),
                behavior_id: None,
                orphan_receipts: missing_stdlibs,
            });
        }
        Ok(())
    }

    fn check_app_head_not_orphaned(&self, behavior_id: BehaviorId) -> Result<(), CasError> {
        let app_exists = self.head_path(&HeadSlot::App(behavior_id)).is_file();
        let arch_exists = self.head_path(&HeadSlot::Archive(behavior_id)).is_file();
        if app_exists && arch_exists {
            return Ok(());
        }
        if app_exists && !arch_exists {
            let orphans: Vec<Digest> = self
                .list_verified_receipts_unlocked()?
                .into_iter()
                .filter(|r| {
                    r.body.kind == ReceiptKind::AppAdmission
                        && r.body.behavior_id == Some(behavior_id)
                })
                .map(|r| r.receipt_id)
                .collect();
            return Err(CasError::RecoveryRequired {
                reason: "archive head file .cas/heads/archive/<behavior_id> is missing while app head exists; refusing to silently reset archive".to_string(),
                behavior_id: Some(behavior_id),
                orphan_receipts: orphans,
            });
        }
        let receipts = self.list_verified_receipts_unlocked()?;
        let orphans: Vec<Digest> = receipts
            .into_iter()
            .filter(|r| {
                r.body.kind == ReceiptKind::AppAdmission && r.body.behavior_id == Some(behavior_id)
            })
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "head file .cas/heads/app/<behavior_id> is missing while prior verified receipts exist; refusing to silently reset to genesis".to_string(),
                behavior_id: Some(behavior_id),
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }

    fn verify_receipt_kernel_quorum(&self, receipt: &AdmissionReceipt) -> Result<(), CasError> {
        if !receipt.body.sandboxed {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!(
                    "receipt {} was not verified inside sandbox (sandboxed=false)",
                    receipt.receipt_id
                ),
            });
        }
        if receipt.body.kernels_total < MIN_PARANOID_KERNELS as u64
            || receipt.body.kernels_ok != receipt.body.kernels_total
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!(
                    "receipt {} fails paranoid kernel quorum ({}/{}, required >= {MIN_PARANOID_KERNELS})",
                    receipt.receipt_id, receipt.body.kernels_ok, receipt.body.kernels_total
                ),
            });
        }
        Ok(())
    }

    /// Verifies receipt sandboxing, paranoid kernel quorum, and transitive `checker_mode` trust:
    /// - `"root"` passes directly after sandbox + quorum checks.
    /// - `"k1:<hex>"` is permitted ONLY for `AppAdmission` and MUST transitively resolve
    ///   `.cas/heads/checker/<hex>` with matching `kernel_id`, `sandboxed == true`,
    ///   `checker_mode == "root"`, and >=6 root kernels.
    /// - `"compiler:<hex>"` is permitted ONLY for `AppAdmission` and MUST transitively resolve
    ///   a `CompilerAdmission` receipt for `<hex>` along `.cas/heads/compiler`'s verified
    ///   `InstallRecord` lineage with matching `kernel_id`, `sandboxed == true`,
    ///   `checker_mode == "root"`, >=6 root kernels, and intact binary + export blobs.
    pub(crate) fn verify_receipt_checker_trust(
        &self,
        receipt: &AdmissionReceipt,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<(), CasError> {
        receipt
            .body
            .validate_target_cone_fields()
            .map_err(|reason| CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason,
            })?;
        self.verify_receipt_kernel_quorum(receipt)?;
        match receipt.body.checker_mode.as_str() {
            "root" => Ok(()),
            s if s.starts_with("k1:") => {
                if receipt.body.kind != ReceiptKind::AppAdmission {
                    return Err(CasError::CorruptReceipt {
                        path: self.receipt_path(receipt.receipt_id),
                        reason: format!(
                            "checker_mode '{s}' is only valid for AppAdmission receipts"
                        ),
                    });
                }
                let hex = &s[3..];
                let k1_digest = Digest::from_hex(hex).map_err(|e| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt.receipt_id),
                    reason: format!("invalid k1 checker digest in checker_mode '{s}': {e}"),
                })?;
                let kid = expected_core_kernel_id.unwrap_or(receipt.body.core_kernel_id);
                let k1_rcpt = self.verify_checker_head_unlocked(k1_digest, kid)?;
                if k1_rcpt.body.checker_mode != "root" {
                    return Err(CasError::CorruptReceipt {
                        path: self.receipt_path(k1_rcpt.receipt_id),
                        reason: format!(
                            "K1 checker receipt {} must be rooted in 'root', found '{}'",
                            k1_rcpt.receipt_id, k1_rcpt.body.checker_mode
                        ),
                    });
                }
                Ok(())
            }
            s if s.starts_with("compiler:") => {
                if receipt.body.kind != ReceiptKind::AppAdmission {
                    return Err(CasError::CorruptReceipt {
                        path: self.receipt_path(receipt.receipt_id),
                        reason: format!(
                            "checker_mode '{s}' is only valid for AppAdmission receipts"
                        ),
                    });
                }
                let hex = &s["compiler:".len()..];
                let comp_digest = Digest::from_hex(hex).map_err(|e| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt.receipt_id),
                    reason: format!("invalid compiler digest in checker_mode '{s}': {e}"),
                })?;
                let kid = expected_core_kernel_id.unwrap_or(receipt.body.core_kernel_id);
                let comp_rcpt = self.verify_compiler_in_lineage_unlocked(comp_digest, kid)?;
                if comp_rcpt.body.checker_mode != "root" {
                    return Err(CasError::CorruptReceipt {
                        path: self.receipt_path(comp_rcpt.receipt_id),
                        reason: format!(
                            "Stage-2 compiler receipt {} must be rooted in 'root', found '{}'",
                            comp_rcpt.receipt_id, comp_rcpt.body.checker_mode
                        ),
                    });
                }
                Ok(())
            }
            other => Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!("unrecognized checker_mode '{other}'"),
            }),
        }
    }

    /// Explicitly recovers a missing or corrupt verified app (and/or archive) head from an
    /// existing verified receipt.
    ///
    /// Refuses to overwrite an existing healthy `(app, archive)` head pair unless
    /// `force_rollback` is explicitly `true`.
    pub fn recover_app_head(
        &self,
        behavior_id: BehaviorId,
        receipt_id: Digest,
        core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
        reason: impl Into<String>,
        force_rollback: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        let receipt = self.get_verified_receipt(receipt_id)?;
        if receipt.body.kind != ReceiptKind::AppAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::InvalidInput(format!(
                "receipt {receipt_id} is not an AppAdmission for behavior {behavior_id}"
            )));
        }
        if receipt.body.core_kernel_id != core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("recover_app_head {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(
            &receipt,
            repo_root,
            &format!("recover_app_head {receipt_id}"),
        )?;
        self.verify_receipt_checker_trust(&receipt, Some(core_kernel_id))?;
        self.verify_receipt_objects(&receipt.body)?;
        // Ensure canonical receipt body exists in objects/<receipt_id> and matches verbatim.
        let _ = self.put_verified_receipt(&receipt)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }

        let app_slot = HeadSlot::App(behavior_id);
        let archive_healthy = matches!(self.read_archive_unlocked(behavior_id), Ok(Some(_)));
        let (skip_app_rewrite, prev) = match self.read_head(&app_slot) {
            Ok(Some(existing_head)) => {
                match self.verify_install_chain(&app_slot, existing_head.record_digest) {
                    Ok(chain) => {
                        if archive_healthy && !force_rollback {
                            return Err(CasError::InvalidInput(format!(
                                "verified app head {} is healthy (record {}); refusing to overwrite without --force-rollback",
                                app_slot.canonical_slot_key(),
                                existing_head.record_digest
                            )));
                        }
                        if !archive_healthy && !force_rollback {
                            let head_receipt_id = chain[0].1.target_digest;
                            if head_receipt_id != receipt_id {
                                return Err(CasError::InvalidInput(format!(
                                    "verified app head {} is healthy and points to receipt {}, refusing to roll back to {} while recovering missing archive without --force-rollback",
                                    app_slot.canonical_slot_key(),
                                    head_receipt_id,
                                    receipt_id
                                )));
                            }
                            (true, Some(existing_head.record_digest))
                        } else {
                            (false, Some(existing_head.record_digest))
                        }
                    }
                    Err(_) => {
                        // Existing head chain is corrupt; allow recovery from verified receipt.
                        (false, None)
                    }
                }
            }
            Ok(None) | Err(_) => (false, None),
        };

        let reason_str = reason.into();
        let app_rec = if skip_app_rewrite {
            prev.expect("skip_app_rewrite requires existing healthy app head")
        } else {
            self.write_install_head_locked(
                &app_slot,
                receipt_id,
                prev,
                core_kernel_id,
                receipt.body.target_cone_id,
                reason_str.clone(),
            )?
        };
        // Also ensure archive head includes this receipt.
        let (prev_arch, mut archive) = match self.read_archive_unlocked(behavior_id) {
            Ok(Some((d, a))) => (Some(d), a),
            _ => (None, MapElitesArchive::new()),
        };
        archive.record(
            receipt.body.niche,
            receipt.body.to_candidate_metrics(receipt_id),
        );
        let arch_bytes = archive.to_json().to_canonical_string().into_bytes();
        let arch_blob = self.put_verified_object(&arch_bytes)?;
        let arch_rec = self.write_install_head_locked(
            &HeadSlot::Archive(behavior_id),
            arch_blob,
            prev_arch,
            core_kernel_id,
            TargetConeId::empty(),
            if skip_app_rewrite {
                reason_str
            } else {
                "recover archive head".to_string()
            },
        )?;
        Ok(if skip_app_rewrite { arch_rec } else { app_rec })
    }

    /// Explicitly recovers a missing or corrupt `.cas/heads/stdlib` head from an
    /// existing verified `StdlibAdmission` receipt.
    pub fn recover_stdlib_head(
        &self,
        receipt_id: Digest,
        core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
        reason: impl Into<String>,
        force_rollback: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        let receipt = self.get_verified_receipt(receipt_id)?;
        if receipt.body.kind != ReceiptKind::StdlibAdmission {
            return Err(CasError::InvalidInput(format!(
                "receipt {receipt_id} is not a StdlibAdmission receipt"
            )));
        }
        if receipt.body.core_kernel_id != core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("recover_stdlib_head {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(
            &receipt,
            repo_root,
            &format!("recover_stdlib_head {receipt_id}"),
        )?;
        self.verify_receipt_checker_trust(&receipt, Some(core_kernel_id))?;

        let man_digest = receipt.body.stdlib_digest.ok_or_else(|| CasError::CorruptReceipt {
            path: self.receipt_path(receipt_id),
            reason: "StdlibAdmission receipt missing stdlib_digest (manifest digest)".to_string(),
        })?;
        let val = self.get_verified_json_object(man_digest)?;
        let manifest = StdlibManifest::from_json(&val).map_err(|reason| CasError::CorruptRecord {
            digest: man_digest,
            reason,
        })?;
        for m in &manifest.modules {
            validate_stdlib_module_name(&m.module_name)
                .map_err(|e| CasError::InvalidInput(e.to_string()))?;
            let _ = self.get_verified_object(m.source_digest)?;
            let _ = self.get_verified_object(m.olean_digest)?;
            self.verify_export_object_integrity(m.export_digest)?;
        }
        self.verify_receipt_objects(&receipt.body)?;
        let _ = self.put_verified_receipt(&receipt)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }

        let slot = HeadSlot::Stdlib;
        let prev = match self.read_head(&slot) {
            Ok(Some(existing_head)) => {
                if self
                    .verify_install_chain(&slot, existing_head.record_digest)
                    .is_ok()
                {
                    if !force_rollback {
                        return Err(CasError::InvalidInput(format!(
                            "verified stdlib head is healthy (record {}); refusing to overwrite without --force-rollback",
                            existing_head.record_digest
                        )));
                    }
                    Some(existing_head.record_digest)
                } else {
                    None
                }
            }
            Ok(None) | Err(_) => None,
        };

        self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            core_kernel_id,
            receipt.body.target_cone_id,
            reason,
        )
    }

    // -----------------------------------------------------------------------
    // Verified admissions & promotion (`.cas/verified/`)
    // -----------------------------------------------------------------------

    /// Admits a verified RV64IM application receipt and its raw verified object blobs into
    /// `.cas/verified/` atomically under `lock_exclusive()`.
    ///
    /// - Checks `RecoveryRequired` fail-closed guard if `heads/app/<behavior_id>` is missing.
    /// - When `promote` is true on a non-genesis head, verifies monotone dominance (or
    ///   `kernel_id` epoch upgrade) BEFORE writing objects, receipts, or archive state.
    /// - Writes all provided `blobs` under the exclusive lock so concurrent `gc` can never
    ///   race with object admission.
    /// - Persists the receipt and updates `.cas/verified/heads/archive/<behavior_id>` (MAP-Elites + Pareto).
    /// - On genesis (0 prior receipts for `<behavior_id>`), establishes the initial verified head
    ///   at `.cas/verified/heads/app/<behavior_id>`.
    pub fn admit_verified_app(
        &self,
        receipt: &AdmissionReceipt,
        blobs: &[&[u8]],
        promote: bool,
        strict_5d: bool,
    ) -> Result<AppAdmissionOutcome, CasError> {
        self.admit_verified_app_with_repo_root(receipt, blobs, promote, strict_5d, None)
    }

    /// Same as `admit_verified_app`, additionally accepting an optional live `repo_root` so
    /// `--promote` can check whether an existing head's *own* `target_modules` have genuinely
    /// been invalidated on disk (without allowing an unrelated `target_cone_id` difference on
    /// a candidate to bypass monotone Pareto dominance).
    pub fn admit_verified_app_with_repo_root(
        &self,
        receipt: &AdmissionReceipt,
        blobs: &[&[u8]],
        promote: bool,
        strict_5d: bool,
        repo_root: Option<&Path>,
    ) -> Result<AppAdmissionOutcome, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;

        receipt
            .body
            .validate_target_cone_fields()
            .map_err(CasError::InvalidInput)?;
        let behavior_id = receipt.body.behavior_id.ok_or_else(|| {
            CasError::InvalidInput("AppAdmission receipt must have behavior_id".to_string())
        })?;
        if receipt.body.kind != ReceiptKind::AppAdmission {
            return Err(CasError::InvalidInput(
                "expected AppAdmission receipt".to_string(),
            ));
        }
        self.verify_receipt_checker_trust(receipt, None)?;

        // Fail closed if head was deleted while prior verified receipts exist!
        self.check_app_head_not_orphaned(behavior_id)?;

        // If promoting onto an existing head, validate promotion eligibility BEFORE writing
        // any objects, receipts, or archive updates (atomic reject on failed promotion).
        let app_slot = HeadSlot::App(behavior_id);
        let existing_head = self.read_head(&app_slot)?;
        if let Some(ref cur_head) = existing_head
            && promote
        {
            let _ = self.check_promotion_eligible_locked(
                behavior_id,
                cur_head,
                receipt,
                repo_root,
                strict_5d,
            )?;
        }

        // Write all verified blobs under the exclusive lock (eliminates GC lock race),
        // storing export cones compressed under their uncompressed SHA-256 digest.
        self.put_admission_blobs(&receipt.body.export_object_digests(), blobs)?;

        // Verify all referenced blobs exist and pass SHA-256 verification before admitting receipt.
        self.verify_receipt_objects(&receipt.body)?;

        // Validate RV64 binary encoding (strict Zkr gating)!
        let allow_zkr = receipt.body.niche.isa_profile == IsaProfile::Rv64ImaZkr;
        let bin_bytes = self.get_verified_object(receipt.body.bin_digest)?;
        let _ = decode_program_bytes_with_zkr(&bin_bytes, allow_zkr).map_err(|e| {
            CasError::InvalidInput(format!("invalid RV64 binary in AppAdmission: {e}"))
        })?;

        let receipt_id = self.put_verified_receipt(receipt)?;

        // Update MAP-Elites + 5-axis Pareto archive head.
        let arch_slot = HeadSlot::Archive(behavior_id);
        let (prev_arch, mut archive) = match self.read_archive_unlocked(behavior_id)? {
            Some((d, a)) => (Some(d), a),
            None => (None, MapElitesArchive::new()),
        };
        let archive_outcome = archive.record(
            receipt.body.niche,
            receipt.body.to_candidate_metrics(receipt_id),
        );
        let arch_bytes = archive.to_json().to_canonical_string().into_bytes();
        let arch_blob = self.put_verified_object(&arch_bytes)?;
        let archive_record_digest = self.write_install_head_locked(
            &arch_slot,
            arch_blob,
            prev_arch,
            receipt.body.core_kernel_id,
            TargetConeId::empty(),
            format!("archive admission {receipt_id} ({archive_outcome:?})"),
        )?;

        // Update app head if genesis OR explicitly promoted via monotone dominance / epoch upgrade.
        let (was_genesis, promoted_head_record) = match existing_head {
            None => {
                let rec_dig = self.write_install_head_locked(
                    &app_slot,
                    receipt_id,
                    None,
                    receipt.body.core_kernel_id,
                    receipt.body.target_cone_id,
                    format!("genesis verified admission {receipt_id}"),
                )?;
                (true, Some(rec_dig))
            }
            Some(cur_head) if promote => {
                let rec_dig = self.promote_app_locked(
                    behavior_id,
                    cur_head,
                    receipt,
                    repo_root,
                    strict_5d,
                )?;
                (false, Some(rec_dig))
            }
            Some(_) => (false, None),
        };

        Ok(AppAdmissionOutcome {
            receipt_id,
            archive_outcome,
            archive_record_digest,
            promoted_head_record,
            was_genesis,
        })
    }

    /// Promotes an already-admitted verified receipt to `.cas/heads/app/<behavior_id>`
    /// iff it strictly dominates the current active head under monotone `CostVec` (or 5D with `strict_5d`),
    /// OR upgrades across a `(core_kernel_id, target_cone_id)` epoch boundary.
    pub fn promote_verified_app(
        &self,
        behavior_id: BehaviorId,
        receipt_id: Digest,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
        strict_5d: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        self.check_app_head_not_orphaned(behavior_id)?;

        let receipt = self.get_verified_receipt(receipt_id)?;
        if receipt.body.kind != ReceiptKind::AppAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::InvalidInput(format!(
                "receipt {receipt_id} does not belong to behavior {behavior_id}"
            )));
        }
        if receipt.body.core_kernel_id != expected_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: expected_core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("promote receipt {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(
            &receipt,
            repo_root,
            &format!("promote receipt {receipt_id}"),
        )?;
        self.verify_receipt_checker_trust(&receipt, Some(expected_core_kernel_id))?;
        self.verify_receipt_objects(&receipt.body)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }

        let app_slot = HeadSlot::App(behavior_id);
        let cur_head = self.read_head(&app_slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified app head for {behavior_id}"),
        })?;
        self.promote_app_locked(behavior_id, cur_head, &receipt, repo_root, strict_5d)
    }

    fn check_promotion_eligible_locked(
        &self,
        behavior_id: BehaviorId,
        cur_head: &ChecksummedHead,
        candidate: &AdmissionReceipt,
        repo_root: Option<&Path>,
        strict_5d: bool,
    ) -> Result<(Digest, bool), CasError> {
        let app_slot = HeadSlot::App(behavior_id);
        let chain = self.verify_install_chain(&app_slot, cur_head.record_digest)?;
        let old_receipt_id = chain[0].1.target_digest;
        let old_receipt = self.get_verified_receipt(old_receipt_id)?;

        // Allow an epoch upgrade bypassing monotone Pareto dominance ONLY when:
        // 1. `old_receipt.core_kernel_id != candidate.core_kernel_id` (core epoch change), OR
        // 2. `old_receipt` itself is invalidated because its OWN `target_modules` no longer match
        //    `old_receipt.target_cone_id` under the live `repo_root`.
        // NEVER treat a mere `old_receipt.target_cone_id != candidate.target_cone_id` mismatch as
        // an epoch upgrade, so a dominated candidate carrying an extra dummy `WrelaTargets` import
        // can NEVER displace a still-valid active head!
        let old_core_stale = old_receipt.body.core_kernel_id != candidate.body.core_kernel_id;
        let old_target_cone_invalidated = if old_receipt.body.target_cone_id.is_empty() {
            false
        } else if let Some(root) = repo_root {
            match target_cone_identity_digest(root, &old_receipt.body.target_modules) {
                Ok(live_cone) => live_cone != old_receipt.body.target_cone_id,
                Err(_) => true,
            }
        } else {
            false
        };
        if old_core_stale || old_target_cone_invalidated {
            return Ok((old_receipt_id, true));
        }

        let min_n = candidate.body.min_n;
        let max_n = candidate.body.representative_n;
        let cand_max_cost = candidate.body.cost_bound.eval(max_n);
        let old_max_cost = old_receipt.body.cost_bound.eval(max_n);

        let verdict = if strict_5d {
            compare_5d_cost_bound_range(
                &candidate.body.cost_bound,
                candidate.body.code_bytes as usize,
                &old_receipt.body.cost_bound,
                old_receipt.body.code_bytes as usize,
                min_n,
                max_n,
                max_n,
            )
        } else {
            compare_cost_bound_range_with_rep(
                &candidate.body.cost_bound,
                &old_receipt.body.cost_bound,
                min_n,
                max_n,
                max_n,
            )
        };

        if verdict != DominanceVerdict::Dominates {
            return Err(CasError::PromotionRejected {
                verdict,
                reason: format!(
                    "candidate {:?} at n={max_n} (min_n={min_n}: {:?}, {}B) does not strictly dominate active head {:?} at n={max_n} (min_n={min_n}: {:?}, {}B)",
                    cand_max_cost,
                    candidate.body.cost_bound.eval(min_n),
                    candidate.body.code_bytes,
                    old_max_cost,
                    old_receipt.body.cost_bound.eval(min_n),
                    old_receipt.body.code_bytes
                ),
            });
        }

        Ok((old_receipt_id, false))
    }

    fn promote_app_locked(
        &self,
        behavior_id: BehaviorId,
        cur_head: ChecksummedHead,
        candidate: &AdmissionReceipt,
        repo_root: Option<&Path>,
        strict_5d: bool,
    ) -> Result<Digest, CasError> {
        let app_slot = HeadSlot::App(behavior_id);
        let (old_receipt_id, is_epoch_upgrade) = self.check_promotion_eligible_locked(
            behavior_id,
            &cur_head,
            candidate,
            repo_root,
            strict_5d,
        )?;

        let reason = if is_epoch_upgrade {
            format!(
                "kernel/cone epoch upgrade to ({}, {}) replacing stale head {old_receipt_id}",
                candidate.body.core_kernel_id, candidate.body.target_cone_id
            )
        } else {
            format!("monotone promotion over {old_receipt_id} (strict_5d={strict_5d})")
        };

        self.write_install_head_locked(
            &app_slot,
            candidate.receipt_id,
            Some(cur_head.record_digest),
            candidate.body.core_kernel_id,
            candidate.body.target_cone_id,
            reason,
        )
    }

    // -----------------------------------------------------------------------
    // Verified CAS Refutation Proofs (`SpecImpossible`, `.cas/heads/refutation/<bid>`)
    // -----------------------------------------------------------------------

    fn check_refutation_head_not_orphaned(&self, behavior_id: BehaviorId) -> Result<(), CasError> {
        if self.head_path(&HeadSlot::Refutation(behavior_id)).is_file() {
            return Ok(());
        }
        let orphans: Vec<Digest> = self
            .list_verified_receipts_unlocked()?
            .into_iter()
            .filter(|r| {
                r.body.kind == ReceiptKind::RefutationAdmission
                    && r.body.behavior_id == Some(behavior_id)
            })
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "head file .cas/heads/refutation/<behavior_id> is missing while prior verified refutation receipts exist; refusing to silently reset".to_string(),
                behavior_id: Some(behavior_id),
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }

    /// Admits a 6-kernel-verified `WrelaCore.Constitution.Lift.SpecImpossible` refutation proof
    /// receipt and its verified blobs into `.cas/heads/refutation/<behavior_id>` atomically
    /// under `lock_exclusive()`.
    pub fn admit_verified_refutation(
        &self,
        receipt: &AdmissionReceipt,
        blobs: &[&[u8]],
        reason: impl Into<String>,
    ) -> Result<RefutationAdmissionOutcome, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;

        receipt
            .body
            .validate_target_cone_fields()
            .map_err(CasError::InvalidInput)?;
        let behavior_id = receipt.body.behavior_id.ok_or_else(|| {
            CasError::InvalidInput("RefutationAdmission receipt must have behavior_id".to_string())
        })?;
        if receipt.body.kind != ReceiptKind::RefutationAdmission {
            return Err(CasError::InvalidInput(
                "expected RefutationAdmission receipt".to_string(),
            ));
        }
        let _spec_digest = receipt.body.spec_digest.ok_or_else(|| {
            CasError::InvalidInput("RefutationAdmission receipt must have spec_digest".to_string())
        })?;
        let _challenge_digest = receipt.body.challenge_export_digest.ok_or_else(|| {
            CasError::InvalidInput(
                "RefutationAdmission receipt must have challenge_export_digest".to_string(),
            )
        })?;
        let _proof_digest = receipt.body.proof_export_digest.ok_or_else(|| {
            CasError::InvalidInput(
                "RefutationAdmission receipt must have proof_export_digest".to_string(),
            )
        })?;
        self.verify_receipt_checker_trust(receipt, None)?;
        self.check_refutation_head_not_orphaned(behavior_id)?;

        // Verify any existing refutation head lineage before chaining `prev` or writing objects.
        let slot = HeadSlot::Refutation(behavior_id);
        let prev = match self.read_head(&slot)? {
            Some(existing) => {
                let _ = self.verify_install_chain(&slot, existing.record_digest)?;
                Some(existing.record_digest)
            }
            None => None,
        };

        self.put_admission_blobs(&receipt.body.export_object_digests(), blobs)?;
        self.verify_receipt_objects(&receipt.body)?;

        let receipt_id = self.put_verified_receipt(receipt)?;
        let record_digest = self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            receipt.body.core_kernel_id,
            receipt.body.target_cone_id,
            reason,
        )?;
        Ok(RefutationAdmissionOutcome {
            receipt_id,
            record_digest,
        })
    }

    /// Resolves and cryptographically verifies `.cas/heads/refutation/<behavior_id>`,
    /// checking checksummed head integrity, full `InstallRecord` hash chain, optional
    /// `expected_core_kernel_id`, live `target_cone_id` match against `repo_root` when non-empty,
    /// `RefutationAdmission` receipt integrity in both `receipts/` and `objects/`, 6/6 sandboxed
    /// root kernel quorum, and SHA-256 of EVERY referenced blob.
    pub fn verify_refutation_head(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedRefutationRecord, CasError> {
        let _lock = self.lock_shared()?;
        self.verify_refutation_head_unlocked(behavior_id, expected_core_kernel_id, repo_root)
    }

    fn verify_refutation_head_unlocked(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedRefutationRecord, CasError> {
        self.check_refutation_head_not_orphaned(behavior_id)?;

        let slot = HeadSlot::Refutation(behavior_id);
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified refutation head for behavior {behavior_id}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        if let Some(expected) = expected_core_kernel_id
            && head_rec.core_kernel_id != expected
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected,
                actual: head_rec.core_kernel_id,
                context: format!("verified refutation head {behavior_id}"),
            });
        }

        let receipt_id = head_rec.target_digest;
        let receipt = self.get_verified_receipt(receipt_id)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "objects/ copy diverges from receipts/ canonical body".to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::RefutationAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!(
                    "refutation receipt {receipt_id} kind or behavior_id mismatch for {behavior_id}"
                ),
            });
        }
        if receipt.body.core_kernel_id != head_rec.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: head_rec.core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("refutation receipt {receipt_id}"),
            });
        }
        if receipt.body.target_cone_id != head_rec.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: head_rec.target_cone_id,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("refutation receipt {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(
            &receipt,
            repo_root,
            &format!("refutation receipt {receipt_id}"),
        )?;
        self.verify_receipt_checker_trust(&receipt, expected_core_kernel_id)?;

        let spec_digest = receipt.body.spec_digest.ok_or_else(|| CasError::CorruptReceipt {
            path: self.receipt_path(receipt_id),
            reason: "refutation receipt missing required spec_digest".to_string(),
        })?;
        let challenge_digest =
            receipt
                .body
                .challenge_export_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt_id),
                    reason: "refutation receipt missing required challenge_export_digest"
                        .to_string(),
                })?;
        let proof_digest =
            receipt
                .body
                .proof_export_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt_id),
                    reason: "refutation receipt missing required proof_export_digest".to_string(),
                })?;

        let _ = self.get_verified_object(receipt.body.bin_digest)?;
        let spec_bytes = Some(self.get_verified_object(spec_digest)?);
        let challenge_export = Some(self.get_verified_export_object(challenge_digest)?);
        let proof_export = Some(self.get_verified_export_object(proof_digest)?);
        let solution_source = match receipt.body.solution_source_digest {
            Some(d) => Some(self.get_verified_object(d)?),
            None => None,
        };
        if let Some(stdlib_d) = receipt.body.stdlib_digest {
            let _ = self.get_verified_object(stdlib_d)?;
        }

        Ok(VerifiedRefutationRecord {
            record_digest: head.record_digest,
            lineage_len: chain.len(),
            receipt,
            spec_bytes,
            challenge_export,
            proof_export,
            solution_source,
        })
    }

    /// Explicitly recovers a missing or corrupt `.cas/heads/refutation/<behavior_id>` head
    /// from an existing verified `RefutationAdmission` receipt.
    pub fn recover_refutation_head(
        &self,
        behavior_id: BehaviorId,
        receipt_id: Digest,
        core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
        reason: impl Into<String>,
        force_rollback: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        let receipt = self.get_verified_receipt(receipt_id)?;
        if receipt.body.kind != ReceiptKind::RefutationAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::InvalidInput(format!(
                "receipt {receipt_id} is not a RefutationAdmission for behavior {behavior_id}"
            )));
        }
        if receipt.body.core_kernel_id != core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("recover_refutation_head {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(
            &receipt,
            repo_root,
            &format!("recover_refutation_head {receipt_id}"),
        )?;
        let _spec_digest = receipt.body.spec_digest.ok_or_else(|| {
            CasError::InvalidInput("RefutationAdmission receipt missing spec_digest".to_string())
        })?;
        let _challenge_digest = receipt.body.challenge_export_digest.ok_or_else(|| {
            CasError::InvalidInput(
                "RefutationAdmission receipt missing challenge_export_digest".to_string(),
            )
        })?;
        let _proof_digest = receipt.body.proof_export_digest.ok_or_else(|| {
            CasError::InvalidInput(
                "RefutationAdmission receipt missing proof_export_digest".to_string(),
            )
        })?;
        self.verify_receipt_checker_trust(&receipt, Some(core_kernel_id))?;
        self.verify_receipt_objects(&receipt.body)?;
        let _ = self.put_verified_receipt(&receipt)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "objects/ copy diverges from receipts/ canonical body".to_string(),
            });
        }

        let slot = HeadSlot::Refutation(behavior_id);
        let prev = match self.read_head(&slot) {
            Ok(Some(existing_head)) => {
                if self
                    .verify_install_chain(&slot, existing_head.record_digest)
                    .is_ok()
                {
                    if !force_rollback {
                        return Err(CasError::InvalidInput(format!(
                            "verified refutation head {} is healthy (record {}); refusing to overwrite without --force-rollback",
                            slot.canonical_slot_key(),
                            existing_head.record_digest
                        )));
                    }
                    Some(existing_head.record_digest)
                } else {
                    None
                }
            }
            Ok(None) | Err(_) => None,
        };

        self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            core_kernel_id,
            receipt.body.target_cone_id,
            reason,
        )
    }

    // -----------------------------------------------------------------------
    // Prior-Epoch Verified Receipt Lifting (`LiftReceipt`, `.cas/heads/lift/<bid>`)
    // -----------------------------------------------------------------------

    fn check_lift_head_not_orphaned(&self, behavior_id: BehaviorId) -> Result<(), CasError> {
        if self.head_path(&HeadSlot::Lift(behavior_id)).is_file() {
            return Ok(());
        }
        let orphans: Vec<Digest> = self
            .list_verified_receipts_unlocked()?
            .into_iter()
            .filter(|r| {
                r.body.kind == ReceiptKind::LiftAdmission && r.body.behavior_id == Some(behavior_id)
            })
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "head file .cas/heads/lift/<behavior_id> is missing while prior verified lift receipts exist; refusing to silently reset".to_string(),
                behavior_id: Some(behavior_id),
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }

    /// Cryptographically validates a prior-epoch `AppAdmission` source receipt for lifting:
    /// 1. Enforces `check_app_head_not_orphaned(behavior_id)`.
    /// 2. Verifies receipt integrity in both `receipts/` and `objects/`, `AppAdmission` kind,
    ///    and matching `behavior_id`.
    /// 3. Requires `spec_digest`, `challenge_export_digest`, and `proof_export_digest` to be `Some`.
    /// 4. Enforces `verify_receipt_checker_trust(&source_receipt, Some(source_receipt.body.core_kernel_id))`
    ///    (blocks `checker_mode` laundering and unverified K1 checkers).
    /// 5. Verifies `source_receipt_id` is anchored in a verified `HeadSlot::App(behavior_id)` or
    ///    `HeadSlot::Archive(behavior_id)` lineage.
    /// 6. Verifies EVERY digest in `source_receipt.body.referenced_object_digests()` exists and
    ///    passes SHA-256 verification in `.cas/objects/` (plus export integrity checks).
    pub(crate) fn verify_source_app_receipt_for_lift(
        &self,
        behavior_id: BehaviorId,
        source_receipt_id: Digest,
    ) -> Result<AdmissionReceipt, CasError> {
        let _lock = self.lock_shared()?;
        self.verify_source_app_receipt_for_lift_unlocked(behavior_id, source_receipt_id)
    }

    fn verify_source_app_receipt_for_lift_unlocked(
        &self,
        behavior_id: BehaviorId,
        source_receipt_id: Digest,
    ) -> Result<AdmissionReceipt, CasError> {
        self.check_app_head_not_orphaned(behavior_id)?;

        let source_receipt = self.get_verified_receipt(source_receipt_id)?;
        let src_obj_bytes = self.get_verified_object(source_receipt_id)?;
        if src_obj_bytes != source_receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(source_receipt_id),
                reason: "source receipt objects/ copy diverges from receipts/ canonical body"
                    .to_string(),
            });
        }
        if source_receipt.body.kind != ReceiptKind::AppAdmission
            || source_receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::InvalidInput(format!(
                "source receipt {source_receipt_id} is not an AppAdmission for behavior {behavior_id}"
            )));
        }
        if source_receipt.body.spec_digest.is_none() {
            return Err(CasError::InvalidInput(format!(
                "source receipt {source_receipt_id} missing required spec_digest"
            )));
        }
        let _src_ch_digest =
            source_receipt
                .body
                .challenge_export_digest
                .ok_or_else(|| {
                    CasError::InvalidInput(format!(
                        "source receipt {source_receipt_id} missing required challenge_export_digest"
                    ))
                })?;
        let _src_pf_digest = source_receipt.body.proof_export_digest.ok_or_else(|| {
            CasError::InvalidInput(format!(
                "source receipt {source_receipt_id} missing required proof_export_digest"
            ))
        })?;

        self.verify_receipt_checker_trust(&source_receipt, Some(source_receipt.body.core_kernel_id))?;

        // Verify source receipt is anchored in verified `HeadSlot::App(bid)` or `HeadSlot::Archive(bid)`.
        let app_slot = HeadSlot::App(behavior_id);
        let app_head = self.read_head(&app_slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified app head anchoring source receipt {source_receipt_id} for behavior {behavior_id}"),
        })?;
        let app_chain = self.verify_install_chain(&app_slot, app_head.record_digest)?;

        let arch_slot = HeadSlot::Archive(behavior_id);
        let arch_head = self.read_head(&arch_slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified archive head anchoring source receipt {source_receipt_id} for behavior {behavior_id}"),
        })?;
        let arch_chain = self.verify_install_chain(&arch_slot, arch_head.record_digest)?;

        let in_app_lineage = app_chain.iter().any(|(_, r)| {
            r.target_digest == source_receipt_id
                && r.core_kernel_id == source_receipt.body.core_kernel_id
        });
        let mut anchored = in_app_lineage;
        if !anchored {
            for (_, rec) in &arch_chain {
                let val = self.get_verified_json_object(rec.target_digest)?;
                let archive = MapElitesArchive::from_json(&val).map_err(|reason| {
                    CasError::CorruptRecord {
                        digest: rec.target_digest,
                        reason,
                    }
                })?;
                if archive.referenced_receipts().contains(&source_receipt_id) {
                    anchored = true;
                    break;
                }
            }
        }
        if !anchored {
            return Err(CasError::NotFound {
                what: format!(
                    "source receipt {source_receipt_id} anchored in verified App or Archive lineage for behavior {behavior_id}"
                ),
            });
        }

        // Verify EVERY digest referenced by source_receipt exists and passes SHA-256.
        self.verify_receipt_objects(&source_receipt.body)?;

        Ok(source_receipt)
    }

    fn verify_lift_receipt_and_manifest(
        &self,
        receipt: &AdmissionReceipt,
        lift_manifest: &LiftReceipt,
        manifest_digest: Digest,
        source_receipt: &AdmissionReceipt,
    ) -> Result<(), CasError> {
        let behavior_id = lift_manifest.behavior_id;
        if receipt.body.kind != ReceiptKind::LiftAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::InvalidInput(format!(
                "expected LiftAdmission receipt for behavior {behavior_id}"
            )));
        }
        if receipt.body.core_kernel_id != lift_manifest.target_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: lift_manifest.target_core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("lift receipt target_core_kernel_id for {behavior_id}"),
            });
        }
        if receipt.body.target_cone_id != lift_manifest.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: lift_manifest.target_cone_id,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("lift receipt target_cone_id for {behavior_id}"),
            });
        }
        if source_receipt.body.core_kernel_id != lift_manifest.source_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: lift_manifest.source_core_kernel_id,
                actual: source_receipt.body.core_kernel_id,
                context: format!("source v2 receipt {}", lift_manifest.source_receipt_id),
            });
        }
        if source_receipt.body.target_cone_id != lift_manifest.source_target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: lift_manifest.source_target_cone_id,
                actual: source_receipt.body.target_cone_id,
                target_modules: source_receipt.body.target_modules.clone(),
                context: format!("source v2 receipt {}", lift_manifest.source_receipt_id),
            });
        }
        if lift_manifest.digest() != manifest_digest {
            return Err(CasError::CorruptRecord {
                digest: manifest_digest,
                reason: format!(
                    "LiftReceipt canonical digest {} does not match object digest {manifest_digest}",
                    lift_manifest.digest()
                ),
            });
        }
        if receipt.body.solution_source_digest != Some(manifest_digest) {
            return Err(CasError::InvalidInput(format!(
                "LiftAdmission solution_source_digest {:?} must equal LiftReceipt manifest digest {manifest_digest}",
                receipt.body.solution_source_digest
            )));
        }
        if receipt.body.bin_digest != lift_manifest.bin_digest
            || source_receipt.body.bin_digest != lift_manifest.bin_digest
        {
            return Err(CasError::InvalidInput(
                "LiftAdmission / source receipt bin_digest does not match LiftReceipt manifest"
                    .to_string(),
            ));
        }
        if receipt.body.cost_bound != lift_manifest.cost_bound
            || source_receipt.body.cost_bound != lift_manifest.cost_bound
        {
            return Err(CasError::InvalidInput(
                "LiftAdmission / source receipt cost_bound does not match LiftReceipt manifest"
                    .to_string(),
            ));
        }
        if receipt.body.challenge_export_digest != Some(lift_manifest.lift_challenge_export_digest)
        {
            return Err(CasError::InvalidInput(
                "LiftAdmission challenge_export_digest does not match LiftReceipt manifest"
                    .to_string(),
            ));
        }
        if receipt.body.proof_export_digest != Some(lift_manifest.lift_proof_export_digest) {
            return Err(CasError::InvalidInput(
                "LiftAdmission proof_export_digest does not match LiftReceipt manifest".to_string(),
            ));
        }
        if receipt.body.spec_digest != source_receipt.body.spec_digest {
            return Err(CasError::InvalidInput(
                "LiftAdmission spec_digest does not match source receipt spec_digest".to_string(),
            ));
        }
        if receipt.body.deploy_id != source_receipt.body.deploy_id {
            return Err(CasError::InvalidInput(
                "LiftAdmission deploy_id does not match source receipt deploy_id".to_string(),
            ));
        }

        // Verify lift receipt itself was checked by >=6 sandboxed kernels AND preserves
        // the verified source receipt's exact `checker_mode` (no k1 -> root laundering!).
        self.verify_receipt_kernel_quorum(receipt)?;
        if receipt.body.checker_mode != source_receipt.body.checker_mode {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!(
                    "LiftAdmission checker_mode '{}' must match verified source receipt checker_mode '{}'",
                    receipt.body.checker_mode, source_receipt.body.checker_mode
                ),
            });
        }
        Ok(())
    }

    /// Admits a 6-kernel-verified prior-epoch v2 -> v3 `LiftReceipt` (`totalCorrect_v2_to_v3`)
    /// chained to an existing verified, anchored v2 `AppAdmission` receipt into
    /// `.cas/heads/lift/<behavior_id>` atomically under `lock_exclusive()`.
    pub fn admit_verified_lift(
        &self,
        receipt: &AdmissionReceipt,
        lift_manifest: &LiftReceipt,
        blobs: &[&[u8]],
        reason: impl Into<String>,
    ) -> Result<LiftAdmissionOutcome, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;

        receipt
            .body
            .validate_target_cone_fields()
            .map_err(CasError::InvalidInput)?;
        let behavior_id = lift_manifest.behavior_id;
        self.check_lift_head_not_orphaned(behavior_id)?;

        // Verify any existing lift head lineage before chaining `prev` or writing objects.
        let slot = HeadSlot::Lift(behavior_id);
        let prev = match self.read_head(&slot)? {
            Some(existing) => {
                let _ = self.verify_install_chain(&slot, existing.record_digest)?;
                Some(existing.record_digest)
            }
            None => None,
        };

        // Cryptographically validate the anchored prior-epoch source receipt & its objects.
        let source_receipt = self.verify_source_app_receipt_for_lift_unlocked(
            behavior_id,
            lift_manifest.source_receipt_id,
        )?;

        let lift_manifest_bytes = lift_manifest.canonical_json_bytes();
        let lift_manifest_digest = sha256(&lift_manifest_bytes);
        self.verify_lift_receipt_and_manifest(
            receipt,
            lift_manifest,
            lift_manifest_digest,
            &source_receipt,
        )?;

        let mut export_digests = receipt.body.export_object_digests();
        export_digests.extend_from_slice(&lift_manifest.export_object_digests());
        self.put_admission_blobs(&export_digests, blobs)?;
        let _ = self.put_verified_object(&lift_manifest_bytes)?;

        // Verify all referenced objects on both receipt and LiftReceipt manifest pass SHA-256.
        self.verify_receipt_objects(&receipt.body)?;
        for obj in lift_manifest.non_export_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        let bin_bytes = self.get_verified_object(lift_manifest.bin_digest)?;
        let _ = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("corrupt lifted binary: {e}")))?;

        let receipt_id = self.put_verified_receipt(receipt)?;
        let record_digest = self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            lift_manifest.target_core_kernel_id,
            lift_manifest.target_cone_id,
            reason,
        )?;
        Ok(LiftAdmissionOutcome {
            receipt_id,
            lift_manifest_digest,
            record_digest,
        })
    }

    /// Resolves and cryptographically verifies `.cas/heads/lift/<behavior_id>`, verifying:
    /// 1. Checksummed head integrity and full `InstallRecord` hash chain,
    /// 2. Target `(core_kernel_id, target_cone_id)` match,
    /// 3. `LiftAdmission` receipt in both `receipts/` and `objects/` + 6/6 sandboxed quorum,
    /// 4. Canonical `LiftReceipt` manifest digest equality + uncompressed export SHA-256,
    /// 5. Anchored prior-epoch verified v2 `source_receipt` integrity + checker trust + all blobs,
    /// 6. Binary blob SHA-256 and valid 32-bit RV64 word decoding.
    pub fn verify_lift_head(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedLiftRecord, CasError> {
        let _lock = self.lock_shared()?;
        self.verify_lift_head_unlocked(behavior_id, expected_core_kernel_id, repo_root)
    }

    fn verify_lift_head_unlocked(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedLiftRecord, CasError> {
        self.check_lift_head_not_orphaned(behavior_id)?;

        let slot = HeadSlot::Lift(behavior_id);
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified lift head for behavior {behavior_id}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        if let Some(expected) = expected_core_kernel_id
            && head_rec.core_kernel_id != expected
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected,
                actual: head_rec.core_kernel_id,
                context: format!("verified lift head {behavior_id}"),
            });
        }

        let receipt_id = head_rec.target_digest;
        let receipt = self.get_verified_receipt(receipt_id)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "objects/ copy diverges from receipts/ canonical body".to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::LiftAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!(
                    "lift receipt {receipt_id} kind or behavior_id mismatch for {behavior_id}"
                ),
            });
        }
        if receipt.body.core_kernel_id != head_rec.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: head_rec.core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("lift receipt {receipt_id}"),
            });
        }
        if receipt.body.target_cone_id != head_rec.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: head_rec.target_cone_id,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("lift receipt {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(&receipt, repo_root, &format!("lift receipt {receipt_id}"))?;

        let manifest_digest = receipt.body.solution_source_digest.ok_or_else(|| {
            CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "LiftAdmission receipt missing LiftReceipt manifest digest".to_string(),
            }
        })?;
        let manifest_val = self.get_verified_json_object(manifest_digest)?;
        let lift_manifest = LiftReceipt::from_json(&manifest_val).map_err(|reason| {
            CasError::CorruptRecord {
                digest: manifest_digest,
                reason,
            }
        })?;
        if lift_manifest.behavior_id != behavior_id {
            return Err(CasError::CorruptRecord {
                digest: manifest_digest,
                reason: "LiftReceipt manifest behavior_id diverges from lift head".to_string(),
            });
        }

        // Verify original anchored prior-epoch v2 source receipt, checker trust, & all its objects.
        let source_receipt = self.verify_source_app_receipt_for_lift_unlocked(
            behavior_id,
            lift_manifest.source_receipt_id,
        )?;

        // Verify strict field & canonical digest equality between LiftAdmission, LiftReceipt, and source_receipt.
        self.verify_lift_receipt_and_manifest(
            &receipt,
            &lift_manifest,
            manifest_digest,
            &source_receipt,
        )?;

        // Verify all referenced objects & lift proof exports pass SHA-256 (+ zstd decode).
        self.verify_receipt_objects(&receipt.body)?;
        let _ = self.get_verified_object(lift_manifest.lift_solution_source_digest)?;

        let bin_bytes = self.get_verified_object(lift_manifest.bin_digest)?;
        let words = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("corrupt lifted binary: {e}")))?;

        Ok(VerifiedLiftRecord {
            record_digest: head.record_digest,
            lineage_len: chain.len(),
            receipt,
            lift_manifest,
            source_receipt,
            bin_bytes,
            words,
        })
    }

    /// Explicitly recovers a missing or corrupt `.cas/heads/lift/<behavior_id>` head
    /// from an existing verified `LiftAdmission` receipt.
    pub fn recover_lift_head(
        &self,
        behavior_id: BehaviorId,
        receipt_id: Digest,
        core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
        reason: impl Into<String>,
        force_rollback: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        let receipt = self.get_verified_receipt(receipt_id)?;
        if receipt.body.kind != ReceiptKind::LiftAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::InvalidInput(format!(
                "receipt {receipt_id} is not a LiftAdmission for behavior {behavior_id}"
            )));
        }
        if receipt.body.core_kernel_id != core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("recover_lift_head {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(
            &receipt,
            repo_root,
            &format!("recover_lift_head {receipt_id}"),
        )?;

        let manifest_digest = receipt.body.solution_source_digest.ok_or_else(|| {
            CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "LiftAdmission receipt missing LiftReceipt manifest digest".to_string(),
            }
        })?;
        let manifest_val = self.get_verified_json_object(manifest_digest)?;
        let lift_manifest = LiftReceipt::from_json(&manifest_val).map_err(|reason| {
            CasError::CorruptRecord {
                digest: manifest_digest,
                reason,
            }
        })?;
        if lift_manifest.behavior_id != behavior_id {
            return Err(CasError::CorruptRecord {
                digest: manifest_digest,
                reason: format!(
                    "LiftReceipt manifest behavior_id {} does not match requested behavior {behavior_id}",
                    lift_manifest.behavior_id
                ),
            });
        }

        let source_receipt = self.verify_source_app_receipt_for_lift_unlocked(
            behavior_id,
            lift_manifest.source_receipt_id,
        )?;
        self.verify_lift_receipt_and_manifest(
            &receipt,
            &lift_manifest,
            manifest_digest,
            &source_receipt,
        )?;

        self.verify_receipt_objects(&receipt.body)?;
        for obj in lift_manifest.non_export_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        let bin_bytes = self.get_verified_object(lift_manifest.bin_digest)?;
        let _ = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("corrupt lifted binary: {e}")))?;

        let _ = self.put_verified_receipt(&receipt)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "objects/ copy diverges from receipts/ canonical body".to_string(),
            });
        }

        let slot = HeadSlot::Lift(behavior_id);
        let prev = match self.read_head(&slot) {
            Ok(Some(existing_head)) => {
                if self
                    .verify_install_chain(&slot, existing_head.record_digest)
                    .is_ok()
                {
                    if !force_rollback {
                        return Err(CasError::InvalidInput(format!(
                            "verified lift head {} is healthy (record {}); refusing to overwrite without --force-rollback",
                            slot.canonical_slot_key(),
                            existing_head.record_digest
                        )));
                    }
                    Some(existing_head.record_digest)
                } else {
                    None
                }
            }
            Ok(None) | Err(_) => None,
        };

        self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            core_kernel_id,
            receipt.body.target_cone_id,
            reason,
        )
    }

    /// Resolves a verified executable binary from a lifted prior-epoch v2 -> v3 receipt head
    /// at `.cas/heads/lift/<behavior_id>` bound to `expected_core_kernel_id`.
    pub fn resolve_verified_lifted_binary(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedExecutable, CasError> {
        let _lock = self.lock_shared()?;
        self.resolve_verified_lifted_binary_unlocked(behavior_id, expected_core_kernel_id, repo_root)
    }

    fn resolve_verified_lifted_binary_unlocked(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedExecutable, CasError> {
        let rec =
            self.verify_lift_head_unlocked(behavior_id, Some(expected_core_kernel_id), repo_root)?;
        Ok(VerifiedExecutable {
            receipt: rec.receipt,
            record_digest: rec.record_digest,
            lineage_len: rec.lineage_len,
            bin_bytes: rec.bin_bytes,
            words: rec.words,
        })
    }

    fn check_checker_head_not_orphaned(&self, bin_digest: Digest) -> Result<(), CasError> {
        if self.head_path(&HeadSlot::Checker(bin_digest)).is_file() {
            return Ok(());
        }
        let orphans: Vec<Digest> = self
            .list_verified_receipts_unlocked()?
            .into_iter()
            .filter(|r| {
                r.body.kind == ReceiptKind::CheckerAdmission && r.body.bin_digest == bin_digest
            })
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: format!(
                    "head file .cas/heads/checker/{bin_digest} is missing while prior verified checker receipts exist; refusing to silently reset"
                ),
                behavior_id: None,
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }

    fn verify_checker_receipt_integrity(
        &self,
        receipt_id: Digest,
        expected_bin_digest: Digest,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let receipt = self.get_verified_receipt(receipt_id)?;
        let obj_bytes = self.get_verified_object(receipt.receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::CheckerAdmission
            || receipt.body.bin_digest != expected_bin_digest
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: "checker receipt bin_digest mismatch".to_string(),
            });
        }
        self.verify_receipt_kernel_quorum(&receipt)?;
        if receipt.body.checker_mode != "root" {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!(
                    "checker receipt {} must have checker_mode 'root', found '{}'",
                    receipt.receipt_id, receipt.body.checker_mode
                ),
            });
        }
        if receipt.body.core_kernel_id != expected_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: expected_core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("checker receipt {}", receipt.receipt_id),
            });
        }
        if !receipt.body.target_cone_id.is_empty() {
            return Err(CasError::TargetConeIdMismatch {
                expected: TargetConeId::empty(),
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("checker receipt {}", receipt.receipt_id),
            });
        }
        let _challenge_digest =
            receipt
                .body
                .challenge_export_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt.receipt_id),
                    reason: "checker receipt missing required challenge_export_digest".to_string(),
                })?;
        let _proof_digest =
            receipt
                .body
                .proof_export_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt.receipt_id),
                    reason: "checker receipt missing required proof_export_digest".to_string(),
                })?;
        self.verify_receipt_objects(&receipt.body)?;
        let bin_bytes = self.get_verified_object(expected_bin_digest)?;
        let _ = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("corrupt verified K1 checker binary: {e}")))?;
        Ok(receipt)
    }

    /// Admits a verified Stage-2 `K1` checker (`CheckerSound`) and its verified blobs into
    /// `.cas/heads/checker/<bin_digest>` atomically under `lock_exclusive()`.
    pub fn admit_verified_checker(
        &self,
        receipt: &AdmissionReceipt,
        blobs: &[&[u8]],
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        receipt
            .body
            .validate_target_cone_fields()
            .map_err(CasError::InvalidInput)?;
        if receipt.body.kind != ReceiptKind::CheckerAdmission {
            return Err(CasError::InvalidInput(
                "expected CheckerAdmission receipt".to_string(),
            ));
        }
        if receipt.body.checker_mode != "root" {
            return Err(CasError::InvalidInput(format!(
                "CheckerAdmission receipt must have checker_mode 'root', found '{}'",
                receipt.body.checker_mode
            )));
        }
        if !receipt.body.target_cone_id.is_empty() {
            return Err(CasError::InvalidInput(
                "CheckerAdmission receipt must bind TargetConeId::empty()".to_string(),
            ));
        }
        let _challenge_digest = receipt.body.challenge_export_digest.ok_or_else(|| {
            CasError::InvalidInput(
                "CheckerAdmission receipt must have challenge_export_digest".to_string(),
            )
        })?;
        let _proof_digest = receipt.body.proof_export_digest.ok_or_else(|| {
            CasError::InvalidInput(
                "CheckerAdmission receipt must have proof_export_digest".to_string(),
            )
        })?;
        self.verify_receipt_checker_trust(receipt, None)?;
        self.check_checker_head_not_orphaned(receipt.body.bin_digest)?;

        let slot = HeadSlot::Checker(receipt.body.bin_digest);
        let prev = match self.read_head(&slot)? {
            Some(existing) => {
                let _ = self.verify_install_chain(&slot, existing.record_digest)?;
                Some(existing.record_digest)
            }
            None => None,
        };

        self.put_admission_blobs(&receipt.body.export_object_digests(), blobs)?;
        self.verify_receipt_objects(&receipt.body)?;
        let bin_bytes = self.get_verified_object(receipt.body.bin_digest)?;
        let _ = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("invalid K1 checker binary: {e}")))?;

        let receipt_id = self.put_verified_receipt(receipt)?;
        self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            receipt.body.core_kernel_id,
            receipt.body.target_cone_id,
            format!("verified K1 checker admission {receipt_id}"),
        )
    }

    /// Verifies that a Stage-2 `K1` checker exists in `.cas/heads/checker/<bin_digest>`,
    /// passes SHA-256 + full `InstallRecord` lineage + paranoid quorum + export integrity +
    /// deterministic RV64IM decoding checks, and matches `expected_core_kernel_id` along lineage.
    pub fn verify_checker_head(
        &self,
        bin_digest: Digest,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let _lock = self.lock_shared()?;
        self.verify_checker_head_unlocked(bin_digest, expected_core_kernel_id)
    }

    fn verify_checker_head_unlocked(
        &self,
        bin_digest: Digest,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        self.check_checker_head_not_orphaned(bin_digest)?;
        let slot = HeadSlot::Checker(bin_digest);
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified checker {bin_digest}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let mut mismatched_kid: Option<CoreKernelId> = None;
        for (_, rec) in &chain {
            if rec.core_kernel_id != expected_core_kernel_id {
                if mismatched_kid.is_none() {
                    mismatched_kid = Some(rec.core_kernel_id);
                }
                continue;
            }
            return self.verify_checker_receipt_integrity(
                rec.target_digest,
                bin_digest,
                expected_core_kernel_id,
            );
        }
        Err(CasError::CoreKernelIdMismatch {
            expected: expected_core_kernel_id,
            actual: mismatched_kid.unwrap_or(chain[0].1.core_kernel_id),
            context: format!("checker head {bin_digest}"),
        })
    }

    fn check_stdlib_head_not_orphaned(&self) -> Result<(), CasError> {
        if self.head_path(&HeadSlot::Stdlib).is_file() {
            return Ok(());
        }
        let orphans: Vec<Digest> = self
            .list_verified_receipts_unlocked()?
            .into_iter()
            .filter(|r| r.body.kind == ReceiptKind::StdlibAdmission)
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "head file .cas/heads/stdlib is missing while prior verified stdlib receipts exist; refusing to silently reset".to_string(),
                behavior_id: None,
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }

    /// Installs (or appends to) a verified multi-module distilled stdlib DAG into
    /// `.cas/heads/stdlib` AND persists a verified `ReceiptKind::StdlibAdmission`
    /// receipt in `.cas/receipts/`.
    ///
    /// When `append == true`, verifies under `lock_exclusive()` that the active stdlib head
    /// `record_digest` still matches `expected_parent_record` (failing closed on concurrent
    /// TOCTOU modification).
    #[allow(clippy::too_many_arguments)]
    pub fn install_verified_stdlib(
        &self,
        module: StdlibModulePayload<'_>,
        spec_behavior_ids: Vec<BehaviorId>,
        mdl_report: &MdlReport,
        kernel_names: Vec<String>,
        core_kernel_id: CoreKernelId,
        target_cone_id: TargetConeId,
        target_modules: Vec<String>,
        repo_root: Option<&Path>,
        append: bool,
        expected_parent_record: Option<Digest>,
    ) -> Result<(Digest, Digest, StdlibManifest), CasError> {
        validate_stdlib_module_name(module.module_name)
            .map_err(|e| CasError::InvalidInput(e.to_string()))?;
        if kernel_names.len() < MIN_PARANOID_KERNELS {
            return Err(CasError::InvalidInput(format!(
                "stdlib admission requires at least {MIN_PARANOID_KERNELS} passing kernels, got {}",
                kernel_names.len()
            )));
        }

        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        self.check_stdlib_head_not_orphaned()?;

        let source_digest = sha256(module.source_bytes);
        let olean_digest = sha256(module.olean_bytes);
        let export_digest = Self::uncompressed_export_digest(module.export_bytes)?;

        let mut const_names = module.const_names;
        const_names.sort();
        const_names.dedup();
        let mut deps = module.deps;
        deps.sort();
        deps.dedup();

        let new_entry = StdlibModuleEntry {
            module_name: module.module_name.to_string(),
            source_digest,
            olean_digest,
            export_digest,
            const_names,
            deps,
            library_size: module.library_size,
        };

        let slot = HeadSlot::Stdlib;
        let prev = match self.read_head(&slot)? {
            Some(existing) => {
                let _ = self.verify_install_chain(&slot, existing.record_digest)?;
                Some(existing.record_digest)
            }
            None => None,
        };

        let mut modules = Vec::new();
        let mut merged_bids = spec_behavior_ids;
        if append {
            let existing = self.verify_verified_stdlib_unlocked(core_kernel_id, repo_root)?;
            let actual_parent = existing.as_ref().map(|r| r.record_digest);
            if actual_parent != expected_parent_record {
                return Err(CasError::InvalidInput(format!(
                    "concurrent modification detected on heads/stdlib during --append (expected parent record {:?}, found {:?})",
                    expected_parent_record.map(|d| d.to_hex()),
                    actual_parent.map(|d| d.to_hex()),
                )));
            }
            if let Some(existing) = existing {
                if existing
                    .manifest
                    .modules
                    .iter()
                    .any(|m| m.module_name == new_entry.module_name)
                {
                    return Err(CasError::InvalidInput(format!(
                        "stdlib DAG already contains module '{}'",
                        new_entry.module_name
                    )));
                }
                modules.extend(existing.manifest.modules);
                merged_bids.extend(existing.manifest.spec_behavior_ids);
            }
        }
        modules.push(new_entry);
        merged_bids.sort();
        merged_bids.dedup();

        let manifest = StdlibManifest {
            schema_version: 2,
            modules,
            spec_behavior_ids: merged_bids,
            mdl_before_total: mdl_report.before_total as u64,
            mdl_after_total: mdl_report.after_total as u64,
            mdl_saved_units: mdl_report.saved_units as u64,
        };
        manifest
            .validate_dag()
            .map_err(CasError::InvalidInput)?;

        let _ = self.put_verified_object(module.source_bytes)?;
        let _ = self.put_verified_object(module.olean_bytes)?;
        let (stored_exp_dig, _) = self.put_verified_export_object(module.export_bytes)?;
        debug_assert_eq!(stored_exp_dig, export_digest);

        let man_bytes = manifest.to_json().to_canonical_string().into_bytes();
        let man_digest = self.put_verified_object(&man_bytes)?;

        let k_count = kernel_names.len() as u64;
        let receipt_body = ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::StdlibAdmission,
            behavior_id: None,
            deploy_id: None,
            core_kernel_id,
            target_cone_id,
            target_modules,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: None,
            bin_digest: source_digest,
            challenge_export_digest: None,
            proof_export_digest: Some(export_digest),
            solution_source_digest: Some(source_digest),
            stdlib_digest: Some(man_digest),
            cost_bound: CostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec::default(),
            code_bytes: module.source_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: NicheKey {
                control_style: ControlStyle::Branchless,
                isa_profile: IsaProfile::Rv64I,
                size_bucket: SizeBucket::Tiny,
                reuse_bucket: ReuseBucket::StdlibBacked,
                composition_style: CompositionStyle::Standalone,
            },
            kernels_ok: k_count,
            kernels_total: k_count,
            kernel_names,
        };
        receipt_body
            .validate_target_cone_fields()
            .map_err(CasError::InvalidInput)?;
        let receipt = AdmissionReceipt::new(receipt_body, ReceiptTelemetry::now(0));
        let receipt_id = self.put_verified_receipt(&receipt)?;

        let rec_digest = self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            core_kernel_id,
            target_cone_id,
            format!(
                "MDL distill '{}' (append={append}, modules={}) saved {} units across {} specs (receipt {})",
                mdl_report.lib_name,
                manifest.modules.len(),
                mdl_report.saved_units,
                mdl_report.spec_count,
                receipt_id
            ),
        )?;
        Ok((rec_digest, receipt_id, manifest))
    }

    /// Reads the active verified multi-module stdlib DAG from `.cas/heads/stdlib`,
    /// verifying:
    /// 1. Checksummed head integrity,
    /// 2. Full `InstallRecord` hash chain,
    /// 3. `StdlibAdmission` receipt SHA-256 (in both `receipts/` and `objects/`),
    ///    `sandboxed == true`, and 6/6 paranoid root kernel quorum,
    /// 4. `StdlibManifest` topological DAG validity, and
    /// 5. SHA-256 of EVERY module's `source_digest`, `olean_digest`, and uncompressed `export_digest`!
    pub fn read_verified_stdlib_with_kernel(
        &self,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        let _lock = self.lock_shared()?;
        self.read_verified_stdlib_with_kernel_unlocked()
    }

    fn read_verified_stdlib_with_kernel_unlocked(
        &self,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        self.check_stdlib_head_not_orphaned()?;
        let slot = HeadSlot::Stdlib;
        let Some(head) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        let receipt_id = head_rec.target_digest;
        let receipt = self.get_verified_receipt(receipt_id)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::StdlibAdmission {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!(
                    "stdlib head target {receipt_id} is not a StdlibAdmission receipt"
                ),
            });
        }
        if receipt.body.core_kernel_id != head_rec.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: head_rec.core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("stdlib receipt {receipt_id}"),
            });
        }
        if receipt.body.target_cone_id != head_rec.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: head_rec.target_cone_id,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("stdlib receipt {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(head_rec.core_kernel_id))?;

        let man_digest = receipt.body.stdlib_digest.ok_or_else(|| CasError::CorruptReceipt {
            path: self.receipt_path(receipt_id),
            reason: "StdlibAdmission receipt missing stdlib_digest".to_string(),
        })?;
        let val = self.get_verified_json_object(man_digest)?;
        let manifest = StdlibManifest::from_json(&val).map_err(|reason| CasError::CorruptRecord {
            digest: man_digest,
            reason,
        })?;

        let mut modules = Vec::with_capacity(manifest.modules.len());
        for entry in &manifest.modules {
            let source_bytes = self.get_verified_object(entry.source_digest)?;
            let olean_bytes = self.get_verified_object(entry.olean_digest)?;
            let export_bytes = self.get_verified_export_object(entry.export_digest)?;
            modules.push(VerifiedStdlibModule {
                entry: entry.clone(),
                source_bytes,
                olean_bytes,
                export_bytes,
            });
        }

        Ok(Some(VerifiedStdlibRecord {
            record_digest: head.record_digest,
            receipt_id,
            core_kernel_id: head_rec.core_kernel_id,
            target_cone_id: head_rec.target_cone_id,
            target_modules: receipt.body.target_modules,
            manifest,
            modules,
        }))
    }

    /// Reads and verifies the active distilled stdlib DAG from `.cas/heads/stdlib`,
    /// failing closed with `CasError::CoreKernelIdMismatch` or `CasError::TargetConeIdMismatch`
    /// if bound to a stale core kernel or stale target cone.
    pub fn verify_verified_stdlib(
        &self,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        let _lock = self.lock_shared()?;
        self.verify_verified_stdlib_unlocked(expected_core_kernel_id, repo_root)
    }

    fn verify_verified_stdlib_unlocked(
        &self,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        let Some(rec) = self.read_verified_stdlib_with_kernel_unlocked()? else {
            return Ok(None);
        };
        if rec.core_kernel_id != expected_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: expected_core_kernel_id,
                actual: rec.core_kernel_id,
                context: "verified stdlib head".to_string(),
            });
        }
        if !rec.target_cone_id.is_empty() {
            let root = repo_root.ok_or_else(|| {
                CasError::InvalidInput(format!(
                    "cannot verify non-empty stdlib target_cone_id {} without repo_root",
                    rec.target_cone_id
                ))
            })?;
            let live_cone =
                target_cone_identity_digest(root, &rec.target_modules).map_err(|e| {
                    CasError::InvalidInput(format!(
                        "failed to recompute stdlib target_cone_id: {e}"
                    ))
                })?;
            if live_cone != rec.target_cone_id {
                return Err(CasError::TargetConeIdMismatch {
                    expected: live_cone,
                    actual: rec.target_cone_id,
                    target_modules: rec.target_modules.clone(),
                    context: "verified stdlib head".to_string(),
                });
            }
        }
        Ok(Some(rec))
    }

    /// Reads and verifies the active distilled stdlib DAG from `.cas/verified/heads/stdlib`.
    pub fn read_verified_stdlib(&self) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        self.read_verified_stdlib_with_kernel()
    }

    // -----------------------------------------------------------------------
    // Verified Stage-2 Compiler Admission (`.cas/heads/compiler`)
    // -----------------------------------------------------------------------

    fn check_compiler_head_not_orphaned(&self) -> Result<(), CasError> {
        if self.head_path(&HeadSlot::Compiler).is_file() {
            return Ok(());
        }
        let orphans: Vec<Digest> = self
            .list_verified_receipts_unlocked()?
            .into_iter()
            .filter(|r| r.body.kind == ReceiptKind::CompilerAdmission)
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "head file .cas/heads/compiler is missing while prior verified compiler receipts exist; refusing to silently reset".to_string(),
                behavior_id: None,
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }

    fn verify_compiler_receipt_integrity(
        &self,
        receipt_id: Digest,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<(AdmissionReceipt, Vec<u8>, Vec<u32>), CasError> {
        let receipt = self.get_verified_receipt(receipt_id)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "objects/ copy diverges from receipts/ canonical body".to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::CompilerAdmission {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!("receipt {receipt_id} is not a CompilerAdmission receipt"),
            });
        }
        if let Some(expected) = expected_core_kernel_id
            && receipt.body.core_kernel_id != expected
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected,
                actual: receipt.body.core_kernel_id,
                context: format!("verified compiler receipt {receipt_id}"),
            });
        }
        if !receipt.body.target_cone_id.is_empty() {
            return Err(CasError::TargetConeIdMismatch {
                expected: TargetConeId::empty(),
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("verified compiler receipt {receipt_id}"),
            });
        }
        self.verify_receipt_kernel_quorum(&receipt)?;
        if receipt.body.checker_mode != "root" {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!(
                    "compiler receipt {receipt_id} must have checker_mode 'root', found '{}'",
                    receipt.body.checker_mode
                ),
            });
        }
        let _challenge_digest =
            receipt
                .body
                .challenge_export_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt_id),
                    reason: "compiler receipt missing required challenge_export_digest".to_string(),
                })?;
        let _proof_digest =
            receipt
                .body
                .proof_export_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt_id),
                    reason: "compiler receipt missing required proof_export_digest".to_string(),
                })?;
        self.verify_receipt_objects(&receipt.body)?;
        let bin_bytes = self.get_verified_object(receipt.body.bin_digest)?;
        let words = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("corrupt verified Stage-2 compiler binary: {e}")))?;
        Ok((receipt, bin_bytes, words))
    }

    /// Admits a 6-kernel-verified Stage-2 `CompilerSound` compiler receipt and its verified blobs
    /// (`C.bin`, challenge export, proof export, solution source) into `.cas/heads/compiler`
    /// atomically under `lock_exclusive()`, chaining `prev_record_digest` along `HeadSlot::Compiler`.
    pub fn admit_verified_compiler(
        &self,
        receipt: &AdmissionReceipt,
        blobs: &[&[u8]],
        reason: impl Into<String>,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        receipt
            .body
            .validate_target_cone_fields()
            .map_err(CasError::InvalidInput)?;
        if receipt.body.kind != ReceiptKind::CompilerAdmission {
            return Err(CasError::InvalidInput(
                "expected CompilerAdmission receipt".to_string(),
            ));
        }
        if receipt.body.checker_mode != "root" {
            return Err(CasError::InvalidInput(format!(
                "CompilerAdmission receipt must have checker_mode 'root', found '{}'",
                receipt.body.checker_mode
            )));
        }
        if !receipt.body.target_cone_id.is_empty() {
            return Err(CasError::InvalidInput(
                "CompilerAdmission receipt must bind TargetConeId::empty()".to_string(),
            ));
        }
        let _challenge_digest = receipt.body.challenge_export_digest.ok_or_else(|| {
            CasError::InvalidInput(
                "CompilerAdmission receipt must have challenge_export_digest".to_string(),
            )
        })?;
        let _proof_digest = receipt.body.proof_export_digest.ok_or_else(|| {
            CasError::InvalidInput(
                "CompilerAdmission receipt must have proof_export_digest".to_string(),
            )
        })?;
        self.verify_receipt_checker_trust(receipt, None)?;
        self.check_compiler_head_not_orphaned()?;

        let slot = HeadSlot::Compiler;
        let prev = match self.read_head(&slot)? {
            Some(existing) => {
                let _ = self.verify_install_chain(&slot, existing.record_digest)?;
                Some(existing.record_digest)
            }
            None => None,
        };

        self.put_admission_blobs(&receipt.body.export_object_digests(), blobs)?;
        self.verify_receipt_objects(&receipt.body)?;
        let bin_bytes = self.get_verified_object(receipt.body.bin_digest)?;
        let _ = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("invalid Stage-2 compiler binary: {e}")))?;

        let receipt_id = self.put_verified_receipt(receipt)?;
        self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            receipt.body.core_kernel_id,
            receipt.body.target_cone_id,
            reason,
        )
    }

    /// Resolves and cryptographically verifies the active Stage-2 compiler head at
    /// `.cas/heads/compiler`, checking checksummed head integrity, full `InstallRecord` lineage,
    /// `expected_core_kernel_id`, `CompilerAdmission` receipt integrity, `sandboxed == true`,
    /// `checker_mode == "root"`, >=6 kernel quorum, export integrity, and RV64IM binary validity.
    pub fn verify_compiler_head(
        &self,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<VerifiedCompilerRecord, CasError> {
        let _lock = self.lock_shared()?;
        self.verify_compiler_head_unlocked(expected_core_kernel_id)
    }

    fn verify_compiler_head_unlocked(
        &self,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<VerifiedCompilerRecord, CasError> {
        self.check_compiler_head_not_orphaned()?;
        let slot = HeadSlot::Compiler;
        let head = self
            .read_head(&slot)?
            .ok_or(CasError::MissingCompiler)?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        if head_rec.core_kernel_id != expected_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: expected_core_kernel_id,
                actual: head_rec.core_kernel_id,
                context: "verified Stage-2 compiler head".to_string(),
            });
        }
        let (receipt, binary_bytes, words) = self.verify_compiler_receipt_integrity(
            head_rec.target_digest,
            Some(expected_core_kernel_id),
        )?;
        let name = extract_compiler_name(&head_rec.reason, receipt.body.bin_digest);
        Ok(VerifiedCompilerRecord {
            record_digest: head.record_digest,
            lineage_len: chain.len(),
            name,
            receipt,
            binary_bytes,
            words,
        })
    }

    /// Verifies a Stage-2 compiler identified by `bin_digest` along `.cas/heads/compiler`'s
    /// hash-linked `InstallRecord` lineage under `expected_core_kernel_id`.
    pub fn verify_compiler_in_lineage(
        &self,
        bin_digest: Digest,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let _lock = self.lock_shared()?;
        self.verify_compiler_in_lineage_unlocked(bin_digest, expected_core_kernel_id)
    }

    fn verify_compiler_in_lineage_unlocked(
        &self,
        bin_digest: Digest,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        self.check_compiler_head_not_orphaned()?;
        let slot = HeadSlot::Compiler;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified Stage-2 compiler {bin_digest}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let mut mismatched_kid: Option<CoreKernelId> = None;
        for (_, rec) in &chain {
            let candidate_rcpt = self.get_verified_receipt(rec.target_digest)?;
            if candidate_rcpt.body.kind != ReceiptKind::CompilerAdmission {
                return Err(CasError::CorruptReceipt {
                    path: self.receipt_path(candidate_rcpt.receipt_id),
                    reason: format!(
                        "HeadSlot::Compiler lineage target {} is not a CompilerAdmission receipt",
                        candidate_rcpt.receipt_id
                    ),
                });
            }
            if candidate_rcpt.body.bin_digest == bin_digest {
                if rec.core_kernel_id != expected_core_kernel_id {
                    mismatched_kid = Some(rec.core_kernel_id);
                    continue;
                }
                let (verified_rcpt, _, _) = self.verify_compiler_receipt_integrity(
                    rec.target_digest,
                    Some(expected_core_kernel_id),
                )?;
                return Ok(verified_rcpt);
            }
        }
        if let Some(actual) = mismatched_kid {
            return Err(CasError::CoreKernelIdMismatch {
                expected: expected_core_kernel_id,
                actual,
                context: format!("verified Stage-2 compiler {bin_digest}"),
            });
        }
        Err(CasError::NotFound {
            what: format!(
                "verified Stage-2 compiler {bin_digest} anchored in .cas/heads/compiler lineage"
            ),
        })
    }

    /// Explicitly recovers a missing or corrupt `.cas/heads/compiler` head from an existing
    /// verified `CompilerAdmission` receipt.
    pub fn recover_compiler_head(
        &self,
        receipt_id: Digest,
        core_kernel_id: CoreKernelId,
        reason: impl Into<String>,
        force_rollback: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        let (receipt, _, _) =
            self.verify_compiler_receipt_integrity(receipt_id, Some(core_kernel_id))?;
        let _ = self.put_verified_receipt(&receipt)?;

        let slot = HeadSlot::Compiler;
        let prev = match self.read_head(&slot) {
            Ok(Some(existing_head)) => {
                if self
                    .verify_install_chain(&slot, existing_head.record_digest)
                    .is_ok()
                {
                    if !force_rollback {
                        return Err(CasError::InvalidInput(format!(
                            "verified compiler head is healthy (record {}); refusing to overwrite without --force-rollback",
                            existing_head.record_digest
                        )));
                    }
                    Some(existing_head.record_digest)
                } else {
                    None
                }
            }
            Ok(None) | Err(_) => None,
        };

        self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            core_kernel_id,
            receipt.body.target_cone_id,
            reason,
        )
    }

    // -----------------------------------------------------------------------
    // Defense-in-depth verified execution resolver for `wrela run`
    // -----------------------------------------------------------------------

    /// Resolves and cryptographically verifies an executable RV64IM binary strictly from
    /// `.cas/` (never from arbitrary filesystem paths).
    ///
    /// Verifies:
    /// 1. Checksummed head integrity (`.cas/heads/app/<behavior_id>` or lifted fallback `.cas/heads/lift/<behavior_id>`).
    /// 2. Full `InstallRecord` hash chain (`prev_record_digest` down to genesis).
    /// 3. Exact `CoreKernelId` match.
    /// 4. When `receipt.body.target_cone_id != TargetConeId::empty()`, live `TargetConeId`
    ///    verification over `receipt.body.target_modules` against `repo_root` (failing closed
    ///    if `repo_root` is `None` or any imported `WrelaTargets` file changed).
    /// 5. Receipt canonical body digest integrity in both `receipts/` and `objects/`.
    /// 6. Binary blob SHA-256 integrity in `objects/<bin_digest>`.
    pub fn resolve_verified_app_binary(
        &self,
        behavior_id: BehaviorId,
        specific_receipt: Option<Digest>,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedExecutable, CasError> {
        let _lock = self.lock_shared()?;
        self.resolve_verified_app_binary_unlocked(
            behavior_id,
            specific_receipt,
            expected_core_kernel_id,
            repo_root,
        )
    }

    fn resolve_verified_app_binary_unlocked(
        &self,
        behavior_id: BehaviorId,
        specific_receipt: Option<Digest>,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedExecutable, CasError> {
        self.check_app_head_not_orphaned(behavior_id)?;

        // If caller explicitly requested a LiftAdmission receipt anchored at `heads/lift/<bid>`,
        // verify and resolve it directly via `resolve_verified_lifted_binary_unlocked`.
        if let Some(req_id) = specific_receipt
            && self.head_path(&HeadSlot::Lift(behavior_id)).is_file()
            && let Ok(lift_rec) = self.resolve_verified_lifted_binary_unlocked(
                behavior_id,
                expected_core_kernel_id,
                repo_root,
            )
            && lift_rec.receipt.receipt_id == req_id
        {
            return Ok(lift_rec);
        }

        let app_slot = HeadSlot::App(behavior_id);
        let app_head = match self.read_head(&app_slot)? {
            Some(h) => h,
            None => {
                if specific_receipt.is_none()
                    && self.head_path(&HeadSlot::Lift(behavior_id)).is_file()
                {
                    return self.resolve_verified_lifted_binary_unlocked(
                        behavior_id,
                        expected_core_kernel_id,
                        repo_root,
                    );
                }
                return Err(CasError::NotFound {
                    what: format!("verified app head for behavior {behavior_id}"),
                });
            }
        };
        let app_chain = self.verify_install_chain(&app_slot, app_head.record_digest)?;

        let (record_digest, lineage_len, receipt_id, head_target_cone) = match specific_receipt {
            None => {
                let head_rec = &app_chain[0].1;
                if head_rec.core_kernel_id != expected_core_kernel_id {
                    if self.head_path(&HeadSlot::Lift(behavior_id)).is_file() {
                        return self.resolve_verified_lifted_binary_unlocked(
                            behavior_id,
                            expected_core_kernel_id,
                            repo_root,
                        );
                    }
                    return Err(CasError::CoreKernelIdMismatch {
                        expected: expected_core_kernel_id,
                        actual: head_rec.core_kernel_id,
                        context: format!("verified app head {behavior_id}"),
                    });
                }
                (
                    app_chain[0].0,
                    app_chain.len(),
                    head_rec.target_digest,
                    Some(head_rec.target_cone_id),
                )
            }
            Some(req_id) => {
                // Verify the requested receipt is anchored either in the app head lineage
                // or in the verified archive head/snapshot for this behavior.
                if let Some((rec_dig, rec)) = app_chain
                    .iter()
                    .find(|(_, r)| r.target_digest == req_id)
                {
                    if rec.core_kernel_id != expected_core_kernel_id {
                        return Err(CasError::CoreKernelIdMismatch {
                            expected: expected_core_kernel_id,
                            actual: rec.core_kernel_id,
                            context: format!("verified lineage record {rec_dig}"),
                        });
                    }
                    (*rec_dig, app_chain.len(), req_id, Some(rec.target_cone_id))
                } else {
                    let arch_slot = HeadSlot::Archive(behavior_id);
                    let Some(arch_head) = self.read_head(&arch_slot)? else {
                        return Err(CasError::NotFound {
                            what: format!(
                                "verified receipt {req_id} in lineage/archive for {behavior_id}"
                            ),
                        });
                    };
                    let arch_chain =
                        self.verify_install_chain(&arch_slot, arch_head.record_digest)?;
                    let arch_rec = &arch_chain[0].1;
                    if arch_rec.core_kernel_id != expected_core_kernel_id {
                        return Err(CasError::CoreKernelIdMismatch {
                            expected: expected_core_kernel_id,
                            actual: arch_rec.core_kernel_id,
                            context: format!("verified archive head {behavior_id}"),
                        });
                    }
                    let val = self.get_verified_json_object(arch_rec.target_digest)?;
                    let archive = MapElitesArchive::from_json(&val).map_err(|reason| {
                        CasError::CorruptRecord {
                            digest: arch_rec.target_digest,
                            reason,
                        }
                    })?;
                    if !archive.referenced_receipts().contains(&req_id) {
                        return Err(CasError::NotFound {
                            what: format!(
                                "verified receipt {req_id} is not anchored in verified lineage or archive for {behavior_id}"
                            ),
                        });
                    }
                    (arch_head.record_digest, app_chain.len(), req_id, None)
                }
            }
        };

        let receipt = self.get_verified_receipt(receipt_id)?;
        // Cross-check canonical receipt object in objects/ as well.
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::AppAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!(
                    "receipt {receipt_id} behavior_id does not match requested behavior {behavior_id}"
                ),
            });
        }
        if receipt.body.core_kernel_id != expected_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: expected_core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("verified receipt {receipt_id}"),
            });
        }
        if let Some(expected_head_cone) = head_target_cone
            && receipt.body.target_cone_id != expected_head_cone
        {
            return Err(CasError::TargetConeIdMismatch {
                expected: expected_head_cone,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("verified receipt {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(
            &receipt,
            repo_root,
            &format!("verified receipt {receipt_id}"),
        )?;
        self.verify_receipt_checker_trust(&receipt, Some(expected_core_kernel_id))?;

        let allow_zkr = receipt.body.niche.isa_profile == IsaProfile::Rv64ImaZkr;
        let bin_bytes = self.get_verified_object(receipt.body.bin_digest)?;
        let words = decode_program_bytes_with_zkr(&bin_bytes, allow_zkr)
            .map_err(|e| CasError::InvalidInput(format!("corrupt verified binary: {e}")))?;

        Ok(VerifiedExecutable {
            receipt,
            record_digest,
            lineage_len,
            bin_bytes,
            words,
        })
    }

    /// Resolves the active verified Stage-2 compiler from `.cas/heads/compiler`.
    /// Stage-1 untrusted compilers NEVER live in `.cas/`; pass `--compiler <cmd>` externally.
    pub fn resolve_active_compiler(
        &self,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<ActiveCompiler, CasError> {
        let _lock = self.lock_shared()?;
        self.resolve_active_compiler_unlocked(expected_core_kernel_id)
    }

    fn resolve_active_compiler_unlocked(
        &self,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<ActiveCompiler, CasError> {
        self.check_compiler_head_not_orphaned()?;
        let slot = HeadSlot::Compiler;
        if let Some(head) = self.read_head(&slot)? {
            let chain = self.verify_install_chain(&slot, head.record_digest)?;
            let head_rec = &chain[0].1;
            if let Some(expected) = expected_core_kernel_id
                && head_rec.core_kernel_id != expected
            {
                return Err(CasError::CoreKernelIdMismatch {
                    expected,
                    actual: head_rec.core_kernel_id,
                    context: "verified Stage-2 compiler head".to_string(),
                });
            }
            let (receipt, binary_bytes, _) = self.verify_compiler_receipt_integrity(
                head_rec.target_digest,
                Some(head_rec.core_kernel_id),
            )?;
            let manifest = VerifiedCompilerManifest {
                schema_version: 2,
                name: extract_compiler_name(&head_rec.reason, receipt.body.bin_digest),
                bin_digest: receipt.body.bin_digest,
                proof_export_digest: receipt.body.proof_export_digest,
                cost_bound: receipt.body.cost_bound,
            };
            return Ok(ActiveCompiler::VerifiedStage2 {
                record_digest: head.record_digest,
                manifest,
                receipt,
                binary_bytes,
            });
        }

        Err(CasError::MissingCompiler)
    }

    // -----------------------------------------------------------------------
    // Head enumeration (`.cas/heads/`)
    // -----------------------------------------------------------------------

    /// Lists all verified head slots currently present under `.cas/heads/` under a shared read lock.
    pub fn list_verified_heads(&self) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> {
        let _lock = self.lock_shared()?;
        self.list_verified_heads_unlocked()
    }

    fn list_verified_heads_unlocked(&self) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> {
        let mut out = Vec::new();
        let heads_dir = self.heads_dir();
        if !heads_dir.is_dir() {
            return Ok(out);
        }

        for subdir in ["app", "archive", "refutation", "lift", "checker"] {
            let p = heads_dir.join(subdir);
            if !p.is_dir() {
                continue;
            }
            let mut names = Vec::new();
            for entry_res in fs::read_dir(&p).map_err(|e| CasError::Io {
                path: p.clone(),
                message: e.to_string(),
            })? {
                let entry = entry_res.map_err(|e| CasError::Io {
                    path: p.clone(),
                    message: e.to_string(),
                })?;
                if !entry.path().is_file() {
                    continue;
                }
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.ends_with(".tmp") {
                    continue;
                }
                names.push(name);
            }
            names.sort();
            for name in names {
                let slot_key = format!("{subdir}/{name}");
                let slot = HeadSlot::parse_slot_key(&slot_key).map_err(|_| {
                    CasError::CorruptHead {
                        path: p.join(&name),
                        reason: format!("invalid head filename '{name}' in {subdir}/"),
                    }
                })?;
                if let Some(head) = self.read_head(&slot)? {
                    out.push((slot, head));
                }
            }
        }

        for single in [HeadSlot::Compiler, HeadSlot::Stdlib] {
            if let Some(head) = self.read_head(&single)? {
                out.push((single, head));
            }
        }

        Ok(out)
    }

    // -----------------------------------------------------------------------
    // Canonical blob-traced GC on `.cas/objects/`
    // -----------------------------------------------------------------------

    /// Performs canonical blob-traced garbage collection on `.cas/objects/` under
    /// exclusive lock.
    ///
    /// - Enforces `RecoveryRequired` fail-closed guard BEFORE deleting anything.
    /// - Traces live digests exclusively by verifying checksummed heads, walking `InstallRecord`
    ///   `prev_record_digest` chains, and parsing verified canonical JSON blobs in `objects/`.
    pub fn gc(&self, dry_run: bool) -> Result<GcReport, CasError> {
        let _lock = self.lock_exclusive()?;

        // 1. Fail closed if verified heads are missing while verified receipts exist!
        self.check_recovery_invariant_unlocked()?;

        // 2. Gather root record digests from every checksummed verified head.
        let heads = self.list_verified_heads_unlocked()?;
        let mut live: BTreeSet<Digest> = BTreeSet::new();
        let mut live_exports: BTreeSet<Digest> = BTreeSet::new();
        let mut queue: VecDeque<Digest> = VecDeque::new();
        let mut healthy_app_head_kernels: BTreeMap<BehaviorId, (CoreKernelId, TargetConeId)> =
            BTreeMap::new();
        let mut healthy_refutation_head_kernels: BTreeMap<
            BehaviorId,
            (CoreKernelId, TargetConeId),
        > = BTreeMap::new();
        let mut healthy_lift_head_kernels: BTreeMap<BehaviorId, (CoreKernelId, TargetConeId)> =
            BTreeMap::new();
        let mut healthy_checker_head_kernels: BTreeMap<Digest, CoreKernelId> = BTreeMap::new();
        let mut healthy_compiler_head_kernel: Option<CoreKernelId> = None;
        let mut healthy_stdlib_head_kernel: Option<(CoreKernelId, TargetConeId)> = None;
        let mut live_stdlib_targets: BTreeSet<Digest> = BTreeSet::new();

        for (slot, head) in &heads {
            // Validate every head's full InstallRecord lineage first.
            let chain = self.verify_install_chain(slot, head.record_digest)?;
            let head_kid = chain[0].1.core_kernel_id;
            let head_cone = chain[0].1.target_cone_id;
            match slot {
                HeadSlot::App(bid) => {
                    healthy_app_head_kernels.insert(*bid, (head_kid, head_cone));
                }
                HeadSlot::Refutation(bid) => {
                    healthy_refutation_head_kernels.insert(*bid, (head_kid, head_cone));
                }
                HeadSlot::Lift(bid) => {
                    healthy_lift_head_kernels.insert(*bid, (head_kid, head_cone));
                }
                HeadSlot::Checker(bin) => {
                    healthy_checker_head_kernels.insert(*bin, head_kid);
                }
                HeadSlot::Compiler => {
                    healthy_compiler_head_kernel = Some(head_kid);
                }
                HeadSlot::Stdlib => {
                    healthy_stdlib_head_kernel = Some((head_kid, head_cone));
                    for (_, rec) in &chain {
                        live_stdlib_targets.insert(rec.target_digest);
                    }
                }
                _ => {}
            }
            if live.insert(head.record_digest) {
                queue.push_back(head.record_digest);
            }
        }

        // Retain unpromoted receipts whose `(core_kernel_id, target_cone_id)` differs from the
        // active head (so new-epoch or new-cone receipts survive GC before promotion) AND
        // StdlibAdmission receipts anchored to `heads/stdlib`'s lineage.
        let all_receipts = self.list_verified_receipts_unlocked()?;
        for r in &all_receipts {
            let r_id = (r.body.core_kernel_id, r.body.target_cone_id);
            let keep = match r.body.kind {
                ReceiptKind::AppAdmission => r
                    .body
                    .behavior_id
                    .and_then(|bid| healthy_app_head_kernels.get(&bid).copied())
                    .is_some_and(|head_id| r_id != head_id),
                ReceiptKind::RefutationAdmission => r
                    .body
                    .behavior_id
                    .and_then(|bid| healthy_refutation_head_kernels.get(&bid).copied())
                    .is_some_and(|head_id| r_id != head_id),
                ReceiptKind::LiftAdmission => r
                    .body
                    .behavior_id
                    .and_then(|bid| healthy_lift_head_kernels.get(&bid).copied())
                    .is_some_and(|head_id| r_id != head_id),
                ReceiptKind::CheckerAdmission => healthy_checker_head_kernels
                    .get(&r.body.bin_digest)
                    .copied()
                    .is_some_and(|head_kid| r.body.core_kernel_id != head_kid),
                ReceiptKind::CompilerAdmission => healthy_compiler_head_kernel
                    .is_some_and(|head_kid| r.body.core_kernel_id != head_kid),
                ReceiptKind::StdlibAdmission => {
                    let anchored = live_stdlib_targets.contains(&r.receipt_id)
                        || r.body
                            .stdlib_digest
                            .is_some_and(|m| live_stdlib_targets.contains(&m));
                    let cross_epoch =
                        healthy_stdlib_head_kernel.is_some_and(|head_id| r_id != head_id);
                    anchored || cross_epoch
                }
            };
            if keep && live.insert(r.receipt_id) {
                queue.push_back(r.receipt_id);
            }
        }

        // 3. BFS over canonical verified blobs in `.cas/objects/`, verifying uncompressed export
        //    objects via `get_verified_export_object`, plus transitive retention of Stage-2
        //    `CompilerAdmission` / `CheckerAdmission` receipts referenced via `checker_mode`.
        loop {
            while let Some(digest) = queue.pop_front() {
                if live_exports.contains(&digest) {
                    self.verify_export_object_integrity(digest)?;
                    continue;
                }
                let bytes = self.get_verified_object(digest)?;
                let (non_export_refs, export_refs) = extract_canonical_blob_references(&bytes);
                for exp in export_refs {
                    live_exports.insert(exp);
                    if live.insert(exp) {
                        queue.push_back(exp);
                    }
                }
                for child in non_export_refs {
                    if live.insert(child) {
                        queue.push_back(child);
                    }
                }
            }
            let mut added_transitive = false;
            for r in &all_receipts {
                if r.body.kind != ReceiptKind::AppAdmission || !live.contains(&r.receipt_id) {
                    continue;
                }
                if let Some(hex) = r.body.checker_mode.strip_prefix("compiler:")
                    && let Ok(comp_bin) = Digest::from_hex(hex)
                {
                    for cr in &all_receipts {
                        if cr.body.kind == ReceiptKind::CompilerAdmission
                            && cr.body.bin_digest == comp_bin
                            && cr.body.core_kernel_id == r.body.core_kernel_id
                            && live.insert(cr.receipt_id)
                        {
                            queue.push_back(cr.receipt_id);
                            added_transitive = true;
                        }
                    }
                } else if let Some(hex) = r.body.checker_mode.strip_prefix("k1:")
                    && let Ok(k1_bin) = Digest::from_hex(hex)
                {
                    for kr in &all_receipts {
                        if kr.body.kind == ReceiptKind::CheckerAdmission
                            && kr.body.bin_digest == k1_bin
                            && kr.body.core_kernel_id == r.body.core_kernel_id
                            && live.insert(kr.receipt_id)
                        {
                            queue.push_back(kr.receipt_id);
                            added_transitive = true;
                        }
                    }
                }
            }
            if !added_transitive {
                break;
            }
        }

        // 4a. Scan `.cas/objects/` and delete only unreferenced blobs.
        let mut deleted_objects = 0usize;
        let mut reclaimed_bytes = 0u64;
        let obj_dir = self.objects_dir();
        if obj_dir.is_dir() {
            let mut entries = Vec::new();
            for entry_res in fs::read_dir(&obj_dir).map_err(|e| CasError::Io {
                path: obj_dir.clone(),
                message: e.to_string(),
            })? {
                let entry = entry_res.map_err(|e| CasError::Io {
                    path: obj_dir.clone(),
                    message: e.to_string(),
                })?;
                let path = entry.path();
                if !path.is_file() {
                    continue;
                }
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.ends_with(".tmp") {
                    continue;
                }
                entries.push((name, path));
            }
            entries.sort_by(|a, b| a.0.cmp(&b.0));

            for (name, path) in entries {
                let is_live = Digest::from_hex(&name)
                    .map(|d| live.contains(&d))
                    .unwrap_or(false);
                if !is_live {
                    let size = fs::metadata(&path).map(|m| m.len()).unwrap_or(0);
                    if !dry_run {
                        fs::remove_file(&path).map_err(|e| CasError::Io {
                            path: path.clone(),
                            message: e.to_string(),
                        })?;
                    }
                    deleted_objects += 1;
                    reclaimed_bytes = reclaimed_bytes.saturating_add(size);
                }
            }
            if !dry_run && deleted_objects > 0 {
                sync_dir(&obj_dir)?;
            }
        }

        // 4b. Clean up unreferenced unpromoted `receipts/<id>.json` whose head is healthy
        // (missing heads already failed closed with `RecoveryRequired` in Step 1, and
        // cross-epoch receipts were already retained in `live` above).
        let mut deleted_receipts = 0usize;
        for r in all_receipts {
            if live.contains(&r.receipt_id) {
                continue;
            }
            let head_healthy = match r.body.kind {
                ReceiptKind::AppAdmission => r
                    .body
                    .behavior_id
                    .is_some_and(|bid| healthy_app_head_kernels.contains_key(&bid)),
                ReceiptKind::RefutationAdmission => r
                    .body
                    .behavior_id
                    .is_some_and(|bid| healthy_refutation_head_kernels.contains_key(&bid)),
                ReceiptKind::LiftAdmission => r
                    .body
                    .behavior_id
                    .is_some_and(|bid| healthy_lift_head_kernels.contains_key(&bid)),
                ReceiptKind::CheckerAdmission => {
                    healthy_checker_head_kernels.contains_key(&r.body.bin_digest)
                }
                ReceiptKind::CompilerAdmission => healthy_compiler_head_kernel.is_some(),
                ReceiptKind::StdlibAdmission => healthy_stdlib_head_kernel.is_some(),
            };
            if head_healthy {
                let rpath = self.receipt_path(r.receipt_id);
                let size = fs::metadata(&rpath).map(|m| m.len()).unwrap_or(0);
                if !dry_run {
                    fs::remove_file(&rpath).map_err(|e| CasError::Io {
                        path: rpath.clone(),
                        message: e.to_string(),
                    })?;
                }
                deleted_receipts += 1;
                reclaimed_bytes = reclaimed_bytes.saturating_add(size);
            }
        }
        if !dry_run && deleted_receipts > 0 {
            sync_dir(&self.receipts_dir())?;
        }

        Ok(GcReport {
            live_objects: live.len(),
            deleted_objects,
            deleted_receipts,
            reclaimed_bytes,
            dry_run,
        })
    }
}

fn extract_compiler_name(reason: &str, bin_digest: Digest) -> String {
    if let Some(after_quote) = reason.split('\'').nth(1) {
        let trimmed = after_quote.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    format!("compiler_{}", &bin_digest.to_hex()[..12])
}

fn extract_canonical_blob_references(bytes: &[u8]) -> (Vec<Digest>, Vec<Digest>) {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return (Vec::new(), Vec::new());
    };
    let Ok(val) = parse_json(text) else {
        return (Vec::new(), Vec::new());
    };

    if let Ok(rec) = InstallRecord::from_json(&val) {
        let mut refs = vec![rec.target_digest];
        if let Some(prev) = rec.prev_record_digest {
            refs.push(prev);
        }
        return (refs, Vec::new());
    }
    if let Ok(body) = ReceiptBody::from_json(&val) {
        return (body.non_export_object_digests(), body.export_object_digests());
    }
    if let Ok(archive) = MapElitesArchive::from_json(&val) {
        return (archive.referenced_receipts(), Vec::new());
    }
    if let Ok(stdlib) = StdlibManifest::from_json(&val) {
        return (stdlib.non_export_blob_digests(), stdlib.export_blob_digests());
    }
    if let Ok(lift) = LiftReceipt::from_json(&val) {
        return (
            lift.non_export_object_digests().to_vec(),
            lift.export_object_digests().to_vec(),
        );
    }
    if let Ok(comp) = VerifiedCompilerManifest::from_json(&val) {
        let mut exports = Vec::new();
        if let Some(p) = comp.proof_export_digest {
            exports.push(p);
        }
        return (vec![comp.bin_digest], exports);
    }
    (Vec::new(), Vec::new())
}
