//! Unified crash-safe Content-Addressed Store (`.cas/`) with explicit verified vs unverified
//! trust separation, OS advisory exclusive locking (`File::lock()`), atomic fsync+rename writes,
//! hash-linked `InstallRecord` lineage, `RecoveryRequired` fail-closed guard, and canonical
//! blob-traced garbage collection.
//!
//! Layout under `<cas_root>`:
//! - `lock`
//! - `verified/`
//!   - `objects/<sha256>`
//!   - `receipts/<sha256>.json`
//!   - `heads/app/<behavior_id>`
//!   - `heads/archive/<behavior_id>`
//!   - `heads/checker/<bin_sha256>`
//!   - `heads/compiler`
//!   - `heads/stdlib`
//! - `unverified/`
//!   - `staging/`
//!   - `compilers/` (`<sha256>`, `<sha256>.json`, `active.json`)
//!   - `tools/`

mod records;

pub use self::records::*;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_spec::{BehaviorId, CostBound, CostVec, Digest, sha256};

use crate::comparator::{MIN_PARANOID_KERNELS, validate_stdlib_module_name};
use crate::elf::decode_program_bytes;
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::KernelId;
use crate::policy::{
    CompositionStyle, ControlStyle, DominanceVerdict, IsaProfile, MapElitesArchive, MdlReport,
    NicheKey, ReuseBucket, SizeBucket, compare_5d_cost_bound_range,
    compare_cost_bound_range_with_rep,
};

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII exclusive OS advisory lock guard on `<cas_root>/lock` (zero `unsafe`).
pub struct CasLockGuard {
    file: File,
}

impl Drop for CasLockGuard {
    fn drop(&mut self) {
        let _ = self.file.unlock();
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

/// Unified crash-safe Content-Addressed Store enforcing explicit `.cas/verified/` vs
/// `.cas/unverified/` isolation.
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

    // --- Verified tree paths (Gatekeeper-only writes) ---
    pub fn verified_dir(&self) -> PathBuf {
        self.root.join("verified")
    }

    pub fn verified_objects_dir(&self) -> PathBuf {
        self.verified_dir().join("objects")
    }

    pub fn verified_receipts_dir(&self) -> PathBuf {
        self.verified_dir().join("receipts")
    }

    pub fn verified_heads_dir(&self) -> PathBuf {
        self.verified_dir().join("heads")
    }

    pub fn head_path(&self, slot: &HeadSlot) -> PathBuf {
        self.verified_heads_dir().join(slot.rel_path())
    }

    pub fn object_path(&self, digest: Digest) -> PathBuf {
        self.verified_objects_dir().join(digest.to_hex())
    }

    pub fn receipt_path(&self, receipt_id: Digest) -> PathBuf {
        self.verified_receipts_dir()
            .join(format!("{}.json", receipt_id.to_hex()))
    }

    // --- Unverified tree paths (Agent workspace, zero soundness trust) ---
    pub fn unverified_dir(&self) -> PathBuf {
        self.root.join("unverified")
    }

    pub fn unverified_staging_dir(&self) -> PathBuf {
        self.unverified_dir().join("staging")
    }

    pub fn unverified_compilers_dir(&self) -> PathBuf {
        self.unverified_dir().join("compilers")
    }

    pub fn unverified_tools_dir(&self) -> PathBuf {
        self.unverified_dir().join("tools")
    }

    /// Ensures the `.cas/verified/` directory tree exists (used only for verified gatekeeper writes).
    pub fn ensure_verified_layout(&self) -> Result<(), CasError> {
        for dir in [
            self.verified_objects_dir(),
            self.verified_receipts_dir(),
            self.verified_heads_dir().join("app"),
            self.verified_heads_dir().join("archive"),
            self.verified_heads_dir().join("checker"),
        ] {
            fs::create_dir_all(&dir).map_err(|e| CasError::Io {
                path: dir,
                message: e.to_string(),
            })?;
        }
        Ok(())
    }

    /// Ensures the `.cas/unverified/` workspace directory tree exists (never touches `.cas/verified/`).
    pub fn ensure_unverified_layout(&self) -> Result<(), CasError> {
        for dir in [
            self.unverified_staging_dir(),
            self.unverified_compilers_dir(),
            self.unverified_tools_dir(),
        ] {
            fs::create_dir_all(&dir).map_err(|e| CasError::Io {
                path: dir,
                message: e.to_string(),
            })?;
        }
        Ok(())
    }

    /// Acquires an OS advisory exclusive lock on `<cas_root>/lock` via `File::lock()`.
    pub fn lock_exclusive(&self) -> Result<CasLockGuard, CasError> {
        fs::create_dir_all(&self.root).map_err(|e| CasError::Io {
            path: self.root.clone(),
            message: e.to_string(),
        })?;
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
        Ok(CasLockGuard { file })
    }

    // -----------------------------------------------------------------------
    // Verified object store (`.cas/verified/objects/<sha256>`)
    // -----------------------------------------------------------------------

    /// Atomically writes a verified content-addressed object into `.cas/verified/objects/<sha256>`.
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

    /// Reads an object from `.cas/verified/objects/<sha256>`, failing closed if tampered.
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

    /// Lists and verifies all admission receipts in `.cas/verified/receipts/`.
    pub fn list_verified_receipts(&self) -> Result<Vec<AdmissionReceipt>, CasError> {
        let dir = self.verified_receipts_dir();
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
                    reason: format!("unexpected non-.json file '{name}' in verified/receipts"),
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

    /// Writes a new `InstallRecord` into `.cas/verified/objects/` and atomically updates the
    /// checksummed head file `.cas/verified/heads/<slot>`. Caller MUST hold `lock_exclusive()`.
    fn write_install_head_locked(
        &self,
        slot: &HeadSlot,
        target_digest: Digest,
        prev_record_digest: Option<Digest>,
        kernel_id: KernelId,
        reason: impl Into<String>,
    ) -> Result<Digest, CasError> {
        self.ensure_verified_layout()?;
        let record = InstallRecord {
            schema_version: 1,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest,
            prev_record_digest,
            kernel_id,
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

    /// Reads the active `MapElitesArchive` snapshot from `.cas/verified/heads/archive/<behavior_id>`.
    pub fn read_archive(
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
        let receipts = self.list_verified_receipts()?;
        let mut missing_apps: BTreeMap<BehaviorId, Vec<Digest>> = BTreeMap::new();
        let mut missing_archives: BTreeMap<BehaviorId, Vec<Digest>> = BTreeMap::new();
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
        let heads = self.list_verified_heads()?;
        for (slot, _) in &heads {
            if let HeadSlot::App(bid) = slot
                && !self.head_path(&HeadSlot::Archive(*bid)).is_file()
            {
                missing_archives.entry(*bid).or_default();
            }
        }

        if let Some((bid, orphans)) = missing_apps.into_iter().next() {
            return Err(CasError::RecoveryRequired {
                reason: "verified receipts exist in .cas/verified/receipts/ without an authoritative head in .cas/verified/heads/app/".to_string(),
                behavior_id: Some(bid),
                orphan_receipts: orphans,
            });
        }
        if let Some((bid, orphans)) = missing_archives.into_iter().next() {
            return Err(CasError::RecoveryRequired {
                reason: "verified app head or receipts exist without an authoritative archive head in .cas/verified/heads/archive/".to_string(),
                behavior_id: Some(bid),
                orphan_receipts: orphans,
            });
        }
        if !missing_checkers.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified checker receipts exist without an authoritative head in .cas/verified/heads/checker/".to_string(),
                behavior_id: None,
                orphan_receipts: missing_checkers,
            });
        }
        if !missing_compilers.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified compiler receipts exist without an authoritative head in .cas/verified/heads/compiler".to_string(),
                behavior_id: None,
                orphan_receipts: missing_compilers,
            });
        }
        if !missing_stdlibs.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified stdlib receipts exist without an authoritative head in .cas/verified/heads/stdlib".to_string(),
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
                .list_verified_receipts()?
                .into_iter()
                .filter(|r| {
                    r.body.kind == ReceiptKind::AppAdmission
                        && r.body.behavior_id == Some(behavior_id)
                })
                .map(|r| r.receipt_id)
                .collect();
            return Err(CasError::RecoveryRequired {
                reason: "archive head file .cas/verified/heads/archive/<behavior_id> is missing while app head exists; refusing to silently reset archive".to_string(),
                behavior_id: Some(behavior_id),
                orphan_receipts: orphans,
            });
        }
        let receipts = self.list_verified_receipts()?;
        let orphans: Vec<Digest> = receipts
            .into_iter()
            .filter(|r| {
                r.body.kind == ReceiptKind::AppAdmission && r.body.behavior_id == Some(behavior_id)
            })
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "head file .cas/verified/heads/app/<behavior_id> is missing while prior verified receipts exist; refusing to silently reset to genesis".to_string(),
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
    ///   `.cas/verified/heads/checker/<hex>` with matching `kernel_id`, `sandboxed == true`,
    ///   `checker_mode == "root"`, and 6/6 root kernels.
    fn verify_receipt_checker_trust(
        &self,
        receipt: &AdmissionReceipt,
        expected_kernel_id: Option<KernelId>,
    ) -> Result<(), CasError> {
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
                let kid = expected_kernel_id.unwrap_or(receipt.body.kernel_id);
                let k1_rcpt = self.verify_checker_head(k1_digest, kid)?;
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
        kernel_id: KernelId,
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
        if receipt.body.kernel_id != kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("recover_app_head {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(kernel_id))?;
        // Verify all referenced blobs exist and pass SHA-256 verification.
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        // Ensure canonical receipt body exists in verified/objects/<receipt_id> and matches verbatim.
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
        let archive_healthy = matches!(self.read_archive(behavior_id), Ok(Some(_)));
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
                kernel_id,
                reason_str.clone(),
            )?
        };
        // Also ensure archive head includes this receipt.
        let (prev_arch, mut archive) = match self.read_archive(behavior_id) {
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
            kernel_id,
            if skip_app_rewrite {
                reason_str
            } else {
                "recover archive head".to_string()
            },
        )?;
        Ok(if skip_app_rewrite { arch_rec } else { app_rec })
    }

    /// Explicitly recovers a missing or corrupt `.cas/verified/heads/stdlib` head from an
    /// existing verified `StdlibAdmission` receipt.
    pub fn recover_stdlib_head(
        &self,
        receipt_id: Digest,
        kernel_id: KernelId,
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
        if receipt.body.kernel_id != kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("recover_stdlib_head {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(kernel_id))?;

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
            for blob_digest in m.blob_digests() {
                let _ = self.get_verified_object(blob_digest)?;
            }
        }
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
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

        self.write_install_head_locked(&slot, receipt_id, prev, kernel_id, reason)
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
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;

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
                strict_5d,
            )?;
        }

        // Write all verified blobs under the exclusive lock (eliminates GC lock race).
        for blob in blobs {
            let _ = self.put_verified_object(blob)?;
        }

        // Verify referenced blobs exist and pass SHA-256 verification before admitting receipt.
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }

        let receipt_id = self.put_verified_receipt(receipt)?;

        // Update MAP-Elites + 5-axis Pareto archive head.
        let arch_slot = HeadSlot::Archive(behavior_id);
        let (prev_arch, mut archive) = match self.read_archive(behavior_id)? {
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
            receipt.body.kernel_id,
            format!("archive admission {receipt_id} ({archive_outcome:?})"),
        )?;

        // Update app head if genesis OR explicitly promoted via monotone dominance / epoch upgrade.
        let (was_genesis, promoted_head_record) = match existing_head {
            None => {
                let rec_dig = self.write_install_head_locked(
                    &app_slot,
                    receipt_id,
                    None,
                    receipt.body.kernel_id,
                    format!("genesis verified admission {receipt_id}"),
                )?;
                (true, Some(rec_dig))
            }
            Some(cur_head) if promote => {
                let rec_dig =
                    self.promote_app_locked(behavior_id, cur_head, receipt, strict_5d)?;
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

    /// Promotes an already-admitted verified receipt to `.cas/verified/heads/app/<behavior_id>`
    /// iff it strictly dominates the current active head under monotone `CostVec` (or 5D with `strict_5d`),
    /// OR upgrades across a `kernel_id` TCB epoch boundary.
    pub fn promote_verified_app(
        &self,
        behavior_id: BehaviorId,
        receipt_id: Digest,
        expected_kernel_id: KernelId,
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
        if receipt.body.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("promote receipt {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(expected_kernel_id))?;
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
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
        self.promote_app_locked(behavior_id, cur_head, &receipt, strict_5d)
    }

    fn check_promotion_eligible_locked(
        &self,
        behavior_id: BehaviorId,
        cur_head: &ChecksummedHead,
        candidate: &AdmissionReceipt,
        strict_5d: bool,
    ) -> Result<(Digest, bool), CasError> {
        let app_slot = HeadSlot::App(behavior_id);
        let chain = self.verify_install_chain(&app_slot, cur_head.record_digest)?;
        let old_receipt_id = chain[0].1.target_digest;
        let old_receipt = self.get_verified_receipt(old_receipt_id)?;

        // Allow promotion when upgrading across a kernel_id TCB epoch boundary so a stale
        // epoch receipt can never deadlock promotion after a TCB fix.
        if old_receipt.body.kernel_id != candidate.body.kernel_id {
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
        strict_5d: bool,
    ) -> Result<Digest, CasError> {
        let app_slot = HeadSlot::App(behavior_id);
        let (old_receipt_id, is_epoch_upgrade) =
            self.check_promotion_eligible_locked(behavior_id, &cur_head, candidate, strict_5d)?;

        let reason = if is_epoch_upgrade {
            format!(
                "kernel_id epoch upgrade to {} replacing stale head {old_receipt_id}",
                candidate.body.kernel_id
            )
        } else {
            format!("monotone promotion over {old_receipt_id} (strict_5d={strict_5d})")
        };

        self.write_install_head_locked(
            &app_slot,
            candidate.receipt_id,
            Some(cur_head.record_digest),
            candidate.body.kernel_id,
            reason,
        )
    }

    /// Admits a verified Stage-2 `K1` checker (`CheckerSound`) and its verified blobs into
    /// `.cas/verified/heads/checker/<bin_digest>` atomically under `lock_exclusive()`.
    pub fn admit_verified_checker(
        &self,
        receipt: &AdmissionReceipt,
        blobs: &[&[u8]],
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        if receipt.body.kind != ReceiptKind::CheckerAdmission {
            return Err(CasError::InvalidInput(
                "expected CheckerAdmission receipt".to_string(),
            ));
        }
        self.verify_receipt_checker_trust(receipt, None)?;
        for blob in blobs {
            let _ = self.put_verified_object(blob)?;
        }
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        let receipt_id = self.put_verified_receipt(receipt)?;
        let slot = HeadSlot::Checker(receipt.body.bin_digest);
        let prev = self.read_head(&slot)?.map(|h| h.record_digest);
        self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            receipt.body.kernel_id,
            format!("verified K1 checker admission {receipt_id}"),
        )
    }

    /// Verifies that a Stage-2 `K1` checker exists in `.cas/verified/heads/checker/<bin_digest>`,
    /// passes SHA-256 + `InstallRecord` lineage + paranoid quorum checks, and matches `expected_kernel_id`.
    pub fn verify_checker_head(
        &self,
        bin_digest: Digest,
        expected_kernel_id: KernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let slot = HeadSlot::Checker(bin_digest);
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified checker {bin_digest}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        if head_rec.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: head_rec.kernel_id,
                context: format!("checker head {bin_digest}"),
            });
        }
        let receipt = self.get_verified_receipt(head_rec.target_digest)?;
        let obj_bytes = self.get_verified_object(receipt.receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::CheckerAdmission
            || receipt.body.bin_digest != bin_digest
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
        if receipt.body.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("checker receipt {}", receipt.receipt_id),
            });
        }
        let _ = self.get_verified_object(bin_digest)?;
        Ok(receipt)
    }

    /// Installs (or appends to) a verified multi-module distilled stdlib DAG into
    /// `.cas/verified/heads/stdlib` AND persists a verified `ReceiptKind::StdlibAdmission`
    /// receipt in `.cas/verified/receipts/`.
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
        kernel_id: KernelId,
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

        let source_digest = sha256(module.source_bytes);
        let olean_digest = sha256(module.olean_bytes);
        let export_digest = sha256(module.export_bytes);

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

        let mut modules = Vec::new();
        let mut merged_bids = spec_behavior_ids;
        if append {
            let existing = self.verify_verified_stdlib(kernel_id)?;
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
        let _ = self.put_verified_object(module.export_bytes)?;

        let man_bytes = manifest.to_json().to_canonical_string().into_bytes();
        let man_digest = self.put_verified_object(&man_bytes)?;

        let k_count = kernel_names.len() as u64;
        let receipt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::StdlibAdmission,
                behavior_id: None,
                deploy_id: None,
                kernel_id,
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
            },
            ReceiptTelemetry::now(0),
        );
        let receipt_id = self.put_verified_receipt(&receipt)?;

        let slot = HeadSlot::Stdlib;
        let prev = self.read_head(&slot)?.map(|h| h.record_digest);
        let rec_digest = self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            kernel_id,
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

    /// Reads the active verified multi-module stdlib DAG from `.cas/verified/heads/stdlib`,
    /// verifying:
    /// 1. Checksummed head integrity,
    /// 2. Full `InstallRecord` hash chain,
    /// 3. `StdlibAdmission` receipt SHA-256 (in both `receipts/` and `objects/`),
    ///    `sandboxed == true`, and 6/6 paranoid root kernel quorum,
    /// 4. `StdlibManifest` topological DAG validity, and
    /// 5. SHA-256 of EVERY module's `source_digest`, `olean_digest`, and `export_digest`!
    pub fn read_verified_stdlib_with_kernel(
        &self,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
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
        if receipt.body.kernel_id != head_rec.kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: head_rec.kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("stdlib receipt {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(head_rec.kernel_id))?;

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
            let export_bytes = self.get_verified_object(entry.export_digest)?;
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
            kernel_id: head_rec.kernel_id,
            manifest,
            modules,
        }))
    }

    /// Reads and verifies the active distilled stdlib DAG from `.cas/verified/heads/stdlib`,
    /// failing closed with `CasError::KernelIdMismatch` if bound to a stale `kernel_id`, and
    /// verifying `InstallRecord` lineage, `sandboxed == true`, quorum, and SHA-256 of EVERY
    /// module's `source_digest`, `olean_digest`, and `export_digest`.
    pub fn verify_verified_stdlib(
        &self,
        expected_kernel_id: KernelId,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        let Some(rec) = self.read_verified_stdlib_with_kernel()? else {
            return Ok(None);
        };
        if rec.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: rec.kernel_id,
                context: "verified stdlib head".to_string(),
            });
        }
        Ok(Some(rec))
    }

    /// Reads and verifies the active distilled stdlib DAG from `.cas/verified/heads/stdlib`.
    pub fn read_verified_stdlib(&self) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        self.read_verified_stdlib_with_kernel()
    }

    /// Installs an optional Stage-2 formally proved compiler into `.cas/verified/heads/compiler`.
    #[allow(dead_code)]
    pub fn install_verified_compiler(
        &self,
        name: impl Into<String>,
        binary_bytes: &[u8],
        proof_export_bytes: Option<&[u8]>,
        cost_bound: CostBound,
        kernel_id: KernelId,
        reason: impl Into<String>,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        let bin_digest = self.put_verified_object(binary_bytes)?;
        let proof_export_digest = match proof_export_bytes {
            Some(b) => Some(self.put_verified_object(b)?),
            None => None,
        };
        let manifest = VerifiedCompilerManifest {
            schema_version: 2,
            name: name.into(),
            bin_digest,
            proof_export_digest,
            cost_bound,
        };
        let man_bytes = manifest.to_json().to_canonical_string().into_bytes();
        let man_digest = self.put_verified_object(&man_bytes)?;
        let slot = HeadSlot::Compiler;
        let prev = self.read_head(&slot)?.map(|h| h.record_digest);
        self.write_install_head_locked(&slot, man_digest, prev, kernel_id, reason)
    }

    // -----------------------------------------------------------------------
    // Defense-in-depth verified execution resolver for `wrela run`
    // -----------------------------------------------------------------------

    /// Resolves and cryptographically verifies an executable RV64IM binary strictly from
    /// `.cas/verified/` (never from `.cas/unverified/` or arbitrary filesystem paths).
    ///
    /// Verifies:
    /// 1. Checksummed head integrity (`.cas/verified/heads/app/<behavior_id>`).
    /// 2. Full `InstallRecord` hash chain (`prev_record_digest` down to genesis).
    /// 3. Exact `kernel_identity_digest()` match.
    /// 4. Receipt canonical body digest integrity in both `receipts/` and `objects/`.
    /// 5. Binary blob SHA-256 integrity in `objects/<bin_digest>`.
    pub fn resolve_verified_app_binary(
        &self,
        behavior_id: BehaviorId,
        specific_receipt: Option<Digest>,
        expected_kernel_id: KernelId,
    ) -> Result<VerifiedExecutable, CasError> {
        self.check_app_head_not_orphaned(behavior_id)?;

        let app_slot = HeadSlot::App(behavior_id);
        let app_head = self.read_head(&app_slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified app head for behavior {behavior_id}"),
        })?;
        let app_chain = self.verify_install_chain(&app_slot, app_head.record_digest)?;

        let (record_digest, lineage_len, receipt_id) = match specific_receipt {
            None => {
                let head_rec = &app_chain[0].1;
                if head_rec.kernel_id != expected_kernel_id {
                    return Err(CasError::KernelIdMismatch {
                        expected: expected_kernel_id,
                        actual: head_rec.kernel_id,
                        context: format!("verified app head {behavior_id}"),
                    });
                }
                (app_chain[0].0, app_chain.len(), head_rec.target_digest)
            }
            Some(req_id) => {
                // Verify the requested receipt is anchored either in the app head lineage
                // or in the verified archive head/snapshot for this behavior.
                if let Some((rec_dig, rec)) = app_chain
                    .iter()
                    .find(|(_, r)| r.target_digest == req_id)
                {
                    if rec.kernel_id != expected_kernel_id {
                        return Err(CasError::KernelIdMismatch {
                            expected: expected_kernel_id,
                            actual: rec.kernel_id,
                            context: format!("verified lineage record {rec_dig}"),
                        });
                    }
                    (*rec_dig, app_chain.len(), req_id)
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
                    if arch_rec.kernel_id != expected_kernel_id {
                        return Err(CasError::KernelIdMismatch {
                            expected: expected_kernel_id,
                            actual: arch_rec.kernel_id,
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
                    (arch_head.record_digest, app_chain.len(), req_id)
                }
            }
        };

        let receipt = self.get_verified_receipt(receipt_id)?;
        // Cross-check canonical receipt object in verified/objects/ as well.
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
        if receipt.body.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("verified receipt {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(expected_kernel_id))?;

        let bin_bytes = self.get_verified_object(receipt.body.bin_digest)?;
        let words = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("corrupt verified binary: {e}")))?;

        Ok(VerifiedExecutable {
            receipt,
            record_digest,
            lineage_len,
            bin_bytes,
            words,
        })
    }

    // -----------------------------------------------------------------------
    // Unverified Stage-1 compiler workspace (`.cas/unverified/compilers/`)
    // -----------------------------------------------------------------------

    /// Installs an untrusted Stage-1 compiler strictly into `.cas/unverified/compilers/`.
    /// NEVER writes to or creates anything under `.cas/verified/`.
    pub fn install_unverified_compiler(
        &self,
        src_path: &Path,
        name_override: Option<&str>,
    ) -> Result<UnverifiedCompilerRecord, CasError> {
        let _lock = self.lock_exclusive()?;
        if !src_path.is_file() {
            return Err(CasError::NotFound {
                what: format!("compiler executable {}", src_path.display()),
            });
        }
        let bytes = fs::read(src_path).map_err(|e| CasError::Io {
            path: src_path.to_path_buf(),
            message: e.to_string(),
        })?;
        if bytes.is_empty() {
            return Err(CasError::InvalidInput(
                "compiler executable is empty".to_string(),
            ));
        }

        self.ensure_unverified_layout()?;
        let digest = sha256(&bytes);
        let dest_bin = self.unverified_compilers_dir().join(digest.to_hex());
        atomic_write(&dest_bin, &bytes)?;
        let mut perms = fs::metadata(&dest_bin)
            .map_err(|e| CasError::Io {
                path: dest_bin.clone(),
                message: e.to_string(),
            })?
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&dest_bin, perms).map_err(|e| CasError::Io {
            path: dest_bin.clone(),
            message: e.to_string(),
        })?;

        let name = name_override
            .map(str::to_string)
            .or_else(|| {
                src_path
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
            })
            .unwrap_or_else(|| "compiler".to_string());
        let installed_unix_secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        let record = UnverifiedCompilerRecord {
            name,
            sha256: digest,
            source_path: src_path.display().to_string(),
            size_bytes: bytes.len() as u64,
            installed_unix_secs,
        };
        let meta_bytes = record.to_json().to_pretty_string().into_bytes();
        let meta_path = self
            .unverified_compilers_dir()
            .join(format!("{}.json", digest.to_hex()));
        atomic_write(&meta_path, &meta_bytes)?;

        let active_path = self.unverified_compilers_dir().join("active.json");
        atomic_write(&active_path, &meta_bytes)?;

        Ok(record)
    }

    /// Reads the active Stage-1 untrusted compiler pointer from `.cas/unverified/compilers/active.json`.
    pub fn read_active_unverified_compiler(
        &self,
    ) -> Result<Option<(UnverifiedCompilerRecord, PathBuf)>, CasError> {
        let active_path = self.unverified_compilers_dir().join("active.json");
        if !active_path.is_file() {
            return Ok(None);
        }
        let text = fs::read_to_string(&active_path).map_err(|e| CasError::Io {
            path: active_path.clone(),
            message: e.to_string(),
        })?;
        let val = parse_json(&text).map_err(|e| CasError::InvalidInput(format!(
            "malformed {}: {e}",
            active_path.display()
        )))?;
        let rec = UnverifiedCompilerRecord::from_json(&val)
            .map_err(|e| CasError::InvalidInput(format!("invalid active.json: {e}")))?;
        let bin_path = self.unverified_compilers_dir().join(rec.sha256.to_hex());
        if !bin_path.is_file() {
            return Err(CasError::NotFound {
                what: format!("unverified compiler binary {}", bin_path.display()),
            });
        }
        let bytes = fs::read(&bin_path).map_err(|e| CasError::Io {
            path: bin_path.clone(),
            message: e.to_string(),
        })?;
        let actual = sha256(&bytes);
        if actual != rec.sha256 {
            return Err(CasError::CorruptObject {
                expected: rec.sha256,
                actual,
                path: bin_path,
            });
        }
        Ok(Some((rec, bin_path)))
    }

    /// Resolves the active compiler: prefers a Stage-2 verified compiler in
    /// `.cas/verified/heads/compiler` if present, otherwise falls back to
    /// `.cas/unverified/compilers/active.json`.
    pub fn resolve_active_compiler(
        &self,
        expected_kernel_id: Option<KernelId>,
    ) -> Result<ActiveCompiler, CasError> {
        let slot = HeadSlot::Compiler;
        if let Some(head) = self.read_head(&slot)? {
            let chain = self.verify_install_chain(&slot, head.record_digest)?;
            let head_rec = &chain[0].1;
            if let Some(expected) = expected_kernel_id
                && head_rec.kernel_id != expected
            {
                return Err(CasError::KernelIdMismatch {
                    expected,
                    actual: head_rec.kernel_id,
                    context: "verified Stage-2 compiler head".to_string(),
                });
            }
            let val = self.get_verified_json_object(head_rec.target_digest)?;
            let manifest = VerifiedCompilerManifest::from_json(&val).map_err(|reason| {
                CasError::CorruptRecord {
                    digest: head_rec.target_digest,
                    reason,
                }
            })?;
            let binary_bytes = self.get_verified_object(manifest.bin_digest)?;
            return Ok(ActiveCompiler::VerifiedStage2 {
                record_digest: head.record_digest,
                manifest,
                binary_bytes,
            });
        }

        if let Some((record, binary_path)) = self.read_active_unverified_compiler()? {
            return Ok(ActiveCompiler::UnverifiedStage1 {
                record,
                binary_path,
            });
        }

        Err(CasError::MissingCompiler)
    }

    // -----------------------------------------------------------------------
    // Head enumeration (`.cas/verified/heads/`)
    // -----------------------------------------------------------------------

    /// Lists all verified head slots currently present under `.cas/verified/heads/`.
    pub fn list_verified_heads(&self) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> {
        let mut out = Vec::new();
        let heads_dir = self.verified_heads_dir();
        if !heads_dir.is_dir() {
            return Ok(out);
        }

        for subdir in ["app", "archive", "checker"] {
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
    // Canonical blob-traced GC on `.cas/verified/objects/`
    // -----------------------------------------------------------------------

    /// Performs canonical blob-traced garbage collection on `.cas/verified/objects/` under
    /// exclusive lock.
    ///
    /// - Enforces `RecoveryRequired` fail-closed guard BEFORE deleting anything.
    /// - Traces live digests exclusively by verifying checksummed heads, walking `InstallRecord`
    ///   `prev_record_digest` chains, and parsing verified canonical JSON blobs in `objects/`.
    /// - Never relies on any mutable `.meta` index or anything in `.cas/unverified/`.
    /// - When `prune_unverified` is true, also cleans `.cas/unverified/staging/` without ever
    ///   touching `.cas/verified/`.
    pub fn gc(&self, dry_run: bool, prune_unverified: bool) -> Result<GcReport, CasError> {
        let _lock = self.lock_exclusive()?;

        // 1. Fail closed if verified heads are missing while verified receipts exist!
        self.check_recovery_invariant()?;

        // 2. Gather root record digests from every checksummed verified head.
        let heads = self.list_verified_heads()?;
        let mut live: BTreeSet<Digest> = BTreeSet::new();
        let mut queue: VecDeque<Digest> = VecDeque::new();
        let mut healthy_app_head_kernels: BTreeMap<BehaviorId, KernelId> = BTreeMap::new();
        let mut healthy_checker_head_kernels: BTreeMap<Digest, KernelId> = BTreeMap::new();
        let mut healthy_compiler_head_kernel: Option<KernelId> = None;
        let mut healthy_stdlib_head_kernel: Option<KernelId> = None;
        let mut live_stdlib_targets: BTreeSet<Digest> = BTreeSet::new();

        for (slot, head) in &heads {
            // Validate every head's full InstallRecord lineage first.
            let chain = self.verify_install_chain(slot, head.record_digest)?;
            let head_kid = chain[0].1.kernel_id;
            match slot {
                HeadSlot::App(bid) => {
                    healthy_app_head_kernels.insert(*bid, head_kid);
                }
                HeadSlot::Checker(bin) => {
                    healthy_checker_head_kernels.insert(*bin, head_kid);
                }
                HeadSlot::Compiler => {
                    healthy_compiler_head_kernel = Some(head_kid);
                }
                HeadSlot::Stdlib => {
                    healthy_stdlib_head_kernel = Some(head_kid);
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

        // Retain unpromoted receipts whose `kernel_id != head_rec.kernel_id` (so new-epoch
        // receipts survive GC before promotion) AND StdlibAdmission receipts anchored to
        // `heads/stdlib`'s lineage.
        let all_receipts = self.list_verified_receipts()?;
        for r in &all_receipts {
            let keep = match r.body.kind {
                ReceiptKind::AppAdmission => r
                    .body
                    .behavior_id
                    .and_then(|bid| healthy_app_head_kernels.get(&bid).copied())
                    .is_some_and(|head_kid| r.body.kernel_id != head_kid),
                ReceiptKind::CheckerAdmission => healthy_checker_head_kernels
                    .get(&r.body.bin_digest)
                    .copied()
                    .is_some_and(|head_kid| r.body.kernel_id != head_kid),
                ReceiptKind::CompilerAdmission => healthy_compiler_head_kernel
                    .is_some_and(|head_kid| r.body.kernel_id != head_kid),
                ReceiptKind::StdlibAdmission => {
                    let anchored = live_stdlib_targets.contains(&r.receipt_id)
                        || r.body
                            .stdlib_digest
                            .is_some_and(|m| live_stdlib_targets.contains(&m));
                    let cross_epoch = healthy_stdlib_head_kernel
                        .is_some_and(|head_kid| r.body.kernel_id != head_kid);
                    anchored || cross_epoch
                }
            };
            if keep && live.insert(r.receipt_id) {
                queue.push_back(r.receipt_id);
            }
        }

        // 3. BFS over canonical verified blobs in `.cas/verified/objects/`.
        while let Some(digest) = queue.pop_front() {
            let bytes = self.get_verified_object(digest)?;
            for child in extract_canonical_blob_references(&bytes) {
                if live.insert(child) {
                    queue.push_back(child);
                }
            }
        }

        // 4a. Scan `.cas/verified/objects/` and delete only unreferenced blobs.
        let mut deleted_objects = 0usize;
        let mut reclaimed_bytes = 0u64;
        let obj_dir = self.verified_objects_dir();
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
            sync_dir(&self.verified_receipts_dir())?;
        }

        // 5. Optional `--prune-unverified`: clean `.cas/unverified/staging/` ONLY.
        let mut pruned_unverified_files = 0usize;
        let mut pruned_unverified_bytes = 0u64;
        if prune_unverified {
            let staging = self.unverified_staging_dir();
            if staging.is_dir() {
                let (files, bytes) = count_dir_tree(&staging)?;
                pruned_unverified_files = files;
                pruned_unverified_bytes = bytes;
                if !dry_run {
                    fs::remove_dir_all(&staging).map_err(|e| CasError::Io {
                        path: staging.clone(),
                        message: e.to_string(),
                    })?;
                    fs::create_dir_all(&staging).map_err(|e| CasError::Io {
                        path: staging,
                        message: e.to_string(),
                    })?;
                }
            }
        }

        Ok(GcReport {
            live_objects: live.len(),
            deleted_objects,
            deleted_receipts,
            reclaimed_bytes,
            dry_run,
            pruned_unverified_files,
            pruned_unverified_bytes,
        })
    }
}

fn extract_canonical_blob_references(bytes: &[u8]) -> Vec<Digest> {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return Vec::new();
    };
    let Ok(val) = parse_json(text) else {
        return Vec::new();
    };

    if let Ok(rec) = InstallRecord::from_json(&val) {
        let mut refs = vec![rec.target_digest];
        if let Some(prev) = rec.prev_record_digest {
            refs.push(prev);
        }
        return refs;
    }
    if let Ok(body) = ReceiptBody::from_json(&val) {
        return body.referenced_object_digests();
    }
    if let Ok(archive) = MapElitesArchive::from_json(&val) {
        return archive.referenced_receipts();
    }
    if let Ok(stdlib) = StdlibManifest::from_json(&val) {
        return stdlib.all_blob_digests();
    }
    if let Ok(comp) = VerifiedCompilerManifest::from_json(&val) {
        let mut refs = vec![comp.bin_digest];
        if let Some(p) = comp.proof_export_digest {
            refs.push(p);
        }
        return refs;
    }
    Vec::new()
}

fn count_dir_tree(dir: &Path) -> Result<(usize, u64), CasError> {
    let mut files = 0usize;
    let mut bytes = 0u64;
    for entry_res in fs::read_dir(dir).map_err(|e| CasError::Io {
        path: dir.to_path_buf(),
        message: e.to_string(),
    })? {
        let entry = entry_res.map_err(|e| CasError::Io {
            path: dir.to_path_buf(),
            message: e.to_string(),
        })?;
        let p = entry.path();
        if p.is_dir() {
            let (f, b) = count_dir_tree(&p)?;
            files += f;
            bytes = bytes.saturating_add(b);
        } else if p.is_file() {
            files += 1;
            bytes = bytes.saturating_add(fs::metadata(&p).map(|m| m.len()).unwrap_or(0));
        }
    }
    Ok((files, bytes))
}

#[cfg(test)]
#[path = "../tests/cas_tests.rs"]
mod tests;
