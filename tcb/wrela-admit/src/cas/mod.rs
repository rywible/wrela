//! Read-only Tier 0A Content-Addressed Store (`.cas/`) verifier, OS advisory lock,
//! hash-linked `InstallRecord` lineage verifier, `RecoveryRequired` fail-closed guard,
//! and streaming zstd export integrity verification.

mod libraries;
mod records;
pub use self::libraries::*;
pub use self::records::*;

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, RwLock, RwLockReadGuard, RwLockWriteGuard};
use std::time::{Duration, Instant};
use std::{env, thread};

use crate::elf::{decode_program_bytes, decode_program_bytes_with_zkr};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{CoreKernelId, TargetConeId, target_cone_identity_digest};
use crate::sha256::{BehaviorId, Digest, Hasher, sha256};

pub const MIN_PARANOID_KERNELS: usize = 6;
pub const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];
pub const MAX_ZSTD_OUTPUT_BYTES: usize = 256 * 1024 * 1024;
pub const DEFAULT_ZSTD_TIMEOUT: Duration = Duration::from_secs(30);

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static CAS_PROCESS_RWLOCKS: [RwLock<()>; 64] = [const { RwLock::new(()) }; 64];

fn cas_rwlock_stripe(root: &Path) -> &'static RwLock<()> {
    let key = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    &CAS_PROCESS_RWLOCKS[usize::from(sha256(key.as_os_str().as_encoded_bytes()).as_bytes()[0]) & 63]
}
pub fn is_zstd_bytes(bytes: &[u8]) -> bool {
    bytes.len() >= 4 && bytes[..4] == ZSTD_MAGIC
}
pub fn find_zstd_bin() -> Result<PathBuf, String> {
    if let Some(pv) = env::var_os("PATH")
        && let Some(p) = env::split_paths(&pv)
            .map(|d| d.join("zstd"))
            .find(|p| p.is_file())
    {
        return Ok(p);
    }
    for fb in ["/usr/bin/zstd", "/bin/zstd", "/usr/local/bin/zstd"] {
        if Path::new(fb).is_file() {
            return Ok(PathBuf::from(fb));
        }
    }
    Err("could not locate `zstd` on PATH or at /usr/bin/zstd".into())
}
fn wait_zstd(
    child: &mut Child,
    lim: &AtomicBool,
    abort: Option<&AtomicBool>,
    max_out: usize,
) -> Result<ExitStatus, String> {
    let start = Instant::now();
    loop {
        if lim.load(Ordering::Acquire) {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "zstd output exceeded maximum allowed byte cap ({max_out} bytes)"
            ));
        }
        match child.try_wait() {
            Ok(Some(st)) => return Ok(st),
            Ok(None) if start.elapsed() >= DEFAULT_ZSTD_TIMEOUT => {
                if let Some(a) = abort {
                    a.store(true, Ordering::Release);
                }
                let _ = child.kill();
                let _ = child.wait();
                return Err("zstd timed out".into());
            }
            Ok(None) => thread::sleep(Duration::from_millis(2)),
            Err(err) => {
                if let Some(a) = abort {
                    a.store(true, Ordering::Release);
                }
                let _ = child.kill();
                let _ = child.wait();
                return Err(err.to_string());
            }
        }
    }
}
fn run_zstd_pipe(args: &[&str], input: &[u8], max_out: usize) -> Result<Vec<u8>, String> {
    let mut child = Command::new(find_zstd_bin()?)
        .env_clear()
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn zstd: {e}"))?;
    let (mut sin, mut sout, serr) = (
        child.stdin.take().unwrap(),
        child.stdout.take().unwrap(),
        child.stderr.take().unwrap(),
    );
    let (lim, abort) = (
        Arc::new(AtomicBool::new(false)),
        Arc::new(AtomicBool::new(false)),
    );
    let (wr, or, er, sr) = thread::scope(|s| {
        let ab = Arc::clone(&abort);
        let w = s.spawn(move || -> std::io::Result<()> {
            let mut off = 0;
            while off < input.len() && !ab.load(Ordering::Relaxed) {
                match sin.write(&input[off..(off + 65536).min(input.len())]) {
                    Ok(0) => {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::WriteZero,
                            "short write",
                        ));
                    }
                    Ok(n) => off += n,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            Ok(())
        });
        let (lo, ao) = (Arc::clone(&lim), Arc::clone(&abort));
        let o = s.spawn(move || -> std::io::Result<Vec<u8>> {
            let (mut buf, mut ch) = (Vec::new(), [0u8; 8192]);
            loop {
                match sout.read(&mut ch) {
                    Ok(0) => break,
                    Ok(n) => {
                        if buf.len().saturating_add(n) > max_out {
                            lo.store(true, Ordering::Release);
                            ao.store(true, Ordering::Release);
                            return Ok(buf);
                        }
                        buf.extend_from_slice(&ch[..n]);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            Ok(buf)
        });
        let e = s.spawn(move || {
            let mut b = Vec::new();
            let _ = serr.take(65536).read_to_end(&mut b);
            b
        });
        let st = wait_zstd(&mut child, &lim, Some(&abort), max_out);
        (
            w.join().unwrap_or(Ok(())),
            o.join().unwrap_or(Ok(Vec::new())),
            e.join().unwrap_or_default(),
            st,
        )
    });
    if lim.load(Ordering::Acquire) {
        return Err(format!(
            "zstd output exceeded maximum allowed byte cap ({max_out} bytes)"
        ));
    }
    let st = sr?;
    if !st.success() {
        return Err(format!(
            "zstd failed ({:?}): {}",
            st.code(),
            String::from_utf8_lossy(&er).trim()
        ));
    }
    if let Err(err) = wr
        && err.kind() != std::io::ErrorKind::BrokenPipe
    {
        return Err(format!("zstd write failed: {err}"));
    }
    or.map_err(|e| format!("zstd read failed: {e}"))
}
pub fn zstd_compress(raw: &[u8]) -> Result<Vec<u8>, String> {
    run_zstd_pipe(&["-q", "-3", "-c"], raw, MAX_ZSTD_OUTPUT_BYTES)
}
pub fn zstd_decompress_bounded(
    compressed: &[u8],
    max_output_bytes: usize,
) -> Result<Vec<u8>, String> {
    run_zstd_pipe(&["-q", "-d", "-c"], compressed, max_output_bytes)
}
pub fn zstd_decompress(compressed: &[u8]) -> Result<Vec<u8>, String> {
    zstd_decompress_bounded(compressed, MAX_ZSTD_OUTPUT_BYTES)
}
pub fn maybe_decompress_zstd(bytes: &[u8]) -> Result<Vec<u8>, String> {
    if is_zstd_bytes(bytes) {
        zstd_decompress(bytes)
    } else {
        Ok(bytes.to_vec())
    }
}

pub fn canonicalize_with_existing_ancestor(path: &Path) -> Result<PathBuf, String> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        env::current_dir().map_err(|e| e.to_string())?.join(path)
    };
    let (mut existing, mut tail) = (abs.as_path(), Vec::new());
    while !existing.exists() {
        if let Ok(m) = fs::symlink_metadata(existing)
            && m.file_type().is_symlink()
        {
            return Err(format!(
                "refusing dangling symlink at {}",
                existing.display()
            ));
        }
        let Some(parent) = existing.parent() else {
            break;
        };
        if let Some(c) = existing.components().next_back() {
            tail.push(c);
        }
        existing = parent;
    }
    let mut res = if existing.exists() {
        fs::canonicalize(existing).map_err(|e| e.to_string())?
    } else {
        existing.to_path_buf()
    };
    for c in tail.into_iter().rev() {
        match c {
            Component::Normal(s) => res.push(s),
            Component::ParentDir => {
                res.pop();
            }
            _ => {}
        }
    }
    Ok(res)
}
pub fn reject_path_overlapping_cas(
    path: &Path,
    label: &str,
    cas_root: &Path,
    is_directory: bool,
) -> Result<PathBuf, String> {
    let (cp, cc) = (
        canonicalize_with_existing_ancestor(path)?,
        canonicalize_with_existing_ancestor(cas_root)?,
    );
    if cp == cc || cp.starts_with(&cc) || (is_directory && cc.starts_with(&cp)) {
        return Err(format!(
            "refusing {label} '{}' overlapping pure-verified CAS '{}'",
            path.display(),
            cas_root.display()
        ));
    }
    Ok(cp)
}

pub struct CasLockGuard {
    file: Option<File>,
    _r: Option<RwLockReadGuard<'static, ()>>,
    _w: Option<RwLockWriteGuard<'static, ()>>,
}
impl Drop for CasLockGuard {
    fn drop(&mut self) {
        if let Some(ref f) = self.file {
            let _ = f.unlock();
        }
    }
}
pub fn sync_dir(dir: &Path) -> Result<(), CasError> {
    File::open(dir)
        .and_then(|d| d.sync_all())
        .map_err(|e| CasError::Io {
            path: dir.to_path_buf(),
            message: e.to_string(),
        })
}
pub fn atomic_write(path: &Path, bytes: &[u8]) -> Result<(), CasError> {
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        Some(_) => Path::new("."),
        None => {
            return Err(CasError::Io {
                path: path.to_path_buf(),
                message: "no parent dir".into(),
            });
        }
    };
    fs::create_dir_all(parent).map_err(|e| CasError::Io {
        path: parent.to_path_buf(),
        message: e.to_string(),
    })?;
    let fname = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "blob".into());
    let tmp = parent.join(format!(
        "{fname}.{}.{}.tmp",
        std::process::id(),
        ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    if let Err(err) = OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(&tmp)
        .and_then(|mut f| {
            f.write_all(bytes)?;
            f.sync_all()
        })
        .map_err(|e| CasError::Io {
            path: tmp.clone(),
            message: e.to_string(),
        })
    {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    fs::rename(&tmp, path).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        CasError::Io {
            path: path.to_path_buf(),
            message: e.to_string(),
        }
    })?;
    sync_dir(parent)
}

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
    pub fn objects_dir(&self) -> PathBuf {
        self.root.join("objects")
    }
    pub fn receipts_dir(&self) -> PathBuf {
        self.root.join("receipts")
    }
    pub fn heads_dir(&self) -> PathBuf {
        self.root.join("heads")
    }
    pub fn migration_journal_path(&self) -> PathBuf {
        self.heads_dir().join(MIGRATION_JOURNAL_FILENAME)
    }
    pub fn head_path(&self, slot: &HeadSlot) -> PathBuf {
        self.heads_dir().join(slot.rel_path())
    }
    pub fn object_path(&self, d: Digest) -> PathBuf {
        self.objects_dir().join(d.to_hex())
    }
    pub fn receipt_path(&self, id: Digest) -> PathBuf {
        self.receipts_dir().join(format!("{}.json", id.to_hex()))
    }
    pub fn encode_export_for_storage(raw: &[u8]) -> Result<Vec<u8>, CasError> {
        if is_zstd_bytes(raw) {
            Ok(raw.to_vec())
        } else {
            zstd_compress(raw).map_err(CasError::InvalidInput)
        }
    }
    pub fn uncompressed_export_digest(bytes: &[u8]) -> Result<Digest, CasError> {
        if is_zstd_bytes(bytes) {
            Ok(sha256(
                &zstd_decompress(bytes).map_err(CasError::InvalidInput)?,
            ))
        } else {
            Ok(sha256(bytes))
        }
    }
    pub fn lock_exclusive(&self) -> Result<CasLockGuard, CasError> {
        fs::create_dir_all(&self.root).map_err(|e| CasError::Io {
            path: self.root.clone(),
            message: e.to_string(),
        })?;
        let (w, lp) = (
            cas_rwlock_stripe(&self.root)
                .write()
                .unwrap_or_else(|p| p.into_inner()),
            self.lock_path(),
        );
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
            message: e.to_string(),
        })?;
        Ok(CasLockGuard {
            file: Some(file),
            _r: None,
            _w: Some(w),
        })
    }
    pub fn lock_shared(&self) -> Result<Option<CasLockGuard>, CasError> {
        let (r, lp) = (
            cas_rwlock_stripe(&self.root)
                .read()
                .unwrap_or_else(|p| p.into_inner()),
            self.lock_path(),
        );
        let file = match OpenOptions::new().read(true).open(&lp) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                return Err(CasError::Io {
                    path: lp,
                    message: e.to_string(),
                });
            }
        };
        file.lock_shared().map_err(|e| CasError::Io {
            path: lp,
            message: e.to_string(),
        })?;
        Ok(Some(CasLockGuard {
            file: Some(file),
            _r: Some(r),
            _w: None,
        }))
    }
    pub fn get_verified_object(&self, d: Digest) -> Result<Vec<u8>, CasError> {
        let p = self.object_path(d);
        if !p.is_file() {
            return Err(CasError::NotFound {
                what: format!("verified object {d}"),
            });
        }
        let bytes = fs::read(&p).map_err(|e| CasError::Io {
            path: p.clone(),
            message: e.to_string(),
        })?;
        let actual = sha256(&bytes);
        if actual != d {
            return Err(CasError::CorruptObject {
                expected: d,
                actual,
                path: p,
            });
        }
        Ok(bytes)
    }
    pub fn get_verified_export_object(&self, expected: Digest) -> Result<Vec<u8>, CasError> {
        let p = self.object_path(expected);
        if !p.is_file() {
            return Err(CasError::NotFound {
                what: format!("verified export {expected}"),
            });
        }
        if fs::metadata(&p)
            .map_err(|e| CasError::Io {
                path: p.clone(),
                message: e.to_string(),
            })?
            .len()
            > MAX_ZSTD_OUTPUT_BYTES as u64
        {
            return Err(CasError::CorruptRecord {
                digest: expected,
                reason: "export exceeds cap".into(),
            });
        }
        let disk = fs::read(&p).map_err(|e| CasError::Io {
            path: p.clone(),
            message: e.to_string(),
        })?;
        let raw = if is_zstd_bytes(&disk) {
            zstd_decompress(&disk).map_err(|_| CasError::CorruptObject {
                expected,
                actual: sha256(&disk),
                path: p.clone(),
            })?
        } else {
            disk
        };
        let actual = sha256(&raw);
        if actual != expected {
            return Err(CasError::CorruptObject {
                expected,
                actual,
                path: p,
            });
        }
        Ok(raw)
    }
    pub fn verify_export_object_integrity(&self, expected: Digest) -> Result<(), CasError> {
        let p = self.object_path(expected);
        let meta = match fs::symlink_metadata(&p) {
            Ok(m) if m.file_type().is_file() => m,
            Ok(_) => {
                return Err(CasError::NotFound {
                    what: format!("verified export {expected}"),
                });
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Err(CasError::NotFound {
                    what: format!("verified export {expected}"),
                });
            }
            Err(e) => {
                return Err(CasError::Io {
                    path: p,
                    message: e.to_string(),
                });
            }
        };
        if meta.len() > MAX_ZSTD_OUTPUT_BYTES as u64 {
            return Err(CasError::CorruptRecord {
                digest: expected,
                reason: "export exceeds cap".into(),
            });
        }
        let mut f = File::open(&p).map_err(|e| CasError::Io {
            path: p.clone(),
            message: e.to_string(),
        })?;
        let (mut head, mut hlen) = ([0u8; 65536], 0usize);
        while hlen < 4 {
            match f.read(&mut head[hlen..]) {
                Ok(0) => break,
                Ok(n) => hlen += n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => {
                    return Err(CasError::Io {
                        path: p,
                        message: e.to_string(),
                    });
                }
            }
        }
        let actual = if is_zstd_bytes(&head[..hlen]) {
            f.seek(SeekFrom::Start(0)).map_err(|e| CasError::Io {
                path: p.clone(),
                message: e.to_string(),
            })?;
            let bin = find_zstd_bin().map_err(|m| CasError::Io {
                path: p.clone(),
                message: m,
            })?;
            let mut child = Command::new(&bin)
                .env_clear()
                .args(["-q", "-d", "-c"])
                .stdin(Stdio::from(f))
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .map_err(|e| CasError::Io {
                    path: p.clone(),
                    message: e.to_string(),
                })?;
            let (mut op, mut ep, lim) = (
                child.stdout.take().unwrap(),
                child.stderr.take().unwrap(),
                AtomicBool::new(false),
            );
            let (hr, ok) = thread::scope(|s| {
                let lr = &lim;
                let r = s.spawn(move || -> std::io::Result<Digest> {
                    let (mut h, mut buf, mut tot) = (Hasher::new(), [0u8; 65536], 0usize);
                    loop {
                        match op.read(&mut buf) {
                            Ok(0) => break,
                            Ok(n) => {
                                tot = tot.saturating_add(n);
                                if tot > MAX_ZSTD_OUTPUT_BYTES {
                                    lr.store(true, Ordering::Release);
                                    return Ok(h.finalize());
                                }
                                h.update(&buf[..n]);
                            }
                            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                            Err(e) => return Err(e),
                        }
                    }
                    Ok(h.finalize())
                });
                let d = s.spawn(move || {
                    let mut b = [0u8; 4096];
                    while let Ok(n) = ep.read(&mut b) {
                        if n == 0 {
                            break;
                        }
                    }
                });
                let ok = wait_zstd(&mut child, &lim, None, MAX_ZSTD_OUTPUT_BYTES)
                    .is_ok_and(|st| st.success());
                let _ = d.join();
                (
                    r.join()
                        .unwrap_or_else(|_| Err(std::io::Error::other("zstd reader panicked"))),
                    ok,
                )
            });
            if lim.load(Ordering::Acquire) || !ok {
                return Err(CasError::CorruptObject {
                    expected,
                    actual: fs::read(&p)
                        .map(|b| sha256(&b))
                        .unwrap_or_else(|_| sha256(b"")),
                    path: p,
                });
            }
            hr.map_err(|e| CasError::Io {
                path: p.clone(),
                message: e.to_string(),
            })?
        } else {
            let (mut h, mut tot) = (Hasher::new(), hlen);
            h.update(&head[..hlen]);
            loop {
                match f.read(&mut head) {
                    Ok(0) => break,
                    Ok(n) => {
                        tot = tot.saturating_add(n);
                        if tot > MAX_ZSTD_OUTPUT_BYTES {
                            return Err(CasError::CorruptRecord {
                                digest: expected,
                                reason: "export exceeds cap".into(),
                            });
                        }
                        h.update(&head[..n]);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        return Err(CasError::Io {
                            path: p,
                            message: e.to_string(),
                        });
                    }
                }
            }
            h.finalize()
        };
        if actual != expected {
            return Err(CasError::CorruptObject {
                expected,
                actual,
                path: p,
            });
        }
        Ok(())
    }
    pub fn verify_receipt_objects(&self, body: &ReceiptBody) -> Result<(), CasError> {
        for obj in body.non_export_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        match body.export_object_digests().as_slice() {
            [] => Ok(()),
            [only] => self.verify_export_object_integrity(*only),
            many => thread::scope(|s| {
                let hs: Vec<_> = many
                    .iter()
                    .map(|&e| s.spawn(move || self.verify_export_object_integrity(e)))
                    .collect();
                for h in hs {
                    h.join()
                        .map_err(|_| CasError::InvalidInput("export verifier panicked".into()))??;
                }
                Ok(())
            }),
        }
    }
    pub fn verify_receipt_target_cone(
        &self,
        r: &AdmissionReceipt,
        repo_root: Option<&Path>,
        ctx: &str,
    ) -> Result<(), CasError> {
        r.body
            .validate_target_cone_fields()
            .map_err(|reason| CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason,
            })?;
        if r.body.target_cone_id.is_empty() {
            return Ok(());
        }
        let root = repo_root.ok_or_else(|| {
            CasError::InvalidInput(format!(
                "cannot verify target_cone_id ({ctx}) without repo_root"
            ))
        })?;
        let live = target_cone_identity_digest(root, &r.body.target_modules)
            .map_err(|e| CasError::InvalidInput(e.to_string()))?;
        if live != r.body.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: live,
                actual: r.body.target_cone_id,
                target_modules: r.body.target_modules.clone(),
                context: ctx.into(),
            });
        }
        Ok(())
    }
    pub fn verify_receipt_canonical_copy(&self, r: &AdmissionReceipt) -> Result<(), CasError> {
        if self.get_verified_object(r.receipt_id)? != r.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: "objects/ copy diverges from receipts/".into(),
            });
        }
        Ok(())
    }
    pub fn get_verified_json_object(&self, d: Digest) -> Result<JsonValue, CasError> {
        let bytes = self.get_verified_object(d)?;
        parse_json(
            std::str::from_utf8(&bytes).map_err(|e| CasError::CorruptRecord {
                digest: d,
                reason: e.to_string(),
            })?,
        )
        .map_err(|e| CasError::CorruptRecord {
            digest: d,
            reason: e.to_string(),
        })
    }
    pub fn get_verified_receipt(&self, id: Digest) -> Result<AdmissionReceipt, CasError> {
        let p = self.receipt_path(id);
        if !p.is_file() {
            return Err(CasError::NotFound {
                what: format!("verified receipt {id}"),
            });
        }
        AdmissionReceipt::parse_and_verify(
            id,
            &fs::read(&p).map_err(|e| CasError::Io {
                path: p.clone(),
                message: e.to_string(),
            })?,
            &p,
        )
    }
    pub fn list_verified_receipts(&self) -> Result<Vec<AdmissionReceipt>, CasError> {
        let _l = self.lock_shared()?;
        self.list_verified_receipts_unlocked()
    }
    pub fn list_verified_receipts_with_lock(
        &self,
        _l: &CasLockGuard,
    ) -> Result<Vec<AdmissionReceipt>, CasError> {
        self.list_verified_receipts_unlocked()
    }
    fn list_verified_receipts_unlocked(&self) -> Result<Vec<AdmissionReceipt>, CasError> {
        let dir = self.receipts_dir();
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        let mut files: Vec<(String, PathBuf)> = fs::read_dir(&dir)
            .map_err(|e| CasError::Io {
                path: dir.clone(),
                message: e.to_string(),
            })?
            .filter_map(Result::ok)
            .filter(|e| e.path().is_file())
            .map(|e| (e.file_name().to_string_lossy().into_owned(), e.path()))
            .filter(|(n, _)| !n.ends_with(".tmp"))
            .collect();
        files.sort_by(|a, b| a.0.cmp(&b.0));
        files
            .into_iter()
            .map(|(n, p)| {
                let hex = n
                    .strip_suffix(".json")
                    .ok_or_else(|| CasError::CorruptReceipt {
                        path: p.clone(),
                        reason: format!("unexpected file '{n}'"),
                    })?;
                let id = Digest::from_hex(hex).map_err(|e| CasError::CorruptReceipt {
                    path: p.clone(),
                    reason: e.to_string(),
                })?;
                AdmissionReceipt::parse_and_verify(
                    id,
                    &fs::read(&p).map_err(|e| CasError::Io {
                        path: p.clone(),
                        message: e.to_string(),
                    })?,
                    &p,
                )
            })
            .collect()
    }
    pub fn read_head(&self, slot: &HeadSlot) -> Result<Option<ChecksummedHead>, CasError> {
        let p = self.head_path(slot);
        if !p.is_file() {
            return Ok(None);
        }
        Ok(Some(ChecksummedHead::parse_and_verify(
            &slot.canonical_slot_key(),
            &fs::read(&p).map_err(|e| CasError::Io {
                path: p.clone(),
                message: e.to_string(),
            })?,
            &p,
        )?))
    }
    pub fn read_migration_journal(&self) -> Result<Option<StdlibMigrationJournal>, CasError> {
        let p = self.migration_journal_path();
        if !p.is_file() {
            return Ok(None);
        }
        let bytes = fs::read(&p).map_err(|e| CasError::Io {
            path: p.clone(),
            message: e.to_string(),
        })?;
        StdlibMigrationJournal::parse_and_verify(&bytes, &p).map(Some)
    }
    pub fn ensure_no_pending_migration_journal(&self) -> Result<(), CasError> {
        if let Some(j) = self.read_migration_journal()? {
            return Err(CasError::MigrationRequired {
                head_path: self.migration_journal_path(),
                legacy_record_digest: j.legacy_head_record_digest,
                legacy_receipt_id: Some(j.legacy_receipt_id),
                reason: format!(
                    "interrupted stdlib->prooflib migration journal in phase '{}'",
                    j.phase.as_str()
                ),
            });
        }
        Ok(())
    }
    pub fn verify_legacy_stdlib_install_chain(
        &self,
        head_rd: Digest,
    ) -> Result<Vec<(Digest, InstallRecord)>, CasError> {
        let (mut chain, mut vis, mut cur) = (Vec::new(), BTreeSet::new(), Some(head_rd));
        while let Some(d) = cur {
            if !vis.insert(d) {
                return Err(CasError::CorruptRecord {
                    digest: d,
                    reason: "cycle in legacy InstallRecord chain".into(),
                });
            }
            let rec = InstallRecord::from_json(&self.get_verified_json_object(d)?)
                .map_err(|reason| CasError::CorruptRecord { digest: d, reason })?;
            if rec.slot != "stdlib" || rec.kind != InstallKind::Stdlib {
                return Err(CasError::MixedHeadKind {
                    path: self.head_path(&HeadSlot::Stdlib),
                    expected_kind: InstallKind::Stdlib.as_str().into(),
                    actual_kind: format!("{}/{}", rec.slot, rec.kind.as_str()),
                    reason: format!("mixed record {d} inside legacy stdlib_head lineage"),
                });
            }
            cur = rec.prev_record_digest;
            chain.push((d, rec));
        }
        Ok(chain)
    }
    pub fn verify_install_chain(
        &self,
        slot: &HeadSlot,
        head_rd: Digest,
    ) -> Result<Vec<(Digest, InstallRecord)>, CasError> {
        let ((es, ek), mut chain, mut vis, mut cur) = (
            (slot.canonical_slot_key(), slot.kind()),
            Vec::new(),
            BTreeSet::new(),
            Some(head_rd),
        );
        let mut in_migrated_legacy_prooflib = false;
        while let Some(d) = cur {
            if !vis.insert(d) {
                return Err(CasError::CorruptRecord {
                    digest: d,
                    reason: "cycle in InstallRecord chain".into(),
                });
            }
            let rec = InstallRecord::from_json(&self.get_verified_json_object(d)?)
                .map_err(|reason| CasError::CorruptRecord { digest: d, reason })?;
            if *slot == HeadSlot::Stdlib
                && chain.is_empty()
                && rec.slot == "stdlib"
                && rec.kind == InstallKind::Stdlib
            {
                return Err(CasError::MigrationRequired {
                    head_path: self.head_path(slot),
                    legacy_record_digest: d,
                    legacy_receipt_id: Some(rec.target_digest),
                    reason: "legacy proof library head (`stdlib_head`) occupies `.cas/heads/stdlib` and cannot be read as curated `SpecStdlibManifest`".into(),
                });
            }
            if *slot == HeadSlot::Prooflib {
                if !in_migrated_legacy_prooflib {
                    if rec.slot == "prooflib" && rec.kind == InstallKind::Prooflib {
                        // Healthy prooflib record.
                    } else if !chain.is_empty()
                        && rec.slot == "stdlib"
                        && rec.kind == InstallKind::Stdlib
                    {
                        // One-way boundary into preserved legacy `stdlib_head` history.
                        in_migrated_legacy_prooflib = true;
                    } else {
                        return Err(CasError::MixedHeadKind {
                            path: self.head_path(slot),
                            expected_kind: InstallKind::Prooflib.as_str().into(),
                            actual_kind: format!("{}/{}", rec.slot, rec.kind.as_str()),
                            reason: format!("record {d} does not match prooflib lineage"),
                        });
                    }
                } else if rec.slot != "stdlib" || rec.kind != InstallKind::Stdlib {
                    return Err(CasError::MixedHeadKind {
                        path: self.head_path(slot),
                        expected_kind: InstallKind::Stdlib.as_str().into(),
                        actual_kind: format!("{}/{}", rec.slot, rec.kind.as_str()),
                        reason: format!(
                            "record {d} breaks one-way migrated legacy lineage under prooflib"
                        ),
                    });
                }
            } else if rec.slot != es || rec.kind != ek {
                if rec.kind != ek {
                    return Err(CasError::MixedHeadKind {
                        path: self.head_path(slot),
                        expected_kind: ek.as_str().into(),
                        actual_kind: rec.kind.as_str().into(),
                        reason: format!(
                            "slot/kind mismatch on record {d}: expected {es}/{}, got {}/{}",
                            ek.as_str(),
                            rec.slot,
                            rec.kind.as_str()
                        ),
                    });
                }
                return Err(CasError::CorruptRecord {
                    digest: d,
                    reason: format!(
                        "slot mismatch: expected {es}/{}, got {}/{}",
                        ek.as_str(),
                        rec.slot,
                        rec.kind.as_str()
                    ),
                });
            }
            cur = rec.prev_record_digest;
            chain.push((d, rec));
        }
        Ok(chain)
    }
    pub fn list_verified_heads(&self) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> {
        let _l = self.lock_shared()?;
        self.list_verified_heads_unlocked()
    }
    pub fn list_verified_heads_with_lock(
        &self,
        _l: &CasLockGuard,
    ) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> {
        self.list_verified_heads_unlocked()
    }
    fn list_verified_heads_unlocked(&self) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> {
        let (mut out, hd) = (Vec::new(), self.heads_dir());
        if !hd.is_dir() {
            return Ok(out);
        }
        for sub in ["app", "archive", "refutation", "lift", "checker"] {
            let p = hd.join(sub);
            if !p.is_dir() {
                continue;
            }
            let mut names: Vec<String> = fs::read_dir(&p)
                .map_err(|e| CasError::Io {
                    path: p.clone(),
                    message: e.to_string(),
                })?
                .filter_map(Result::ok)
                .filter(|e| e.path().is_file())
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .filter(|n| !n.ends_with(".tmp"))
                .collect();
            names.sort();
            for n in names {
                let slot = HeadSlot::parse_slot_key(&format!("{sub}/{n}")).map_err(|_| {
                    CasError::CorruptHead {
                        path: p.join(&n),
                        reason: format!("invalid head filename '{n}'"),
                    }
                })?;
                if let Some(h) = self.read_head(&slot)? {
                    out.push((slot, h));
                }
            }
        }
        for s in [HeadSlot::Compiler, HeadSlot::Stdlib, HeadSlot::Prooflib] {
            if let Some(h) = self.read_head(&s)? {
                out.push((s, h));
            }
        }
        Ok(out)
    }

    pub fn inspect_stdlib_head_status(&self) -> Result<StdlibHeadStatus, CasError> {
        let _l = self.lock_shared()?;
        self.inspect_stdlib_head_status_unlocked()
    }
    pub fn inspect_stdlib_head_status_with_lock(
        &self,
        _l: &CasLockGuard,
    ) -> Result<StdlibHeadStatus, CasError> {
        self.inspect_stdlib_head_status_unlocked()
    }
    fn inspect_stdlib_head_status_unlocked(&self) -> Result<StdlibHeadStatus, CasError> {
        if let Some(j) = self.read_migration_journal()? {
            return Ok(StdlibHeadStatus::MigrationInProgress {
                phase: j.phase,
                legacy_record_digest: j.legacy_head_record_digest,
            });
        }
        let Some(head) = self.read_head(&HeadSlot::Stdlib)? else {
            return Ok(StdlibHeadStatus::Absent);
        };
        let top = InstallRecord::from_json(&self.get_verified_json_object(head.record_digest)?)
            .map_err(|reason| CasError::CorruptRecord {
                digest: head.record_digest,
                reason,
            })?;
        if top.slot != "stdlib" {
            return Err(CasError::MixedHeadKind {
                path: self.head_path(&HeadSlot::Stdlib),
                expected_kind: InstallKind::SpecStdlib.as_str().into(),
                actual_kind: format!("{}/{}", top.slot, top.kind.as_str()),
                reason: "heads/stdlib points to record with wrong slot".into(),
            });
        }
        match top.kind {
            InstallKind::SpecStdlib => {
                let _ = self.verify_install_chain(&HeadSlot::Stdlib, head.record_digest)?;
                Ok(StdlibHeadStatus::CuratedSpecStdlib {
                    record_digest: head.record_digest,
                })
            }
            InstallKind::Stdlib => {
                let _ = self.verify_legacy_stdlib_install_chain(head.record_digest)?;
                Ok(StdlibHeadStatus::LegacyProofHead {
                    record_digest: head.record_digest,
                    receipt_id: top.target_digest,
                })
            }
            other => Err(CasError::MixedHeadKind {
                path: self.head_path(&HeadSlot::Stdlib),
                expected_kind: InstallKind::SpecStdlib.as_str().into(),
                actual_kind: other.as_str().into(),
                reason: "heads/stdlib carries unexpected InstallKind".into(),
            }),
        }
    }

    pub fn verify_legacy_stdlib_head(
        &self,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedLegacyStdlibRecord>, CasError> {
        let _l = self.lock_shared()?;
        self.verify_legacy_stdlib_head_unlocked(expected_kid, repo_root)
    }
    pub fn verify_legacy_stdlib_head_with_lock(
        &self,
        _l: &CasLockGuard,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedLegacyStdlibRecord>, CasError> {
        self.verify_legacy_stdlib_head_unlocked(expected_kid, repo_root)
    }
    fn verify_legacy_stdlib_head_unlocked(
        &self,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedLegacyStdlibRecord>, CasError> {
        let Some(head) = self.read_head(&HeadSlot::Stdlib)? else {
            return Ok(None);
        };
        let chain = self.verify_legacy_stdlib_install_chain(head.record_digest)?;
        let hr = &chain[0].1;
        if let Some(exp) = expected_kid
            && hr.core_kernel_id != exp
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected: exp,
                actual: hr.core_kernel_id,
                context: "legacy stdlib head".into(),
            });
        }
        let receipt = self.get_verified_receipt(hr.target_digest)?;
        self.verify_receipt_canonical_copy(&receipt)?;
        if receipt.body.kind != ReceiptKind::StdlibAdmission || receipt.body.checker_mode != "root"
        {
            return Err(CasError::MixedHeadKind {
                path: self.receipt_path(receipt.receipt_id),
                expected_kind: ReceiptKind::StdlibAdmission.as_str().into(),
                actual_kind: receipt.body.kind.as_str().into(),
                reason: "legacy stdlib head target is not a root StdlibAdmission receipt".into(),
            });
        }
        if receipt.body.core_kernel_id != hr.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: hr.core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: "legacy stdlib receipt".into(),
            });
        }
        if receipt.body.target_cone_id != hr.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: hr.target_cone_id,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: "legacy stdlib receipt".into(),
            });
        }
        if repo_root.is_some() || receipt.body.target_cone_id.is_empty() {
            self.verify_receipt_target_cone(&receipt, repo_root, "legacy stdlib receipt")?;
        }
        self.verify_receipt_checker_trust(&receipt, Some(hr.core_kernel_id))?;
        let manifest_digest =
            receipt
                .body
                .stdlib_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt.receipt_id),
                    reason: "legacy StdlibAdmission receipt missing stdlib_digest".into(),
                })?;
        let manifest = StdlibManifest::from_json(&self.get_verified_json_object(manifest_digest)?)
            .map_err(|reason| CasError::CorruptRecord {
                digest: manifest_digest,
                reason,
            })?;
        let mut modules = Vec::with_capacity(manifest.modules.len());
        for entry in &manifest.modules {
            let source_bytes = self.get_verified_object(entry.source_digest)?;
            let olean_bytes = self.get_verified_object(entry.olean_digest)?;
            let export_bytes = self.get_verified_export_object(entry.export_digest)?;
            modules.push(VerifiedLegacyStdlibModule {
                entry: entry.clone(),
                source_bytes,
                olean_bytes,
                export_bytes,
            });
        }
        Ok(Some(VerifiedLegacyStdlibRecord {
            record_digest: head.record_digest,
            receipt_id: receipt.receipt_id,
            manifest_digest,
            lineage_len: chain.len(),
            core_kernel_id: hr.core_kernel_id,
            target_cone_id: hr.target_cone_id,
            target_modules: receipt.body.target_modules,
            manifest,
            modules,
        }))
    }

    pub fn verify_spec_stdlib_head(
        &self,
        expected_kid: Option<CoreKernelId>,
    ) -> Result<Option<VerifiedSpecStdlibRecord>, CasError> {
        let _l = self.lock_shared()?;
        self.verify_spec_stdlib_head_unlocked(expected_kid, None)
    }
    pub fn verify_spec_stdlib_head_with_policy(
        &self,
        expected_kid: Option<CoreKernelId>,
        official_policy: Option<&OfficialPublisherPolicy>,
    ) -> Result<Option<VerifiedSpecStdlibRecord>, CasError> {
        let _l = self.lock_shared()?;
        self.verify_spec_stdlib_head_unlocked(expected_kid, official_policy)
    }
    pub fn verify_spec_stdlib_head_with_lock(
        &self,
        _l: &CasLockGuard,
        expected_kid: Option<CoreKernelId>,
    ) -> Result<Option<VerifiedSpecStdlibRecord>, CasError> {
        self.verify_spec_stdlib_head_unlocked(expected_kid, None)
    }
    fn verify_spec_stdlib_head_unlocked(
        &self,
        expected_kid: Option<CoreKernelId>,
        official_policy: Option<&OfficialPublisherPolicy>,
    ) -> Result<Option<VerifiedSpecStdlibRecord>, CasError> {
        self.ensure_no_pending_migration_journal()?;
        let slot = HeadSlot::Stdlib;
        self.check_slot_not_orphaned(&slot, ReceiptKind::SpecStdlibAdmission, |_| true, None)?;
        let Some(head) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let hr = &chain[0].1;
        if let Some(exp) = expected_kid
            && hr.core_kernel_id != exp
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected: exp,
                actual: hr.core_kernel_id,
                context: "spec stdlib head".into(),
            });
        }
        let receipt = self.get_verified_receipt(hr.target_digest)?;
        self.verify_receipt_canonical_copy(&receipt)?;
        if receipt.body.kind != ReceiptKind::SpecStdlibAdmission {
            return Err(CasError::MixedHeadKind {
                path: self.receipt_path(receipt.receipt_id),
                expected_kind: ReceiptKind::SpecStdlibAdmission.as_str().into(),
                actual_kind: receipt.body.kind.as_str().into(),
                reason: "heads/stdlib target is not a SpecStdlibAdmission receipt".into(),
            });
        }
        if receipt.body.core_kernel_id != hr.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: hr.core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: "spec stdlib receipt".into(),
            });
        }
        self.verify_spec_stdlib_receipt_attestation(&receipt)?;
        let manifest_digest =
            receipt
                .body
                .stdlib_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt.receipt_id),
                    reason: "SpecStdlibAdmission receipt missing stdlib_digest".into(),
                })?;
        let manifest =
            SpecStdlibManifest::from_json(&self.get_verified_json_object(manifest_digest)?)
                .map_err(|reason| CasError::CorruptRecord {
                    digest: manifest_digest,
                    reason,
                })?;
        let mut packages = Vec::with_capacity(manifest.packages.len());
        for entry in &manifest.packages {
            if let Some(policy) = official_policy {
                policy.verify_package_entry(entry).map_err(|reason| {
                    CasError::UnauthorizedNamespace {
                        package_name: entry.package_name.clone(),
                        reason,
                    }
                })?;
            }
            let raw_source_bytes = self.get_verified_object(entry.raw_source_digest)?;
            let recomputed = compute_spec_package_semantic_digest(&raw_source_bytes, &entry.deps)
                .map_err(|reason| CasError::CorruptRecord {
                digest: entry.raw_source_digest,
                reason,
            })?;
            if recomputed != entry.semantic_digest {
                return Err(CasError::CorruptRecord {
                    digest: entry.raw_source_digest,
                    reason: format!(
                        "spec package '{}' semantic_digest mismatch (expected {}, actual {recomputed})",
                        entry.package_name, entry.semantic_digest
                    ),
                });
            }
            packages.push(VerifiedSpecStdlibPackage {
                entry: entry.clone(),
                raw_source_bytes,
            });
        }
        Ok(Some(VerifiedSpecStdlibRecord {
            record_digest: head.record_digest,
            receipt_id: receipt.receipt_id,
            manifest_digest,
            lineage_len: chain.len(),
            core_kernel_id: hr.core_kernel_id,
            manifest,
            packages,
        }))
    }

    /// Deterministically resolves the verified transitive import closure for `requested_packages`
    /// from `.cas/heads/stdlib`, verifying every object digest and canonical semantic digest.
    /// Fails closed on missing head, legacy proof head (`MigrationRequired`), missing/unverified
    /// imports, cycles, or tampered dependency objects.
    pub fn resolve_spec_stdlib_import_closure(
        &self,
        requested_packages: &[&str],
        expected_kid: Option<CoreKernelId>,
    ) -> Result<ResolvedSpecImportClosure, CasError> {
        let t0 = Instant::now();
        let _l = self.lock_shared()?;
        let rec = self
            .verify_spec_stdlib_head_unlocked(expected_kid, None)?
            .ok_or_else(|| CasError::NotFound {
                what: "verified curated spec stdlib at .cas/heads/stdlib".into(),
            })?;
        let ordered_names = rec
            .manifest
            .resolve_transitive_names(requested_packages)
            .map_err(|msg| {
                if msg.contains("unverified or missing") {
                    CasError::NotFound { what: msg }
                } else {
                    CasError::InvalidInput(msg)
                }
            })?;
        let by_name: BTreeMap<&str, &VerifiedSpecStdlibPackage> = rec
            .packages
            .iter()
            .map(|p| (p.entry.package_name.as_str(), p))
            .collect();
        let mut resolved = Vec::with_capacity(ordered_names.len());
        let mut sem_pairs: Vec<(&str, Digest)> = Vec::with_capacity(ordered_names.len());
        for name in &ordered_names {
            let pkg = by_name
                .get(name.as_str())
                .ok_or_else(|| CasError::NotFound {
                    what: format!("unverified spec stdlib package '{name}'"),
                })?;
            resolved.push((*pkg).clone());
            sem_pairs.push((pkg.entry.package_name.as_str(), pkg.entry.semantic_digest));
        }
        let closure_semantic_digest = compute_spec_closure_semantic_digest(&sem_pairs);
        Ok(ResolvedSpecImportClosure {
            head_record_digest: rec.record_digest,
            manifest_digest: rec.manifest_digest,
            packages: resolved,
            closure_semantic_digest,
            elapsed_us: t0.elapsed().as_micros() as u64,
        })
    }

    pub fn verify_prooflib_head(
        &self,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedProoflibRecord>, CasError> {
        let _l = self.lock_shared()?;
        self.verify_prooflib_head_unlocked(expected_kid, repo_root)
    }
    pub fn verify_prooflib_head_with_lock(
        &self,
        _l: &CasLockGuard,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedProoflibRecord>, CasError> {
        self.verify_prooflib_head_unlocked(expected_kid, repo_root)
    }
    pub fn verify_prooflib_legacy_lineage(
        &self,
        chain: &[(Digest, InstallRecord)],
        manifest: &ProoflibManifest,
        manifest_digest: Digest,
        repo_root: Option<&Path>,
    ) -> Result<(), CasError> {
        manifest
            .provenance
            .validate()
            .map_err(|reason| CasError::CorruptRecord {
                digest: manifest_digest,
                reason,
            })?;
        let legacy_boundary = chain
            .iter()
            .find(|(_, rec)| rec.kind == InstallKind::Stdlib);
        let prov = (
            manifest.provenance.migrated_from_legacy_record,
            manifest.provenance.migrated_from_legacy_receipt,
            manifest.provenance.migrated_from_legacy_manifest,
        );
        match (legacy_boundary, prov) {
            (None, (None, None, None)) => Ok(()),
            (Some((leg_rd, leg_rec)), (Some(prov_rec), Some(prov_rcpt), Some(prov_man))) => {
                if *leg_rd != prov_rec {
                    return Err(CasError::CorruptRecord {
                        digest: manifest_digest,
                        reason: format!(
                            "prooflib legacy lineage record mismatch (chain boundary {leg_rd} != provenance {prov_rec})"
                        ),
                    });
                }
                if leg_rec.slot != "stdlib" || leg_rec.kind != InstallKind::Stdlib {
                    return Err(CasError::MixedHeadKind {
                        path: self.head_path(&HeadSlot::Prooflib),
                        expected_kind: InstallKind::Stdlib.as_str().into(),
                        actual_kind: format!("{}/{}", leg_rec.slot, leg_rec.kind.as_str()),
                        reason: "invalid legacy boundary record in prooflib lineage".into(),
                    });
                }
                if leg_rec.target_digest != prov_rcpt {
                    return Err(CasError::CorruptRecord {
                        digest: manifest_digest,
                        reason: format!(
                            "prooflib legacy lineage receipt mismatch (chain target {} != provenance {prov_rcpt})",
                            leg_rec.target_digest
                        ),
                    });
                }
                let leg_receipt = self.get_verified_receipt(prov_rcpt)?;
                self.verify_receipt_canonical_copy(&leg_receipt)?;
                if leg_receipt.body.kind != ReceiptKind::StdlibAdmission
                    || leg_receipt.body.checker_mode != "root"
                {
                    return Err(CasError::MixedHeadKind {
                        path: self.receipt_path(leg_receipt.receipt_id),
                        expected_kind: ReceiptKind::StdlibAdmission.as_str().into(),
                        actual_kind: leg_receipt.body.kind.as_str().into(),
                        reason:
                            "migrated legacy boundary target is not a root StdlibAdmission receipt"
                                .into(),
                    });
                }
                if leg_receipt.body.core_kernel_id != leg_rec.core_kernel_id {
                    return Err(CasError::CoreKernelIdMismatch {
                        expected: leg_rec.core_kernel_id,
                        actual: leg_receipt.body.core_kernel_id,
                        context: "migrated legacy stdlib receipt".into(),
                    });
                }
                if leg_receipt.body.target_cone_id != leg_rec.target_cone_id {
                    return Err(CasError::TargetConeIdMismatch {
                        expected: leg_rec.target_cone_id,
                        actual: leg_receipt.body.target_cone_id,
                        target_modules: leg_receipt.body.target_modules.clone(),
                        context: "migrated legacy stdlib receipt".into(),
                    });
                }
                if repo_root.is_some() || leg_receipt.body.target_cone_id.is_empty() {
                    self.verify_receipt_target_cone(
                        &leg_receipt,
                        repo_root,
                        "migrated legacy stdlib receipt",
                    )?;
                }
                self.verify_receipt_checker_trust(&leg_receipt, Some(leg_rec.core_kernel_id))?;
                if leg_receipt.body.stdlib_digest != Some(prov_man) {
                    return Err(CasError::CorruptRecord {
                        digest: manifest_digest,
                        reason: format!(
                            "prooflib legacy lineage manifest mismatch (legacy receipt stdlib_digest {:?} != provenance {prov_man})",
                            leg_receipt.body.stdlib_digest
                        ),
                    });
                }
                let _ = StdlibManifest::from_json(&self.get_verified_json_object(prov_man)?)
                    .map_err(|reason| CasError::CorruptRecord {
                        digest: prov_man,
                        reason,
                    })?;
                Ok(())
            }
            (Some((leg_rd, _)), (None, None, None)) => Err(CasError::CorruptRecord {
                digest: manifest_digest,
                reason: format!(
                    "prooflib install chain transitions to legacy stdlib record {leg_rd} but ProoflibManifest provenance omits migrated_from_legacy_*"
                ),
            }),
            (None, (Some(prov_rec), _, _)) => Err(CasError::CorruptRecord {
                digest: manifest_digest,
                reason: format!(
                    "ProoflibManifest claims migrated_from_legacy_record {prov_rec} but heads/prooflib install chain has no legacy stdlib boundary record"
                ),
            }),
            _ => Err(CasError::CorruptRecord {
                digest: manifest_digest,
                reason: "inconsistent ProoflibProvenance legacy migration fields".into(),
            }),
        }
    }

    pub fn check_no_orphaned_legacy_stdlib_with_lock(
        &self,
        _l: Option<&CasLockGuard>,
    ) -> Result<(), CasError> {
        self.check_no_orphaned_legacy_stdlib_unlocked()
    }
    fn check_no_orphaned_legacy_stdlib_unlocked(&self) -> Result<(), CasError> {
        if self.head_path(&HeadSlot::Prooflib).is_file() {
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
                reason:
                    "orphaned legacy StdlibAdmission receipt(s) exist without .cas/heads/prooflib"
                        .into(),
                behavior_id: None,
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }

    fn verify_prooflib_head_unlocked(
        &self,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedProoflibRecord>, CasError> {
        self.ensure_no_pending_migration_journal()?;
        // Refuse silent aliasing or mixed dual-head state if legacy `stdlib_head` is still present.
        if let StdlibHeadStatus::LegacyProofHead {
            record_digest,
            receipt_id,
        } = self.inspect_stdlib_head_status_unlocked()?
        {
            if self.head_path(&HeadSlot::Prooflib).is_file() {
                return Err(CasError::MixedHeadKind {
                    path: self.head_path(&HeadSlot::Stdlib),
                    expected_kind: InstallKind::SpecStdlib.as_str().into(),
                    actual_kind: InstallKind::Stdlib.as_str().into(),
                    reason:
                        "both legacy proof head at heads/stdlib and active heads/prooflib exist"
                            .into(),
                });
            }
            return Err(CasError::MigrationRequired {
                head_path: self.head_path(&HeadSlot::Stdlib),
                legacy_record_digest: record_digest,
                legacy_receipt_id: Some(receipt_id),
                reason: "legacy proof library is still at `.cas/heads/stdlib`; migrate to `.cas/heads/prooflib` first".into(),
            });
        }
        let slot = HeadSlot::Prooflib;
        self.check_slot_not_orphaned(&slot, ReceiptKind::ProoflibAdmission, |_| true, None)?;
        self.check_no_orphaned_legacy_stdlib_unlocked()?;
        let Some(head) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let hr = &chain[0].1;
        if let Some(exp) = expected_kid
            && hr.core_kernel_id != exp
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected: exp,
                actual: hr.core_kernel_id,
                context: "verified prooflib head".into(),
            });
        }
        let receipt = self.get_verified_receipt(hr.target_digest)?;
        self.verify_receipt_canonical_copy(&receipt)?;
        if receipt.body.kind != ReceiptKind::ProoflibAdmission
            || receipt.body.checker_mode != "root"
        {
            return Err(CasError::MixedHeadKind {
                path: self.receipt_path(receipt.receipt_id),
                expected_kind: ReceiptKind::ProoflibAdmission.as_str().into(),
                actual_kind: receipt.body.kind.as_str().into(),
                reason: "heads/prooflib target is not a root ProoflibAdmission receipt".into(),
            });
        }
        if receipt.body.core_kernel_id != hr.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: hr.core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: "prooflib receipt".into(),
            });
        }
        if receipt.body.target_cone_id != hr.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: hr.target_cone_id,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: "prooflib receipt".into(),
            });
        }
        if repo_root.is_some() || receipt.body.target_cone_id.is_empty() {
            self.verify_receipt_target_cone(&receipt, repo_root, "verified prooflib head")?;
        }
        self.verify_receipt_checker_trust(&receipt, Some(hr.core_kernel_id))?;
        let manifest_digest =
            receipt
                .body
                .stdlib_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt.receipt_id),
                    reason: "ProoflibAdmission receipt missing stdlib_digest (manifest digest)"
                        .into(),
                })?;
        let manifest = ProoflibManifest::from_json(
            &self.get_verified_json_object(manifest_digest)?,
        )
        .map_err(|reason| CasError::CorruptRecord {
            digest: manifest_digest,
            reason,
        })?;
        if manifest.core_kernel_id != receipt.body.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: receipt.body.core_kernel_id,
                actual: manifest.core_kernel_id,
                context: "prooflib manifest".into(),
            });
        }
        if manifest.target_cone_id != receipt.body.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: receipt.body.target_cone_id,
                actual: manifest.target_cone_id,
                target_modules: manifest.target_modules.clone(),
                context: "prooflib manifest".into(),
            });
        }
        self.verify_prooflib_legacy_lineage(&chain, &manifest, manifest_digest, repo_root)?;
        let mut modules = Vec::with_capacity(manifest.modules.len());
        for entry in &manifest.modules {
            let source_bytes = self.get_verified_object(entry.source_digest)?;
            let olean_bytes = self.get_verified_object(entry.olean_digest)?;
            let export_bytes = self.get_verified_export_object(entry.export_digest)?;
            modules.push(VerifiedProoflibModule {
                entry: entry.clone(),
                source_bytes,
                olean_bytes,
                export_bytes,
            });
        }
        Ok(Some(VerifiedProoflibRecord {
            record_digest: head.record_digest,
            receipt_id: receipt.receipt_id,
            manifest_digest,
            lineage_len: chain.len(),
            core_kernel_id: hr.core_kernel_id,
            target_cone_id: hr.target_cone_id,
            target_modules: receipt.body.target_modules,
            manifest,
            modules,
        }))
    }

    pub fn check_recovery_invariant(&self) -> Result<(), CasError> {
        let _l = self.lock_shared()?;
        self.check_recovery_invariant_unlocked()
    }
    pub fn check_recovery_invariant_with_lock(&self, _l: &CasLockGuard) -> Result<(), CasError> {
        self.check_recovery_invariant_unlocked()
    }
    fn check_recovery_invariant_unlocked(&self) -> Result<(), CasError> {
        self.ensure_no_pending_migration_journal()?;
        let has_prooflib = self.head_path(&HeadSlot::Prooflib).is_file();
        match self.inspect_stdlib_head_status_unlocked()? {
            StdlibHeadStatus::LegacyProofHead {
                record_digest,
                receipt_id,
            } => {
                if has_prooflib {
                    return Err(CasError::MixedHeadKind {
                        path: self.head_path(&HeadSlot::Stdlib),
                        expected_kind: InstallKind::SpecStdlib.as_str().into(),
                        actual_kind: InstallKind::Stdlib.as_str().into(),
                        reason: "both legacy heads/stdlib (stdlib_head) and heads/prooflib exist"
                            .into(),
                    });
                }
                return Err(CasError::MigrationRequired {
                    head_path: self.head_path(&HeadSlot::Stdlib),
                    legacy_record_digest: record_digest,
                    legacy_receipt_id: Some(receipt_id),
                    reason: "legacy proof library head at `.cas/heads/stdlib` must be migrated before CAS maintenance".into(),
                });
            }
            StdlibHeadStatus::MigrationInProgress {
                phase,
                legacy_record_digest,
            } => {
                return Err(CasError::MigrationRequired {
                    head_path: self.migration_journal_path(),
                    legacy_record_digest,
                    legacy_receipt_id: None,
                    reason: format!("interrupted migration in phase '{}'", phase.as_str()),
                });
            }
            StdlibHeadStatus::Absent | StdlibHeadStatus::CuratedSpecStdlib { .. } => {}
        }

        type MMap = BTreeMap<BehaviorId, Vec<Digest>>;
        let (mut m_app, mut m_arch, mut m_ref, mut m_lift) =
            (MMap::new(), MMap::new(), MMap::new(), MMap::new());
        let (mut m_chk, mut m_cmp, mut m_spec_std, mut m_proof, mut m_leg_std) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for r in &self.list_verified_receipts_unlocked()? {
            let berr = || CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: "missing behavior_id".into(),
            };
            match r.body.kind {
                ReceiptKind::AppAdmission => {
                    let b = r.body.behavior_id.ok_or_else(berr)?;
                    if !self.head_path(&HeadSlot::App(b)).is_file() {
                        m_app.entry(b).or_default().push(r.receipt_id);
                    }
                    if !self.head_path(&HeadSlot::Archive(b)).is_file() {
                        m_arch.entry(b).or_default().push(r.receipt_id);
                    }
                }
                ReceiptKind::RefutationAdmission => {
                    let b = r.body.behavior_id.ok_or_else(berr)?;
                    if !self.head_path(&HeadSlot::Refutation(b)).is_file() {
                        m_ref.entry(b).or_default().push(r.receipt_id);
                    }
                }
                ReceiptKind::LiftAdmission => {
                    let b = r.body.behavior_id.ok_or_else(berr)?;
                    if !self.head_path(&HeadSlot::Lift(b)).is_file() {
                        m_lift.entry(b).or_default().push(r.receipt_id);
                    }
                }
                ReceiptKind::CheckerAdmission => {
                    if !self
                        .head_path(&HeadSlot::Checker(r.body.bin_digest))
                        .is_file()
                    {
                        m_chk.push(r.receipt_id);
                    }
                }
                ReceiptKind::CompilerAdmission => {
                    if !self.head_path(&HeadSlot::Compiler).is_file() {
                        m_cmp.push(r.receipt_id);
                    }
                }
                ReceiptKind::StdlibAdmission => {
                    if !has_prooflib {
                        m_leg_std.push(r.receipt_id);
                    }
                }
                ReceiptKind::SpecStdlibAdmission => {
                    if !self.head_path(&HeadSlot::Stdlib).is_file() {
                        m_spec_std.push(r.receipt_id);
                    }
                }
                ReceiptKind::ProoflibAdmission => {
                    if !has_prooflib {
                        m_proof.push(r.receipt_id);
                    }
                }
            }
        }
        for (slot, _) in &self.list_verified_heads_unlocked()? {
            if let HeadSlot::App(b) = slot
                && !self.head_path(&HeadSlot::Archive(*b)).is_file()
            {
                m_arch.entry(*b).or_default();
            }
        }
        for (map, msg) in [
            (m_app, "missing app head"),
            (m_arch, "missing archive head"),
            (m_ref, "missing refutation head"),
            (m_lift, "missing lift head"),
        ] {
            if let Some((b, o)) = map.into_iter().next() {
                return Err(CasError::RecoveryRequired {
                    reason: msg.into(),
                    behavior_id: Some(b),
                    orphan_receipts: o,
                });
            }
        }
        for (v, msg) in [
            (m_chk, "missing checker head"),
            (m_cmp, "missing compiler head"),
            (m_spec_std, "missing spec stdlib head"),
            (m_proof, "missing prooflib head"),
            (m_leg_std, "missing legacy stdlib / prooflib head"),
        ] {
            if !v.is_empty() {
                return Err(CasError::RecoveryRequired {
                    reason: msg.into(),
                    behavior_id: None,
                    orphan_receipts: v,
                });
            }
        }
        Ok(())
    }
    pub fn check_slot_not_orphaned_with_lock(
        &self,
        _l: Option<&CasLockGuard>,
        slot: &HeadSlot,
        kind: ReceiptKind,
        pred: impl Fn(&AdmissionReceipt) -> bool,
        bid: Option<BehaviorId>,
    ) -> Result<(), CasError> {
        self.check_slot_not_orphaned(slot, kind, pred, bid)
    }
    fn check_slot_not_orphaned(
        &self,
        slot: &HeadSlot,
        kind: ReceiptKind,
        pred: impl Fn(&AdmissionReceipt) -> bool,
        bid: Option<BehaviorId>,
    ) -> Result<(), CasError> {
        if self.head_path(slot).is_file() {
            return Ok(());
        }
        let orphans: Vec<Digest> = self
            .list_verified_receipts_unlocked()?
            .into_iter()
            .filter(|r| r.body.kind == kind && pred(r))
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: format!("missing head .cas/heads/{}", slot.canonical_slot_key()),
                behavior_id: bid,
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }
    pub fn check_app_head_not_orphaned_with_lock(
        &self,
        _l: &CasLockGuard,
        bid: BehaviorId,
    ) -> Result<(), CasError> {
        self.check_app_head_not_orphaned(bid)
    }
    fn check_app_head_not_orphaned(&self, bid: BehaviorId) -> Result<(), CasError> {
        let (a, ar) = (
            self.head_path(&HeadSlot::App(bid)).is_file(),
            self.head_path(&HeadSlot::Archive(bid)).is_file(),
        );
        if a && ar {
            return Ok(());
        }
        if a && !ar {
            let o = self
                .list_verified_receipts_unlocked()?
                .into_iter()
                .filter(|r| {
                    r.body.kind == ReceiptKind::AppAdmission && r.body.behavior_id == Some(bid)
                })
                .map(|r| r.receipt_id)
                .collect();
            return Err(CasError::RecoveryRequired {
                reason: "archive head missing while app head exists".into(),
                behavior_id: Some(bid),
                orphan_receipts: o,
            });
        }
        self.check_slot_not_orphaned(
            &HeadSlot::App(bid),
            ReceiptKind::AppAdmission,
            |r| r.body.behavior_id == Some(bid),
            Some(bid),
        )
    }

    pub fn verify_quorum(&self, r: &AdmissionReceipt) -> Result<(), CasError> {
        if !r.body.sandboxed
            || r.body.kernels_total < MIN_PARANOID_KERNELS as u64
            || r.body.kernels_ok != r.body.kernels_total
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: format!(
                    "quorum/sandbox failure ({}/{}, sandboxed={})",
                    r.body.kernels_ok, r.body.kernels_total, r.body.sandboxed
                ),
            });
        }
        Ok(())
    }
    pub fn verify_spec_stdlib_receipt_attestation(
        &self,
        r: &AdmissionReceipt,
    ) -> Result<(), CasError> {
        let mk = |reason: String| CasError::CorruptReceipt {
            path: self.receipt_path(r.receipt_id),
            reason,
        };
        r.body.validate_target_cone_fields().map_err(mk)?;
        if r.body.kind != ReceiptKind::SpecStdlibAdmission {
            return Err(mk(format!(
                "expected SpecStdlibAdmission receipt, got {}",
                r.body.kind.as_str()
            )));
        }
        if r.body.checker_mode != SPEC_STDLIB_CHECKER_MODE
            || r.body.sandboxed
            || r.body.kernels_ok != 0
            || r.body.kernels_total != 0
            || !r.body.kernel_names.is_empty()
            || !r.body.target_cone_id.is_empty()
            || !r.body.target_modules.is_empty()
        {
            return Err(mk(format!(
                "invalid SpecStdlibAdmission attestation (expected checker_mode='{SPEC_STDLIB_CHECKER_MODE}', sandboxed=false, kernels=0/0, kernel_names=[], empty target cone; got checker_mode='{}', sandboxed={}, kernels={}/{}, kernel_names_len={})",
                r.body.checker_mode,
                r.body.sandboxed,
                r.body.kernels_ok,
                r.body.kernels_total,
                r.body.kernel_names.len()
            )));
        }
        Ok(())
    }
    pub fn verify_receipt_checker_trust(
        &self,
        r: &AdmissionReceipt,
        expected_kid: Option<CoreKernelId>,
    ) -> Result<(), CasError> {
        if r.body.kind == ReceiptKind::SpecStdlibAdmission {
            return self.verify_spec_stdlib_receipt_attestation(r);
        }
        r.body
            .validate_target_cone_fields()
            .map_err(|reason| CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason,
            })?;
        self.verify_quorum(r)?;
        let mk = |reason: String| CasError::CorruptReceipt {
            path: self.receipt_path(r.receipt_id),
            reason,
        };
        match r.body.checker_mode.as_str() {
            "root" => Ok(()),
            s if s.starts_with("k1:") => {
                if r.body.kind != ReceiptKind::AppAdmission {
                    return Err(mk("k1 checker_mode only valid for AppAdmission".into()));
                } else if self
                    .verify_checker_head_unlocked(
                        Digest::from_hex(&s[3..]).map_err(|e| mk(e.to_string()))?,
                        expected_kid.unwrap_or(r.body.core_kernel_id),
                    )?
                    .body
                    .checker_mode
                    != "root"
                {
                    return Err(mk("K1 checker must be rooted in 'root'".into()));
                }
                Ok(())
            }
            s if s.starts_with("compiler:") => {
                if r.body.kind != ReceiptKind::AppAdmission {
                    return Err(mk(
                        "compiler checker_mode only valid for AppAdmission".into()
                    ));
                } else if self
                    .verify_compiler_in_lineage_unlocked(
                        Digest::from_hex(&s[9..]).map_err(|e| mk(e.to_string()))?,
                        expected_kid.unwrap_or(r.body.core_kernel_id),
                    )?
                    .body
                    .checker_mode
                    != "root"
                {
                    return Err(mk("Stage-2 compiler must be rooted in 'root'".into()));
                }
                Ok(())
            }
            o => Err(mk(format!("unrecognized checker_mode '{o}'"))),
        }
    }
    pub fn verify_root_stage2_receipt(
        &self,
        r: &AdmissionReceipt,
        kind: ReceiptKind,
        expected_kid: Option<CoreKernelId>,
        ctx: &str,
    ) -> Result<(Vec<u8>, Vec<u32>), CasError> {
        self.verify_receipt_canonical_copy(r)?;
        if r.body.kind != kind
            || r.body.checker_mode != "root"
            || r.body.challenge_export_digest.is_none()
            || r.body.proof_export_digest.is_none()
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: format!("invalid {ctx}"),
            });
        }
        if let Some(exp) = expected_kid
            && r.body.core_kernel_id != exp
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected: exp,
                actual: r.body.core_kernel_id,
                context: ctx.into(),
            });
        }
        if !r.body.target_cone_id.is_empty() {
            return Err(CasError::TargetConeIdMismatch {
                expected: TargetConeId::empty(),
                actual: r.body.target_cone_id,
                target_modules: r.body.target_modules.clone(),
                context: ctx.into(),
            });
        }
        self.verify_quorum(r)?;
        self.verify_receipt_objects(&r.body)?;
        let bin = self.get_verified_object(r.body.bin_digest)?;
        let words = decode_program_bytes(&bin)
            .map_err(|e| CasError::InvalidInput(format!("corrupt {ctx} binary: {e}")))?;
        Ok((bin, words))
    }
    pub fn read_archive_with_lock(
        &self,
        _l: &CasLockGuard,
        bid: BehaviorId,
    ) -> Result<Option<(Digest, MapElitesArchive)>, CasError> {
        let slot = HeadSlot::Archive(bid);
        let Some(h) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let t = self.verify_install_chain(&slot, h.record_digest)?[0]
            .1
            .target_digest;
        Ok(Some((
            h.record_digest,
            MapElitesArchive::from_json(&self.get_verified_json_object(t)?)
                .map_err(|reason| CasError::CorruptRecord { digest: t, reason })?,
        )))
    }
    pub fn verify_source_app_receipt_for_lift(
        &self,
        bid: BehaviorId,
        src_id: Digest,
    ) -> Result<AdmissionReceipt, CasError> {
        let _l = self.lock_shared()?;
        self.verify_source_app_for_lift_unlocked(bid, src_id)
    }
    pub fn verify_source_app_for_lift_with_lock(
        &self,
        _l: &CasLockGuard,
        bid: BehaviorId,
        src_id: Digest,
    ) -> Result<AdmissionReceipt, CasError> {
        self.verify_source_app_for_lift_unlocked(bid, src_id)
    }
    fn verify_source_app_for_lift_unlocked(
        &self,
        bid: BehaviorId,
        src_id: Digest,
    ) -> Result<AdmissionReceipt, CasError> {
        self.check_app_head_not_orphaned(bid)?;
        let src = self.get_verified_receipt(src_id)?;
        self.verify_receipt_canonical_copy(&src)?;
        if src.body.kind != ReceiptKind::AppAdmission
            || src.body.behavior_id != Some(bid)
            || src.body.spec_digest.is_none()
            || src.body.challenge_export_digest.is_none()
            || src.body.proof_export_digest.is_none()
        {
            return Err(CasError::InvalidInput(format!(
                "source receipt {src_id} invalid for lift"
            )));
        }
        self.verify_receipt_checker_trust(&src, Some(src.body.core_kernel_id))?;
        let app_c = self.verify_install_chain(
            &HeadSlot::App(bid),
            self.read_head(&HeadSlot::App(bid))?
                .ok_or_else(|| CasError::NotFound {
                    what: "app head".into(),
                })?
                .record_digest,
        )?;
        let arch_c = self.verify_install_chain(
            &HeadSlot::Archive(bid),
            self.read_head(&HeadSlot::Archive(bid))?
                .ok_or_else(|| CasError::NotFound {
                    what: "archive head".into(),
                })?
                .record_digest,
        )?;
        let mut anchored = app_c
            .iter()
            .any(|(_, r)| r.target_digest == src_id && r.core_kernel_id == src.body.core_kernel_id);
        if !anchored {
            for (_, rec) in &arch_c {
                if MapElitesArchive::from_json(&self.get_verified_json_object(rec.target_digest)?)
                    .map_err(|reason| CasError::CorruptRecord {
                        digest: rec.target_digest,
                        reason,
                    })?
                    .referenced_receipts()
                    .contains(&src_id)
                {
                    anchored = true;
                    break;
                }
            }
        }
        if !anchored {
            return Err(CasError::NotFound {
                what: format!("source receipt {src_id} anchored in App/Archive"),
            });
        }
        self.verify_receipt_objects(&src.body)?;
        Ok(src)
    }
    pub fn check_lift_manifest(
        &self,
        r: &AdmissionReceipt,
        m: &LiftReceipt,
        md: Digest,
        src: &AdmissionReceipt,
    ) -> Result<(), CasError> {
        if r.body.kind != ReceiptKind::LiftAdmission || r.body.behavior_id != Some(m.behavior_id) {
            return Err(CasError::InvalidInput("not LiftAdmission".into()));
        }
        if r.body.core_kernel_id != m.target_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: m.target_core_kernel_id,
                actual: r.body.core_kernel_id,
                context: "lift target".into(),
            });
        }
        if r.body.target_cone_id != m.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: m.target_cone_id,
                actual: r.body.target_cone_id,
                target_modules: r.body.target_modules.clone(),
                context: "lift target".into(),
            });
        }
        if src.body.core_kernel_id != m.source_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: m.source_core_kernel_id,
                actual: src.body.core_kernel_id,
                context: "lift source".into(),
            });
        }
        if src.body.target_cone_id != m.source_target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: m.source_target_cone_id,
                actual: src.body.target_cone_id,
                target_modules: src.body.target_modules.clone(),
                context: "lift source".into(),
            });
        }
        if m.digest() != md
            || r.body.solution_source_digest != Some(md)
            || r.body.bin_digest != m.bin_digest
            || src.body.bin_digest != m.bin_digest
            || r.body.cost_bound != m.cost_bound
            || src.body.cost_bound != m.cost_bound
            || r.body.challenge_export_digest != Some(m.lift_challenge_export_digest)
            || r.body.proof_export_digest != Some(m.lift_proof_export_digest)
            || r.body.spec_digest != src.body.spec_digest
            || r.body.deploy_id != src.body.deploy_id
            || r.body.checker_mode != src.body.checker_mode
        {
            return Err(CasError::InvalidInput(
                "LiftAdmission diverges from LiftReceipt/source".into(),
            ));
        }
        self.verify_quorum(r)
    }
    pub fn verify_lift_head(
        &self,
        bid: BehaviorId,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedLiftRecord, CasError> {
        let _l = self.lock_shared()?;
        self.verify_lift_head_unlocked(bid, expected_kid, repo_root)
    }
    fn verify_lift_head_unlocked(
        &self,
        bid: BehaviorId,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedLiftRecord, CasError> {
        let slot = HeadSlot::Lift(bid);
        self.check_slot_not_orphaned(
            &slot,
            ReceiptKind::LiftAdmission,
            |x| x.body.behavior_id == Some(bid),
            Some(bid),
        )?;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("lift head {bid}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let hr = &chain[0].1;
        if let Some(exp) = expected_kid
            && hr.core_kernel_id != exp
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected: exp,
                actual: hr.core_kernel_id,
                context: "lift head".into(),
            });
        }
        let r = self.get_verified_receipt(hr.target_digest)?;
        self.verify_receipt_canonical_copy(&r)?;
        if r.body.core_kernel_id != hr.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: hr.core_kernel_id,
                actual: r.body.core_kernel_id,
                context: "lift receipt".into(),
            });
        }
        if r.body.target_cone_id != hr.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: hr.target_cone_id,
                actual: r.body.target_cone_id,
                target_modules: r.body.target_modules.clone(),
                context: "lift receipt".into(),
            });
        }
        self.verify_receipt_target_cone(&r, repo_root, "lift receipt")?;
        let md = r
            .body
            .solution_source_digest
            .ok_or_else(|| CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: "missing lift manifest".into(),
            })?;
        let m = LiftReceipt::from_json(&self.get_verified_json_object(md)?)
            .map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
        let src = self.verify_source_app_for_lift_unlocked(bid, m.source_receipt_id)?;
        self.check_lift_manifest(&r, &m, md, &src)?;
        self.verify_receipt_objects(&r.body)?;
        for o in m.non_export_object_digests() {
            let _ = self.get_verified_object(o)?;
        }
        let bin_bytes = self.get_verified_object(m.bin_digest)?;
        let words =
            decode_program_bytes(&bin_bytes).map_err(|e| CasError::InvalidInput(e.to_string()))?;
        Ok(VerifiedLiftRecord {
            record_digest: head.record_digest,
            lineage_len: chain.len(),
            receipt: r,
            lift_manifest: m,
            source_receipt: src,
            bin_bytes,
            words,
        })
    }
    pub fn verify_checker_head(
        &self,
        bin_digest: Digest,
        kid: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let _l = self.lock_shared()?;
        self.verify_checker_head_unlocked(bin_digest, kid)
    }
    fn verify_checker_head_unlocked(
        &self,
        bin_digest: Digest,
        kid: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let slot = HeadSlot::Checker(bin_digest);
        self.check_slot_not_orphaned(
            &slot,
            ReceiptKind::CheckerAdmission,
            |r| r.body.bin_digest == bin_digest,
            None,
        )?;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("checker {bin_digest}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let mut mismatch = None;
        for (_, rec) in &chain {
            if rec.core_kernel_id != kid {
                mismatch.get_or_insert(rec.core_kernel_id);
                continue;
            }
            let r = self.get_verified_receipt(rec.target_digest)?;
            if r.body.bin_digest != bin_digest {
                return Err(CasError::CorruptReceipt {
                    path: self.receipt_path(r.receipt_id),
                    reason: "checker bin_digest mismatch".into(),
                });
            }
            let _ = self.verify_root_stage2_receipt(
                &r,
                ReceiptKind::CheckerAdmission,
                Some(kid),
                "checker",
            )?;
            return Ok(r);
        }
        Err(CasError::CoreKernelIdMismatch {
            expected: kid,
            actual: mismatch.unwrap_or(chain[0].1.core_kernel_id),
            context: format!("checker {bin_digest}"),
        })
    }
    pub fn verify_compiler_head_for_admit(
        &self,
        kid: CoreKernelId,
    ) -> Result<(AdmissionReceipt, Vec<u32>), CasError> {
        let _l = self.lock_shared()?;
        let slot = HeadSlot::Compiler;
        self.check_slot_not_orphaned(&slot, ReceiptKind::CompilerAdmission, |_| true, None)?;
        let head = self.read_head(&slot)?.ok_or(CasError::MissingCompiler)?;
        let hr = &self.verify_install_chain(&slot, head.record_digest)?[0].1;
        if hr.core_kernel_id != kid {
            return Err(CasError::CoreKernelIdMismatch {
                expected: kid,
                actual: hr.core_kernel_id,
                context: "compiler head".into(),
            });
        }
        let r = self.get_verified_receipt(hr.target_digest)?;
        let (_, words) = self.verify_root_stage2_receipt(
            &r,
            ReceiptKind::CompilerAdmission,
            Some(kid),
            "compiler",
        )?;
        Ok((r, words))
    }
    pub fn verify_compiler_in_lineage(
        &self,
        bin_digest: Digest,
        kid: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let _l = self.lock_shared()?;
        self.verify_compiler_in_lineage_unlocked(bin_digest, kid)
    }
    fn verify_compiler_in_lineage_unlocked(
        &self,
        bin_digest: Digest,
        kid: CoreKernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let slot = HeadSlot::Compiler;
        self.check_slot_not_orphaned(&slot, ReceiptKind::CompilerAdmission, |_| true, None)?;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("compiler {bin_digest}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let mut mismatch = None;
        for (_, rec) in &chain {
            let c = self.get_verified_receipt(rec.target_digest)?;
            if c.body.kind != ReceiptKind::CompilerAdmission {
                return Err(CasError::CorruptReceipt {
                    path: self.receipt_path(c.receipt_id),
                    reason: "compiler lineage target invalid".into(),
                });
            }
            if c.body.bin_digest == bin_digest {
                if rec.core_kernel_id != kid {
                    mismatch = Some(rec.core_kernel_id);
                    continue;
                }
                let _ = self.verify_root_stage2_receipt(
                    &c,
                    ReceiptKind::CompilerAdmission,
                    Some(kid),
                    "compiler",
                )?;
                return Ok(c);
            }
        }
        if let Some(a) = mismatch {
            return Err(CasError::CoreKernelIdMismatch {
                expected: kid,
                actual: a,
                context: format!("compiler {bin_digest}"),
            });
        }
        Err(CasError::NotFound {
            what: format!("compiler {bin_digest} in lineage"),
        })
    }
    pub fn resolve_verified_lifted_binary(
        &self,
        bid: BehaviorId,
        kid: CoreKernelId,
        root: Option<&Path>,
    ) -> Result<VerifiedExecutable, CasError> {
        let _l = self.lock_shared()?;
        let rec = self.verify_lift_head_unlocked(bid, Some(kid), root)?;
        Ok(VerifiedExecutable {
            receipt: rec.receipt,
            record_digest: rec.record_digest,
            lineage_len: rec.lineage_len,
            bin_bytes: rec.bin_bytes,
            words: rec.words,
        })
    }
    pub fn resolve_verified_app_binary(
        &self,
        bid: BehaviorId,
        specific: Option<Digest>,
        kid: CoreKernelId,
        root: Option<&Path>,
    ) -> Result<VerifiedExecutable, CasError> {
        let _l = self.lock_shared()?;
        self.check_app_head_not_orphaned(bid)?;
        let try_lift = || {
            self.verify_lift_head_unlocked(bid, Some(kid), root)
                .map(|r| VerifiedExecutable {
                    receipt: r.receipt,
                    record_digest: r.record_digest,
                    lineage_len: r.lineage_len,
                    bin_bytes: r.bin_bytes,
                    words: r.words,
                })
        };
        if let Some(req) = specific
            && self.head_path(&HeadSlot::Lift(bid)).is_file()
            && let Ok(l) = try_lift()
            && l.receipt.receipt_id == req
        {
            return Ok(l);
        }
        let app_slot = HeadSlot::App(bid);
        let app_head = match self.read_head(&app_slot)? {
            Some(h) => h,
            None => {
                return if specific.is_none() && self.head_path(&HeadSlot::Lift(bid)).is_file() {
                    try_lift()
                } else {
                    Err(CasError::NotFound {
                        what: format!("verified app head {bid}"),
                    })
                };
            }
        };
        let app_c = self.verify_install_chain(&app_slot, app_head.record_digest)?;
        let (rd, llen, rid, hcone) = match specific {
            None => {
                let hr = &app_c[0].1;
                if hr.core_kernel_id != kid {
                    if self.head_path(&HeadSlot::Lift(bid)).is_file() {
                        return try_lift();
                    }
                    return Err(CasError::CoreKernelIdMismatch {
                        expected: kid,
                        actual: hr.core_kernel_id,
                        context: format!("app head {bid}"),
                    });
                }
                (
                    app_c[0].0,
                    app_c.len(),
                    hr.target_digest,
                    Some(hr.target_cone_id),
                )
            }
            Some(req) => {
                if let Some((rd, rec)) = app_c.iter().find(|(_, r)| r.target_digest == req) {
                    if rec.core_kernel_id != kid {
                        return Err(CasError::CoreKernelIdMismatch {
                            expected: kid,
                            actual: rec.core_kernel_id,
                            context: "lineage".into(),
                        });
                    }
                    (*rd, app_c.len(), req, Some(rec.target_cone_id))
                } else {
                    let ah = self.read_head(&HeadSlot::Archive(bid))?.ok_or_else(|| {
                        CasError::NotFound {
                            what: format!("archive for {bid}"),
                        }
                    })?;
                    let ar =
                        &self.verify_install_chain(&HeadSlot::Archive(bid), ah.record_digest)?[0].1;
                    if ar.core_kernel_id != kid {
                        return Err(CasError::CoreKernelIdMismatch {
                            expected: kid,
                            actual: ar.core_kernel_id,
                            context: "archive".into(),
                        });
                    }
                    if !MapElitesArchive::from_json(
                        &self.get_verified_json_object(ar.target_digest)?,
                    )
                    .map_err(|reason| CasError::CorruptRecord {
                        digest: ar.target_digest,
                        reason,
                    })?
                    .referenced_receipts()
                    .contains(&req)
                    {
                        return Err(CasError::NotFound {
                            what: format!("receipt {req} in lineage/archive"),
                        });
                    }
                    (ah.record_digest, app_c.len(), req, None)
                }
            }
        };
        let r = self.get_verified_receipt(rid)?;
        self.verify_receipt_canonical_copy(&r)?;
        if r.body.kind != ReceiptKind::AppAdmission || r.body.behavior_id != Some(bid) {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "behavior_id mismatch".into(),
            });
        }
        if r.body.core_kernel_id != kid {
            return Err(CasError::CoreKernelIdMismatch {
                expected: kid,
                actual: r.body.core_kernel_id,
                context: "receipt".into(),
            });
        }
        if let Some(hc) = hcone
            && r.body.target_cone_id != hc
        {
            return Err(CasError::TargetConeIdMismatch {
                expected: hc,
                actual: r.body.target_cone_id,
                target_modules: r.body.target_modules.clone(),
                context: "receipt".into(),
            });
        }
        self.verify_receipt_target_cone(&r, root, "receipt")?;
        self.verify_receipt_checker_trust(&r, Some(kid))?;
        let bin_bytes = self.get_verified_object(r.body.bin_digest)?;
        let words = decode_program_bytes_with_zkr(
            &bin_bytes,
            r.body.niche.isa_profile == IsaProfile::Rv64ImaZkr,
        )
        .map_err(|e| CasError::InvalidInput(e.to_string()))?;
        Ok(VerifiedExecutable {
            receipt: r,
            record_digest: rd,
            lineage_len: llen,
            bin_bytes,
            words,
        })
    }
}
