//! Read-only Tier 0A Content-Addressed Store (`.cas/`) verifier, OS advisory lock,
//! hash-linked `InstallRecord` lineage verifier, `RecoveryRequired` fail-closed guard,
//! and streaming zstd export integrity verification.

mod libraries;
mod records;
mod selector;
mod target;
pub use self::libraries::*;
pub use self::records::*;
pub use self::selector::*;
pub use self::target::*;

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, RwLock, RwLockReadGuard, RwLockWriteGuard};
use std::time::{Duration, Instant};
use std::{env, thread};

use crate::elf::decode_program_bytes;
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
        while let Some(d) = cur {
            if !vis.insert(d) {
                return Err(CasError::CorruptRecord {
                    digest: d,
                    reason: "cycle in InstallRecord chain".into(),
                });
            }
            let rec = InstallRecord::from_json(&self.get_verified_json_object(d)?)
                .map_err(|reason| CasError::CorruptRecord { digest: d, reason })?;
            if rec.slot != es || rec.kind != ek {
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
        for sub in ["candidates", "archive", "refutation", "checker", "adapter"] {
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
            other => Err(CasError::MixedHeadKind {
                path: self.head_path(&HeadSlot::Stdlib),
                expected_kind: InstallKind::SpecStdlib.as_str().into(),
                actual_kind: other.as_str().into(),
                reason: "heads/stdlib carries unexpected InstallKind".into(),
            }),
        }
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
    fn verify_prooflib_head_unlocked(
        &self,
        expected_kid: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedProoflibRecord>, CasError> {
        let slot = HeadSlot::Prooflib;
        self.check_slot_not_orphaned(&slot, ReceiptKind::ProoflibAdmission, |_| true, None)?;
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
        let has_prooflib = self.head_path(&HeadSlot::Prooflib).is_file();
        let _ = self.inspect_stdlib_head_status_unlocked()?;

        type MMap = BTreeMap<BehaviorId, Vec<Digest>>;
        let (mut m_app, mut m_arch, mut m_ref) = (MMap::new(), MMap::new(), MMap::new());
        let (mut m_chk, mut m_adp, mut m_cmp, mut m_spec_std, mut m_proof) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for r in &self.list_verified_receipts_unlocked()? {
            let berr = || CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: "missing behavior_id".into(),
            };
            match r.body.kind {
                ReceiptKind::AppAdmission => {
                    let b = r.body.behavior_id.ok_or_else(berr)?;
                    if !self.head_path(&HeadSlot::Candidates(b)).is_file() {
                        m_app.entry(b).or_default().push(r.receipt_id);
                    }
                    if !self.head_path(&HeadSlot::Archive(b)).is_file() {
                        m_arch.entry(b).or_default().push(r.receipt_id);
                    }
                }
                ReceiptKind::AdapterAdmission => {
                    if !self
                        .head_path(&HeadSlot::Adapter(r.body.artifact_sha256))
                        .is_file()
                    {
                        m_adp.push(r.receipt_id);
                    }
                }
                ReceiptKind::RefutationAdmission => {
                    let b = r.body.behavior_id.ok_or_else(berr)?;
                    if !self.head_path(&HeadSlot::Refutation(b)).is_file() {
                        m_ref.entry(b).or_default().push(r.receipt_id);
                    }
                }
                ReceiptKind::CheckerAdmission => {
                    if !self
                        .head_path(&HeadSlot::Checker(r.body.artifact_sha256))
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
            if let HeadSlot::Candidates(b) = slot
                && !self.head_path(&HeadSlot::Archive(*b)).is_file()
            {
                m_arch.entry(*b).or_default();
            }
        }
        for (map, msg) in [
            (m_app, "missing candidate index head"),
            (m_arch, "missing archive head"),
            (m_ref, "missing refutation head"),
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
            (m_adp, "missing adapter head"),
            (m_cmp, "missing compiler head"),
            (m_spec_std, "missing spec stdlib head"),
            (m_proof, "missing prooflib head"),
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
            self.head_path(&HeadSlot::Candidates(bid)).is_file(),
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
                reason: "archive head missing while candidate index head exists".into(),
                behavior_id: Some(bid),
                orphan_receipts: o,
            });
        }
        self.check_slot_not_orphaned(
            &HeadSlot::Candidates(bid),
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
        let bin = self.get_verified_object(r.body.artifact_sha256)?;
        let words = decode_program_bytes(&bin)
            .map_err(|e| CasError::InvalidInput(format!("corrupt {ctx} binary: {e}")))?;
        Ok((bin, words))
    }
    pub fn read_candidate_index(
        &self,
        bid: BehaviorId,
    ) -> Result<Option<(Digest, usize, CandidateIndex)>, CasError> {
        let _l = self.lock_shared()?;
        self.read_candidate_index_unlocked(bid)
    }
    pub fn read_candidate_index_with_lock(
        &self,
        _l: &CasLockGuard,
        bid: BehaviorId,
    ) -> Result<Option<(Digest, usize, CandidateIndex)>, CasError> {
        self.read_candidate_index_unlocked(bid)
    }
    fn read_candidate_index_unlocked(
        &self,
        bid: BehaviorId,
    ) -> Result<Option<(Digest, usize, CandidateIndex)>, CasError> {
        Ok(self
            .read_candidate_index_with_digest_unlocked(bid)?
            .map(|(rd, _, len, idx)| (rd, len, idx)))
    }
    fn read_candidate_index_with_digest_unlocked(
        &self,
        bid: BehaviorId,
    ) -> Result<Option<(Digest, Digest, usize, CandidateIndex)>, CasError> {
        let slot = HeadSlot::Candidates(bid);
        let Some(h) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, h.record_digest)?;
        let t = chain[0].1.target_digest;
        let idx = CandidateIndex::from_json(&self.get_verified_json_object(t)?)
            .map_err(|reason| CasError::CorruptRecord { digest: t, reason })?;
        if idx.behavior_id != bid {
            return Err(CasError::CorruptRecord {
                digest: t,
                reason: format!(
                    "candidate index behavior_id ({}) != slot behavior_id ({bid})",
                    idx.behavior_id
                ),
            });
        }
        Ok(Some((h.record_digest, t, chain.len(), idx)))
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
    pub fn verify_adapter_head(
        &self,
        adapter_digest: Digest,
        kid: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedAdapter, CasError> {
        let _l = self.lock_shared()?;
        self.verify_adapter_head_unlocked(adapter_digest, kid, repo_root)
    }

    fn verify_adapter_head_unlocked(
        &self,
        adapter_digest: Digest,
        kid: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedAdapter, CasError> {
        let slot = HeadSlot::Adapter(adapter_digest);
        self.check_slot_not_orphaned(
            &slot,
            ReceiptKind::AdapterAdmission,
            |r| r.body.artifact_sha256 == adapter_digest,
            None,
        )?;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified adapter {adapter_digest}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let hr = &chain[0].1;
        if hr.core_kernel_id != kid {
            return Err(CasError::CoreKernelIdMismatch {
                expected: kid,
                actual: hr.core_kernel_id,
                context: format!("adapter head {adapter_digest}"),
            });
        }
        let r = self.get_verified_receipt(hr.target_digest)?;
        self.verify_receipt_canonical_copy(&r)?;
        if r.body.kind != ReceiptKind::AdapterAdmission
            || r.body.checker_mode != "root"
            || r.body.challenge_export_digest.is_none()
            || r.body.proof_export_digest.is_none()
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: "invalid AdapterAdmission receipt".into(),
            });
        }
        if r.body.artifact_sha256 != adapter_digest {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: format!(
                    "adapter receipt artifact_sha256 ({}) != slot digest ({adapter_digest})",
                    r.body.artifact_sha256
                ),
            });
        }
        if r.body.core_kernel_id != kid {
            return Err(CasError::CoreKernelIdMismatch {
                expected: kid,
                actual: r.body.core_kernel_id,
                context: format!("adapter receipt {adapter_digest}"),
            });
        }
        if r.body.target_cone_id != hr.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: hr.target_cone_id,
                actual: r.body.target_cone_id,
                target_modules: r.body.target_modules.clone(),
                context: format!("adapter receipt {adapter_digest}"),
            });
        }
        r.body
            .validate_for_admission()
            .map_err(|reason| CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason,
            })?;
        self.verify_receipt_target_cone(&r, repo_root, "adapter")?;
        self.verify_quorum(&r)?;
        self.verify_receipt_objects(&r.body)?;
        let td = r
            .body
            .target_descriptor
            .clone()
            .ok_or_else(|| CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: "adapter receipt missing target_descriptor".into(),
            })?;
        let ep = r
            .body
            .execution_plan
            .clone()
            .ok_or_else(|| CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: "adapter receipt missing execution_plan".into(),
            })?;
        let artifact_bytes = self.get_verified_object(adapter_digest)?;
        if artifact_bytes.len() as u64 != r.body.artifact_len {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason: format!(
                    "adapter byte length ({}) != receipt artifact_len ({})",
                    artifact_bytes.len(),
                    r.body.artifact_len
                ),
            });
        }
        td.validate_adapter_artifact(&artifact_bytes)
            .map_err(|reason| CasError::CorruptReceipt {
                path: self.receipt_path(r.receipt_id),
                reason,
            })?;
        Ok(VerifiedAdapter {
            receipt: r,
            target: td,
            execution_plan: ep,
            record_digest: head.record_digest,
            lineage_len: chain.len(),
            artifact_bytes,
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
            |r| r.body.artifact_sha256 == bin_digest,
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
            if r.body.artifact_sha256 != bin_digest {
                return Err(CasError::CorruptReceipt {
                    path: self.receipt_path(r.receipt_id),
                    reason: "checker artifact_sha256 mismatch".into(),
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
            if c.body.artifact_sha256 == bin_digest {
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
    #[allow(clippy::too_many_arguments)]
    fn verify_candidate_for_selection(
        &self,
        bid: BehaviorId,
        indexed_entry: &CandidateIndexEntry,
        index_digest: Digest,
        constraints: &SelectionConstraints,
        host_probe: Option<&dyn HostCapabilityProbe>,
        kid: CoreKernelId,
        root: Option<&Path>,
    ) -> Result<Result<VerifiedCandidateLoad, RejectionReason>, CasError> {
        let rid = indexed_entry.receipt_id;
        let r = self.get_verified_receipt(rid)?;
        self.verify_receipt_canonical_copy(&r)?;
        if r.body.kind != ReceiptKind::AppAdmission || r.body.behavior_id != Some(bid) {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "indexed candidate receipt kind or behavior_id mismatch".into(),
            });
        }
        let actual_entry =
            r.body
                .to_candidate_index_entry(rid)
                .map_err(|reason| CasError::CorruptReceipt {
                    path: self.receipt_path(rid),
                    reason,
                })?;
        if indexed_entry != &actual_entry {
            return Err(CasError::CorruptRecord {
                digest: index_digest,
                reason: format!(
                    "candidate index entry for receipt {rid} diverges from verified receipt body"
                ),
            });
        }
        if r.body.core_kernel_id != kid {
            return Ok(Err(RejectionReason::CoreKernelIdMismatch {
                expected: kid,
                actual: r.body.core_kernel_id,
            }));
        }
        match self.verify_receipt_target_cone(&r, root, "select_candidate") {
            Ok(()) => {}
            Err(CasError::TargetConeIdMismatch {
                expected, actual, ..
            }) => {
                return Ok(Err(RejectionReason::TargetConeIdMismatch {
                    expected,
                    actual,
                }));
            }
            Err(err) => return Err(err),
        }
        match self.verify_receipt_checker_trust(&r, Some(kid)) {
            Ok(()) => {}
            Err(CasError::CoreKernelIdMismatch {
                expected, actual, ..
            }) => {
                return Ok(Err(RejectionReason::CoreKernelIdMismatch {
                    expected,
                    actual,
                }));
            }
            Err(CasError::TargetConeIdMismatch {
                expected, actual, ..
            }) => {
                return Ok(Err(RejectionReason::TargetConeIdMismatch {
                    expected,
                    actual,
                }));
            }
            Err(err) => return Err(err),
        }

        let Some(tid) = r.body.target_id else {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "receipt missing target_id".into(),
            });
        };
        let Some(td) = r.body.target_descriptor.clone() else {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "receipt missing target_descriptor".into(),
            });
        };
        let Some(epid) = r.body.execution_plan_id else {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "receipt missing execution_plan_id".into(),
            });
        };
        let Some(ep) = r.body.execution_plan.clone() else {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "receipt missing execution_plan".into(),
            });
        };

        if ep.execution_plan_id() != epid {
            return Ok(Err(RejectionReason::SubstitutedExecutionPlan(format!(
                "execution_plan_id mismatch: receipt {epid} vs descriptor {}",
                ep.execution_plan_id()
            ))));
        }
        if ep.target_id != tid || ep.artifact_digest != r.body.artifact_sha256 {
            return Ok(Err(RejectionReason::SubstitutedExecutionPlan(format!(
                "execution plan target/artifact mismatch (plan target={} artifact={})",
                ep.target_id, ep.artifact_digest
            ))));
        }
        let mode = match ep.validate_checked(tid, r.body.artifact_sha256, &td) {
            Ok(m) => m,
            Err(msg) => {
                // Distinguish missing component receipts even on malformed serial plans.
                for &comp_rid in &ep.component_receipts {
                    match self.get_verified_receipt(comp_rid) {
                        Ok(_) => {}
                        Err(CasError::NotFound { .. }) => {
                            return Ok(Err(RejectionReason::MissingComponentReceipt(comp_rid)));
                        }
                        Err(err) => return Err(err),
                    }
                }
                return Ok(Err(RejectionReason::UnsupportedExecutionPlan(msg)));
            }
        };
        if mode.is_parallel() {
            if let Some(req_w) = constraints.requested_workers
                && ep.worker_min > req_w
            {
                return Ok(Err(RejectionReason::InsufficientWorkers {
                    required: ep.worker_min,
                    available: req_w,
                }));
            }
            if let Err(reason) = self.verify_execution_plan_dag(
                &ep,
                Some(rid),
                kid,
                host_probe,
                constraints.requested_workers,
                root,
            )? {
                return Ok(Err(reason));
            }
        }

        let target_kind = match td.validate_registered_target() {
            Ok(k) => k,
            Err(m) => return Ok(Err(RejectionReason::UnrecognizedTarget(m))),
        };
        if matches!(target_kind, RegisteredTargetKind::WasmPrivate)
            && (r.body.target_cone_id.is_empty()
                || !has_required_wasm_target_modules(&r.body.target_modules))
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "Wasm receipt missing required WrelaTargets.Isa.Wasm / WrelaTargets.Isa.WasmTarget target_cone_id"
                    .into(),
            });
        }
        if matches!(target_kind, RegisteredTargetKind::WasmSimdPrivate)
            && (r.body.target_cone_id.is_empty()
                || !has_required_wasm_simd_target_modules(&r.body.target_modules))
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "wasm_simd128 receipt missing required WrelaTargets.Isa.Wasm / WasmTarget / WasmSeqTarget / WasmSimd / WasmSimdTarget target_cone_id"
                    .into(),
            });
        }
        if matches!(
            target_kind,
            RegisteredTargetKind::WasmSharedRegionsScalar
                | RegisteredTargetKind::WasmSharedRegionsSimd
        ) && (r.body.target_cone_id.is_empty()
            || !has_required_wasm_shared_regions_target_modules(&r.body.target_modules))
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: "wasm_shared_regions receipt missing required WrelaTargets.Isa.WasmSharedRegions / WasmSharedRegionsTarget target_cone_id"
                    .into(),
            });
        }

        if let Err(reason) = filter_index_entry(&actual_entry, constraints, kid) {
            return Ok(Err(reason));
        }

        if let Some(probe) = host_probe
            && let Err(m) = probe.check_candidate(&td, &ep, &r.body)
        {
            return Ok(Err(RejectionReason::HostCapabilityRejected(m)));
        }

        let artifact_bytes = self.get_verified_object(r.body.artifact_sha256)?;
        if artifact_bytes.len() as u64 != r.body.artifact_len {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(rid),
                reason: format!(
                    "artifact byte length ({}) != receipt artifact_len ({})",
                    artifact_bytes.len(),
                    r.body.artifact_len
                ),
            });
        }
        let payload = match target_kind {
            RegisteredTargetKind::Rv64(_) => {
                let (profile, words) =
                    td.decode_rv64_artifact(&artifact_bytes).map_err(|reason| {
                        CasError::CorruptReceipt {
                            path: self.receipt_path(rid),
                            reason,
                        }
                    })?;
                VerifiedPayload::Rv64 { profile, words }
            }
            RegisteredTargetKind::WasmPrivate
            | RegisteredTargetKind::WasmSimdPrivate
            | RegisteredTargetKind::WasmSharedRegionsScalar
            | RegisteredTargetKind::WasmSharedRegionsSimd => {
                let _ = td
                    .validate_raw_artifact(&artifact_bytes)
                    .map_err(|reason| CasError::CorruptReceipt {
                        path: self.receipt_path(rid),
                        reason,
                    })?;
                VerifiedPayload::Wasm {
                    raw_bytes: artifact_bytes.clone(),
                }
            }
        };

        Ok(Ok(VerifiedCandidateLoad {
            receipt: r,
            target: td,
            execution_plan: ep,
            artifact_bytes,
            payload,
        }))
    }

    /// Deterministic, fail-closed compatibility-aware candidate selector across all indexed
    /// candidates for `bid`. Filters by ALL support constraints before Pareto/cost ranking
    /// strictly within comparable `(TargetId, cost_model)` cells.
    pub fn select_candidate(
        &self,
        bid: BehaviorId,
        constraints: &SelectionConstraints,
        host_probe: Option<&dyn HostCapabilityProbe>,
        kid: CoreKernelId,
        root: Option<&Path>,
    ) -> Result<SelectionResult, CasError> {
        let (res, _) = self.select_candidate_inner(bid, constraints, host_probe, kid, root)?;
        Ok(res)
    }

    /// Selects the winning compatible candidate and loads its verified executable artifact.
    pub fn select_and_load_verified_executable(
        &self,
        bid: BehaviorId,
        constraints: &SelectionConstraints,
        host_probe: Option<&dyn HostCapabilityProbe>,
        kid: CoreKernelId,
        root: Option<&Path>,
    ) -> Result<VerifiedExecutable, CasError> {
        let (_, exec) = self.select_candidate_inner(bid, constraints, host_probe, kid, root)?;
        Ok(exec)
    }

    /// Compatibility-aware verified executable loader returning `(raw_bytes, TargetDescriptor, ReceiptBody)`
    /// decoded up to `profile.max_program_words()`.
    pub fn load_verified_executable(
        &self,
        bid: BehaviorId,
        constraints: &SelectionConstraints,
        kid: CoreKernelId,
        root: Option<&Path>,
    ) -> Result<(Vec<u8>, TargetDescriptor, ReceiptBody), CasError> {
        let exec = self.select_and_load_verified_executable(bid, constraints, None, kid, root)?;
        Ok((exec.artifact_bytes, exec.target, exec.receipt.body))
    }

    fn select_candidate_inner(
        &self,
        bid: BehaviorId,
        constraints: &SelectionConstraints,
        host_probe: Option<&dyn HostCapabilityProbe>,
        kid: CoreKernelId,
        root: Option<&Path>,
    ) -> Result<(SelectionResult, VerifiedExecutable), CasError> {
        let t0 = Instant::now();
        let _l = self.lock_shared()?;
        self.check_app_head_not_orphaned(bid)?;
        let Some((record_digest, index_digest, lineage_len, index)) =
            self.read_candidate_index_with_digest_unlocked(bid)?
        else {
            return Err(CasError::NotFound {
                what: format!("verified candidate index for behavior {bid}"),
            });
        };

        // Pre-validate globally unsupported constraint values so zero candidates match fail-closed
        // with explicit structured rejection reasons.
        let global_rejection: Option<RejectionReason> =
            if let Some(ref mm) = constraints.memory_mode {
                if mm.trim() == "auto" {
                    None
                } else {
                    MemoryMode::parse(mm)
                        .err()
                        .map(RejectionReason::UnsupportedMemoryMode)
                }
            } else if let Some(ref pk) = constraints.execution_plan_kind
                && ExecutionPlanMode::parse(pk).is_err()
            {
                Some(RejectionReason::UnsupportedExecutionPlan(
                    ExecutionPlanMode::parse(pk).unwrap_err(),
                ))
            } else if let Some(ref tn) = constraints.target_name {
                TargetDescriptor::for_registered_target(tn)
                    .err()
                    .map(RejectionReason::UnrecognizedTarget)
            } else {
                None
            };

        let evaluated_count = index.candidates.len();
        let active_set = index.active_receipt_ids();
        let mut rejected: Vec<RejectedCandidate> = Vec::new();

        if let Some(reason) = global_rejection {
            for entry in index.candidates.values() {
                rejected.push(RejectedCandidate {
                    receipt_id: entry.receipt_id,
                    target_id: Some(entry.target_id),
                    reason: reason.clone(),
                });
            }
            return Err(CasError::SelectionFailed {
                behavior_id: bid,
                reason: reason.to_string(),
                rejected,
            });
        }

        if let Some(pinned) = constraints.pinned_receipt_id
            && !index.candidates.contains_key(&pinned)
        {
            for entry in index.candidates.values() {
                rejected.push(RejectedCandidate {
                    receipt_id: entry.receipt_id,
                    target_id: Some(entry.target_id),
                    reason: RejectionReason::NotPinnedReceipt,
                });
            }
            return Err(CasError::NotFound {
                what: format!("pinned receipt {pinned} in candidate index for behavior {bid}"),
            });
        }

        // Step 1: filter all candidates by support constraints BEFORE ranking.
        let mut passed_filter: Vec<(&CandidateIndexEntry, bool)> = Vec::new();
        for entry in index.candidates.values() {
            match filter_index_entry(entry, constraints, kid) {
                Ok(()) => {
                    let is_active = active_set.contains(&entry.receipt_id);
                    passed_filter.push((entry, is_active));
                }
                Err(reason) => {
                    rejected.push(RejectedCandidate {
                        receipt_id: entry.receipt_id,
                        target_id: Some(entry.target_id),
                        reason,
                    });
                }
            }
        }

        // Step 2: deterministic, provably transitive ranking strictly within comparable
        // `(TargetId, cost_model)` cells (with scoped active winners preferred over inactive candidates).
        rank_compatible_entries(&mut passed_filter);

        // Step 3: cryptographically verify the top-ranked candidate(s) and check host probe.
        // Corruption / tampering / missing objects in .cas/ ALWAYS fail closed immediately
        // (never silently downgrading to an older candidate).
        let total_filter_passed = passed_filter.len();
        let mut extra_rejected = 0usize;
        for (entry, is_active) in passed_filter {
            match self.verify_candidate_for_selection(
                bid,
                entry,
                index_digest,
                constraints,
                host_probe,
                kid,
                root,
            )? {
                Ok(VerifiedCandidateLoad {
                    receipt,
                    target,
                    execution_plan,
                    artifact_bytes,
                    payload,
                }) => {
                    let selected = SelectedCandidate {
                        receipt_id: receipt.receipt_id,
                        target_id: target.target_id(),
                        execution_plan_id: execution_plan.execution_plan_id(),
                        memory_mode: receipt.body.memory_mode,
                        target_arch: receipt.body.target_arch.clone(),
                        isa_profile: receipt.body.isa_profile.clone(),
                        mem_profile: receipt.body.mem_profile.clone(),
                        artifact_format: receipt.body.artifact_format.clone(),
                        cost_model: target.cost_model.clone(),
                        artifact_sha256: receipt.body.artifact_sha256,
                        artifact_len: receipt.body.artifact_len,
                        is_scoped_active: is_active,
                        record_digest,
                        lineage_len,
                    };
                    let requested_memory_mode = constraints
                        .memory_mode
                        .as_deref()
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .unwrap_or("auto")
                        .to_string();
                    let memory_mode_reason = if requested_memory_mode == "auto" {
                        let shared_rejected = rejected.iter().any(|r| {
                            matches!(
                                r.reason,
                                RejectionReason::HostCapabilityRejected(ref m)
                                    if m.contains("shared_regions")
                            )
                        });
                        if selected.memory_mode == MemoryMode::Private && shared_rejected {
                            "selected verified private candidate (shared_regions unsupported by host)".into()
                        } else {
                            format!(
                                "selected verified '{}' candidate under auto policy",
                                selected.memory_mode.as_str()
                            )
                        }
                    } else {
                        format!(
                            "matched explicit memory_mode '{}'",
                            selected.memory_mode.as_str()
                        )
                    };
                    let sel_res = SelectionResult {
                        behavior_id: bid,
                        selected,
                        requested_memory_mode,
                        memory_mode_reason,
                        evaluated_count,
                        compatible_count: total_filter_passed.saturating_sub(extra_rejected),
                        rejected,
                        elapsed_us: t0.elapsed().as_micros() as u64,
                    };
                    let exec = VerifiedExecutable {
                        receipt,
                        target,
                        execution_plan,
                        record_digest,
                        lineage_len,
                        artifact_bytes,
                        payload,
                    };
                    return Ok((sel_res, exec));
                }
                Err(reason) => {
                    extra_rejected += 1;
                    rejected.push(RejectedCandidate {
                        receipt_id: entry.receipt_id,
                        target_id: Some(entry.target_id),
                        reason,
                    });
                }
            }
        }

        let primary_rejection = rejected
            .iter()
            .find(|r| {
                !matches!(
                    r.reason,
                    RejectionReason::TargetMismatch(_) | RejectionReason::NotPinnedReceipt
                )
            })
            .or_else(|| rejected.first());
        let summary = if let Some(first) = primary_rejection {
            format!(
                "zero compatible verified candidates (e.g. {})",
                first.reason
            )
        } else {
            "candidate index contains zero candidates".into()
        };
        Err(CasError::SelectionFailed {
            behavior_id: bid,
            reason: summary,
            rejected,
        })
    }

    pub fn resolve_verified_app_binary(
        &self,
        bid: BehaviorId,
        specific: Option<Digest>,
        kid: CoreKernelId,
        root: Option<&Path>,
    ) -> Result<VerifiedExecutable, CasError> {
        let constraints = SelectionConstraints {
            pinned_receipt_id: specific,
            ..SelectionConstraints::default()
        };
        let rv64_caps = HostCapabilities::rv64_default();
        match self.select_and_load_verified_executable(
            bid,
            &constraints,
            Some(&rv64_caps),
            kid,
            root,
        ) {
            Ok(exec) => Ok(exec),
            Err(CasError::SelectionFailed {
                rejected,
                behavior_id,
                reason,
            }) => {
                // Surface specific CoreKernelIdMismatch / TargetConeIdMismatch directly when all
                // rejections share that root cause, preserving crisp diagnostics for callers.
                if let Some(first) = rejected.first() {
                    match &first.reason {
                        RejectionReason::CoreKernelIdMismatch { expected, actual } => {
                            return Err(CasError::CoreKernelIdMismatch {
                                expected: *expected,
                                actual: *actual,
                                context: format!("candidate index for behavior {behavior_id}"),
                            });
                        }
                        RejectionReason::TargetConeIdMismatch { expected, actual } => {
                            return Err(CasError::TargetConeIdMismatch {
                                expected: *expected,
                                actual: *actual,
                                target_modules: Vec::new(),
                                context: format!("candidate index for behavior {behavior_id}"),
                            });
                        }
                        _ => {}
                    }
                }
                Err(CasError::SelectionFailed {
                    behavior_id,
                    reason,
                    rejected,
                })
            }
            Err(other) => Err(other),
        }
    }
    /// Verifies a composite `ExecutionPlanDescriptor` DAG against `.cas/` fail-closed:
    /// - Enforces DAG acyclicity (zero self-reference, zero cycles across component receipts).
    /// - Verifies every component receipt exists in `.cas/`, passes full 6-kernel quorum,
    ///   `sandboxed == true`, canonical object integrity, `core_kernel_id == kid`,
    ///   `target_cone_id`, `MemoryMode::Private`, registered target, and `host_probe`.
    /// - Enforces host worker availability (`worker_min <= host_workers`) and aggregate
    ///   memory bounds across all active workers (never per-worker-only!).
    pub fn verify_execution_plan_dag(
        &self,
        plan: &ExecutionPlanDescriptor,
        root_receipt_id: Option<Digest>,
        kid: CoreKernelId,
        host_probe: Option<&dyn HostCapabilityProbe>,
        host_workers: Option<u32>,
        repo_root: Option<&Path>,
    ) -> Result<Result<Vec<VerifiedComponentReceipt>, RejectionReason>, CasError> {
        let mode = match plan.mode() {
            Ok(m) => m,
            Err(msg) => return Ok(Err(RejectionReason::UnsupportedExecutionPlan(msg))),
        };
        if plan.kind != mode.as_str() {
            return Ok(Err(RejectionReason::UnsupportedExecutionPlan(format!(
                "non-canonical execution plan kind '{}' (expected '{}')",
                plan.kind,
                mode.as_str()
            ))));
        }
        if !mode.is_parallel() {
            if !plan.is_supported_serial() {
                return Ok(Err(RejectionReason::UnsupportedExecutionPlan(
                    "serial execution plan must have worker_range (1, 1), empty component_receipts, and no parallel extensions".into(),
                )));
            }
            return Ok(Ok(Vec::new()));
        }

        // Validate worker_range, non-empty 1:1 component bindings, allowed roles, and mode
        // contracts BEFORE checking host workers, clamping, or traversing the DAG.
        let (_, budget) = match plan.validate_parallel_structure() {
            Ok(v) => v,
            Err(msg) => return Ok(Err(RejectionReason::UnsupportedExecutionPlan(msg))),
        };
        let min_mem_workers = if mode == ExecutionPlanMode::SharedRegions {
            1
        } else {
            plan.worker_min
        };
        if let Err(msg) = budget.validate(plan.resource_limits.max_mem_bytes, min_mem_workers) {
            return Ok(Err(RejectionReason::ParallelBudgetExceeded(msg)));
        }

        if let Some(avail_w) = host_workers
            && plan.worker_min > avail_w
        {
            return Ok(Err(RejectionReason::InsufficientWorkers {
                required: plan.worker_min,
                available: avail_w,
            }));
        }

        let mut active_stack = BTreeSet::new();
        let mut verified_dag = BTreeSet::new();
        if let Some(root_rid) = root_receipt_id {
            active_stack.insert(root_rid);
        }

        let mut components = Vec::with_capacity(plan.component_roles.len());
        let mut max_comp_mem: u64 = if mode == ExecutionPlanMode::SharedRegions {
            plan.shared_regions
                .as_ref()
                .map_or(plan.resource_limits.max_mem_bytes, |sr| {
                    sr.shared_mem_bytes()
                })
        } else {
            0
        };

        for binding in &plan.component_roles {
            let comp = match self.verify_component_receipt_recursive(
                binding.receipt_id,
                binding.role,
                kid,
                host_probe,
                repo_root,
                &mut active_stack,
                &mut verified_dag,
            )? {
                Ok(c) => c,
                Err(reason) => return Ok(Err(reason)),
            };
            max_comp_mem = max_comp_mem.max(comp.target.max_mem_bytes);
            components.push(comp);
        }

        // Enforce aggregate memory bound across the active worker pool (not just per-worker!).
        // Level 3 shared_regions allocates ONE shared backing (1x), not Wx private replicas.
        let effective_workers = match host_workers {
            Some(avail) => avail.clamp(plan.worker_min, plan.worker_max),
            None => plan.worker_min,
        };
        let min_agg_mem = if mode == ExecutionPlanMode::SharedRegions {
            max_comp_mem
        } else {
            max_comp_mem.saturating_mul(plan.worker_min as u64)
        };
        if min_agg_mem > budget.max_aggregate_memory_bytes {
            return Ok(Err(RejectionReason::ParallelBudgetExceeded(format!(
                "minimum aggregate worker memory ({min_agg_mem} bytes for {} workers) exceeds plan max_aggregate_memory_bytes ({})",
                plan.worker_min, budget.max_aggregate_memory_bytes
            ))));
        }
        let eff_agg_mem = if mode == ExecutionPlanMode::SharedRegions {
            max_comp_mem
        } else {
            max_comp_mem.saturating_mul(effective_workers as u64)
        };
        if eff_agg_mem > budget.max_aggregate_memory_bytes {
            return Ok(Err(RejectionReason::ParallelBudgetExceeded(format!(
                "aggregate worker memory ({eff_agg_mem} bytes for {effective_workers} workers) exceeds plan max_aggregate_memory_bytes ({})",
                budget.max_aggregate_memory_bytes
            ))));
        }

        Ok(Ok(components))
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_component_receipt_recursive(
        &self,
        comp_rid: Digest,
        role: ComponentRole,
        kid: CoreKernelId,
        host_probe: Option<&dyn HostCapabilityProbe>,
        repo_root: Option<&Path>,
        active_stack: &mut BTreeSet<Digest>,
        verified_dag: &mut BTreeSet<Digest>,
    ) -> Result<Result<VerifiedComponentReceipt, RejectionReason>, CasError> {
        if active_stack.contains(&comp_rid) {
            return Ok(Err(RejectionReason::ExecutionPlanCycle(comp_rid)));
        }
        let receipt = match self.get_verified_receipt(comp_rid) {
            Ok(r) => r,
            Err(CasError::NotFound { .. }) => {
                return Ok(Err(RejectionReason::MissingComponentReceipt(comp_rid)));
            }
            Err(err) => return Err(err),
        };
        if receipt.body.kind != ReceiptKind::AppAdmission {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: format!(
                    "component receipt kind '{}' is not 'app_admission'",
                    receipt.body.kind.as_str()
                ),
            }));
        }
        if !receipt.body.sandboxed {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: "component receipt was not verified inside sandbox".into(),
            }));
        }
        if receipt.body.kernels_ok < MIN_PARANOID_KERNELS as u64
            || receipt.body.kernels_ok != receipt.body.kernels_total
        {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: format!(
                    "component receipt failed 6-kernel quorum ({}/{})",
                    receipt.body.kernels_ok, receipt.body.kernels_total
                ),
            }));
        }
        if receipt.body.core_kernel_id != kid {
            return Ok(Err(RejectionReason::CoreKernelIdMismatch {
                expected: kid,
                actual: receipt.body.core_kernel_id,
            }));
        }

        self.verify_receipt_canonical_copy(&receipt)?;
        self.verify_receipt_objects(&receipt.body)?;
        match self.verify_receipt_target_cone(&receipt, repo_root, "execution_plan_component") {
            Ok(()) => {}
            Err(CasError::TargetConeIdMismatch {
                expected, actual, ..
            }) => {
                return Ok(Err(RejectionReason::TargetConeIdMismatch {
                    expected,
                    actual,
                }));
            }
            Err(err) => return Err(err),
        }
        match self.verify_receipt_checker_trust(&receipt, Some(kid)) {
            Ok(()) => {}
            Err(CasError::CoreKernelIdMismatch {
                expected, actual, ..
            }) => {
                return Ok(Err(RejectionReason::CoreKernelIdMismatch {
                    expected,
                    actual,
                }));
            }
            Err(CasError::TargetConeIdMismatch {
                expected, actual, ..
            }) => {
                return Ok(Err(RejectionReason::TargetConeIdMismatch {
                    expected,
                    actual,
                }));
            }
            Err(err) => return Err(err),
        }

        let Some(td) = receipt.body.target_descriptor.clone() else {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: "component receipt missing target_descriptor".into(),
            }));
        };
        let Some(tid) = receipt.body.target_id else {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: "component receipt missing target_id".into(),
            }));
        };
        let Some(ep) = receipt.body.execution_plan.clone() else {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: "component receipt missing execution_plan".into(),
            }));
        };
        let Some(epid) = receipt.body.execution_plan_id else {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: "component receipt missing execution_plan_id".into(),
            }));
        };
        if ep.execution_plan_id() != epid {
            return Ok(Err(RejectionReason::SubstitutedExecutionPlan(format!(
                "component receipt {comp_rid} execution_plan_id mismatch"
            ))));
        }
        if let Err(msg) = ep.validate_checked(tid, receipt.body.artifact_sha256, &td) {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: msg,
            }));
        }

        let target_kind = match td.validate_registered_target() {
            Ok(k) => k,
            Err(msg) => return Ok(Err(RejectionReason::UnrecognizedTarget(msg))),
        };
        if matches!(target_kind, RegisteredTargetKind::WasmPrivate)
            && (receipt.body.target_cone_id.is_empty()
                || !has_required_wasm_target_modules(&receipt.body.target_modules))
        {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason: "Wasm component receipt missing required WasmTarget target_cone_id".into(),
            }));
        }
        if matches!(target_kind, RegisteredTargetKind::WasmSimdPrivate)
            && (receipt.body.target_cone_id.is_empty()
                || !has_required_wasm_simd_target_modules(&receipt.body.target_modules))
        {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason:
                    "wasm_simd128 component receipt missing required WasmSimdTarget target_cone_id"
                        .into(),
            }));
        }
        if matches!(
            target_kind,
            RegisteredTargetKind::WasmSharedRegionsScalar
                | RegisteredTargetKind::WasmSharedRegionsSimd
        ) && (receipt.body.target_cone_id.is_empty()
            || !has_required_wasm_shared_regions_target_modules(&receipt.body.target_modules))
        {
            return Ok(Err(RejectionReason::IncompatibleComponentReceipt {
                receipt_id: comp_rid,
                reason:
                    "wasm_shared_regions component receipt missing required WasmSharedRegionsTarget target_cone_id"
                        .into(),
            }));
        }

        if let Some(probe) = host_probe
            && let Err(msg) = probe.check_candidate(&td, &ep, &receipt.body)
        {
            return Ok(Err(RejectionReason::HostCapabilityRejected(format!(
                "component receipt {comp_rid}: {msg}"
            ))));
        }

        if !verified_dag.contains(&comp_rid) {
            active_stack.insert(comp_rid);
            for sub in &ep.component_roles {
                if let Err(reason) = self.verify_component_receipt_recursive(
                    sub.receipt_id,
                    sub.role,
                    kid,
                    host_probe,
                    repo_root,
                    active_stack,
                    verified_dag,
                )? {
                    active_stack.remove(&comp_rid);
                    return Ok(Err(reason));
                }
            }
            active_stack.remove(&comp_rid);
            verified_dag.insert(comp_rid);
        }

        let artifact_bytes = self.get_verified_object(receipt.body.artifact_sha256)?;
        if artifact_bytes.len() as u64 != receipt.body.artifact_len {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(comp_rid),
                reason: format!(
                    "component artifact byte length ({}) != receipt artifact_len ({})",
                    artifact_bytes.len(),
                    receipt.body.artifact_len
                ),
            });
        }
        let payload = match target_kind {
            RegisteredTargetKind::Rv64(_) => {
                let (profile, words) =
                    td.decode_rv64_artifact(&artifact_bytes).map_err(|reason| {
                        CasError::CorruptReceipt {
                            path: self.receipt_path(comp_rid),
                            reason,
                        }
                    })?;
                VerifiedPayload::Rv64 { profile, words }
            }
            RegisteredTargetKind::WasmPrivate
            | RegisteredTargetKind::WasmSimdPrivate
            | RegisteredTargetKind::WasmSharedRegionsScalar
            | RegisteredTargetKind::WasmSharedRegionsSimd => {
                let _ = td
                    .validate_raw_artifact(&artifact_bytes)
                    .map_err(|reason| CasError::CorruptReceipt {
                        path: self.receipt_path(comp_rid),
                        reason,
                    })?;
                VerifiedPayload::Wasm {
                    raw_bytes: artifact_bytes.clone(),
                }
            }
        };

        Ok(Ok(VerifiedComponentReceipt {
            role,
            receipt,
            target: td,
            execution_plan: ep,
            artifact_bytes,
            payload,
        }))
    }
}

/// Cryptographically verified component receipt belonging to a composite parallel plan DAG.
#[derive(Debug, Clone)]
pub struct VerifiedComponentReceipt {
    pub role: ComponentRole,
    pub receipt: AdmissionReceipt,
    pub target: TargetDescriptor,
    pub execution_plan: ExecutionPlanDescriptor,
    pub artifact_bytes: Vec<u8>,
    pub payload: VerifiedPayload,
}

struct VerifiedCandidateLoad {
    receipt: AdmissionReceipt,
    target: TargetDescriptor,
    execution_plan: ExecutionPlanDescriptor,
    artifact_bytes: Vec<u8>,
    payload: VerifiedPayload,
}
