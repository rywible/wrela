//! Pure-verified crash-safe Content-Addressed Store (`.cas/`) with OS advisory locking,
//! atomic fsync+rename writes, hash-linked `InstallRecord` lineage, `RecoveryRequired`
//! fail-closed guard, and streaming zstd export integrity verification.

mod records;
pub use self::records::*;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, RwLock, RwLockReadGuard, RwLockWriteGuard};
use std::thread;
use std::time::{Duration, Instant};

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

pub fn is_zstd_bytes(bytes: &[u8]) -> bool { bytes.len() >= 4 && bytes[..4] == ZSTD_MAGIC }

pub fn find_zstd_bin() -> Result<PathBuf, String> {
    if let Some(pv) = env::var_os("PATH") && let Some(p) = env::split_paths(&pv).map(|d| d.join("zstd")).find(|p| p.is_file()) {
        return Ok(p);
    }
    for fb in ["/usr/bin/zstd", "/bin/zstd", "/usr/local/bin/zstd"] {
        if Path::new(fb).is_file() { return Ok(PathBuf::from(fb)); }
    }
    Err("could not locate `zstd` on PATH or at /usr/bin/zstd".into())
}

fn run_zstd_pipe(args: &[&str], input: &[u8], max_out: usize) -> Result<Vec<u8>, String> {
    let mut child = Command::new(find_zstd_bin()?).env_clear().args(args)
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()
        .map_err(|e| format!("failed to spawn zstd: {e}"))?;
    let (mut sin, mut sout, serr) = (child.stdin.take().unwrap(), child.stdout.take().unwrap(), child.stderr.take().unwrap());
    let (lim, abort) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicBool::new(false)));
    let (wr, or, er, sr) = thread::scope(|s| {
        let ab = Arc::clone(&abort);
        let w = s.spawn(move || -> std::io::Result<()> {
            let mut off = 0;
            while off < input.len() && !ab.load(Ordering::Relaxed) {
                match sin.write(&input[off..(off + 65536).min(input.len())]) {
                    Ok(0) => return Err(std::io::Error::new(std::io::ErrorKind::WriteZero, "short write")),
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
                        if buf.len().saturating_add(n) > max_out { lo.store(true, Ordering::Release); ao.store(true, Ordering::Release); return Ok(buf); }
                        buf.extend_from_slice(&ch[..n]);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            Ok(buf)
        });
        let e = s.spawn(move || { let mut b = Vec::new(); let _ = serr.take(65536).read_to_end(&mut b); b });
        let start = Instant::now();
        let st = loop {
            if lim.load(Ordering::Acquire) { let _ = child.kill(); let _ = child.wait(); break Err("zstd output exceeded cap".into()); }
            match child.try_wait() {
                Ok(Some(st)) => break Ok(st),
                Ok(None) if start.elapsed() >= DEFAULT_ZSTD_TIMEOUT => { abort.store(true, Ordering::Release); let _ = child.kill(); let _ = child.wait(); break Err("zstd timed out".into()); }
                Ok(None) => thread::sleep(Duration::from_millis(2)),
                Err(err) => { abort.store(true, Ordering::Release); let _ = child.kill(); let _ = child.wait(); break Err(err.to_string()); }
            }
        };
        (w.join().unwrap_or(Ok(())), o.join().unwrap_or(Ok(Vec::new())), e.join().unwrap_or_default(), st)
    });
    if lim.load(Ordering::Acquire) { return Err("zstd output exceeded cap".into()); }
    let st = sr?;
    if !st.success() { return Err(format!("zstd failed ({:?}): {}", st.code(), String::from_utf8_lossy(&er).trim())); }
    if let Err(err) = wr && err.kind() != std::io::ErrorKind::BrokenPipe { return Err(format!("zstd write failed: {err}")); }
    or.map_err(|e| format!("zstd read failed: {e}"))
}

pub fn zstd_compress(raw: &[u8]) -> Result<Vec<u8>, String> { run_zstd_pipe(&["-q", "-3", "-c"], raw, MAX_ZSTD_OUTPUT_BYTES) }
pub fn zstd_decompress(compressed: &[u8]) -> Result<Vec<u8>, String> { run_zstd_pipe(&["-q", "-d", "-c"], compressed, MAX_ZSTD_OUTPUT_BYTES) }
pub fn maybe_decompress_zstd(bytes: &[u8]) -> Result<Vec<u8>, String> { if is_zstd_bytes(bytes) { zstd_decompress(bytes) } else { Ok(bytes.to_vec()) } }

pub fn canonicalize_with_existing_ancestor(path: &Path) -> Result<PathBuf, String> {
    let abs = if path.is_absolute() { path.to_path_buf() } else { env::current_dir().map_err(|e| e.to_string())?.join(path) };
    let (mut existing, mut tail) = (abs.as_path(), Vec::new());
    while !existing.exists() {
        if let Ok(m) = fs::symlink_metadata(existing) && m.file_type().is_symlink() { return Err(format!("refusing dangling symlink at {}", existing.display())); }
        let Some(parent) = existing.parent() else { break; };
        if let Some(c) = existing.components().next_back() { tail.push(c); }
        existing = parent;
    }
    let mut res = if existing.exists() { fs::canonicalize(existing).map_err(|e| e.to_string())? } else { existing.to_path_buf() };
    for c in tail.into_iter().rev() {
        match c { Component::Normal(s) => res.push(s), Component::ParentDir => { res.pop(); } _ => {} }
    }
    Ok(res)
}

pub fn reject_path_overlapping_cas(path: &Path, label: &str, cas_root: &Path, is_directory: bool) -> Result<PathBuf, String> {
    let (cp, cc) = (canonicalize_with_existing_ancestor(path)?, canonicalize_with_existing_ancestor(cas_root)?);
    if cp == cc || cp.starts_with(&cc) || (is_directory && cc.starts_with(&cp)) {
        return Err(format!("refusing {label} '{}' overlapping pure-verified CAS '{}'", path.display(), cas_root.display()));
    }
    Ok(cp)
}

pub struct CasLockGuard { file: Option<File>, _r: Option<RwLockReadGuard<'static, ()>>, _w: Option<RwLockWriteGuard<'static, ()>> }
impl Drop for CasLockGuard { fn drop(&mut self) { if let Some(ref f) = self.file { let _ = f.unlock(); } } }

pub fn sync_dir(dir: &Path) -> Result<(), CasError> {
    File::open(dir).and_then(|d| d.sync_all()).map_err(|e| CasError::Io { path: dir.to_path_buf(), message: e.to_string() })
}

pub fn atomic_write(path: &Path, bytes: &[u8]) -> Result<(), CasError> {
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        Some(_) => Path::new("."),
        None => return Err(CasError::Io { path: path.to_path_buf(), message: "no parent dir".into() }),
    };
    fs::create_dir_all(parent).map_err(|e| CasError::Io { path: parent.to_path_buf(), message: e.to_string() })?;
    let fname = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_else(|| "blob".into());
    let tmp = parent.join(format!("{fname}.{}.{}.tmp", std::process::id(), ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed)));
    let wr = OpenOptions::new().create_new(true).write(true).open(&tmp)
        .and_then(|mut f| { f.write_all(bytes)?; f.sync_all() })
        .map_err(|e| CasError::Io { path: tmp.clone(), message: e.to_string() });
    if let Err(err) = wr { let _ = fs::remove_file(&tmp); return Err(err); }
    fs::rename(&tmp, path).map_err(|e| { let _ = fs::remove_file(&tmp); CasError::Io { path: path.to_path_buf(), message: e.to_string() } })?;
    sync_dir(parent)
}

#[derive(Debug, Clone)]
pub struct CasStore { root: PathBuf }

impl CasStore {
    pub fn new(root: impl Into<PathBuf>) -> Self { Self { root: root.into() } }
    pub fn root(&self) -> &Path { &self.root }
    pub fn lock_path(&self) -> PathBuf { self.root.join("lock") }
    pub fn objects_dir(&self) -> PathBuf { self.root.join("objects") }
    pub fn receipts_dir(&self) -> PathBuf { self.root.join("receipts") }
    pub fn heads_dir(&self) -> PathBuf { self.root.join("heads") }
    pub fn head_path(&self, slot: &HeadSlot) -> PathBuf { self.heads_dir().join(slot.rel_path()) }
    pub fn object_path(&self, d: Digest) -> PathBuf { self.objects_dir().join(d.to_hex()) }
    pub fn receipt_path(&self, id: Digest) -> PathBuf { self.receipts_dir().join(format!("{}.json", id.to_hex())) }

    pub fn ensure_verified_layout(&self) -> Result<(), CasError> {
        for d in [self.objects_dir(), self.receipts_dir(), self.heads_dir().join("app"), self.heads_dir().join("archive"), self.heads_dir().join("refutation"), self.heads_dir().join("lift"), self.heads_dir().join("checker")] {
            fs::create_dir_all(&d).map_err(|e| CasError::Io { path: d, message: e.to_string() })?;
        }
        Ok(())
    }

    pub fn lock_exclusive(&self) -> Result<CasLockGuard, CasError> {
        fs::create_dir_all(&self.root).map_err(|e| CasError::Io { path: self.root.clone(), message: e.to_string() })?;
        let w = cas_rwlock_stripe(&self.root).write().unwrap_or_else(|p| p.into_inner());
        let lp = self.lock_path();
        let file = OpenOptions::new().create(true).read(true).write(true).truncate(false).open(&lp)
            .map_err(|e| CasError::Io { path: lp.clone(), message: e.to_string() })?;
        file.lock().map_err(|e| CasError::Io { path: lp, message: e.to_string() })?;
        Ok(CasLockGuard { file: Some(file), _r: None, _w: Some(w) })
    }

    pub fn lock_shared(&self) -> Result<Option<CasLockGuard>, CasError> {
        let r = cas_rwlock_stripe(&self.root).read().unwrap_or_else(|p| p.into_inner());
        let lp = self.lock_path();
        let file = match OpenOptions::new().read(true).open(&lp) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(CasError::Io { path: lp, message: e.to_string() }),
        };
        file.lock_shared().map_err(|e| CasError::Io { path: lp, message: e.to_string() })?;
        Ok(Some(CasLockGuard { file: Some(file), _r: Some(r), _w: None }))
    }

    pub fn encode_export_for_storage(raw: &[u8]) -> Result<Vec<u8>, CasError> {
        if is_zstd_bytes(raw) { Ok(raw.to_vec()) } else { zstd_compress(raw).map_err(CasError::InvalidInput) }
    }
    pub fn uncompressed_export_digest(bytes: &[u8]) -> Result<Digest, CasError> {
        if is_zstd_bytes(bytes) { Ok(sha256(&zstd_decompress(bytes).map_err(CasError::InvalidInput)?)) } else { Ok(sha256(bytes)) }
    }

    pub fn put_verified_object(&self, bytes: &[u8]) -> Result<Digest, CasError> {
        let d = sha256(bytes);
        let p = self.object_path(d);
        if p.exists() {
            let actual = sha256(&fs::read(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?);
            if actual != d { return Err(CasError::CorruptObject { expected: d, actual, path: p }); }
            return Ok(d);
        }
        atomic_write(&p, bytes)?; Ok(d)
    }

    pub fn put_verified_export_object(&self, bytes: &[u8]) -> Result<(Digest, Vec<u8>), CasError> {
        let (raw, stored) = if is_zstd_bytes(bytes) { (zstd_decompress(bytes).map_err(CasError::InvalidInput)?, bytes.to_vec()) }
            else { (bytes.to_vec(), Self::encode_export_for_storage(bytes)?) };
        let rd = sha256(&raw);
        let p = self.object_path(rd);
        if p.exists() { self.verify_export_object_integrity(rd)?; return Ok((rd, stored)); }
        atomic_write(&p, &stored)?; Ok((rd, stored))
    }

    pub fn get_verified_object(&self, d: Digest) -> Result<Vec<u8>, CasError> {
        let p = self.object_path(d);
        if !p.is_file() { return Err(CasError::NotFound { what: format!("verified object {d}") }); }
        let bytes = fs::read(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?;
        let actual = sha256(&bytes);
        if actual != d { return Err(CasError::CorruptObject { expected: d, actual, path: p }); }
        Ok(bytes)
    }

    pub fn get_verified_export_object(&self, expected: Digest) -> Result<Vec<u8>, CasError> {
        let p = self.object_path(expected);
        if !p.is_file() { return Err(CasError::NotFound { what: format!("verified export {expected}") }); }
        if fs::metadata(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?.len() > MAX_ZSTD_OUTPUT_BYTES as u64 {
            return Err(CasError::CorruptRecord { digest: expected, reason: "export exceeds cap".into() });
        }
        let disk = fs::read(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?;
        let raw = if is_zstd_bytes(&disk) { zstd_decompress(&disk).map_err(|_| CasError::CorruptObject { expected, actual: sha256(&disk), path: p.clone() })? } else { disk };
        let actual = sha256(&raw);
        if actual != expected { return Err(CasError::CorruptObject { expected, actual, path: p }); }
        Ok(raw)
    }

    pub fn verify_export_object_integrity(&self, expected: Digest) -> Result<(), CasError> {
        let p = self.object_path(expected);
        let meta = match fs::symlink_metadata(&p) {
            Ok(m) if m.file_type().is_file() => m,
            Ok(_) => return Err(CasError::NotFound { what: format!("verified export {expected}") }),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Err(CasError::NotFound { what: format!("verified export {expected}") }),
            Err(e) => return Err(CasError::Io { path: p, message: e.to_string() }),
        };
        if meta.len() > MAX_ZSTD_OUTPUT_BYTES as u64 { return Err(CasError::CorruptRecord { digest: expected, reason: "export exceeds cap".into() }); }
        let mut f = File::open(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?;
        let (mut head, mut hlen) = ([0u8; 65536], 0usize);
        while hlen < 4 {
            match f.read(&mut head[hlen..]) {
                Ok(0) => break, Ok(n) => hlen += n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(CasError::Io { path: p, message: e.to_string() }),
            }
        }
        let actual = if is_zstd_bytes(&head[..hlen]) {
            f.seek(SeekFrom::Start(0)).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?;
            let bin = find_zstd_bin().map_err(|m| CasError::Io { path: p.clone(), message: m })?;
            let mut child = Command::new(&bin).env_clear().args(["-q", "-d", "-c"]).stdin(Stdio::from(f))
                .stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?;
            let (mut op, mut ep) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
            let lim = AtomicBool::new(false);
            let (hr, ok) = thread::scope(|s| {
                let lr = &lim;
                let r = s.spawn(move || -> std::io::Result<Digest> {
                    let (mut h, mut buf, mut tot) = (Hasher::new(), [0u8; 65536], 0usize);
                    loop {
                        match op.read(&mut buf) {
                            Ok(0) => break,
                            Ok(n) => { tot = tot.saturating_add(n); if tot > MAX_ZSTD_OUTPUT_BYTES { lr.store(true, Ordering::Release); return Ok(h.finalize()); } h.update(&buf[..n]); }
                            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                            Err(e) => return Err(e),
                        }
                    }
                    Ok(h.finalize())
                });
                let d = s.spawn(move || { let mut b = [0u8; 4096]; while let Ok(n) = ep.read(&mut b) { if n == 0 { break; } } });
                let start = Instant::now();
                let ok = loop {
                    if lim.load(Ordering::Acquire) { let _ = child.kill(); let _ = child.wait(); break false; }
                    match child.try_wait() {
                        Ok(Some(st)) => break st.success(),
                        Ok(None) if start.elapsed() >= DEFAULT_ZSTD_TIMEOUT => { let _ = child.kill(); let _ = child.wait(); break false; }
                        Ok(None) => thread::sleep(Duration::from_millis(2)),
                        Err(_) => { let _ = child.kill(); let _ = child.wait(); break false; }
                    }
                };
                let _ = d.join();
                (r.join().unwrap_or_else(|_| Err(std::io::Error::other("zstd reader panicked"))), ok)
            });
            if lim.load(Ordering::Acquire) || !ok {
                let act = fs::read(&p).map(|b| sha256(&b)).unwrap_or_else(|_| sha256(b""));
                return Err(CasError::CorruptObject { expected, actual: act, path: p });
            }
            hr.map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?
        } else {
            let (mut h, mut tot) = (Hasher::new(), hlen);
            h.update(&head[..hlen]);
            loop {
                match f.read(&mut head) {
                    Ok(0) => break,
                    Ok(n) => { tot = tot.saturating_add(n); if tot > MAX_ZSTD_OUTPUT_BYTES { return Err(CasError::CorruptRecord { digest: expected, reason: "export exceeds cap".into() }); } h.update(&head[..n]); }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(CasError::Io { path: p, message: e.to_string() }),
                }
            }
            h.finalize()
        };
        if actual != expected { return Err(CasError::CorruptObject { expected, actual, path: p }); }
        Ok(())
    }

    fn put_verified_export_with_digest(&self, bytes: &[u8], known_raw: Option<Digest>) -> Result<Digest, CasError> {
        let (rd, stored) = if is_zstd_bytes(bytes) {
            (sha256(&zstd_decompress(bytes).map_err(CasError::InvalidInput)?), bytes.to_vec())
        } else {
            (known_raw.unwrap_or_else(|| sha256(bytes)), Self::encode_export_for_storage(bytes)?)
        };
        let p = self.object_path(rd);
        if p.exists() { self.verify_export_object_integrity(rd)?; return Ok(rd); }
        atomic_write(&p, &stored)?; Ok(rd)
    }

    fn put_admission_blobs(&self, exports: &[Digest], blobs: &[&[u8]]) -> Result<(), CasError> {
        if blobs.len() <= 1 {
            for &b in blobs {
                if is_zstd_bytes(b) { let _ = self.put_verified_export_with_digest(b, None)?; }
                else {
                    let d = sha256(b);
                    if exports.contains(&d) { let _ = self.put_verified_export_with_digest(b, Some(d))?; }
                    else { let p = self.object_path(d); if p.exists() { let _ = self.get_verified_object(d)?; } else { atomic_write(&p, b)?; } }
                }
            }
            return Ok(());
        }
        thread::scope(|s| {
            let hs: Vec<_> = blobs.iter().map(|&b| s.spawn(move || -> Result<(), CasError> {
                if is_zstd_bytes(b) { let _ = self.put_verified_export_with_digest(b, None)?; }
                else {
                    let d = sha256(b);
                    if exports.contains(&d) { let _ = self.put_verified_export_with_digest(b, Some(d))?; }
                    else { let p = self.object_path(d); if p.exists() { let _ = self.get_verified_object(d)?; } else { atomic_write(&p, b)?; } }
                }
                Ok(())
            })).collect();
            for h in hs { h.join().map_err(|_| CasError::InvalidInput("blob writer panicked".into()))??; }
            Ok(())
        })
    }

    pub fn verify_receipt_objects(&self, body: &ReceiptBody) -> Result<(), CasError> {
        for obj in body.non_export_object_digests() { let _ = self.get_verified_object(obj)?; }
        let exports = body.export_object_digests();
        match exports.as_slice() {
            [] => Ok(()),
            [only] => self.verify_export_object_integrity(*only),
            many => thread::scope(|s| {
                let hs: Vec<_> = many.iter().map(|&e| s.spawn(move || self.verify_export_object_integrity(e))).collect();
                for h in hs { h.join().map_err(|_| CasError::InvalidInput("export verifier panicked".into()))??; }
                Ok(())
            }),
        }
    }

    pub fn verify_receipt_target_cone(&self, r: &AdmissionReceipt, repo_root: Option<&Path>, ctx: &str) -> Result<(), CasError> {
        r.body.validate_target_cone_fields().map_err(|reason| CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason })?;
        if r.body.target_cone_id.is_empty() { return Ok(()); }
        let root = repo_root.ok_or_else(|| CasError::InvalidInput(format!("cannot verify target_cone_id ({ctx}) without repo_root")))?;
        let live = target_cone_identity_digest(root, &r.body.target_modules).map_err(|e| CasError::InvalidInput(e.to_string()))?;
        if live != r.body.target_cone_id {
            return Err(CasError::TargetConeIdMismatch { expected: live, actual: r.body.target_cone_id, target_modules: r.body.target_modules.clone(), context: ctx.into() });
        }
        Ok(())
    }

    pub fn verify_receipt_canonical_copy(&self, r: &AdmissionReceipt) -> Result<(), CasError> {
        if self.get_verified_object(r.receipt_id)? != r.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason: "objects/ copy diverges from receipts/".into() });
        }
        Ok(())
    }

    pub fn get_verified_json_object(&self, d: Digest) -> Result<JsonValue, CasError> {
        let bytes = self.get_verified_object(d)?;
        let text = std::str::from_utf8(&bytes).map_err(|e| CasError::CorruptRecord { digest: d, reason: e.to_string() })?;
        parse_json(text).map_err(|e| CasError::CorruptRecord { digest: d, reason: e.to_string() })
    }

    pub fn put_verified_receipt(&self, r: &AdmissionReceipt) -> Result<Digest, CasError> {
        r.body.validate_target_cone_fields().map_err(CasError::InvalidInput)?;
        let canon = r.body.canonical_json_bytes();
        let id = sha256(&canon);
        if id != r.receipt_id { return Err(CasError::InvalidInput(format!("receipt_id mismatch: {} vs {id}", r.receipt_id))); }
        self.put_verified_object(&canon)?;
        let p = self.receipt_path(id);
        if !p.exists() { atomic_write(&p, r.to_json().to_pretty_string().as_bytes())?; } else { let _ = self.get_verified_receipt(id)?; }
        Ok(id)
    }

    pub fn get_verified_receipt(&self, id: Digest) -> Result<AdmissionReceipt, CasError> {
        let p = self.receipt_path(id);
        if !p.is_file() { return Err(CasError::NotFound { what: format!("verified receipt {id}") }); }
        AdmissionReceipt::parse_and_verify(id, &fs::read(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?, &p)
    }

    pub fn list_verified_receipts(&self) -> Result<Vec<AdmissionReceipt>, CasError> { let _l = self.lock_shared()?; self.list_verified_receipts_unlocked() }
    pub fn list_verified_receipts_with_lock(&self, _l: &CasLockGuard) -> Result<Vec<AdmissionReceipt>, CasError> { self.list_verified_receipts_unlocked() }

    fn list_verified_receipts_unlocked(&self) -> Result<Vec<AdmissionReceipt>, CasError> {
        let dir = self.receipts_dir();
        if !dir.is_dir() { return Ok(Vec::new()); }
        let mut files: Vec<(String, PathBuf)> = fs::read_dir(&dir).map_err(|e| CasError::Io { path: dir.clone(), message: e.to_string() })?
            .filter_map(Result::ok).filter(|e| e.path().is_file()).map(|e| (e.file_name().to_string_lossy().into_owned(), e.path()))
            .filter(|(n, _)| !n.ends_with(".tmp")).collect();
        files.sort_by(|a, b| a.0.cmp(&b.0));
        files.into_iter().map(|(n, p)| {
            let hex = n.strip_suffix(".json").ok_or_else(|| CasError::CorruptReceipt { path: p.clone(), reason: format!("unexpected file '{n}'") })?;
            let id = Digest::from_hex(hex).map_err(|e| CasError::CorruptReceipt { path: p.clone(), reason: e.to_string() })?;
            AdmissionReceipt::parse_and_verify(id, &fs::read(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?, &p)
        }).collect()
    }

    pub fn read_head(&self, slot: &HeadSlot) -> Result<Option<ChecksummedHead>, CasError> {
        let p = self.head_path(slot);
        if !p.is_file() { return Ok(None); }
        Ok(Some(ChecksummedHead::parse_and_verify(&slot.canonical_slot_key(), &fs::read(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?, &p)?))
    }

    fn write_install_head_locked(&self, slot: &HeadSlot, target: Digest, prev: Option<Digest>, kid: CoreKernelId, cone: TargetConeId, reason: impl Into<String>) -> Result<Digest, CasError> {
        self.ensure_verified_layout()?;
        let rec = InstallRecord { schema_version: 2, kind: slot.kind(), slot: slot.canonical_slot_key(), target_digest: target, prev_record_digest: prev, core_kernel_id: kid, target_cone_id: cone, reason: reason.into() };
        let rd = self.put_verified_object(&rec.to_json().to_canonical_string().into_bytes())?;
        atomic_write(&self.head_path(slot), ChecksummedHead::new(&slot.canonical_slot_key(), rd).to_json().to_pretty_string().as_bytes())?;
        Ok(rd)
    }

    pub fn verify_install_chain(&self, slot: &HeadSlot, head_rd: Digest) -> Result<Vec<(Digest, InstallRecord)>, CasError> {
        let (es, ek) = (slot.canonical_slot_key(), slot.kind());
        let (mut chain, mut vis, mut cur) = (Vec::new(), BTreeSet::new(), Some(head_rd));
        while let Some(d) = cur {
            if !vis.insert(d) { return Err(CasError::CorruptRecord { digest: d, reason: "cycle in InstallRecord chain".into() }); }
            let rec = InstallRecord::from_json(&self.get_verified_json_object(d)?).map_err(|reason| CasError::CorruptRecord { digest: d, reason })?;
            if rec.slot != es || rec.kind != ek { return Err(CasError::CorruptRecord { digest: d, reason: format!("slot/kind mismatch: expected {es}/{}, got {}/{}", ek.as_str(), rec.slot, rec.kind.as_str()) }); }
            cur = rec.prev_record_digest; chain.push((d, rec));
        }
        Ok(chain)
    }

    pub fn list_verified_heads(&self) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> { let _l = self.lock_shared()?; self.list_verified_heads_unlocked() }
    pub fn list_verified_heads_with_lock(&self, _l: &CasLockGuard) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> { self.list_verified_heads_unlocked() }

    fn list_verified_heads_unlocked(&self) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> {
        let (mut out, hd) = (Vec::new(), self.heads_dir());
        if !hd.is_dir() { return Ok(out); }
        for sub in ["app", "archive", "refutation", "lift", "checker"] {
            let p = hd.join(sub);
            if !p.is_dir() { continue; }
            let mut names: Vec<String> = fs::read_dir(&p).map_err(|e| CasError::Io { path: p.clone(), message: e.to_string() })?
                .filter_map(Result::ok).filter(|e| e.path().is_file()).map(|e| e.file_name().to_string_lossy().into_owned()).filter(|n| !n.ends_with(".tmp")).collect();
            names.sort();
            for n in names {
                let slot = HeadSlot::parse_slot_key(&format!("{sub}/{n}")).map_err(|_| CasError::CorruptHead { path: p.join(&n), reason: format!("invalid head filename '{n}'") })?;
                if let Some(h) = self.read_head(&slot)? { out.push((slot, h)); }
            }
        }
        for s in [HeadSlot::Compiler, HeadSlot::Stdlib] { if let Some(h) = self.read_head(&s)? { out.push((s, h)); } }
        Ok(out)
    }

    pub fn check_recovery_invariant(&self) -> Result<(), CasError> { let _l = self.lock_shared()?; self.check_recovery_invariant_unlocked() }
    pub fn check_recovery_invariant_with_lock(&self, _l: &CasLockGuard) -> Result<(), CasError> { self.check_recovery_invariant_unlocked() }

    fn check_recovery_invariant_unlocked(&self) -> Result<(), CasError> {
        type MissingMap = BTreeMap<BehaviorId, Vec<Digest>>;
        let (mut m_app, mut m_arch, mut m_ref, mut m_lift) = (MissingMap::new(), MissingMap::new(), MissingMap::new(), MissingMap::new());
        let (mut m_chk, mut m_cmp, mut m_std) = (Vec::new(), Vec::new(), Vec::new());
        for r in &self.list_verified_receipts_unlocked()? {
            let bid_err = || CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason: "missing behavior_id".into() };
            match r.body.kind {
                ReceiptKind::AppAdmission => {
                    let b = r.body.behavior_id.ok_or_else(bid_err)?;
                    if !self.head_path(&HeadSlot::App(b)).is_file() { m_app.entry(b).or_default().push(r.receipt_id); }
                    if !self.head_path(&HeadSlot::Archive(b)).is_file() { m_arch.entry(b).or_default().push(r.receipt_id); }
                }
                ReceiptKind::RefutationAdmission => { let b = r.body.behavior_id.ok_or_else(bid_err)?; if !self.head_path(&HeadSlot::Refutation(b)).is_file() { m_ref.entry(b).or_default().push(r.receipt_id); } }
                ReceiptKind::LiftAdmission => { let b = r.body.behavior_id.ok_or_else(bid_err)?; if !self.head_path(&HeadSlot::Lift(b)).is_file() { m_lift.entry(b).or_default().push(r.receipt_id); } }
                ReceiptKind::CheckerAdmission => if !self.head_path(&HeadSlot::Checker(r.body.bin_digest)).is_file() { m_chk.push(r.receipt_id); },
                ReceiptKind::CompilerAdmission => if !self.head_path(&HeadSlot::Compiler).is_file() { m_cmp.push(r.receipt_id); },
                ReceiptKind::StdlibAdmission => if !self.head_path(&HeadSlot::Stdlib).is_file() { m_std.push(r.receipt_id); },
            }
        }
        for (slot, _) in &self.list_verified_heads_unlocked()? {
            if let HeadSlot::App(b) = slot && !self.head_path(&HeadSlot::Archive(*b)).is_file() { m_arch.entry(*b).or_default(); }
        }
        for (map, msg) in [(m_app, "missing app head"), (m_arch, "missing archive head"), (m_ref, "missing refutation head"), (m_lift, "missing lift head")] {
            if let Some((b, o)) = map.into_iter().next() { return Err(CasError::RecoveryRequired { reason: msg.into(), behavior_id: Some(b), orphan_receipts: o }); }
        }
        for (v, msg) in [(m_chk, "missing checker head"), (m_cmp, "missing compiler head"), (m_std, "missing stdlib head")] {
            if !v.is_empty() { return Err(CasError::RecoveryRequired { reason: msg.into(), behavior_id: None, orphan_receipts: v }); }
        }
        Ok(())
    }

    pub fn check_slot_not_orphaned_with_lock(&self, _l: Option<&CasLockGuard>, slot: &HeadSlot, kind: ReceiptKind, pred: impl Fn(&AdmissionReceipt) -> bool, bid: Option<BehaviorId>) -> Result<(), CasError> {
        self.check_slot_not_orphaned(slot, kind, pred, bid)
    }

    fn check_slot_not_orphaned(&self, slot: &HeadSlot, kind: ReceiptKind, pred: impl Fn(&AdmissionReceipt) -> bool, bid: Option<BehaviorId>) -> Result<(), CasError> {
        if self.head_path(slot).is_file() { return Ok(()); }
        let orphans: Vec<Digest> = self.list_verified_receipts_unlocked()?.into_iter().filter(|r| r.body.kind == kind && pred(r)).map(|r| r.receipt_id).collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired { reason: format!("missing head .cas/heads/{}", slot.canonical_slot_key()), behavior_id: bid, orphan_receipts: orphans });
        }
        Ok(())
    }

    fn check_app_head_not_orphaned(&self, bid: BehaviorId) -> Result<(), CasError> {
        let (a, ar) = (self.head_path(&HeadSlot::App(bid)).is_file(), self.head_path(&HeadSlot::Archive(bid)).is_file());
        if a && ar { return Ok(()); }
        if a && !ar {
            let o = self.list_verified_receipts_unlocked()?.into_iter().filter(|r| r.body.kind == ReceiptKind::AppAdmission && r.body.behavior_id == Some(bid)).map(|r| r.receipt_id).collect();
            return Err(CasError::RecoveryRequired { reason: "archive head missing while app head exists".into(), behavior_id: Some(bid), orphan_receipts: o });
        }
        self.check_slot_not_orphaned(&HeadSlot::App(bid), ReceiptKind::AppAdmission, |r| r.body.behavior_id == Some(bid), Some(bid))
    }

    fn verify_quorum(&self, r: &AdmissionReceipt) -> Result<(), CasError> {
        if !r.body.sandboxed || r.body.kernels_total < MIN_PARANOID_KERNELS as u64 || r.body.kernels_ok != r.body.kernels_total {
            return Err(CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason: format!("quorum/sandbox failure ({}/{}, sandboxed={})", r.body.kernels_ok, r.body.kernels_total, r.body.sandboxed) });
        }
        Ok(())
    }

    pub fn verify_receipt_checker_trust(&self, r: &AdmissionReceipt, expected_kid: Option<CoreKernelId>) -> Result<(), CasError> {
        r.body.validate_target_cone_fields().map_err(|reason| CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason })?;
        self.verify_quorum(r)?;
        let mk = |reason: String| CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason };
        match r.body.checker_mode.as_str() {
            "root" => Ok(()),
            s if s.starts_with("k1:") => {
                if r.body.kind != ReceiptKind::AppAdmission { return Err(mk("k1 checker_mode only valid for AppAdmission".into())); }
                let k1 = Digest::from_hex(&s[3..]).map_err(|e| mk(e.to_string()))?;
                if self.verify_checker_head_unlocked(k1, expected_kid.unwrap_or(r.body.core_kernel_id))?.body.checker_mode != "root" {
                    return Err(mk("K1 checker must be rooted in 'root'".into()));
                }
                Ok(())
            }
            s if s.starts_with("compiler:") => {
                if r.body.kind != ReceiptKind::AppAdmission { return Err(mk("compiler checker_mode only valid for AppAdmission".into())); }
                let cmp = Digest::from_hex(&s[9..]).map_err(|e| mk(e.to_string()))?;
                if self.verify_compiler_in_lineage_unlocked(cmp, expected_kid.unwrap_or(r.body.core_kernel_id))?.body.checker_mode != "root" {
                    return Err(mk("Stage-2 compiler must be rooted in 'root'".into()));
                }
                Ok(())
            }
            o => Err(mk(format!("unrecognized checker_mode '{o}'"))),
        }
    }

    pub fn verify_root_stage2_receipt(&self, r: &AdmissionReceipt, kind: ReceiptKind, expected_kid: Option<CoreKernelId>, ctx: &str) -> Result<(Vec<u8>, Vec<u32>), CasError> {
        self.verify_receipt_canonical_copy(r)?;
        let mk = |reason: String| CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason };
        if r.body.kind != kind || r.body.checker_mode != "root" || r.body.challenge_export_digest.is_none() || r.body.proof_export_digest.is_none() {
            return Err(mk(format!("invalid {ctx}")));
        }
        if let Some(exp) = expected_kid && r.body.core_kernel_id != exp {
            return Err(CasError::CoreKernelIdMismatch { expected: exp, actual: r.body.core_kernel_id, context: ctx.into() });
        }
        if !r.body.target_cone_id.is_empty() {
            return Err(CasError::TargetConeIdMismatch { expected: TargetConeId::empty(), actual: r.body.target_cone_id, target_modules: r.body.target_modules.clone(), context: ctx.into() });
        }
        self.verify_quorum(r)?;
        self.verify_receipt_objects(&r.body)?;
        let bin = self.get_verified_object(r.body.bin_digest)?;
        let words = decode_program_bytes(&bin).map_err(|e| CasError::InvalidInput(format!("corrupt {ctx} binary: {e}")))?;
        Ok((bin, words))
    }

    fn read_archive_unlocked(&self, bid: BehaviorId) -> Result<Option<(Digest, MapElitesArchive)>, CasError> {
        let slot = HeadSlot::Archive(bid);
        let Some(h) = self.read_head(&slot)? else { return Ok(None); };
        let t = self.verify_install_chain(&slot, h.record_digest)?[0].1.target_digest;
        Ok(Some((h.record_digest, MapElitesArchive::from_json(&self.get_verified_json_object(t)?).map_err(|reason| CasError::CorruptRecord { digest: t, reason })?)))
    }

    fn check_healthy_for_recover(&self, slot: &HeadSlot, force: bool) -> Result<Option<Digest>, CasError> {
        match self.read_head(slot) {
            Ok(Some(h)) if self.verify_install_chain(slot, h.record_digest).is_ok() => {
                if !force { return Err(CasError::InvalidInput(format!("head {} is healthy; pass --force-rollback to overwrite", slot.canonical_slot_key()))); }
                Ok(Some(h.record_digest))
            }
            _ => Ok(None),
        }
    }

    // -----------------------------------------------------------------------
    // App admission, monotone promotion, and recovery
    // -----------------------------------------------------------------------

    pub fn admit_verified_app(&self, r: &AdmissionReceipt, blobs: &[&[u8]], promote: bool, strict_5d: bool) -> Result<AppAdmissionOutcome, CasError> {
        self.admit_verified_app_with_repo_root(r, blobs, promote, strict_5d, None)
    }

    pub fn admit_verified_app_with_repo_root(&self, r: &AdmissionReceipt, blobs: &[&[u8]], promote: bool, strict_5d: bool, repo_root: Option<&Path>) -> Result<AppAdmissionOutcome, CasError> {
        let _l = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        r.body.validate_target_cone_fields().map_err(CasError::InvalidInput)?;
        let bid = r.body.behavior_id.ok_or_else(|| CasError::InvalidInput("AppAdmission missing behavior_id".into()))?;
        if r.body.kind != ReceiptKind::AppAdmission { return Err(CasError::InvalidInput("expected AppAdmission".into())); }
        self.verify_receipt_checker_trust(r, None)?;
        self.check_app_head_not_orphaned(bid)?;
        let app_slot = HeadSlot::App(bid);
        let existing = self.read_head(&app_slot)?;
        if let Some(ref cur) = existing && promote { let _ = self.check_promo_locked(bid, cur, r, repo_root, strict_5d)?; }
        self.put_admission_blobs(&r.body.export_object_digests(), blobs)?;
        self.verify_receipt_objects(&r.body)?;
        let _ = decode_program_bytes_with_zkr(&self.get_verified_object(r.body.bin_digest)?, r.body.niche.isa_profile == IsaProfile::Rv64ImaZkr)
            .map_err(|e| CasError::InvalidInput(format!("invalid RV64 binary: {e}")))?;
        let rid = self.put_verified_receipt(r)?;
        let (prev_a, mut arch) = self.read_archive_unlocked(bid)?.map_or((None, MapElitesArchive::new()), |(d, a)| (Some(d), a));
        let aout = arch.record(r.body.niche, r.body.to_candidate_metrics(rid));
        let ablob = self.put_verified_object(&arch.to_json().to_canonical_string().into_bytes())?;
        let arec = self.write_install_head_locked(&HeadSlot::Archive(bid), ablob, prev_a, r.body.core_kernel_id, TargetConeId::empty(), format!("archive admission {rid} ({aout:?})"))?;
        let (was_genesis, promoted_head_record) = match existing {
            None => (true, Some(self.write_install_head_locked(&app_slot, rid, None, r.body.core_kernel_id, r.body.target_cone_id, format!("genesis verified admission {rid}"))?)),
            Some(cur) if promote => (false, Some(self.promote_app_locked(bid, cur, r, repo_root, strict_5d)?)),
            Some(_) => (false, None),
        };
        Ok(AppAdmissionOutcome { receipt_id: rid, archive_outcome: aout, archive_record_digest: arec, promoted_head_record, was_genesis })
    }

    pub fn promote_verified_app(&self, bid: BehaviorId, rid: Digest, kid: CoreKernelId, repo_root: Option<&Path>, strict_5d: bool) -> Result<Digest, CasError> {
        let _l = self.lock_exclusive()?;
        self.check_app_head_not_orphaned(bid)?;
        let r = self.get_verified_receipt(rid)?;
        if r.body.kind != ReceiptKind::AppAdmission || r.body.behavior_id != Some(bid) { return Err(CasError::InvalidInput("receipt behavior mismatch".into())); }
        if r.body.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: r.body.core_kernel_id, context: "promote".into() }); }
        self.verify_receipt_target_cone(&r, repo_root, "promote")?;
        self.verify_receipt_checker_trust(&r, Some(kid))?;
        self.verify_receipt_objects(&r.body)?;
        self.verify_receipt_canonical_copy(&r)?;
        let cur = self.read_head(&HeadSlot::App(bid))?.ok_or_else(|| CasError::NotFound { what: format!("app head {bid}") })?;
        self.promote_app_locked(bid, cur, &r, repo_root, strict_5d)
    }

    fn check_promo_locked(&self, bid: BehaviorId, cur: &ChecksummedHead, cand: &AdmissionReceipt, repo_root: Option<&Path>, strict_5d: bool) -> Result<(Digest, bool), CasError> {
        let old_id = self.verify_install_chain(&HeadSlot::App(bid), cur.record_digest)?[0].1.target_digest;
        let old = self.get_verified_receipt(old_id)?;
        let stale = old.body.core_kernel_id != cand.body.core_kernel_id
            || (!old.body.target_cone_id.is_empty() && repo_root.is_some_and(|r| target_cone_identity_digest(r, &old.body.target_modules).map(|l| l != old.body.target_cone_id).unwrap_or(true)));
        if stale { return Ok((old_id, true)); }
        let (lo, hi) = (cand.body.min_n, cand.body.representative_n);
        let verdict = if strict_5d { compare_5d_cost_bound_range(&cand.body.cost_bound, cand.body.code_bytes as usize, &old.body.cost_bound, old.body.code_bytes as usize, lo, hi, hi) }
            else { compare_cost_bound_range_with_rep(&cand.body.cost_bound, &old.body.cost_bound, lo, hi, hi) };
        if verdict != DominanceVerdict::Dominates {
            return Err(CasError::PromotionRejected { verdict, reason: format!("candidate does not strictly dominate active head {old_id}") });
        }
        Ok((old_id, false))
    }

    fn promote_app_locked(&self, bid: BehaviorId, cur: ChecksummedHead, cand: &AdmissionReceipt, repo_root: Option<&Path>, strict_5d: bool) -> Result<Digest, CasError> {
        let (old_id, up) = self.check_promo_locked(bid, &cur, cand, repo_root, strict_5d)?;
        let reason = if up { format!("epoch upgrade replacing stale head {old_id}") } else { format!("monotone promotion over {old_id} (strict_5d={strict_5d})") };
        self.write_install_head_locked(&HeadSlot::App(bid), cand.receipt_id, Some(cur.record_digest), cand.body.core_kernel_id, cand.body.target_cone_id, reason)
    }

    pub fn recover_app_head(&self, bid: BehaviorId, rid: Digest, kid: CoreKernelId, repo_root: Option<&Path>, reason: impl Into<String>, force: bool) -> Result<Digest, CasError> {
        let _l = self.lock_exclusive()?;
        let r = self.get_verified_receipt(rid)?;
        if r.body.kind != ReceiptKind::AppAdmission || r.body.behavior_id != Some(bid) { return Err(CasError::InvalidInput("not an AppAdmission for behavior".into())); }
        if r.body.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: r.body.core_kernel_id, context: "recover_app_head".into() }); }
        self.verify_receipt_target_cone(&r, repo_root, "recover_app_head")?;
        self.verify_receipt_checker_trust(&r, Some(kid))?; self.verify_receipt_objects(&r.body)?;
        let _ = self.put_verified_receipt(&r)?; self.verify_receipt_canonical_copy(&r)?;
        let app_slot = HeadSlot::App(bid);
        let arch_ok = matches!(self.read_archive_unlocked(bid), Ok(Some(_)));
        let (skip_app, prev) = match self.read_head(&app_slot) {
            Ok(Some(h)) => match self.verify_install_chain(&app_slot, h.record_digest) {
                Ok(_) if arch_ok && !force => return Err(CasError::InvalidInput("app head healthy; pass --force-rollback".into())),
                Ok(c) if !arch_ok && !force => {
                    if c[0].1.target_digest != rid { return Err(CasError::InvalidInput("refusing rollback while recovering archive without --force-rollback".into())); }
                    (true, Some(h.record_digest))
                }
                Ok(_) => (false, Some(h.record_digest)),
                Err(_) => (false, None),
            },
            _ => (false, None),
        };
        let rs = reason.into();
        let app_rd = if skip_app { prev.unwrap() } else { self.write_install_head_locked(&app_slot, rid, prev, kid, r.body.target_cone_id, rs.clone())? };
        let (pa, mut arch) = match self.read_archive_unlocked(bid) { Ok(Some((d, a))) => (Some(d), a), _ => (None, MapElitesArchive::new()) };
        arch.record(r.body.niche, r.body.to_candidate_metrics(rid));
        let ab = self.put_verified_object(&arch.to_json().to_canonical_string().into_bytes())?;
        let ard = self.write_install_head_locked(&HeadSlot::Archive(bid), ab, pa, kid, TargetConeId::empty(), if skip_app { rs } else { "recover archive head".into() })?;
        Ok(if skip_app { ard } else { app_rd })
    }

    // -----------------------------------------------------------------------
    // Refutation, Checker, Compiler, Lift, and Stdlib admissions + recovery
    // -----------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn admit_simple_slot_locked(&self, slot: &HeadSlot, r: &AdmissionReceipt, blobs: &[&[u8]], decode_bin: bool, pred: impl Fn(&AdmissionReceipt) -> bool, bid: Option<BehaviorId>, reason: impl Into<String>) -> Result<(Digest, Digest), CasError> {
        self.ensure_verified_layout()?;
        r.body.validate_target_cone_fields().map_err(CasError::InvalidInput)?;
        self.verify_receipt_checker_trust(r, None)?;
        self.check_slot_not_orphaned(slot, r.body.kind, pred, bid)?;
        let prev = match self.read_head(slot)? { Some(h) => { let _ = self.verify_install_chain(slot, h.record_digest)?; Some(h.record_digest) } None => None };
        self.put_admission_blobs(&r.body.export_object_digests(), blobs)?;
        self.verify_receipt_objects(&r.body)?;
        if decode_bin { let _ = decode_program_bytes(&self.get_verified_object(r.body.bin_digest)?).map_err(|e| CasError::InvalidInput(e.to_string()))?; }
        let rid = self.put_verified_receipt(r)?;
        let rd = self.write_install_head_locked(slot, rid, prev, r.body.core_kernel_id, r.body.target_cone_id, reason)?;
        Ok((rid, rd))
    }

    pub fn admit_verified_refutation(&self, r: &AdmissionReceipt, blobs: &[&[u8]], reason: impl Into<String>) -> Result<RefutationAdmissionOutcome, CasError> {
        let _l = self.lock_exclusive()?;
        let bid = r.body.behavior_id.ok_or_else(|| CasError::InvalidInput("RefutationAdmission missing behavior_id".into()))?;
        if r.body.kind != ReceiptKind::RefutationAdmission || r.body.spec_digest.is_none() || r.body.challenge_export_digest.is_none() || r.body.proof_export_digest.is_none() {
            return Err(CasError::InvalidInput("invalid RefutationAdmission".into()));
        }
        let (receipt_id, record_digest) = self.admit_simple_slot_locked(&HeadSlot::Refutation(bid), r, blobs, false, |x| x.body.behavior_id == Some(bid), Some(bid), reason)?;
        Ok(RefutationAdmissionOutcome { receipt_id, record_digest })
    }

    pub fn admit_verified_checker(&self, r: &AdmissionReceipt, blobs: &[&[u8]]) -> Result<Digest, CasError> {
        let _l = self.lock_exclusive()?;
        if r.body.kind != ReceiptKind::CheckerAdmission || r.body.checker_mode != "root" || !r.body.target_cone_id.is_empty() || r.body.challenge_export_digest.is_none() || r.body.proof_export_digest.is_none() {
            return Err(CasError::InvalidInput("invalid CheckerAdmission".into()));
        }
        Ok(self.admit_simple_slot_locked(&HeadSlot::Checker(r.body.bin_digest), r, blobs, true, |x| x.body.bin_digest == r.body.bin_digest, None, format!("verified K1 checker admission {}", r.receipt_id))?.1)
    }

    pub fn admit_verified_compiler(&self, r: &AdmissionReceipt, blobs: &[&[u8]], reason: impl Into<String>) -> Result<Digest, CasError> {
        let _l = self.lock_exclusive()?;
        if r.body.kind != ReceiptKind::CompilerAdmission || r.body.checker_mode != "root" || !r.body.target_cone_id.is_empty() || r.body.challenge_export_digest.is_none() || r.body.proof_export_digest.is_none() {
            return Err(CasError::InvalidInput("invalid CompilerAdmission".into()));
        }
        Ok(self.admit_simple_slot_locked(&HeadSlot::Compiler, r, blobs, true, |_| true, None, reason)?.1)
    }

    pub fn verify_source_app_receipt_for_lift(&self, bid: BehaviorId, src_id: Digest) -> Result<AdmissionReceipt, CasError> {
        let _l = self.lock_shared()?; self.verify_source_app_for_lift_unlocked(bid, src_id)
    }

    fn verify_source_app_for_lift_unlocked(&self, bid: BehaviorId, src_id: Digest) -> Result<AdmissionReceipt, CasError> {
        self.check_app_head_not_orphaned(bid)?;
        let src = self.get_verified_receipt(src_id)?;
        self.verify_receipt_canonical_copy(&src)?;
        if src.body.kind != ReceiptKind::AppAdmission || src.body.behavior_id != Some(bid) || src.body.spec_digest.is_none() || src.body.challenge_export_digest.is_none() || src.body.proof_export_digest.is_none() {
            return Err(CasError::InvalidInput(format!("source receipt {src_id} invalid for lift")));
        }
        self.verify_receipt_checker_trust(&src, Some(src.body.core_kernel_id))?;
        let app_c = self.verify_install_chain(&HeadSlot::App(bid), self.read_head(&HeadSlot::App(bid))?.ok_or_else(|| CasError::NotFound { what: "app head".into() })?.record_digest)?;
        let arch_c = self.verify_install_chain(&HeadSlot::Archive(bid), self.read_head(&HeadSlot::Archive(bid))?.ok_or_else(|| CasError::NotFound { what: "archive head".into() })?.record_digest)?;
        let mut anchored = app_c.iter().any(|(_, r)| r.target_digest == src_id && r.core_kernel_id == src.body.core_kernel_id);
        if !anchored {
            for (_, rec) in &arch_c {
                let a = MapElitesArchive::from_json(&self.get_verified_json_object(rec.target_digest)?).map_err(|reason| CasError::CorruptRecord { digest: rec.target_digest, reason })?;
                if a.referenced_receipts().contains(&src_id) { anchored = true; break; }
            }
        }
        if !anchored { return Err(CasError::NotFound { what: format!("source receipt {src_id} anchored in App/Archive") }); }
        self.verify_receipt_objects(&src.body)?;
        Ok(src)
    }

    fn check_lift_manifest(&self, r: &AdmissionReceipt, m: &LiftReceipt, md: Digest, src: &AdmissionReceipt) -> Result<(), CasError> {
        if r.body.kind != ReceiptKind::LiftAdmission || r.body.behavior_id != Some(m.behavior_id) { return Err(CasError::InvalidInput("not LiftAdmission".into())); }
        if r.body.core_kernel_id != m.target_core_kernel_id { return Err(CasError::CoreKernelIdMismatch { expected: m.target_core_kernel_id, actual: r.body.core_kernel_id, context: "lift target".into() }); }
        if r.body.target_cone_id != m.target_cone_id { return Err(CasError::TargetConeIdMismatch { expected: m.target_cone_id, actual: r.body.target_cone_id, target_modules: r.body.target_modules.clone(), context: "lift target".into() }); }
        if src.body.core_kernel_id != m.source_core_kernel_id { return Err(CasError::CoreKernelIdMismatch { expected: m.source_core_kernel_id, actual: src.body.core_kernel_id, context: "lift source".into() }); }
        if src.body.target_cone_id != m.source_target_cone_id { return Err(CasError::TargetConeIdMismatch { expected: m.source_target_cone_id, actual: src.body.target_cone_id, target_modules: src.body.target_modules.clone(), context: "lift source".into() }); }
        if m.digest() != md || r.body.solution_source_digest != Some(md) || r.body.bin_digest != m.bin_digest || src.body.bin_digest != m.bin_digest
            || r.body.cost_bound != m.cost_bound || src.body.cost_bound != m.cost_bound
            || r.body.challenge_export_digest != Some(m.lift_challenge_export_digest) || r.body.proof_export_digest != Some(m.lift_proof_export_digest)
            || r.body.spec_digest != src.body.spec_digest || r.body.deploy_id != src.body.deploy_id || r.body.checker_mode != src.body.checker_mode
        {
            return Err(CasError::InvalidInput("LiftAdmission diverges from LiftReceipt/source".into()));
        }
        self.verify_quorum(r)
    }

    pub fn admit_verified_lift(&self, r: &AdmissionReceipt, m: &LiftReceipt, blobs: &[&[u8]], reason: impl Into<String>) -> Result<LiftAdmissionOutcome, CasError> {
        let _l = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        r.body.validate_target_cone_fields().map_err(CasError::InvalidInput)?;
        let (bid, slot) = (m.behavior_id, HeadSlot::Lift(m.behavior_id));
        self.check_slot_not_orphaned(&slot, ReceiptKind::LiftAdmission, |x| x.body.behavior_id == Some(bid), Some(bid))?;
        let src = self.verify_source_app_for_lift_unlocked(bid, m.source_receipt_id)?;
        let mb = m.canonical_json_bytes(); let md = sha256(&mb);
        self.check_lift_manifest(r, m, md, &src)?;
        let prev = match self.read_head(&slot)? { Some(h) => { let _ = self.verify_install_chain(&slot, h.record_digest)?; Some(h.record_digest) } None => None };
        let _ = self.put_verified_object(&mb)?;
        let mut exps = r.body.export_object_digests(); exps.extend(m.export_object_digests());
        self.put_admission_blobs(&exps, blobs)?;
        self.verify_receipt_objects(&r.body)?;
        for o in m.non_export_object_digests() { let _ = self.get_verified_object(o)?; }
        let _ = decode_program_bytes(&self.get_verified_object(m.bin_digest)?).map_err(|e| CasError::InvalidInput(e.to_string()))?;
        let rid = self.put_verified_receipt(r)?;
        let rd = self.write_install_head_locked(&slot, rid, prev, r.body.core_kernel_id, r.body.target_cone_id, reason)?;
        Ok(LiftAdmissionOutcome { receipt_id: rid, lift_manifest_digest: md, record_digest: rd })
    }

    pub fn verify_lift_head(&self, bid: BehaviorId, expected_kid: Option<CoreKernelId>, repo_root: Option<&Path>) -> Result<VerifiedLiftRecord, CasError> {
        let _l = self.lock_shared()?; self.verify_lift_head_unlocked(bid, expected_kid, repo_root)
    }

    fn verify_lift_head_unlocked(&self, bid: BehaviorId, expected_kid: Option<CoreKernelId>, repo_root: Option<&Path>) -> Result<VerifiedLiftRecord, CasError> {
        let slot = HeadSlot::Lift(bid);
        self.check_slot_not_orphaned(&slot, ReceiptKind::LiftAdmission, |x| x.body.behavior_id == Some(bid), Some(bid))?;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound { what: format!("lift head {bid}") })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let hr = &chain[0].1;
        if let Some(exp) = expected_kid && hr.core_kernel_id != exp { return Err(CasError::CoreKernelIdMismatch { expected: exp, actual: hr.core_kernel_id, context: "lift head".into() }); }
        let r = self.get_verified_receipt(hr.target_digest)?; self.verify_receipt_canonical_copy(&r)?;
        if r.body.core_kernel_id != hr.core_kernel_id { return Err(CasError::CoreKernelIdMismatch { expected: hr.core_kernel_id, actual: r.body.core_kernel_id, context: "lift receipt".into() }); }
        if r.body.target_cone_id != hr.target_cone_id { return Err(CasError::TargetConeIdMismatch { expected: hr.target_cone_id, actual: r.body.target_cone_id, target_modules: r.body.target_modules.clone(), context: "lift receipt".into() }); }
        self.verify_receipt_target_cone(&r, repo_root, "lift receipt")?;
        let md = r.body.solution_source_digest.ok_or_else(|| CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason: "missing lift manifest".into() })?;
        let m = LiftReceipt::from_json(&self.get_verified_json_object(md)?).map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
        let src = self.verify_source_app_for_lift_unlocked(bid, m.source_receipt_id)?;
        self.check_lift_manifest(&r, &m, md, &src)?;
        self.verify_receipt_objects(&r.body)?;
        for o in m.non_export_object_digests() { let _ = self.get_verified_object(o)?; }
        let bin_bytes = self.get_verified_object(m.bin_digest)?;
        let words = decode_program_bytes(&bin_bytes).map_err(|e| CasError::InvalidInput(e.to_string()))?;
        Ok(VerifiedLiftRecord { record_digest: head.record_digest, lineage_len: chain.len(), receipt: r, lift_manifest: m, source_receipt: src, bin_bytes, words })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn install_verified_stdlib(
        &self, module: StdlibModulePayload<'_>, spec_behavior_ids: Vec<BehaviorId>,
        lib_label: &str, mdl_before: u64, mdl_after: u64, mdl_saved: u64,
        kernel_names: Vec<String>, kid: CoreKernelId, cone_id: TargetConeId, target_modules: Vec<String>,
        repo_root: Option<&Path>, append: bool, expected_parent_record: Option<Digest>,
    ) -> Result<(Digest, Digest, StdlibManifest), CasError> {
        validate_stdlib_module_name(module.module_name).map_err(CasError::InvalidInput)?;
        if kernel_names.len() < MIN_PARANOID_KERNELS { return Err(CasError::InvalidInput("insufficient kernels for stdlib".into())); }
        let _l = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        let slot = HeadSlot::Stdlib;
        self.check_slot_not_orphaned(&slot, ReceiptKind::StdlibAdmission, |_| true, None)?;
        let (sd, od, ed) = (sha256(module.source_bytes), sha256(module.olean_bytes), Self::uncompressed_export_digest(module.export_bytes)?);
        let mut consts = module.const_names; consts.sort(); consts.dedup();
        let mut deps = module.deps; deps.sort(); deps.dedup();
        let entry = StdlibModuleEntry { module_name: module.module_name.into(), source_digest: sd, olean_digest: od, export_digest: ed, const_names: consts, deps, library_size: module.library_size };
        let prev = match self.read_head(&slot)? { Some(h) => { let _ = self.verify_install_chain(&slot, h.record_digest)?; Some(h.record_digest) } None => None };
        let (mut modules, mut bids) = (Vec::new(), spec_behavior_ids);
        if append {
            if prev != expected_parent_record { return Err(CasError::InvalidInput("concurrent modification on heads/stdlib during --append".into())); }
            if let Some(prev_rd) = prev {
                let hr = &self.verify_install_chain(&slot, prev_rd)?[0].1;
                if hr.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: hr.core_kernel_id, context: "stdlib --append".into() }); }
                let pr = self.get_verified_receipt(hr.target_digest)?;
                self.verify_receipt_target_cone(&pr, repo_root, "stdlib --append")?;
                let md = pr.body.stdlib_digest.ok_or_else(|| CasError::CorruptReceipt { path: self.receipt_path(pr.receipt_id), reason: "missing stdlib_digest".into() })?;
                let ex = StdlibManifest::from_json(&self.get_verified_json_object(md)?).map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
                if ex.modules.iter().any(|m| m.module_name == entry.module_name) { return Err(CasError::InvalidInput(format!("duplicate stdlib module '{}'", entry.module_name))); }
                modules.extend(ex.modules); bids.extend(ex.spec_behavior_ids);
            }
        }
        modules.push(entry); bids.sort(); bids.dedup();
        let manifest = StdlibManifest { schema_version: 2, modules, spec_behavior_ids: bids, mdl_before_total: mdl_before, mdl_after_total: mdl_after, mdl_saved_units: mdl_saved };
        manifest.validate_dag().map_err(CasError::InvalidInput)?;
        let _ = self.put_verified_object(module.source_bytes)?; let _ = self.put_verified_object(module.olean_bytes)?;
        let _ = self.put_verified_export_object(module.export_bytes)?;
        let md = self.put_verified_object(&manifest.to_json().to_canonical_string().into_bytes())?;
        let k = kernel_names.len() as u64;
        let body = ReceiptBody {
            schema_version: 3, kind: ReceiptKind::StdlibAdmission, behavior_id: None, deploy_id: None,
            core_kernel_id: kid, target_cone_id: cone_id, target_modules, checker_mode: "root".into(), sandboxed: true,
            spec_digest: None, bin_digest: sd, challenge_export_digest: None, proof_export_digest: Some(ed),
            solution_source_digest: Some(sd), stdlib_digest: Some(md), cost_bound: CostBound::zero(), min_n: 1, representative_n: 1,
            representative_cost: CostVec::default(), code_bytes: module.source_bytes.len() as u64, composition_style: CompositionStyle::Standalone,
            niche: NicheKey { control_style: ControlStyle::Branchless, isa_profile: IsaProfile::Rv64I, size_bucket: SizeBucket::Tiny, reuse_bucket: ReuseBucket::StdlibBacked, composition_style: CompositionStyle::Standalone },
            kernels_ok: k, kernels_total: k, kernel_names,
        };
        let rid = self.put_verified_receipt(&AdmissionReceipt::new(body, ReceiptTelemetry::now(0)))?;
        let rd = self.write_install_head_locked(&slot, rid, prev, kid, cone_id, format!("MDL distill '{lib_label}' (append={append}, modules={}) saved {mdl_saved} units (receipt {rid})", manifest.modules.len()))?;
        Ok((rd, rid, manifest))
    }

    pub fn recover_refutation_head(&self, bid: BehaviorId, rid: Digest, kid: CoreKernelId, root: Option<&Path>, reason: impl Into<String>, force: bool) -> Result<Digest, CasError> {
        let _l = self.lock_exclusive()?;
        let r = self.get_verified_receipt(rid)?;
        if r.body.kind != ReceiptKind::RefutationAdmission || r.body.behavior_id != Some(bid) || r.body.spec_digest.is_none() || r.body.challenge_export_digest.is_none() || r.body.proof_export_digest.is_none() {
            return Err(CasError::InvalidInput("invalid refutation receipt for recover".into()));
        }
        if r.body.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: r.body.core_kernel_id, context: "recover_refutation".into() }); }
        self.verify_receipt_target_cone(&r, root, "recover_refutation")?;
        self.verify_receipt_checker_trust(&r, Some(kid))?; self.verify_receipt_objects(&r.body)?;
        let _ = self.put_verified_receipt(&r)?; self.verify_receipt_canonical_copy(&r)?;
        let slot = HeadSlot::Refutation(bid);
        let prev = self.check_healthy_for_recover(&slot, force)?;
        self.write_install_head_locked(&slot, rid, prev, kid, r.body.target_cone_id, reason)
    }

    pub fn recover_lift_head(&self, bid: BehaviorId, rid: Digest, kid: CoreKernelId, root: Option<&Path>, reason: impl Into<String>, force: bool) -> Result<Digest, CasError> {
        let _l = self.lock_exclusive()?;
        let r = self.get_verified_receipt(rid)?;
        if r.body.kind != ReceiptKind::LiftAdmission || r.body.behavior_id != Some(bid) { return Err(CasError::InvalidInput("not LiftAdmission".into())); }
        if r.body.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: r.body.core_kernel_id, context: "recover_lift".into() }); }
        self.verify_receipt_target_cone(&r, root, "recover_lift")?;
        let md = r.body.solution_source_digest.ok_or_else(|| CasError::CorruptReceipt { path: self.receipt_path(rid), reason: "missing lift manifest".into() })?;
        let m = LiftReceipt::from_json(&self.get_verified_json_object(md)?).map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
        let src = self.verify_source_app_for_lift_unlocked(bid, m.source_receipt_id)?;
        self.check_lift_manifest(&r, &m, md, &src)?; self.verify_receipt_objects(&r.body)?;
        for o in m.non_export_object_digests() { let _ = self.get_verified_object(o)?; }
        let _ = decode_program_bytes(&self.get_verified_object(m.bin_digest)?).map_err(|e| CasError::InvalidInput(e.to_string()))?;
        let _ = self.put_verified_receipt(&r)?; self.verify_receipt_canonical_copy(&r)?;
        let slot = HeadSlot::Lift(bid);
        let prev = self.check_healthy_for_recover(&slot, force)?;
        self.write_install_head_locked(&slot, rid, prev, kid, r.body.target_cone_id, reason)
    }

    pub fn recover_stdlib_head(&self, rid: Digest, kid: CoreKernelId, root: Option<&Path>, reason: impl Into<String>, force: bool) -> Result<Digest, CasError> {
        let _l = self.lock_exclusive()?;
        let r = self.get_verified_receipt(rid)?;
        if r.body.kind != ReceiptKind::StdlibAdmission { return Err(CasError::InvalidInput("not StdlibAdmission".into())); }
        if r.body.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: r.body.core_kernel_id, context: "recover_stdlib".into() }); }
        self.verify_receipt_target_cone(&r, root, "recover_stdlib")?; self.verify_receipt_checker_trust(&r, Some(kid))?;
        let md = r.body.stdlib_digest.ok_or_else(|| CasError::CorruptReceipt { path: self.receipt_path(rid), reason: "missing stdlib_digest".into() })?;
        let m = StdlibManifest::from_json(&self.get_verified_json_object(md)?).map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
        for e in &m.modules { let _ = self.get_verified_object(e.source_digest)?; let _ = self.get_verified_object(e.olean_digest)?; self.verify_export_object_integrity(e.export_digest)?; }
        self.verify_receipt_objects(&r.body)?; let _ = self.put_verified_receipt(&r)?; self.verify_receipt_canonical_copy(&r)?;
        let prev = self.check_healthy_for_recover(&HeadSlot::Stdlib, force)?;
        self.write_install_head_locked(&HeadSlot::Stdlib, rid, prev, kid, r.body.target_cone_id, reason)
    }

    pub fn recover_compiler_head(&self, rid: Digest, kid: CoreKernelId, reason: impl Into<String>, force: bool) -> Result<Digest, CasError> {
        let _l = self.lock_exclusive()?;
        let r = self.get_verified_receipt(rid)?;
        let _ = self.verify_root_stage2_receipt(&r, ReceiptKind::CompilerAdmission, Some(kid), "compiler receipt")?;
        let _ = self.put_verified_receipt(&r)?;
        let prev = self.check_healthy_for_recover(&HeadSlot::Compiler, force)?;
        self.write_install_head_locked(&HeadSlot::Compiler, rid, prev, kid, r.body.target_cone_id, reason)
    }

    // -----------------------------------------------------------------------
    // Verified checker, compiler-lineage, and executable binary resolution
    // -----------------------------------------------------------------------

    pub fn verify_checker_head(&self, bin_digest: Digest, kid: CoreKernelId) -> Result<AdmissionReceipt, CasError> {
        let _l = self.lock_shared()?; self.verify_checker_head_unlocked(bin_digest, kid)
    }

    fn verify_checker_head_unlocked(&self, bin_digest: Digest, kid: CoreKernelId) -> Result<AdmissionReceipt, CasError> {
        let slot = HeadSlot::Checker(bin_digest);
        self.check_slot_not_orphaned(&slot, ReceiptKind::CheckerAdmission, |r| r.body.bin_digest == bin_digest, None)?;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound { what: format!("checker {bin_digest}") })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let mut mismatch = None;
        for (_, rec) in &chain {
            if rec.core_kernel_id != kid { mismatch.get_or_insert(rec.core_kernel_id); continue; }
            let r = self.get_verified_receipt(rec.target_digest)?;
            if r.body.bin_digest != bin_digest { return Err(CasError::CorruptReceipt { path: self.receipt_path(r.receipt_id), reason: "checker bin_digest mismatch".into() }); }
            let _ = self.verify_root_stage2_receipt(&r, ReceiptKind::CheckerAdmission, Some(kid), "checker")?;
            return Ok(r);
        }
        Err(CasError::CoreKernelIdMismatch { expected: kid, actual: mismatch.unwrap_or(chain[0].1.core_kernel_id), context: format!("checker {bin_digest}") })
    }

    pub fn verify_compiler_in_lineage(&self, bin_digest: Digest, kid: CoreKernelId) -> Result<AdmissionReceipt, CasError> {
        let _l = self.lock_shared()?; self.verify_compiler_in_lineage_unlocked(bin_digest, kid)
    }

    fn verify_compiler_in_lineage_unlocked(&self, bin_digest: Digest, kid: CoreKernelId) -> Result<AdmissionReceipt, CasError> {
        let slot = HeadSlot::Compiler;
        self.check_slot_not_orphaned(&slot, ReceiptKind::CompilerAdmission, |_| true, None)?;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound { what: format!("compiler {bin_digest}") })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let mut mismatch = None;
        for (_, rec) in &chain {
            let c = self.get_verified_receipt(rec.target_digest)?;
            if c.body.kind != ReceiptKind::CompilerAdmission { return Err(CasError::CorruptReceipt { path: self.receipt_path(c.receipt_id), reason: "compiler lineage target invalid".into() }); }
            if c.body.bin_digest == bin_digest {
                if rec.core_kernel_id != kid { mismatch = Some(rec.core_kernel_id); continue; }
                let _ = self.verify_root_stage2_receipt(&c, ReceiptKind::CompilerAdmission, Some(kid), "compiler")?;
                return Ok(c);
            }
        }
        if let Some(a) = mismatch { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: a, context: format!("compiler {bin_digest}") }); }
        Err(CasError::NotFound { what: format!("compiler {bin_digest} in lineage") })
    }

    pub fn resolve_verified_lifted_binary(&self, bid: BehaviorId, kid: CoreKernelId, root: Option<&Path>) -> Result<VerifiedExecutable, CasError> {
        let _l = self.lock_shared()?;
        let rec = self.verify_lift_head_unlocked(bid, Some(kid), root)?;
        Ok(VerifiedExecutable { receipt: rec.receipt, record_digest: rec.record_digest, lineage_len: rec.lineage_len, bin_bytes: rec.bin_bytes, words: rec.words })
    }

    pub fn resolve_verified_app_binary(&self, bid: BehaviorId, specific: Option<Digest>, kid: CoreKernelId, root: Option<&Path>) -> Result<VerifiedExecutable, CasError> {
        let _l = self.lock_shared()?;
        self.check_app_head_not_orphaned(bid)?;
        let try_lift = || self.verify_lift_head_unlocked(bid, Some(kid), root).map(|r| VerifiedExecutable { receipt: r.receipt, record_digest: r.record_digest, lineage_len: r.lineage_len, bin_bytes: r.bin_bytes, words: r.words });
        if let Some(req) = specific && self.head_path(&HeadSlot::Lift(bid)).is_file() && let Ok(l) = try_lift() && l.receipt.receipt_id == req {
            return Ok(l);
        }
        let app_slot = HeadSlot::App(bid);
        let app_head = match self.read_head(&app_slot)? {
            Some(h) => h,
            None => if specific.is_none() && self.head_path(&HeadSlot::Lift(bid)).is_file() { return try_lift(); }
                else { return Err(CasError::NotFound { what: format!("verified app head {bid}") }); },
        };
        let app_c = self.verify_install_chain(&app_slot, app_head.record_digest)?;
        let (rd, llen, rid, hcone) = match specific {
            None => {
                let hr = &app_c[0].1;
                if hr.core_kernel_id != kid {
                    if self.head_path(&HeadSlot::Lift(bid)).is_file() { return try_lift(); }
                    return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: hr.core_kernel_id, context: format!("app head {bid}") });
                }
                (app_c[0].0, app_c.len(), hr.target_digest, Some(hr.target_cone_id))
            }
            Some(req) => if let Some((rd, rec)) = app_c.iter().find(|(_, r)| r.target_digest == req) {
                if rec.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: rec.core_kernel_id, context: "lineage".into() }); }
                (*rd, app_c.len(), req, Some(rec.target_cone_id))
            } else {
                let ah = self.read_head(&HeadSlot::Archive(bid))?.ok_or_else(|| CasError::NotFound { what: format!("archive for {bid}") })?;
                let ar = &self.verify_install_chain(&HeadSlot::Archive(bid), ah.record_digest)?[0].1;
                if ar.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: ar.core_kernel_id, context: "archive".into() }); }
                let a = MapElitesArchive::from_json(&self.get_verified_json_object(ar.target_digest)?).map_err(|reason| CasError::CorruptRecord { digest: ar.target_digest, reason })?;
                if !a.referenced_receipts().contains(&req) { return Err(CasError::NotFound { what: format!("receipt {req} in lineage/archive") }); }
                (ah.record_digest, app_c.len(), req, None)
            },
        };
        let r = self.get_verified_receipt(rid)?; self.verify_receipt_canonical_copy(&r)?;
        if r.body.kind != ReceiptKind::AppAdmission || r.body.behavior_id != Some(bid) { return Err(CasError::CorruptReceipt { path: self.receipt_path(rid), reason: "behavior_id mismatch".into() }); }
        if r.body.core_kernel_id != kid { return Err(CasError::CoreKernelIdMismatch { expected: kid, actual: r.body.core_kernel_id, context: "receipt".into() }); }
        if let Some(hc) = hcone && r.body.target_cone_id != hc { return Err(CasError::TargetConeIdMismatch { expected: hc, actual: r.body.target_cone_id, target_modules: r.body.target_modules.clone(), context: "receipt".into() }); }
        self.verify_receipt_target_cone(&r, root, "receipt")?;
        self.verify_receipt_checker_trust(&r, Some(kid))?;
        let bin_bytes = self.get_verified_object(r.body.bin_digest)?;
        let words = decode_program_bytes_with_zkr(&bin_bytes, r.body.niche.isa_profile == IsaProfile::Rv64ImaZkr).map_err(|e| CasError::InvalidInput(e.to_string()))?;
        Ok(VerifiedExecutable { receipt: r, record_digest: rd, lineage_len: llen, bin_bytes, words })
    }
}
