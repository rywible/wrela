//! Crash-safe transactional outbox/WAL (`<state_file>.outbox.wal`), `DurableStateFile`,
//! exclusive advisory lockfiles (`<path>.lock`), and atomic `0600` file writes.
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

use crate::secret::{REDACTED_SECRET_MARKER, SecretMask};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::BehaviorId;

static PRIVATE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static ACTIVE_FILE_LOCKS: OnceLock<Mutex<BTreeSet<PathBuf>>> = OnceLock::new();
fn active_locks() -> &'static Mutex<BTreeSet<PathBuf>> {
    ACTIVE_FILE_LOCKS.get_or_init(|| Mutex::new(BTreeSet::new()))
}

pub fn load_json_verified(path: &Path, label: &str) -> Result<JsonValue, String> {
    parse_json(
        &fs::read_to_string(path)
            .map_err(|e| format!("failed to read {label} {}: {e}", path.display()))?,
    )
    .map_err(|e| format!("malformed {label} {}: {e}", path.display()))
}
pub fn outbox_wal_path(state_file: &Path) -> PathBuf {
    let mut os: OsString = state_file.as_os_str().to_os_string();
    os.push(".outbox.wal");
    PathBuf::from(os)
}
pub fn advisory_lock_path(path: &Path) -> PathBuf {
    let mut os: OsString = path.as_os_str().to_os_string();
    os.push(".lock");
    PathBuf::from(os)
}

pub fn reject_symlink_or_non_regular(path: &Path, label: &str) -> Result<bool, String> {
    match fs::symlink_metadata(path) {
        Ok(m) if m.file_type().is_symlink() => {
            Err(format!("refusing symlink for {label} {}", path.display()))
        }
        Ok(m) if !m.file_type().is_file() => Err(format!(
            "refusing non-regular file for {label} {}",
            path.display()
        )),
        Ok(_) => Ok(true),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("failed to inspect {label} {}: {e}", path.display())),
    }
}

fn prepare_private_parent(path: &Path) -> Result<&Path, String> {
    let _ = reject_symlink_or_non_regular(path, "private durable file")?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if parent != Path::new(".") {
        match fs::symlink_metadata(parent) {
            Ok(m) if m.file_type().is_symlink() => {
                return Err(format!(
                    "refusing symlink parent directory {}",
                    parent.display()
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => {
                fs::create_dir_all(parent).map_err(|err| {
                    format!(
                        "failed to create parent directory {}: {err}",
                        parent.display()
                    )
                })?
            }
            Err(e) => {
                return Err(format!(
                    "failed to inspect parent directory {}: {e}",
                    parent.display()
                ));
            }
        }
    }
    Ok(parent)
}

fn create_and_write_private_tmp(
    path: &Path,
    parent: &Path,
    bytes: &[u8],
) -> Result<(PathBuf, File), String> {
    let (name, pid) = (
        path.file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("wrela_private"),
        std::process::id(),
    );
    for _ in 0..64 {
        let cand = parent.join(format!(
            ".{name}.{pid}.{}.tmp",
            PRIVATE_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        opts.mode(0o600);
        match opts.open(&cand) {
            Ok(mut f) => {
                #[cfg(unix)]
                if let Err(e) = f.set_permissions(fs::Permissions::from_mode(0o600)) {
                    drop(f);
                    let _ = fs::remove_file(&cand);
                    return Err(format!("failed to set 0600 on {}: {e}", cand.display()));
                }
                if let Err(e) = f.write_all(bytes) {
                    drop(f);
                    let _ = fs::remove_file(&cand);
                    return Err(format!("failed to write {}: {e}", cand.display()));
                }
                return Ok((cand, f));
            }
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "failed to create private temp file {}: {e}",
                    cand.display()
                ));
            }
        }
    }
    Err(format!(
        "failed to allocate unique private temp file for {}",
        path.display()
    ))
}

fn finish_private_rename(tmp: &Path, path: &Path) -> Result<(), String> {
    if let Err(e) = reject_symlink_or_non_regular(path, "private durable file") {
        let _ = fs::remove_file(tmp);
        return Err(e);
    }
    fs::rename(tmp, path).map_err(|e| {
        let _ = fs::remove_file(tmp);
        format!(
            "failed to atomically rename {} -> {}: {e}",
            tmp.display(),
            path.display()
        )
    })
}

pub(crate) fn sync_parent_dir(dir: &Path) -> Result<(), String> {
    let d = File::open(dir).map_err(|e| {
        format!(
            "failed to open parent directory {} for fsync: {e}",
            dir.display()
        )
    })?;
    d.sync_all()
        .map_err(|e| format!("failed to fsync parent directory {}: {e}", dir.display()))
}

pub fn atomic_write_private(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = prepare_private_parent(path)?;
    let (tmp, file) = create_and_write_private_tmp(path, parent, bytes)?;
    if let Err(e) = file.sync_all() {
        drop(file);
        let _ = fs::remove_file(&tmp);
        return Err(format!("failed to fsync {}: {e}", tmp.display()));
    }
    drop(file);
    finish_private_rename(&tmp, path)?;
    sync_parent_dir(parent)?;
    Ok(())
}

pub fn atomic_write_private_unsynced(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = prepare_private_parent(path)?;
    let (tmp, file) = create_and_write_private_tmp(path, parent, bytes)?;
    drop(file);
    finish_private_rename(&tmp, path)
}

pub fn atomic_write_private_pair(p1: &Path, b1: &[u8], p2: &Path, b2: &[u8]) -> Result<(), String> {
    let (par1, par2) = (prepare_private_parent(p1)?, prepare_private_parent(p2)?);
    let (t1, f1) = create_and_write_private_tmp(p1, par1, b1)?;
    let (t2, f2) = match create_and_write_private_tmp(p2, par2, b2) {
        Ok(p) => p,
        Err(e) => {
            drop(f1);
            let _ = fs::remove_file(&t1);
            return Err(e);
        }
    };
    if let Err(e) = f1.sync_data().and_then(|()| f2.sync_data()) {
        drop(f1);
        drop(f2);
        let _ = fs::remove_file(&t1);
        let _ = fs::remove_file(&t2);
        return Err(format!("failed to fsync paired private files: {e}"));
    }
    drop(f1);
    drop(f2);
    if let Err(e) = finish_private_rename(&t1, p1) {
        let _ = fs::remove_file(&t2);
        return Err(e);
    }
    finish_private_rename(&t2, p2)?;
    sync_parent_dir(par1)?;
    if par2 != par1 {
        sync_parent_dir(par2)?;
    }
    Ok(())
}

pub struct ExclusiveFileLock {
    canon_key: PathBuf,
    lock_path: PathBuf,
}
impl ExclusiveFileLock {
    pub fn acquire(target_path: &Path, label: &str) -> Result<Self, String> {
        let lock_path = advisory_lock_path(target_path);
        let _ = reject_symlink_or_non_regular(&lock_path, "advisory lockfile")?;
        if let Some(p) = lock_path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(p).map_err(|e| {
                format!(
                    "failed to create parent dir for {label} lockfile {}: {e}",
                    lock_path.display()
                )
            })?;
        }
        let parent = lock_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let canon_parent = fs::canonicalize(parent).unwrap_or_else(|_| parent.to_path_buf());
        let canon_key = lock_path
            .file_name()
            .map_or_else(|| lock_path.clone(), |n| canon_parent.join(n));
        if !active_locks()
            .lock()
            .map_err(|_| "advisory lock registry poisoned")?
            .insert(canon_key.clone())
        {
            return Err(format!(
                "concurrent access refused: {label} '{}' is already locked by an active ServeRuntime",
                target_path.display()
            ));
        }
        let release = |key: &PathBuf| {
            if let Ok(mut s) = active_locks().lock() {
                s.remove(key);
            }
        };
        match try_create_lockfile(&lock_path) {
            Ok(()) => Ok(Self {
                canon_key,
                lock_path,
            }),
            Err(Some(msg)) => {
                release(&canon_key);
                Err(format!(
                    "failed to acquire lockfile {} for {label}: {msg}",
                    lock_path.display()
                ))
            }
            Err(None) => {
                if lockfile_owner_is_dead(&lock_path) {
                    let _ = fs::remove_file(&lock_path);
                    if try_create_lockfile(&lock_path).is_ok() {
                        return Ok(Self {
                            canon_key,
                            lock_path,
                        });
                    }
                }
                release(&canon_key);
                Err(format!(
                    "concurrent access refused: {label} '{}' is locked ({})",
                    target_path.display(),
                    lock_path.display()
                ))
            }
        }
    }
    pub fn lock_path(&self) -> &Path {
        &self.lock_path
    }
}
impl Drop for ExclusiveFileLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.lock_path);
        if let Ok(mut s) = active_locks().lock() {
            s.remove(&self.canon_key);
        }
    }
}

fn try_create_lockfile(lock_path: &Path) -> Result<(), Option<String>> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    opts.mode(0o600);
    match opts.open(lock_path) {
        Ok(mut f) => {
            #[cfg(unix)]
            let _ = f.set_permissions(fs::Permissions::from_mode(0o600));
            if let Err(e) = f
                .write_all(format!("pid={}\n", std::process::id()).as_bytes())
                .and_then(|()| f.sync_all())
            {
                drop(f);
                let _ = fs::remove_file(lock_path);
                return Err(Some(e.to_string()));
            }
            Ok(())
        }
        Err(e) if e.kind() == ErrorKind::AlreadyExists => Err(None),
        Err(e) => Err(Some(e.to_string())),
    }
}
fn lockfile_owner_is_dead(lock_path: &Path) -> bool {
    let Some(pid) = fs::read_to_string(lock_path)
        .ok()
        .and_then(|t| t.trim().strip_prefix("pid=")?.trim().parse::<u32>().ok())
    else {
        return false;
    };
    if pid == 0 {
        return true;
    }
    if pid == std::process::id() {
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        let pd = PathBuf::from(format!("/proc/{pid}"));
        if !pd.exists() {
            return true;
        }
        if let Ok(st) = fs::read_to_string(pd.join("stat"))
            && let Some(rp) = st.rfind(')')
            && st[rp + 1..].trim_start().starts_with('Z')
        {
            return true;
        }
    }
    false
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DispatchedEffect {
    pub seq: u64,
    pub index: usize,
    pub tag: u64,
    pub port: String,
    pub args: Vec<u64>,
    pub secret_arg_mask: u8,
}
impl DispatchedEffect {
    pub fn to_wal_json(&self) -> JsonValue {
        let args = JsonValue::Array(
            self.args
                .iter()
                .enumerate()
                .map(|(i, &a)| {
                    if i < 8 && ((self.secret_arg_mask >> i) & 1) != 0 {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(a)
                    }
                })
                .collect(),
        );
        let mut f = vec![
            ("seq", JsonValue::Uint(self.seq)),
            ("index", JsonValue::from(self.index)),
            ("tag", JsonValue::Uint(self.tag)),
            ("port", JsonValue::from(self.port.as_str())),
            ("args", args),
        ];
        if self.secret_arg_mask != 0 {
            f.push((
                "secret_arg_mask",
                JsonValue::Uint(u64::from(self.secret_arg_mask)),
            ));
        }
        JsonValue::object(f)
    }
    pub fn from_json(item: &JsonValue) -> Result<Self, String> {
        let (seq, tag, port) = (
            item.req_u64("seq")?,
            item.req_u64("tag")?,
            item.req_str("port")?.to_string(),
        );
        let index = usize::try_from(item.req_u64("index")?).map_err(|_| "effect index overflow")?;
        let mut mask = item
            .get("secret_arg_mask")
            .and_then(JsonValue::as_u64)
            .map_or(0, |v| (v & 0xff) as u8);
        let mut args = Vec::new();
        for (i, a) in item.req_array("args")?.iter().enumerate() {
            if let Some(u) = a.as_u64() {
                args.push(u);
            } else if a.as_str() == Some(REDACTED_SECRET_MARKER) {
                args.push(0);
                if i < 8 {
                    mask |= 1 << i;
                }
            } else {
                return Err("effect arg must be u64 or redacted marker".into());
            }
        }
        Ok(Self {
            seq,
            index,
            tag,
            port,
            args,
            secret_arg_mask: mask,
        })
    }
    pub fn redacted_public_copy(&self, mask: u8) -> Self {
        let combined = self.secret_arg_mask | mask;
        let args = self
            .args
            .iter()
            .enumerate()
            .map(|(i, &a)| {
                if i < 8 && ((combined >> i) & 1) != 0 {
                    0
                } else {
                    a
                }
            })
            .collect();
        Self {
            seq: self.seq,
            index: self.index,
            tag: self.tag,
            port: self.port.clone(),
            args,
            secret_arg_mask: combined,
        }
    }
    pub fn to_json(&self) -> JsonValue {
        self.to_json_with_mask(&SecretMask::new())
    }
    pub fn to_json_with_mask(&self, mask: &SecretMask) -> JsonValue {
        let args = JsonValue::Array(
            self.args
                .iter()
                .enumerate()
                .map(|(i, &a)| {
                    if (i < 8 && ((self.secret_arg_mask >> i) & 1) != 0)
                        || mask.is_secret_effect_arg(&self.port, i)
                    {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(a)
                    }
                })
                .collect(),
        );
        JsonValue::object(vec![
            ("seq", JsonValue::Uint(self.seq)),
            ("index", JsonValue::from(self.index)),
            ("tag", JsonValue::Uint(self.tag)),
            ("port", JsonValue::from(self.port.as_str())),
            ("args", args),
        ])
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutboxEntry {
    pub seq: u64,
    pub effects: Vec<DispatchedEffect>,
    pub out_log_acked: bool,
    pub adapter_acked_count: usize,
    pub adapters_required: bool,
}
impl OutboxEntry {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("seq", JsonValue::Uint(self.seq)),
            (
                "effects",
                JsonValue::Array(
                    self.effects
                        .iter()
                        .map(DispatchedEffect::to_wal_json)
                        .collect(),
                ),
            ),
            ("out_log_acked", JsonValue::Bool(self.out_log_acked)),
            (
                "adapter_acked_count",
                JsonValue::from(self.adapter_acked_count),
            ),
            ("adapters_required", JsonValue::Bool(self.adapters_required)),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let _ = v
            .as_object()
            .ok_or("outbox WAL entry must be a JSON object")?;
        Ok(Self {
            seq: v.req_u64("seq")?,
            effects: v
                .req_array("effects")?
                .iter()
                .map(DispatchedEffect::from_json)
                .collect::<Result<Vec<_>, _>>()?,
            out_log_acked: v
                .get("out_log_acked")
                .and_then(JsonValue::as_bool)
                .unwrap_or(false),
            adapter_acked_count: v
                .get("adapter_acked_count")
                .and_then(JsonValue::as_u64)
                .map_or(0, |n| usize::try_from(n).unwrap_or(usize::MAX)),
            adapters_required: v
                .get("adapters_required")
                .and_then(JsonValue::as_bool)
                .unwrap_or(false),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutboxWal {
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub entries: Vec<OutboxEntry>,
}
impl OutboxWal {
    pub fn empty(behavior_id: BehaviorId) -> Self {
        Self {
            schema_version: 1,
            behavior_id,
            entries: Vec::new(),
        }
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "entries",
                JsonValue::Array(self.entries.iter().map(OutboxEntry::to_json).collect()),
            ),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v.as_object().ok_or("outbox WAL must be a JSON object")? {
            if !matches!(k.as_str(), "schema_version" | "behavior_id" | "entries") {
                return Err(format!("unknown key '{k}' in outbox WAL"));
            }
        }
        let sv = v.req_u64("schema_version")?;
        if sv != 1 {
            return Err(format!(
                "unsupported outbox WAL schema_version {sv} (expected 1)"
            ));
        }
        let bid = BehaviorId::from_hex(v.req_str("behavior_id")?)
            .map_err(|e| format!("invalid behavior_id in outbox WAL: {e}"))?;
        let mut entries = v
            .req_array("entries")?
            .iter()
            .map(OutboxEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        entries.sort_by_key(|e| e.seq);
        Ok(Self {
            schema_version: sv,
            behavior_id: bid,
            entries,
        })
    }
    pub fn load_or_empty(path: &Path, expected_bid: BehaviorId) -> Result<Self, String> {
        if !reject_symlink_or_non_regular(path, "outbox WAL")? {
            return Ok(Self::empty(expected_bid));
        }
        let wal = Self::from_json(&load_json_verified(path, "outbox WAL")?)?;
        if wal.behavior_id != expected_bid {
            return Err(format!(
                "outbox WAL {} behavior_id ({}) does not match spec behavior_id ({expected_bid})",
                path.display(),
                wal.behavior_id
            ));
        }
        Ok(wal)
    }
    pub fn save_atomic(&self, path: &Path) -> Result<(), String> {
        atomic_write_private(path, self.to_json().to_pretty_string().as_bytes())
            .map_err(|e| format!("atomic outbox WAL persistence failed: {e}"))
    }
    pub fn discard_uncommitted(&mut self, committed_seq: u64) -> usize {
        let b = self.entries.len();
        self.entries.retain(|e| e.seq <= committed_seq);
        b - self.entries.len()
    }
    pub fn upsert_entry(&mut self, entry: OutboxEntry) {
        if let Some(ex) = self.entries.iter_mut().find(|e| e.seq == entry.seq) {
            *ex = entry;
        } else {
            self.entries.push(entry);
            self.entries.sort_by_key(|e| e.seq);
        }
    }
    pub fn remove_seq(&mut self, seq: u64) {
        self.entries.retain(|e| e.seq != seq);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurableStateFile {
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub seq: u64,
    pub durable_words: Vec<u64>,
}
impl DurableStateFile {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("seq", JsonValue::Uint(self.seq)),
            (
                "durable_words",
                JsonValue::Array(
                    self.durable_words
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
        ])
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("durable state file must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "schema_version" | "behavior_id" | "seq" | "durable_words"
            ) {
                return Err(format!("unknown key '{k}' in durable state file"));
            }
        }
        let sv = v.req_u64("schema_version")?;
        if sv != 1 {
            return Err(format!(
                "unsupported durable state file schema_version {sv} (expected 1)"
            ));
        }
        let bid = BehaviorId::from_hex(v.req_str("behavior_id")?)
            .map_err(|e| format!("invalid behavior_id in state file: {e}"))?;
        let seq = v.req_u64("seq")?;
        let durable_words = v
            .req_array("durable_words")?
            .iter()
            .map(|x| {
                x.as_u64()
                    .ok_or_else(|| "durable_words entries must be u64".to_string())
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            schema_version: sv,
            behavior_id: bid,
            seq,
            durable_words,
        })
    }
    pub fn load_and_verify(path: &Path, expected_bid: BehaviorId) -> Result<Self, String> {
        let _ = reject_symlink_or_non_regular(path, "durable state file")?;
        let sf = Self::from_json(&load_json_verified(path, "state file")?)?;
        if sf.behavior_id != expected_bid {
            return Err(format!(
                "state file {} behavior_id ({}) does not match spec behavior_id ({expected_bid})",
                path.display(),
                sf.behavior_id
            ));
        }
        Ok(sf)
    }
    pub fn save_atomic(&self, path: &Path) -> Result<(), String> {
        atomic_write_private(path, self.to_json().to_pretty_string().as_bytes())
            .map_err(|e| format!("atomic state persistence failed: {e}"))
    }
}
