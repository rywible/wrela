//! Crash-safe transactional outbox/WAL (`<state_file>.outbox.wal`), exclusive advisory
//! lockfiles (`<path>.lock`), private `0600` atomic file writes, and shadow restart state
//! persistence (`<state_file>.shadows.json`).
//!
//! 100% safe Rust (`#![forbid(unsafe_code)]`), zero external dependencies.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};

use wrela_admit::json::{JsonValue, parse_json};
use wrela_spec::BehaviorId;

use crate::{DispatchedEffect, reject_symlink_or_non_regular};

static PRIVATE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static ACTIVE_FILE_LOCKS: OnceLock<Mutex<BTreeSet<PathBuf>>> = OnceLock::new();

fn active_locks() -> &'static Mutex<BTreeSet<PathBuf>> {
    ACTIVE_FILE_LOCKS.get_or_init(|| Mutex::new(BTreeSet::new()))
}

/// Derives the canonical transactional outbox WAL path `<state_file>.outbox.wal`.
pub fn outbox_wal_path(state_file: &Path) -> PathBuf {
    let mut os: OsString = state_file.as_os_str().to_os_string();
    os.push(".outbox.wal");
    PathBuf::from(os)
}

/// Derives the canonical shadow restart state sidecar path `<state_file>.shadows.json`.
pub fn shadow_state_path(state_file: &Path) -> PathBuf {
    let mut os: OsString = state_file.as_os_str().to_os_string();
    os.push(".shadows.json");
    PathBuf::from(os)
}

/// Derives the advisory lockfile path `<path>.lock`.
pub fn advisory_lock_path(path: &Path) -> PathBuf {
    let mut os: OsString = path.as_os_str().to_os_string();
    os.push(".lock");
    PathBuf::from(os)
}

fn prepare_private_parent(path: &Path) -> Result<&Path, String> {
    let _ = reject_symlink_or_non_regular(path, "private durable file")?;
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    if parent != Path::new(".") {
        match fs::symlink_metadata(parent) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "refusing symlink parent directory {}",
                        parent.display()
                    ));
                }
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {
                fs::create_dir_all(parent).map_err(|err| {
                    format!(
                        "failed to create parent directory {}: {err}",
                        parent.display()
                    )
                })?;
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

fn create_and_write_private_tmp(path: &Path, parent: &Path, bytes: &[u8]) -> Result<(PathBuf, File), String> {
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("wrela_private");
    let pid = std::process::id();
    let mut tmp_path = None;
    let mut tmp_file = None;

    for _ in 0..64 {
        let seq = PRIVATE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(".{file_name}.{pid}.{seq}.tmp"));
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        opts.mode(0o600);
        match opts.open(&candidate) {
            Ok(f) => {
                tmp_path = Some(candidate);
                tmp_file = Some(f);
                break;
            }
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "failed to create private temp file {}: {e}",
                    candidate.display()
                ));
            }
        }
    }

    let tmp_path = tmp_path.ok_or_else(|| {
        format!(
            "failed to allocate unique private temp file for {}",
            path.display()
        )
    })?;
    let mut file = tmp_file.expect("tmp_file set whenever tmp_path is Some");

    #[cfg(unix)]
    if let Err(e) = file.set_permissions(fs::Permissions::from_mode(0o600)) {
        drop(file);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "failed to set 0600 permissions on {}: {e}",
            tmp_path.display()
        ));
    }

    if let Err(e) = file.write_all(bytes) {
        drop(file);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("failed to write {}: {e}", tmp_path.display()));
    }
    Ok((tmp_path, file))
}

fn finish_private_rename(tmp_path: &Path, path: &Path) -> Result<(), String> {
    if let Err(e) = reject_symlink_or_non_regular(path, "private durable file") {
        let _ = fs::remove_file(tmp_path);
        return Err(e);
    }
    if let Err(e) = fs::rename(tmp_path, path) {
        let _ = fs::remove_file(tmp_path);
        return Err(format!(
            "failed to atomically rename {} -> {}: {e}",
            tmp_path.display(),
            path.display()
        ));
    }
    Ok(())
}

/// Atomically writes `bytes` to `path` with strict `0600` owner-only permissions on Unix,
/// rejecting symlinks on `path` and its parent directory, fsyncing the temp file, atomically
/// renaming into place, and fsyncing the parent directory.
pub fn atomic_write_private(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = prepare_private_parent(path)?;
    let (tmp_path, file) = create_and_write_private_tmp(path, parent, bytes)?;
    if let Err(e) = file.sync_all() {
        drop(file);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("failed to fsync {}: {e}", tmp_path.display()));
    }
    drop(file);
    finish_private_rename(&tmp_path, path)?;
    if let Ok(dir) = File::open(parent) {
        let _ = dir.sync_all();
    }
    Ok(())
}

/// Atomically writes an ephemeral `0600` private file (`open(0600) + write + rename`) without
/// `fsync`, used only when `--state-file` durability is disabled and no outbound effects are staged.
pub fn atomic_write_private_unsynced(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = prepare_private_parent(path)?;
    let (tmp_path, file) = create_and_write_private_tmp(path, parent, bytes)?;
    drop(file);
    finish_private_rename(&tmp_path, path)
}

/// Atomically and durably commits two `0600` private files (`first_path` then `second_path`) in
/// one batched journal commit: writes both temp files before syncing, renames `first_path` before
/// `second_path`, and performs a single parent-directory `fsync` when they share a parent.
pub fn atomic_write_private_pair(
    first_path: &Path,
    first_bytes: &[u8],
    second_path: &Path,
    second_bytes: &[u8],
) -> Result<(), String> {
    let parent1 = prepare_private_parent(first_path)?;
    let parent2 = prepare_private_parent(second_path)?;
    let (tmp1, file1) = create_and_write_private_tmp(first_path, parent1, first_bytes)?;
    let (tmp2, file2) = match create_and_write_private_tmp(second_path, parent2, second_bytes) {
        Ok(pair) => pair,
        Err(e) => {
            drop(file1);
            let _ = fs::remove_file(&tmp1);
            return Err(e);
        }
    };
    if let Err(e) = file1.sync_data().and_then(|()| file2.sync_data()) {
        drop(file1);
        drop(file2);
        let _ = fs::remove_file(&tmp1);
        let _ = fs::remove_file(&tmp2);
        return Err(format!("failed to fsync paired private files: {e}"));
    }
    drop(file1);
    drop(file2);
    if let Err(e) = finish_private_rename(&tmp1, first_path) {
        let _ = fs::remove_file(&tmp2);
        return Err(e);
    }
    finish_private_rename(&tmp2, second_path)?;
    if let Ok(dir) = File::open(parent1) {
        let _ = dir.sync_all();
    }
    if parent2 != parent1
        && let Ok(dir) = File::open(parent2)
    {
        let _ = dir.sync_all();
    }
    Ok(())
}

/// Exclusive advisory lockfile guard preventing concurrent `ServeRuntime` corruption on
/// `--state-file` and `--out-log`.
pub struct ExclusiveFileLock {
    canon_key: PathBuf,
    lock_path: PathBuf,
}

impl ExclusiveFileLock {
    /// Acquires an exclusive lock for `target_path` (creating `<target_path>.lock` with `0600`
    /// mode and tracking active in-process locks to reject same-process concurrent opens too).
    pub fn acquire(target_path: &Path, label: &str) -> Result<Self, String> {
        let lock_path = advisory_lock_path(target_path);
        let _ = reject_symlink_or_non_regular(&lock_path, "advisory lockfile")?;

        if let Some(parent) = lock_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|e| {
                format!(
                    "failed to create parent directory for {label} lockfile {}: {e}",
                    lock_path.display()
                )
            })?;
        }

        let canon_key = canonical_lock_key(&lock_path);

        // 1. Guard against same-process concurrent `ServeRuntime` opens.
        {
            let mut set = active_locks()
                .lock()
                .map_err(|_| "advisory lock registry poisoned".to_string())?;
            if !set.insert(canon_key.clone()) {
                return Err(format!(
                    "concurrent access refused: {label} '{}' is already locked by an active ServeRuntime",
                    target_path.display()
                ));
            }
        }

        // 2. Acquire cross-process exclusive lockfile via `O_CREAT | O_EXCL` (`create_new(true)`).
        match try_create_lockfile(&lock_path) {
            Ok(()) => Ok(Self {
                canon_key,
                lock_path,
            }),
            Err(CreateLockErr::AlreadyExists) => {
                // Check whether the existing lock belongs to a dead process (stale lock).
                if lockfile_owner_is_dead(&lock_path) {
                    let _ = fs::remove_file(&lock_path);
                    if try_create_lockfile(&lock_path).is_ok() {
                        return Ok(Self {
                            canon_key,
                            lock_path,
                        });
                    }
                }
                if let Ok(mut set) = active_locks().lock() {
                    set.remove(&canon_key);
                }
                Err(format!(
                    "concurrent access refused: {label} '{}' is locked ({})",
                    target_path.display(),
                    lock_path.display()
                ))
            }
            Err(CreateLockErr::Io(msg)) => {
                if let Ok(mut set) = active_locks().lock() {
                    set.remove(&canon_key);
                }
                Err(format!(
                    "failed to acquire lockfile {} for {label}: {msg}",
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
        if let Ok(mut set) = active_locks().lock() {
            set.remove(&self.canon_key);
        }
    }
}

enum CreateLockErr {
    AlreadyExists,
    Io(String),
}

fn try_create_lockfile(lock_path: &Path) -> Result<(), CreateLockErr> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    opts.mode(0o600);
    match opts.open(lock_path) {
        Ok(mut f) => {
            #[cfg(unix)]
            let _ = f.set_permissions(fs::Permissions::from_mode(0o600));
            let content = format!("pid={}\n", std::process::id());
            if let Err(e) = f.write_all(content.as_bytes()).and_then(|()| f.sync_all()) {
                drop(f);
                let _ = fs::remove_file(lock_path);
                return Err(CreateLockErr::Io(e.to_string()));
            }
            Ok(())
        }
        Err(e) if e.kind() == ErrorKind::AlreadyExists => Err(CreateLockErr::AlreadyExists),
        Err(e) => Err(CreateLockErr::Io(e.to_string())),
    }
}

fn canonical_lock_key(lock_path: &Path) -> PathBuf {
    let parent = match lock_path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let canon_parent = fs::canonicalize(parent).unwrap_or_else(|_| parent.to_path_buf());
    match lock_path.file_name() {
        Some(name) => canon_parent.join(name),
        None => lock_path.to_path_buf(),
    }
}

fn lockfile_owner_is_dead(lock_path: &Path) -> bool {
    let Ok(text) = fs::read_to_string(lock_path) else {
        return false;
    };
    let Some(pid_str) = text.trim().strip_prefix("pid=") else {
        return false;
    };
    let Ok(pid) = pid_str.trim().parse::<u32>() else {
        return false;
    };
    if pid == 0 {
        return true;
    }
    if pid == std::process::id() {
        // Same PID, yet not in `ACTIVE_FILE_LOCKS`: leftover from an earlier crashed run that
        // happened to share this PID, or manually planted stale lock.
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        let proc_dir = PathBuf::from(format!("/proc/{pid}"));
        if !proc_dir.exists() {
            return true;
        }
        if let Ok(stat) = fs::read_to_string(proc_dir.join("stat"))
            && let Some(rparen) = stat.rfind(')')
            && let Some(state_ch) = stat[rparen + 1..].trim_start().chars().next()
            && state_ch == 'Z'
        {
            return true;
        }
        false
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = pid;
        false
    }
}

/// One pending committed transaction's outbound effects tracked in `<state_file>.outbox.wal`.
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
                JsonValue::Array(self.effects.iter().map(DispatchedEffect::to_wal_json).collect()),
            ),
            ("out_log_acked", JsonValue::Bool(self.out_log_acked)),
            (
                "adapter_acked_count",
                JsonValue::from(self.adapter_acked_count),
            ),
            ("adapters_required", JsonValue::Bool(self.adapters_required)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let _ = val
            .as_object()
            .ok_or_else(|| "outbox WAL entry must be a JSON object".to_string())?;
        let seq = val.req_u64("seq")?;
        let eff_arr = val.req_array("effects")?;
        let mut effects = Vec::with_capacity(eff_arr.len());
        for item in eff_arr {
            let eff_seq = item.req_u64("seq")?;
            let index = usize::try_from(item.req_u64("index")?)
                .map_err(|_| "outbox effect index exceeds usize".to_string())?;
            let tag = item.req_u64("tag")?;
            let port = item.req_str("port")?.to_string();
            let args_arr = item.req_array("args")?;
            let mut args = Vec::with_capacity(args_arr.len());
            for a in args_arr {
                args.push(
                    a.as_u64()
                        .ok_or_else(|| "outbox effect arg must be u64".to_string())?,
                );
            }
            let secret_arg_mask = item
                .get("secret_arg_mask")
                .and_then(JsonValue::as_u64)
                .map(|v| (v & 0xff) as u8)
                .unwrap_or(0);
            effects.push(DispatchedEffect {
                seq: eff_seq,
                index,
                tag,
                port,
                args,
                secret_arg_mask,
            });
        }
        let out_log_acked = val.get("out_log_acked").and_then(JsonValue::as_bool).unwrap_or(false);
        let adapter_acked_count = val
            .get("adapter_acked_count")
            .and_then(JsonValue::as_u64)
            .map(|n| usize::try_from(n).unwrap_or(usize::MAX))
            .unwrap_or(0);
        let adapters_required = val
            .get("adapters_required")
            .and_then(JsonValue::as_bool)
            .unwrap_or(false);
        Ok(Self {
            seq,
            effects,
            out_log_acked,
            adapter_acked_count,
            adapters_required,
        })
    }
}

/// Crash-safe transactional outbox WAL stored atomically at `<state_file>.outbox.wal` (`0600`).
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

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let entries_obj = val
            .as_object()
            .ok_or_else(|| "outbox WAL must be a JSON object".to_string())?;
        const ALLOWED: &[&str] = &["schema_version", "behavior_id", "entries"];
        for (k, _) in entries_obj {
            if !ALLOWED.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' in outbox WAL"));
            }
        }
        let schema_version = val.req_u64("schema_version")?;
        if schema_version != 1 {
            return Err(format!(
                "unsupported outbox WAL schema_version {schema_version} (expected 1)"
            ));
        }
        let behavior_id = BehaviorId::from_hex(val.req_str("behavior_id")?)
            .map_err(|e| format!("invalid behavior_id in outbox WAL: {e}"))?;
        let raw_entries = val.req_array("entries")?;
        let mut entries = Vec::with_capacity(raw_entries.len());
        for item in raw_entries {
            entries.push(OutboxEntry::from_json(item)?);
        }
        entries.sort_by_key(|e| e.seq);
        Ok(Self {
            schema_version,
            behavior_id,
            entries,
        })
    }

    /// Loads `<state_file>.outbox.wal` if present, refusing symlinks and verifying `behavior_id`.
    pub fn load_or_empty(
        path: &Path,
        expected_behavior_id: BehaviorId,
    ) -> Result<Self, String> {
        if !reject_symlink_or_non_regular(path, "outbox WAL")? {
            return Ok(Self::empty(expected_behavior_id));
        }
        let text = fs::read_to_string(path)
            .map_err(|e| format!("failed to read outbox WAL {}: {e}", path.display()))?;
        let val = parse_json(&text)
            .map_err(|e| format!("malformed outbox WAL {}: {e}", path.display()))?;
        let wal = Self::from_json(&val)?;
        if wal.behavior_id != expected_behavior_id {
            return Err(format!(
                "outbox WAL {} behavior_id ({}) does not match spec behavior_id ({expected_behavior_id})",
                path.display(),
                wal.behavior_id
            ));
        }
        Ok(wal)
    }

    /// Atomically persists the outbox WAL with `0600` mode + fsync + rename + dir_fsync.
    pub fn save_atomic(&self, path: &Path) -> Result<(), String> {
        let bytes = self.to_json().to_pretty_string().into_bytes();
        atomic_write_private(path, &bytes)
            .map_err(|e| format!("atomic outbox WAL persistence failed: {e}"))
    }

    /// Discards uncommitted entries (`entry.seq > committed_seq`) left over from a crash
    /// between outbox staging and `DurableStateFile` commit. Returns count discarded.
    pub fn discard_uncommitted(&mut self, committed_seq: u64) -> usize {
        let before = self.entries.len();
        self.entries.retain(|e| e.seq <= committed_seq);
        before - self.entries.len()
    }

    pub fn upsert_entry(&mut self, entry: OutboxEntry) {
        if let Some(existing) = self.entries.iter_mut().find(|e| e.seq == entry.seq) {
            *existing = entry;
        } else {
            self.entries.push(entry);
            self.entries.sort_by_key(|e| e.seq);
        }
    }

    pub fn remove_seq(&mut self, seq: u64) {
        self.entries.retain(|e| e.seq != seq);
    }
}

/// Persisted durable state snapshot for a single shadow instance across server restarts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedShadowState {
    pub behavior_id: BehaviorId,
    pub seq: u64,
    pub durable_words: Vec<u64>,
}

/// Sidecar file `<state_file>.shadows.json` keeping shadow durable states synchronized across
/// restarts (written atomically with `0600` permissions).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ShadowStateFile {
    pub shadows: BTreeMap<String, PersistedShadowState>,
}

impl ShadowStateFile {
    pub fn load_or_empty(path: &Path) -> Result<Self, String> {
        if !reject_symlink_or_non_regular(path, "shadow state file")? {
            return Ok(Self::default());
        }
        let text = fs::read_to_string(path)
            .map_err(|e| format!("failed to read shadow state file {}: {e}", path.display()))?;
        let val = parse_json(&text)
            .map_err(|e| format!("malformed shadow state file {}: {e}", path.display()))?;
        let obj = val
            .as_object()
            .ok_or_else(|| "shadow state file must be a JSON object".to_string())?;
        let _ = obj;
        let schema_version = val.req_u64("schema_version")?;
        if schema_version != 1 {
            return Err(format!(
                "unsupported shadow state file schema_version {schema_version} (expected 1)"
            ));
        }
        let shadows_obj = val.req_object("shadows")?;
        let mut shadows = BTreeMap::new();
        for (sid, s_val) in shadows_obj.as_object().unwrap_or(&[]) {
            let behavior_id = BehaviorId::from_hex(s_val.req_str("behavior_id")?)
                .map_err(|e| format!("invalid shadow '{sid}' behavior_id: {e}"))?;
            let seq = s_val.req_u64("seq")?;
            let words_arr = s_val.req_array("durable_words")?;
            let mut durable_words = Vec::with_capacity(words_arr.len());
            for w in words_arr {
                durable_words.push(
                    w.as_u64()
                        .ok_or_else(|| format!("shadow '{sid}' durable_words must be u64"))?,
                );
            }
            shadows.insert(
                sid.clone(),
                PersistedShadowState {
                    behavior_id,
                    seq,
                    durable_words,
                },
            );
        }
        Ok(Self { shadows })
    }

    pub fn save_atomic(&self, path: &Path) -> Result<(), String> {
        let mut shadow_entries = Vec::with_capacity(self.shadows.len());
        for (sid, st) in &self.shadows {
            shadow_entries.push((
                sid.clone(),
                JsonValue::object(vec![
                    ("behavior_id", JsonValue::Str(st.behavior_id.to_hex())),
                    ("seq", JsonValue::Uint(st.seq)),
                    (
                        "durable_words",
                        JsonValue::Array(
                            st.durable_words
                                .iter()
                                .copied()
                                .map(JsonValue::Uint)
                                .collect(),
                        ),
                    ),
                ]),
            ));
        }
        let doc = JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("shadows", JsonValue::Object(shadow_entries)),
        ]);
        let bytes = doc.to_pretty_string().into_bytes();
        atomic_write_private(path, &bytes)
            .map_err(|e| format!("atomic shadow state persistence failed: {e}"))
    }
}
