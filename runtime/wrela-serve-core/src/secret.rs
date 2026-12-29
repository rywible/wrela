//! ABI-enforced disjoint `PUBLIC_OUT_BASE` / `SECRET_STATE_BASE` secrecy isolation.
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{Ordering, compiler_fence};
use std::{fmt, fs};

pub use wrela_admit::elf::{PUBLIC_OUT_BASE, SECRET_STATE_BASE};
use wrela_admit::json::JsonValue;

pub const REDACTED_SECRET_MARKER: &str = "[REDACTED_SECRET]";
#[cfg(unix)]
pub(crate) const O_NOFOLLOW: i32 = if cfg!(not(target_os = "linux")) {
    0x0100
} else if cfg!(any(
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "powerpc",
    target_arch = "powerpc64"
)) {
    0x10000
} else {
    0x20000
};

pub fn parse_secret_fields_csv(raw: &str) -> Result<Vec<usize>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("--secret-fields value must not be empty".into());
    }
    trimmed
        .split(',')
        .map(|p| {
            let t = p.trim();
            if t.is_empty() {
                Err(format!("empty index in --secret-fields '{raw}'"))
            } else {
                t.parse::<usize>().map_err(|e| {
                    format!("invalid state word index '{t}' in --secret-fields '{raw}': {e}")
                })
            }
        })
        .collect::<Result<BTreeSet<_>, _>>()
        .map(|s| s.into_iter().collect())
}

pub fn secret_state_path(base: &Path) -> PathBuf {
    let mut os: OsString = base.components().collect::<PathBuf>().into_os_string();
    os.push(".secret_state");
    PathBuf::from(os)
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PublicOutSlice {
    words: Vec<u64>,
}
impl PublicOutSlice {
    pub fn new(words: Vec<u64>) -> Self {
        Self { words }
    }
    pub fn words(&self) -> &[u64] {
        &self.words
    }
    pub fn to_json(&self) -> JsonValue {
        JsonValue::Array(self.words.iter().copied().map(JsonValue::Uint).collect())
    }
}

/// Opaque secret region mapped to `SECRET_STATE_BASE` (`0x4002_0000`) & `0600` disk files.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct OpaqueSecretBlob {
    bytes: Vec<u8>,
}
impl fmt::Debug for OpaqueSecretBlob {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "OpaqueSecretBlob(<{} bytes redacted>)", self.bytes.len())
    }
}
impl Drop for OpaqueSecretBlob {
    fn drop(&mut self) {
        self.bytes.fill(0);
        compiler_fence(Ordering::SeqCst);
        self.bytes.clear();
    }
}
impl OpaqueSecretBlob {
    pub fn zeroed(word_count: usize) -> Self {
        Self {
            bytes: vec![0u8; word_count.saturating_mul(8)],
        }
    }
    pub fn from_raw_bytes(bytes: Vec<u8>) -> Self {
        Self { bytes }
    }
    pub fn from_secret_words(words: &[u64]) -> Self {
        Self {
            bytes: words.iter().flat_map(|w| w.to_le_bytes()).collect(),
        }
    }
    pub fn byte_len(&self) -> usize {
        self.bytes.len()
    }
    pub fn word_len(&self) -> usize {
        self.bytes.len() / 8
    }
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }
    pub fn ct_eq(&self, other: &Self) -> bool {
        self.bytes.len() == other.bytes.len()
            && self
                .bytes
                .iter()
                .zip(&other.bytes)
                .fold(0u8, |a, (x, y)| a | (x ^ y))
                == 0
    }
    pub(crate) fn raw_bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn sha256(&self) -> wrela_admit::sha256::Digest {
        wrela_admit::sha256::sha256(&self.bytes)
    }
    pub fn save_private_0600(&self, path: &Path) -> Result<(), String> {
        crate::outbox::atomic_write_private(path, &self.bytes)
            .map_err(|e| format!("SECRET_STATE_BASE persist failed: {e}"))
    }
    pub fn load_private_0600_any_len(path: &Path) -> Result<Self, String> {
        let _ = crate::outbox::reject_symlink_or_non_regular(path, "SECRET_STATE_BASE")?;
        let mut opts = fs::OpenOptions::new();
        opts.read(true);
        #[cfg(unix)]
        opts.custom_flags(O_NOFOLLOW);
        let mut file = opts
            .open(path)
            .map_err(|e| format!("failed to open SECRET_STATE_BASE {}: {e}", path.display()))?;
        let meta = file
            .metadata()
            .map_err(|e| format!("failed to stat SECRET_STATE_BASE {}: {e}", path.display()))?;
        if !meta.file_type().is_file() {
            return Err(format!(
                "refusing non-regular file for SECRET_STATE_BASE {}",
                path.display()
            ));
        }
        #[cfg(unix)]
        if (meta.permissions().mode() & 0o077) != 0 {
            return Err(format!(
                "SECRET_STATE_BASE file {} must have 0600 permissions",
                path.display()
            ));
        }
        let mut blob = Self { bytes: Vec::new() };
        file.read_to_end(&mut blob.bytes)
            .map_err(|e| format!("failed to read SECRET_STATE_BASE {}: {e}", path.display()))?;
        Ok(blob)
    }
    pub fn load_private_0600_if_exists(path: &Path) -> Result<Option<Self>, String> {
        if !crate::outbox::reject_symlink_or_non_regular(path, "SECRET_STATE_BASE")? {
            return Ok(None);
        }
        Self::load_private_0600_any_len(path).map(Some)
    }
    pub fn load_private_0600(path: &Path, expected_words: usize) -> Result<Self, String> {
        let blob = Self::load_private_0600_any_len(path)?;
        if blob.bytes.len() != expected_words * 8 {
            Err(format!(
                "SECRET_STATE_BASE {} length {} != expected {}",
                path.display(),
                blob.bytes.len(),
                expected_words * 8
            ))
        } else {
            Ok(blob)
        }
    }
    pub fn copy_into_in_base(
        &self,
        state: &mut [u64],
        secret_indices: &[usize],
    ) -> Result<(), String> {
        if self.bytes.len() != secret_indices.len() * 8 {
            return Err("SECRET_STATE_BASE word count mismatch".into());
        }
        for (slot, &idx) in secret_indices.iter().enumerate() {
            *state
                .get_mut(idx)
                .ok_or_else(|| format!("secret word index {idx} out of bounds"))? =
                u64::from_le_bytes(self.bytes[slot * 8..(slot + 1) * 8].try_into().unwrap());
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ServeRunRegions {
    pub public_out: PublicOutSlice,
    pub secret_state: OpaqueSecretBlob,
}
impl ServeRunRegions {
    pub fn new(public_out: PublicOutSlice, secret_state: OpaqueSecretBlob) -> Self {
        Self {
            public_out,
            secret_state,
        }
    }
    pub fn split_state(state: &[u64], secret_indices: &[usize]) -> Self {
        let (mut pub_w, mut sec_w) = (
            Vec::with_capacity(state.len()),
            Vec::with_capacity(secret_indices.len()),
        );
        for (idx, &w) in state.iter().enumerate() {
            if secret_indices.contains(&idx) {
                sec_w.push(w);
            } else {
                pub_w.push(w);
            }
        }
        Self {
            public_out: PublicOutSlice::new(pub_w),
            secret_state: OpaqueSecretBlob::from_secret_words(&sec_w),
        }
    }
    pub fn from_abi_split(
        public_out: PublicOutSlice,
        secret_state: OpaqueSecretBlob,
        total: usize,
        abi_sec: &[usize],
        all_sec: &[usize],
    ) -> Result<Self, String> {
        if abi_sec == all_sec {
            return Ok(Self {
                public_out,
                secret_state,
            });
        }
        let mut full = Self {
            public_out,
            secret_state,
        }
        .assemble_in_base(total, abi_sec)?;
        let res = Self::split_state(&full, all_sec);
        full.fill(0);
        Ok(res)
    }
    pub fn assemble_in_base(
        &self,
        total_words: usize,
        secret_indices: &[usize],
    ) -> Result<Vec<u64>, String> {
        let (mut out, mut p_it) = (
            vec![0u64; total_words],
            self.public_out.words().iter().copied(),
        );
        for (idx, slot) in out.iter_mut().enumerate() {
            if !secret_indices.contains(&idx) {
                *slot = p_it
                    .next()
                    .ok_or_else(|| "PUBLIC_OUT_BASE underflow".to_string())?;
            }
        }
        self.secret_state
            .copy_into_in_base(&mut out, secret_indices)?;
        Ok(out)
    }
    pub fn public_state_masked(&self, total_words: usize, secret_indices: &[usize]) -> Vec<u64> {
        let (mut out, mut p_it) = (
            vec![0u64; total_words],
            self.public_out.words().iter().copied(),
        );
        for (idx, slot) in out.iter_mut().enumerate() {
            if !secret_indices.contains(&idx) {
                *slot = p_it.next().unwrap_or(0);
            }
        }
        out
    }
}

/// Pure-data ABI secrecy mask governing redaction across TCP, `--out-log`, and `SidecarFrame`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SecretMask {
    pub word_indices: BTreeSet<usize>,
    pub handler_args: BTreeSet<(u64, usize)>,
    pub handler_name_args: BTreeSet<(String, usize)>,
    pub secret_reply_cmds: BTreeSet<u64>,
    pub secret_reply_handlers: BTreeSet<String>,
    pub secret_effect_args: BTreeSet<(String, usize)>,
}
impl SecretMask {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn is_empty(&self) -> bool {
        self.word_indices.is_empty()
            && self.handler_args.is_empty()
            && self.handler_name_args.is_empty()
            && self.secret_reply_cmds.is_empty()
            && self.secret_reply_handlers.is_empty()
            && self.secret_effect_args.is_empty()
    }
    pub fn is_secret_word(&self, idx: usize) -> bool {
        self.word_indices.contains(&idx)
    }
    pub fn is_secret_handler_arg_for(&self, cmd_id: u64, hname: &str, arg_idx: usize) -> bool {
        self.handler_args.contains(&(cmd_id, arg_idx))
            || self
                .handler_name_args
                .contains(&(hname.to_string(), arg_idx))
    }
    pub fn is_secret_reply(&self, cmd_id: u64, hname: &str) -> bool {
        self.secret_reply_cmds.contains(&cmd_id) || self.secret_reply_handlers.contains(hname)
    }
    pub fn is_secret_effect_arg(&self, port: &str, arg_idx: usize) -> bool {
        self.secret_effect_args
            .contains(&(port.to_string(), arg_idx))
    }
    pub fn effect_secret_arg_mask(&self, port: &str, arity: usize) -> u8 {
        (0..arity.min(8)).fold(0u8, |m, i| {
            if self.is_secret_effect_arg(port, i) {
                m | (1 << i)
            } else {
                m
            }
        })
    }
    pub fn secret_word_indices(&self) -> Vec<usize> {
        self.word_indices.iter().copied().collect()
    }
    pub fn scrub_state_slice(&self, state: &[u64]) -> JsonValue {
        JsonValue::Array(
            state
                .iter()
                .enumerate()
                .map(|(i, &w)| {
                    if self.is_secret_word(i) {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(w)
                    }
                })
                .collect(),
        )
    }
    pub fn redact_args_array(
        &self,
        cmd_id: u64,
        hname: &str,
        mut args: [u64; 3],
    ) -> ([u64; 3], Vec<usize>) {
        let mut red = Vec::new();
        for (i, slot) in args.iter_mut().enumerate() {
            if self.is_secret_handler_arg_for(cmd_id, hname, i) {
                *slot = 0;
                red.push(i);
            }
        }
        (args, red)
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let mut m = Self::new();
        let idx = |x: &JsonValue| {
            usize::try_from(x.as_u64().ok_or("expected u64")?).map_err(|_| "overflow".to_string())
        };
        for x in v
            .get("word_indices")
            .and_then(JsonValue::as_array)
            .into_iter()
            .flatten()
        {
            m.word_indices.insert(idx(x)?);
        }
        for p in v
            .get("handler_args")
            .and_then(JsonValue::as_array)
            .into_iter()
            .flatten()
        {
            let a = p.as_array().filter(|a| a.len() == 2).ok_or("bad pair")?;
            m.handler_args
                .insert((a[0].as_u64().ok_or("cmd")?, idx(&a[1])?));
        }
        for p in v
            .get("handler_name_args")
            .and_then(JsonValue::as_array)
            .into_iter()
            .flatten()
        {
            let a = p.as_array().filter(|a| a.len() == 2).ok_or("bad pair")?;
            m.handler_name_args
                .insert((a[0].as_str().ok_or("name")?.into(), idx(&a[1])?));
        }
        for x in v
            .get("secret_reply_cmds")
            .and_then(JsonValue::as_array)
            .into_iter()
            .flatten()
        {
            m.secret_reply_cmds.insert(x.as_u64().ok_or("cmd")?);
        }
        for x in v
            .get("secret_reply_handlers")
            .and_then(JsonValue::as_array)
            .into_iter()
            .flatten()
        {
            m.secret_reply_handlers
                .insert(x.as_str().ok_or("name")?.into());
        }
        for p in v
            .get("secret_effect_args")
            .and_then(JsonValue::as_array)
            .into_iter()
            .flatten()
        {
            let a = p.as_array().filter(|a| a.len() == 2).ok_or("bad pair")?;
            m.secret_effect_args
                .insert((a[0].as_str().ok_or("port")?.into(), idx(&a[1])?));
        }
        Ok(m)
    }
}
