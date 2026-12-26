//! ABI-enforced disjoint `PUBLIC_OUT_BASE` / `SECRET_STATE_BASE` secrecy isolation.
//! Never parses `.wrela` source or regex-scrubs JSON at runtime.
use std::{collections::{BTreeMap, BTreeSet}, ffi::OsString, fmt, fs, io::Read, path::{Path, PathBuf}, sync::atomic::{Ordering, compiler_fence}};
#[cfg(unix)] use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use wrela_admit::json::JsonValue;
use wrela_spec::{CheckedSpec, TopItem, TypeExpr, VocabItem};
pub use wrela_admit::elf::{PUBLIC_OUT_BASE, SECRET_STATE_BASE};
pub const REDACTED_SECRET_MARKER: &str = "[REDACTED_SECRET]";
#[cfg(unix)] const O_NOFOLLOW: i32 = if cfg!(not(target_os = "linux")) { 0x0100 } else if cfg!(any(target_arch = "aarch64", target_arch = "arm", target_arch = "powerpc", target_arch = "powerpc64")) { 0x10000 } else { 0x20000 };

pub fn parse_secret_fields_csv(raw: &str) -> Result<Vec<usize>, String> {
    let trimmed = raw.trim(); if trimmed.is_empty() { return Err("--secret-fields value must not be empty".to_string()); }
    trimmed.split(',').map(|p| { let t = p.trim(); if t.is_empty() { Err(format!("empty index in --secret-fields '{raw}'")) } else { t.parse::<usize>().map_err(|e| format!("invalid state word index '{t}' in --secret-fields '{raw}': {e}")) } }).collect::<Result<BTreeSet<_>, _>>().map(|s| s.into_iter().collect())
}
pub fn secret_state_path(base: &Path) -> PathBuf { let mut os: OsString = base.components().collect::<PathBuf>().into_os_string(); os.push(".secret_state"); PathBuf::from(os) }

/// Public output words strictly mapped to `PUBLIC_OUT_BASE` (`0x4001_c000`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PublicOutSlice { words: Vec<u64> }
impl PublicOutSlice {
    pub fn new(words: Vec<u64>) -> Self { Self { words } }
    pub fn words(&self) -> &[u64] { &self.words }
    pub fn to_json(&self) -> JsonValue { JsonValue::Array(self.words.iter().copied().map(JsonValue::Uint).collect()) }
}
/// Strictly opaque secret region mapped to `SECRET_STATE_BASE` (`0x4002_0000`) & `0600` disk files.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct OpaqueSecretBlob { bytes: Vec<u8> }
impl fmt::Debug for OpaqueSecretBlob { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "OpaqueSecretBlob(<{} bytes redacted>)", self.bytes.len()) } }
impl Drop for OpaqueSecretBlob { fn drop(&mut self) { self.bytes.fill(0); compiler_fence(Ordering::SeqCst); self.bytes.clear(); } }
impl OpaqueSecretBlob {
    pub fn zeroed(word_count: usize) -> Self { Self { bytes: vec![0u8; word_count.saturating_mul(8)] } }
    pub fn from_raw_bytes(bytes: Vec<u8>) -> Self { Self { bytes } }
    pub fn from_secret_words(words: &[u64]) -> Self { Self { bytes: words.iter().flat_map(|w| w.to_le_bytes()).collect() } }
    pub fn byte_len(&self) -> usize { self.bytes.len() }
    pub fn word_len(&self) -> usize { self.bytes.len() / 8 }
    pub fn is_empty(&self) -> bool { self.bytes.is_empty() }
    pub fn ct_eq(&self, other: &Self) -> bool { self.bytes.len() == other.bytes.len() && self.bytes.iter().zip(&other.bytes).fold(0u8, |a, (x, y)| a | (x ^ y)) == 0 }
    pub(crate) fn raw_bytes(&self) -> &[u8] { &self.bytes }
    pub fn save_private_0600(&self, path: &Path) -> Result<(), String> { crate::outbox::atomic_write_private(path, &self.bytes).map_err(|e| format!("SECRET_STATE_BASE persist failed: {e}")) }
    pub fn load_private_0600(path: &Path, expected_words: usize) -> Result<Self, String> {
        let mut opts = fs::OpenOptions::new(); opts.read(true); #[cfg(unix)] opts.custom_flags(O_NOFOLLOW);
        let mut file = opts.open(path).map_err(|e| format!("failed to open SECRET_STATE_BASE {}: {e}", path.display()))?;
        let meta = file.metadata().map_err(|e| format!("failed to stat SECRET_STATE_BASE {}: {e}", path.display()))?;
        if !meta.file_type().is_file() { return Err(format!("refusing non-regular file for SECRET_STATE_BASE {}", path.display())); }
        #[cfg(unix)] if (meta.permissions().mode() & 0o077) != 0 { return Err(format!("SECRET_STATE_BASE file {} must have 0600 permissions", path.display())); }
        let mut bytes = Vec::with_capacity(expected_words.saturating_mul(8));
        file.read_to_end(&mut bytes).map_err(|e| format!("failed to read SECRET_STATE_BASE {}: {e}", path.display()))?;
        let blob = Self { bytes };
        if blob.bytes.len() != expected_words * 8 { Err(format!("SECRET_STATE_BASE {} length {} != expected {}", path.display(), blob.bytes.len(), expected_words * 8)) } else { Ok(blob) }
    }
    pub(crate) fn copy_into_in_base(&self, state: &mut [u64], secret_indices: &[usize]) -> Result<(), String> {
        if self.bytes.len() != secret_indices.len() * 8 { return Err("SECRET_STATE_BASE word count mismatch".into()); }
        for (slot, &idx) in secret_indices.iter().enumerate() { *state.get_mut(idx).ok_or_else(|| format!("secret word index {idx} out of bounds"))? = u64::from_le_bytes(self.bytes[slot * 8..(slot + 1) * 8].try_into().unwrap()); } Ok(())
    }
}
/// Disjoint runtime region pair: `public_out` (`PUBLIC_OUT_BASE`) + opaque `secret_state` (`SECRET_STATE_BASE`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ServeRunRegions { pub public_out: PublicOutSlice, pub secret_state: OpaqueSecretBlob }
impl ServeRunRegions {
    pub fn new(public_out: PublicOutSlice, secret_state: OpaqueSecretBlob) -> Self { Self { public_out, secret_state } }
    pub fn split_state(state: &[u64], secret_indices: &[usize]) -> Self {
        let (mut pub_w, mut sec_w) = (Vec::with_capacity(state.len()), Vec::with_capacity(secret_indices.len()));
        for (idx, &w) in state.iter().enumerate() { if secret_indices.contains(&idx) { sec_w.push(w); } else { pub_w.push(w); } }
        Self { public_out: PublicOutSlice::new(pub_w), secret_state: OpaqueSecretBlob::from_secret_words(&sec_w) }
    }
    pub fn from_abi_split(public_out: PublicOutSlice, secret_state: OpaqueSecretBlob, total: usize, abi_sec: &[usize], all_sec: &[usize]) -> Result<Self, String> {
        if abi_sec == all_sec { return Ok(Self { public_out, secret_state }); }
        let mut full = Self { public_out, secret_state }.assemble_in_base(total, abi_sec)?; let res = Self::split_state(&full, all_sec); full.fill(0); Ok(res)
    }
    pub fn assemble_in_base(&self, total_words: usize, secret_indices: &[usize]) -> Result<Vec<u64>, String> {
        let (mut out, mut p_it) = (vec![0u64; total_words], self.public_out.words().iter().copied());
        for (idx, slot) in out.iter_mut().enumerate() { if !secret_indices.contains(&idx) { *slot = p_it.next().ok_or_else(|| "PUBLIC_OUT_BASE underflow".to_string())?; } }
        self.secret_state.copy_into_in_base(&mut out, secret_indices)?; Ok(out)
    }
    pub fn public_state_masked(&self, total_words: usize, secret_indices: &[usize]) -> Vec<u64> {
        let (mut out, mut p_it) = (vec![0u64; total_words], self.public_out.words().iter().copied());
        for (idx, slot) in out.iter_mut().enumerate() { if !secret_indices.contains(&idx) { *slot = p_it.next().unwrap_or(0); } } out
    }
}
fn ty_is_secret(ty: &TypeExpr, adts: &BTreeMap<&str, Vec<&TypeExpr>>, depth: usize) -> bool {
    if depth == 0 || ty.is_secret() { return true; }
    match ty {
        TypeExpr::Graded { inner, .. } | TypeExpr::Option { inner } | TypeExpr::Dist { inner } => ty_is_secret(&inner.node, adts, depth - 1),
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => ty_is_secret(&elem.node, adts, depth - 1),
        TypeExpr::Map { key, val, .. } => ty_is_secret(&key.node, adts, depth - 1) || ty_is_secret(&val.node, adts, depth - 1),
        TypeExpr::Result { ok, err } => ty_is_secret(&ok.node, adts, depth - 1) || err.as_ref().is_some_and(|e| ty_is_secret(&e.node, adts, depth - 1)),
        TypeExpr::Named(n) => adts.get(n.as_str()).is_some_and(|ts| ts.iter().any(|t| ty_is_secret(t, adts, depth - 1))),
        _ => false,
    }
}
/// Declarative ABI secrecy guard derived solely from typed `CheckedSpec` + `--secret-fields`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SecretScrubber {
    word_indices: BTreeSet<usize>, handler_args: BTreeSet<(u64, usize)>, handler_name_args: BTreeSet<(String, usize)>,
    secret_reply_cmds: BTreeSet<u64>, secret_reply_handlers: BTreeSet<String>, secret_effect_args: BTreeSet<(String, usize)>,
}
impl SecretScrubber {
    pub fn new() -> Self { Self::default() }
    pub fn from_indices(indices: impl IntoIterator<Item = usize>) -> Self { let mut s = Self::new(); s.add_word_indices(indices); s }
    pub fn from_indices_csv(csv: &str) -> Result<Self, String> { Ok(Self::from_indices(parse_secret_fields_csv(csv)?)) }
    pub fn from_checked_spec(checked: &CheckedSpec, _source: Option<&str>) -> Self { let mut s = Self::new(); s.add_from_checked_spec(checked, None); s }
    pub fn add_word_index(&mut self, idx: usize) { self.word_indices.insert(idx); }
    pub fn add_word_indices(&mut self, indices: impl IntoIterator<Item = usize>) { self.word_indices.extend(indices); }
    pub fn add_handler_arg(&mut self, cmd_id: u64, arg_idx: usize) { self.handler_args.insert((cmd_id, arg_idx)); }
    pub fn add_secret_reply_cmd(&mut self, cmd_id: u64) { self.secret_reply_cmds.insert(cmd_id); }
    pub fn add_secret_effect_arg(&mut self, port: impl Into<String>, arg_idx: usize) { self.secret_effect_args.insert((port.into(), arg_idx)); }
    pub fn add_from_checked_spec(&mut self, checked: &CheckedSpec, _source: Option<&str>) {
        self.add_word_indices(checked.secret_word_indices().iter().copied());
        let mut adts: BTreeMap<&str, Vec<&TypeExpr>> = BTreeMap::new();
        for item in &checked.ast.items { match item {
            TopItem::Struct(s) => { adts.insert(&s.name.node, s.fields.iter().map(|f| &f.ty.node).collect()); }
            TopItem::Enum(e) => { adts.insert(&e.name.node, e.variants.iter().flat_map(|v| v.payload_types.iter().map(|p| &p.node)).collect()); }
            TopItem::Vocab(v) => for vi in &v.items { if let VocabItem::Struct(s) = vi { adts.insert(&s.name.node, s.fields.iter().map(|f| &f.ty.node).collect()); } else if let VocabItem::Enum(e) = vi { adts.insert(&e.name.node, e.variants.iter().flat_map(|va| va.payload_types.iter().map(|p| &p.node)).collect()); } }
            _ => {}
        } }
        let (sec, hs, mut csec, mut crep) = (|ty: &TypeExpr| ty_is_secret(ty, &adts, 32), checked.handlers(), Vec::<(String, String, usize)>::new(), Vec::<(String, String)>::new());
        for item in &checked.ast.items { if let TopItem::Machine(m) = item {
            for e in &m.effects { for (i, p) in e.params.iter().enumerate() { if sec(&p.ty.node) { self.add_secret_effect_arg(&e.name.node, i); } } }
            for h in &m.handlers { let cmd = hs.iter().find(|hm| hm.name == h.name.node).map(|hm| hm.cmd_id);
                for (i, p) in h.params.iter().enumerate() { if sec(&p.ty.node) { csec.push((m.name.node.clone(), h.name.node.clone(), i)); self.handler_name_args.insert((h.name.node.clone(), i)); if let Some(c) = cmd { self.add_handler_arg(c, i); } } }
                if sec(&h.ok_type.node) { crep.push((m.name.node.clone(), h.name.node.clone())); self.secret_reply_handlers.insert(h.name.node.clone()); if let Some(c) = cmd { self.add_secret_reply_cmd(c); } } }
        } }
        for item in &checked.ast.items { if let TopItem::Compose(c) = item { for eh in &c.exposed_handlers { let cmd = hs.iter().find(|hm| hm.name == eh.name.node).map(|hm| hm.cmd_id);
            for (i, p) in eh.params.iter().enumerate() { if sec(&p.ty.node) { self.handler_name_args.insert((eh.name.node.clone(), i)); if let Some(cid) = cmd { self.add_handler_arg(cid, i); } } }
            if let Some(mn) = c.uses.iter().find(|u| u.alias.node == eh.dst_alias.node).map(|u| &u.machine.node).or_else(|| c.spawns.iter().find(|s| s.alias.node == eh.dst_alias.node).map(|s| &s.machine.node)) {
                for (ci, da) in eh.dst_args.iter().enumerate() { if csec.iter().any(|(m, h, a)| m == mn && h == &eh.dst_handler.node && *a == ci) && let Some(ei) = eh.params.iter().position(|p| p.name.node == da.node) { self.handler_name_args.insert((eh.name.node.clone(), ei)); if let Some(cid) = cmd { self.add_handler_arg(cid, ei); } } }
                if crep.iter().any(|(m, h)| m == mn && h == &eh.dst_handler.node) { self.secret_reply_handlers.insert(eh.name.node.clone()); if let Some(cid) = cmd { self.add_secret_reply_cmd(cid); } }
            }
        } } }
    }
    pub fn merge(&self, o: &Self) -> Self { Self { word_indices: self.word_indices.union(&o.word_indices).copied().collect(), handler_args: self.handler_args.union(&o.handler_args).copied().collect(), handler_name_args: self.handler_name_args.union(&o.handler_name_args).cloned().collect(), secret_reply_cmds: self.secret_reply_cmds.union(&o.secret_reply_cmds).copied().collect(), secret_reply_handlers: self.secret_reply_handlers.union(&o.secret_reply_handlers).cloned().collect(), secret_effect_args: self.secret_effect_args.union(&o.secret_effect_args).cloned().collect() } }
    pub fn is_empty(&self) -> bool { self.word_indices.is_empty() && self.handler_args.is_empty() && self.handler_name_args.is_empty() && self.secret_reply_cmds.is_empty() && self.secret_reply_handlers.is_empty() && self.secret_effect_args.is_empty() }
    pub fn is_secret_word(&self, idx: usize) -> bool { self.word_indices.contains(&idx) }
    pub fn is_secret_handler_arg(&self, cmd_id: u64, arg_idx: usize) -> bool { self.handler_args.contains(&(cmd_id, arg_idx)) }
    pub fn is_secret_handler_arg_for(&self, cmd_id: u64, hname: &str, arg_idx: usize) -> bool { self.handler_args.contains(&(cmd_id, arg_idx)) || self.handler_name_args.contains(&(hname.to_string(), arg_idx)) }
    pub fn is_secret_reply(&self, cmd_id: u64, hname: &str) -> bool { self.secret_reply_cmds.contains(&cmd_id) || self.secret_reply_handlers.contains(hname) }
    pub fn is_secret_effect_arg(&self, port: &str, arg_idx: usize) -> bool { self.secret_effect_args.contains(&(port.to_string(), arg_idx)) }
    pub fn effect_secret_arg_mask(&self, port: &str, arity: usize) -> u8 { (0..arity.min(8)).fold(0u8, |m, i| if self.is_secret_effect_arg(port, i) { m | (1 << i) } else { m }) }
    pub fn secret_word_indices(&self) -> Vec<usize> { self.word_indices.iter().copied().collect() }
    pub fn scrub_state_slice(&self, state: &[u64]) -> JsonValue { JsonValue::Array(state.iter().enumerate().map(|(i, &w)| if self.is_secret_word(i) { JsonValue::from(REDACTED_SECRET_MARKER) } else { JsonValue::Uint(w) }).collect()) }
    pub fn scrub_reply(&self, cmd_id: u64, hname: &str, reply: u64) -> JsonValue { if self.is_secret_reply(cmd_id, hname) { JsonValue::from(REDACTED_SECRET_MARKER) } else { JsonValue::Uint(reply) } }
    pub fn scrub_effect_args(&self, port: &str, args: &[u64]) -> JsonValue { JsonValue::Array(args.iter().enumerate().map(|(i, &a)| if self.is_secret_effect_arg(port, i) { JsonValue::from(REDACTED_SECRET_MARKER) } else { JsonValue::Uint(a) }).collect()) }
    pub fn scrub_effect_args_strings(&self, port: &str, args: &[u64]) -> Vec<String> { args.iter().enumerate().map(|(i, &a)| if self.is_secret_effect_arg(port, i) { REDACTED_SECRET_MARKER.to_string() } else { a.to_string() }).collect() }
    pub fn scrub_event_args_for_handler(&self, cmd_id: u64, hname: &str, args: &[u64; 3], arity: usize) -> JsonValue { JsonValue::Array((0..arity.min(3)).map(|i| if self.is_secret_handler_arg_for(cmd_id, hname, i) { JsonValue::from(REDACTED_SECRET_MARKER) } else { JsonValue::Uint(args[i]) }).collect()) }
    pub fn redacted_arg_indices_for_handler(&self, cmd_id: u64, hname: &str, arity: usize) -> Vec<usize> { (0..arity.min(3)).filter(|&i| self.is_secret_handler_arg_for(cmd_id, hname, i)).collect() }
}
