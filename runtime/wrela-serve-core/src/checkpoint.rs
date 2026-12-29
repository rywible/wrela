#![forbid(unsafe_code)]

//! Canonical cross-target & cross-representation checkpoint interchange,
//! crash-safe atomic replacement journal, interrupted-swap recovery, and
//! public-behavior admissibility comparison for Tier 1 (`wrela-serve-core`).
//!
//! Hard invariants:
//! - `#![forbid(unsafe_code)]`, zero third-party crates.
//! - Public checkpoint JSON NEVER carries secret state words or secret effect arguments.
//! - Secret-bearing checkpoints require an isolated `0600` secret handoff blob whose
//!   SHA-256 matches `secret_handoff.secret_blob_sha256` (fail-closed otherwise).
//! - Every import verifies `checkpoint_sha256`, `behavior_id`, `schema_fields`, monotonic
//!   `(epoch, sequence_num)`, and a 6/6 `.cas/`-verified destination receipt before mutating
//!   any durable file.
//! - Crash-safe two-phase journal (`<state_file>.swap.journal`) guarantees interrupted
//!   replacements cleanly roll back to the exact prior consistent `(state, outbox, secret)`
//!   snapshot with zero lost or duplicated pending effects.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use wrela_admit::cas::{
    CasStore, ExecutionPlanId, HostCapabilities, MemoryMode, SelectionConstraints, TargetId,
    reject_path_overlapping_cas,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};

use crate::clock::{ClockMonitorSnapshot, clock_monitor_path};
use crate::outbox::{
    DispatchedEffect, DurableStateFile, ExclusiveFileLock, OutboxEntry, OutboxWal,
    atomic_write_private, load_json_verified, outbox_wal_path, reject_symlink_or_non_regular,
    sync_parent_dir,
};
use crate::secret::{OpaqueSecretBlob, secret_state_path};
use crate::{MachineRuntimeMeta, ServeCoreRuntime};

pub const CANONICAL_CHECKPOINT_FORMAT: &str = "wrela.canonical.checkpoint";
pub const CANONICAL_CHECKPOINT_DIGEST_DOMAIN: &str = "wrela.canonical.checkpoint.digest";
pub const REPLACEMENT_JOURNAL_FORMAT: &str = "wrela.runtime.replacement.journal";
pub const REPLACEMENT_META_FORMAT: &str = "wrela.runtime.replacement.meta";
pub const TRACE_PROJECTION_DOMAIN: &str = "wrela.runtime.trace.projection";

/// Durability classification for a logical state field in a canonical checkpoint schema.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckpointFieldDurability {
    Durable,
    Ephemeral,
    Secret,
}

impl CheckpointFieldDurability {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Durable => "durable",
            Self::Ephemeral => "ephemeral",
            Self::Secret => "secret",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "durable" => Ok(Self::Durable),
            "ephemeral" => Ok(Self::Ephemeral),
            "secret" => Ok(Self::Secret),
            other => Err(format!(
                "invalid checkpoint field durability '{other}' (expected durable|ephemeral|secret)"
            )),
        }
    }
}

/// Logical state field schema entry validated strictly on checkpoint import.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckpointFieldSchema {
    pub name: String,
    pub ty: String,
    pub word_count: usize,
    pub durability: CheckpointFieldDurability,
}

impl CheckpointFieldSchema {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("name", JsonValue::from(self.name.as_str())),
            ("ty", JsonValue::from(self.ty.as_str())),
            ("word_count", JsonValue::from(self.word_count)),
            ("durability", JsonValue::from(self.durability.as_str())),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("checkpoint schema_fields entry must be a JSON object")?
        {
            if !matches!(k.as_str(), "name" | "ty" | "word_count" | "durability") {
                return Err(format!("unknown key '{k}' in checkpoint schema_fields"));
            }
        }
        let name = v.req_str("name")?.to_string();
        let ty = v.req_str("ty")?.to_string();
        if name.is_empty() || ty.is_empty() {
            return Err("checkpoint schema field name and ty must be non-empty".into());
        }
        let word_count = usize::try_from(v.req_u64("word_count")?)
            .map_err(|_| "checkpoint schema word_count overflow".to_string())?;
        let durability = CheckpointFieldDurability::parse(v.req_str("durability")?)?;
        Ok(Self {
            name,
            ty,
            word_count,
            durability,
        })
    }

    /// Derives a default direct word-level schema from `MachineRuntimeMeta`.
    pub fn default_from_meta(meta: &MachineRuntimeMeta) -> Vec<Self> {
        let mut fields = Vec::with_capacity(meta.state_word_count);
        for idx in 0..meta.state_word_count {
            let durability = if meta.secret_mask.is_secret_word(idx) {
                CheckpointFieldDurability::Secret
            } else if meta.durable_word_indices.contains(&idx) {
                CheckpointFieldDurability::Durable
            } else {
                CheckpointFieldDurability::Ephemeral
            };
            fields.push(Self {
                name: format!("word_{idx}"),
                ty: "U64".into(),
                word_count: 1,
                durability,
            });
        }
        fields
    }
}

/// Abstract, representation-independent canonical public state value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalValue {
    Scalar(u64),
    Words(Vec<u64>),
    /// Strictly ascending, deduplicated finite set of `u64` elements (e.g., `Set<Seat>`).
    SetU64(Vec<u64>),
    /// Canonical key-sorted map/record entries.
    Records(Vec<(String, u64)>),
}

impl CanonicalValue {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Scalar(v) => JsonValue::object(vec![
                ("kind", JsonValue::from("scalar")),
                ("value", JsonValue::Uint(*v)),
            ]),
            Self::Words(ws) => JsonValue::object(vec![
                ("kind", JsonValue::from("words")),
                (
                    "value",
                    JsonValue::Array(ws.iter().copied().map(JsonValue::Uint).collect()),
                ),
            ]),
            Self::SetU64(elems) => JsonValue::object(vec![
                ("kind", JsonValue::from("set_u64")),
                (
                    "value",
                    JsonValue::Array(elems.iter().copied().map(JsonValue::Uint).collect()),
                ),
            ]),
            Self::Records(entries) => JsonValue::object(vec![
                ("kind", JsonValue::from("records")),
                (
                    "value",
                    JsonValue::Array(
                        entries
                            .iter()
                            .map(|(k, v)| {
                                JsonValue::object(vec![
                                    ("key", JsonValue::from(k.as_str())),
                                    ("val", JsonValue::Uint(*v)),
                                ])
                            })
                            .collect(),
                    ),
                ),
            ]),
        }
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("canonical state value must be a JSON object")?
        {
            if !matches!(k.as_str(), "kind" | "value") {
                return Err(format!("unknown key '{k}' in canonical state value"));
            }
        }
        match v.req_str("kind")? {
            "scalar" => Ok(Self::Scalar(v.req_u64("value")?)),
            "words" => {
                let arr = v
                    .req_array("value")?
                    .iter()
                    .map(|x| {
                        x.as_u64()
                            .ok_or_else(|| "canonical words entry must be u64".to_string())
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Self::Words(arr))
            }
            "set_u64" => {
                let arr = v
                    .req_array("value")?
                    .iter()
                    .map(|x| {
                        x.as_u64()
                            .ok_or_else(|| "canonical set_u64 entry must be u64".to_string())
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                for pair in arr.windows(2) {
                    if pair[0] >= pair[1] {
                        return Err(format!(
                            "non-canonical set_u64 order or duplicate element ({} >= {})",
                            pair[0], pair[1]
                        ));
                    }
                }
                Ok(Self::SetU64(arr))
            }
            "records" => {
                let mut entries = Vec::new();
                for item in v.req_array("value")? {
                    let key = item.req_str("key")?.to_string();
                    let val = item.req_u64("val")?;
                    entries.push((key, val));
                }
                for pair in entries.windows(2) {
                    if pair[0].0 >= pair[1].0 {
                        return Err(format!(
                            "non-canonical records key order or duplicate key ('{}' >= '{}')",
                            pair[0].0, pair[1].0
                        ));
                    }
                }
                Ok(Self::Records(entries))
            }
            other => Err(format!("unknown canonical state value kind '{other}'")),
        }
    }
}

/// Named abstract public state field in a `CanonicalCheckpoint`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalStateField {
    pub name: String,
    pub value: CanonicalValue,
}

impl CanonicalStateField {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("name", JsonValue::from(self.name.as_str())),
            ("data", self.value.to_json()),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("canonical_state entry must be a JSON object")?
        {
            if !matches!(k.as_str(), "name" | "data") {
                return Err(format!("unknown key '{k}' in canonical_state entry"));
            }
        }
        let name = v.req_str("name")?.to_string();
        if name.is_empty() {
            return Err("canonical_state field name must be non-empty".into());
        }
        let data = v
            .get("data")
            .ok_or("missing 'data' in canonical_state entry")?;
        Ok(Self {
            name,
            value: CanonicalValue::from_json(data)?,
        })
    }
}

/// Metadata binding any isolated `0600` secret-state handoff without exposing secret bytes.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SecretHandoffMeta {
    pub has_secret_fields: bool,
    pub secret_word_count: usize,
    pub secret_blob_sha256: Option<Digest>,
}

impl SecretHandoffMeta {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("has_secret_fields", JsonValue::Bool(self.has_secret_fields)),
            ("secret_word_count", JsonValue::from(self.secret_word_count)),
            (
                "secret_blob_sha256",
                self.secret_blob_sha256
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("secret_handoff must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "has_secret_fields" | "secret_word_count" | "secret_blob_sha256"
            ) {
                return Err(format!("unknown key '{k}' in secret_handoff"));
            }
        }
        let has_secret_fields = v
            .get("has_secret_fields")
            .and_then(JsonValue::as_bool)
            .ok_or("missing boolean 'has_secret_fields' in secret_handoff")?;
        let secret_word_count = usize::try_from(v.req_u64("secret_word_count")?)
            .map_err(|_| "secret_word_count overflow".to_string())?;
        let secret_blob_sha256 = match v.get("secret_blob_sha256") {
            None | Some(JsonValue::Null) => None,
            Some(s) => Some(
                Digest::from_hex(
                    s.as_str()
                        .ok_or("secret_blob_sha256 must be hex string or null")?,
                )
                .map_err(|e| format!("invalid secret_blob_sha256: {e}"))?,
            ),
        };
        if has_secret_fields && (secret_word_count == 0 || secret_blob_sha256.is_none()) {
            return Err(
                "secret_handoff with has_secret_fields=true requires secret_word_count > 0 and secret_blob_sha256"
                    .into(),
            );
        }
        if !has_secret_fields && (secret_word_count != 0 || secret_blob_sha256.is_some()) {
            return Err(
                "secret_handoff with has_secret_fields=false must have zero secret_word_count and null digest"
                    .into(),
            );
        }
        Ok(Self {
            has_secret_fields,
            secret_word_count,
            secret_blob_sha256,
        })
    }
}

/// Representation-projection codec translating concrete private durable words
/// into canonical abstract public state (and back), enabling cross-representation
/// swaps such as `bitset <-> sorted_set` without assuming identical private memory layouts.
pub trait RepresentationCodec {
    fn repr_name(&self) -> &str;

    /// Projects concrete public durable words (already excluding secret words)
    /// into representation-independent `CanonicalStateField`s.
    fn export_public(
        &self,
        public_durable_words: &[u64],
    ) -> Result<Vec<CanonicalStateField>, String>;

    /// Reconstructs concrete public durable words of length `expected_public_words`
    /// from representation-independent `CanonicalStateField`s.
    fn import_public(
        &self,
        fields: &[CanonicalStateField],
        expected_public_words: usize,
    ) -> Result<Vec<u64>, String>;
}

/// Built-in canonical representation codecs covering direct word layouts as well as
/// finite 64-seat `bitset` and `sorted_set` implementations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinReprCodec {
    /// 1-to-1 public durable word projection.
    Direct,
    /// Bitset representation of a 64-element finite set (`taken: u64` bitmask, plus optional
    /// trailing `(count, cap)` words when `len == 3`).
    Bitset64,
    /// Strictly ascending sorted-set array representation (`[len, elem_0, ..., elem_{len-1}, 0...]`
    /// for 65-word resident arrays, or 1-word canonical bitmask interchange when `len == 1`).
    SortedSet64,
}

impl BuiltinReprCodec {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Direct => "direct",
            Self::Bitset64 => "bitset",
            Self::SortedSet64 => "sorted_set",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "direct" => Ok(Self::Direct),
            "bitset" | "bitset64" => Ok(Self::Bitset64),
            "sorted_set" | "sortedset" | "sorted_set64" => Ok(Self::SortedSet64),
            other => Err(format!(
                "unknown state representation '{other}' (expected direct|bitset|sorted_set)"
            )),
        }
    }
}

fn bitmask_to_sorted_seats(mask: u64) -> Vec<u64> {
    let mut out = Vec::new();
    for bit in 0..64u64 {
        if ((mask >> bit) & 1) != 0 {
            out.push(bit);
        }
    }
    out
}

fn sorted_seats_to_bitmask(elems: &[u64]) -> Result<u64, String> {
    let mut mask = 0u64;
    let mut prev: Option<u64> = None;
    for &s in elems {
        if s >= 64 {
            return Err(format!(
                "canonical seat element {s} out of range (must be < 64)"
            ));
        }
        if let Some(p) = prev
            && s <= p
        {
            return Err(format!(
                "canonical seat set not strictly ascending ({p} then {s})"
            ));
        }
        mask |= 1u64 << s;
        prev = Some(s);
    }
    Ok(mask)
}

impl RepresentationCodec for BuiltinReprCodec {
    fn repr_name(&self) -> &str {
        self.as_str()
    }

    fn export_public(
        &self,
        public_durable_words: &[u64],
    ) -> Result<Vec<CanonicalStateField>, String> {
        match self {
            Self::Direct => Ok(vec![CanonicalStateField {
                name: "durable_words".into(),
                value: CanonicalValue::Words(public_durable_words.to_vec()),
            }]),
            Self::Bitset64 => {
                if public_durable_words.is_empty() {
                    return Err("bitset representation requires at least 1 durable word".into());
                }
                let mask = public_durable_words[0];
                let elems = bitmask_to_sorted_seats(mask);
                if public_durable_words.len() >= 2 {
                    let count = public_durable_words[1];
                    if count != elems.len() as u64 {
                        return Err(format!(
                            "bitset representation count word ({count}) disagrees with popcount(taken) ({})",
                            elems.len()
                        ));
                    }
                }
                let mut fields = vec![CanonicalStateField {
                    name: "taken".into(),
                    value: CanonicalValue::SetU64(elems),
                }];
                if public_durable_words.len() > 2 && public_durable_words[2..] != [64] {
                    fields.push(CanonicalStateField {
                        name: "aux_words".into(),
                        value: CanonicalValue::Words(public_durable_words[2..].to_vec()),
                    });
                }
                Ok(fields)
            }
            Self::SortedSet64 => {
                if public_durable_words.is_empty() {
                    return Err("sorted_set representation requires at least 1 durable word".into());
                }
                // 1-word canonical bitmask interchange (e.g., seats_sorted_set interchange ABI)
                if public_durable_words.len() == 1 {
                    let elems = bitmask_to_sorted_seats(public_durable_words[0]);
                    return Ok(vec![CanonicalStateField {
                        name: "taken".into(),
                        value: CanonicalValue::SetU64(elems),
                    }]);
                }
                // Multi-word sorted array layout: [len, elem_0, ..., elem_{len-1}, 0...]
                let len = usize::try_from(public_durable_words[0])
                    .map_err(|_| "sorted_set length overflow".to_string())?;
                if len > 64 || 1 + len > public_durable_words.len() {
                    return Err(format!(
                        "sorted_set length ({len}) exceeds backing slice ({} words)",
                        public_durable_words.len()
                    ));
                }
                let elems = public_durable_words[1..1 + len].to_vec();
                // Validate strict ascending order and < 64 domain bound.
                let _ = sorted_seats_to_bitmask(&elems)?;
                Ok(vec![CanonicalStateField {
                    name: "taken".into(),
                    value: CanonicalValue::SetU64(elems),
                }])
            }
        }
    }

    fn import_public(
        &self,
        fields: &[CanonicalStateField],
        expected_public_words: usize,
    ) -> Result<Vec<u64>, String> {
        match self {
            Self::Direct => {
                let field = fields.iter().find(|f| f.name == "durable_words").ok_or(
                    "missing 'durable_words' in canonical_state for direct representation",
                )?;
                let CanonicalValue::Words(ws) = &field.value else {
                    return Err("'durable_words' must have kind 'words'".into());
                };
                if ws.len() != expected_public_words {
                    return Err(format!(
                        "canonical durable_words length ({}) does not match expected public durable words ({expected_public_words})",
                        ws.len()
                    ));
                }
                Ok(ws.clone())
            }
            Self::Bitset64 => {
                let taken = fields
                    .iter()
                    .find(|f| f.name == "taken")
                    .ok_or("missing 'taken' set in canonical_state for bitset representation")?;
                let CanonicalValue::SetU64(elems) = &taken.value else {
                    return Err("'taken' must have kind 'set_u64'".into());
                };
                let mask = sorted_seats_to_bitmask(elems)?;
                if expected_public_words == 0 {
                    return Err("bitset destination requires expected_public_words >= 1".into());
                }
                let mut out = vec![0u64; expected_public_words];
                out[0] = mask;
                if expected_public_words >= 2 {
                    out[1] = elems.len() as u64;
                }
                if let Some(aux) = fields.iter().find(|f| f.name == "aux_words") {
                    let CanonicalValue::Words(aw) = &aux.value else {
                        return Err("'aux_words' must have kind 'words'".into());
                    };
                    let expected_aux = expected_public_words.saturating_sub(2);
                    if aw.len() != expected_aux {
                        return Err(format!(
                            "'aux_words' length ({}) does not match expected trailing words ({expected_aux})",
                            aw.len()
                        ));
                    }
                    if expected_aux > 0 {
                        out[2..].copy_from_slice(aw);
                    }
                } else if expected_public_words == 3 {
                    out[2] = 64;
                } else if expected_public_words > 3 {
                    return Err(format!(
                        "missing 'aux_words' in canonical_state for {expected_public_words}-word bitset representation"
                    ));
                }
                Ok(out)
            }
            Self::SortedSet64 => {
                let taken = fields.iter().find(|f| f.name == "taken").ok_or(
                    "missing 'taken' set in canonical_state for sorted_set representation",
                )?;
                let CanonicalValue::SetU64(elems) = &taken.value else {
                    return Err("'taken' must have kind 'set_u64'".into());
                };
                let mask = sorted_seats_to_bitmask(elems)?;
                if expected_public_words == 0 {
                    return Err("sorted_set destination requires expected_public_words >= 1".into());
                }
                if expected_public_words == 1 {
                    return Ok(vec![mask]);
                }
                if 1 + elems.len() > expected_public_words {
                    return Err(format!(
                        "sorted_set destination capacity ({expected_public_words} words) cannot hold {} elements",
                        elems.len()
                    ));
                }
                let mut out = vec![0u64; expected_public_words];
                out[0] = elems.len() as u64;
                for (idx, &seat) in elems.iter().enumerate() {
                    out[1 + idx] = seat;
                }
                Ok(out)
            }
        }
    }
}

/// Canonical, self-authenticating, target- and representation-independent checkpoint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalCheckpoint {
    pub format: String,
    pub behavior_id: BehaviorId,
    pub source_receipt_id: Digest,
    pub source_target: String,
    pub source_repr: String,
    pub schema_fields: Vec<CheckpointFieldSchema>,
    pub canonical_state: Vec<CanonicalStateField>,
    pub epoch: u64,
    pub sequence_num: u64,
    pub pending_outbox: Vec<OutboxEntry>,
    pub secret_handoff: SecretHandoffMeta,
    pub clock_monitor: Option<ClockMonitorSnapshot>,
    pub checkpoint_sha256: Digest,
}

impl CanonicalCheckpoint {
    fn payload_json(&self) -> JsonValue {
        let mut fields = vec![
            ("format", JsonValue::from(self.format.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "source_receipt_id",
                JsonValue::Str(self.source_receipt_id.to_hex()),
            ),
            (
                "source_target",
                JsonValue::from(self.source_target.as_str()),
            ),
            ("source_repr", JsonValue::from(self.source_repr.as_str())),
            (
                "schema_fields",
                JsonValue::Array(
                    self.schema_fields
                        .iter()
                        .map(CheckpointFieldSchema::to_json)
                        .collect(),
                ),
            ),
            (
                "canonical_state",
                JsonValue::Array(
                    self.canonical_state
                        .iter()
                        .map(CanonicalStateField::to_json)
                        .collect(),
                ),
            ),
            ("epoch", JsonValue::Uint(self.epoch)),
            ("sequence_num", JsonValue::Uint(self.sequence_num)),
            (
                "pending_outbox",
                JsonValue::Array(
                    self.pending_outbox
                        .iter()
                        .map(OutboxEntry::to_json)
                        .collect(),
                ),
            ),
            ("secret_handoff", self.secret_handoff.to_json()),
        ];
        if let Some(ref cm) = self.clock_monitor {
            fields.push(("clock_monitor", cm.to_json()));
        }
        JsonValue::object(fields)
    }

    pub fn compute_digest(&self) -> Digest {
        let payload = self.payload_json();
        let mut h = Hasher::new();
        h.update_domain(CANONICAL_CHECKPOINT_DIGEST_DOMAIN);
        h.update(payload.to_canonical_string().as_bytes());
        h.finalize()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn build(
        behavior_id: BehaviorId,
        source_receipt_id: Digest,
        source_target: String,
        source_repr: String,
        schema_fields: Vec<CheckpointFieldSchema>,
        canonical_state: Vec<CanonicalStateField>,
        epoch: u64,
        sequence_num: u64,
        mut pending_outbox: Vec<OutboxEntry>,
        secret_handoff: SecretHandoffMeta,
    ) -> Result<Self, String> {
        if source_target.trim().is_empty() || source_repr.trim().is_empty() {
            return Err("source_target and source_repr must be non-empty".into());
        }
        pending_outbox.sort_by_key(|e| e.seq);
        let mut cp = Self {
            format: CANONICAL_CHECKPOINT_FORMAT.into(),
            behavior_id,
            source_receipt_id,
            source_target,
            source_repr,
            schema_fields,
            canonical_state,
            epoch,
            sequence_num,
            pending_outbox,
            secret_handoff,
            clock_monitor: None,
            checkpoint_sha256: Digest::from_bytes([0u8; 32]),
        };
        cp.checkpoint_sha256 = cp.compute_digest();
        cp.verify_integrity()?;
        Ok(cp)
    }

    /// Attaches a verified `ClockMonitorSnapshot` to this checkpoint and recomputes
    /// `checkpoint_sha256`.
    pub fn with_clock_monitor(mut self, cm: ClockMonitorSnapshot) -> Result<Self, String> {
        cm.verify_integrity()?;
        if cm.behavior_id != self.behavior_id {
            return Err(format!(
                "clock monitor snapshot behavior_id ({}) != checkpoint behavior_id ({})",
                cm.behavior_id, self.behavior_id
            ));
        }
        self.clock_monitor = Some(cm);
        self.checkpoint_sha256 = self.compute_digest();
        self.verify_integrity()?;
        Ok(self)
    }

    pub fn verify_integrity(&self) -> Result<(), String> {
        if self.format != CANONICAL_CHECKPOINT_FORMAT {
            return Err(format!(
                "unsupported checkpoint format '{}' (expected '{CANONICAL_CHECKPOINT_FORMAT}')",
                self.format
            ));
        }
        if self.source_target.trim().is_empty() || self.source_repr.trim().is_empty() {
            return Err("checkpoint source_target and source_repr must be non-empty".into());
        }
        validate_unique_schema_field_names(&self.schema_fields)?;
        let mut seen_state_names = BTreeSet::new();
        for f in &self.canonical_state {
            if f.name.trim().is_empty() {
                return Err("canonical_state field name must be non-empty".into());
            }
            if !seen_state_names.insert(f.name.as_str()) {
                return Err(format!("duplicate canonical_state field '{}'", f.name));
            }
        }
        validate_pending_outbox_seqs(&self.pending_outbox, None)?;
        if let Some(ref cm) = self.clock_monitor {
            cm.verify_integrity()?;
            if cm.behavior_id != self.behavior_id {
                return Err(format!(
                    "checkpoint clock_monitor behavior_id ({}) != checkpoint behavior_id ({})",
                    cm.behavior_id, self.behavior_id
                ));
            }
        }
        let expected = self.compute_digest();
        if self.checkpoint_sha256 != expected {
            return Err(format!(
                "checkpoint integrity mismatch: stored digest {} != computed digest {expected}",
                self.checkpoint_sha256
            ));
        }
        Ok(())
    }

    /// Validates a checkpoint against a destination behavior, logical schema, and active
    /// monotonic `(epoch, sequence_num)` watermark (fail-closed, zero mutation).
    pub fn validate_monotonic_swap(
        &self,
        expected_behavior_id: BehaviorId,
        expected_schema: &[CheckpointFieldSchema],
        active_epoch: u64,
        active_seq: u64,
    ) -> Result<(), String> {
        self.verify_integrity()?;
        if self.behavior_id != expected_behavior_id {
            return Err(format!(
                "checkpoint behavior_id ({}) does not match target behavior_id ({expected_behavior_id})",
                self.behavior_id
            ));
        }
        validate_schema_compatibility(&self.schema_fields, expected_schema)?;
        validate_pending_outbox_seqs(&self.pending_outbox, Some(self.sequence_num))?;
        if self.epoch < active_epoch {
            return Err(format!(
                "stale checkpoint rejected: checkpoint epoch ({}) < active durable epoch ({active_epoch})",
                self.epoch
            ));
        }
        if self.sequence_num < active_seq {
            return Err(format!(
                "stale checkpoint rejected: checkpoint sequence_num ({}) < active durable seq ({active_seq})",
                self.sequence_num
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut fields = vec![
            ("format", JsonValue::from(self.format.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "source_receipt_id",
                JsonValue::Str(self.source_receipt_id.to_hex()),
            ),
            (
                "source_target",
                JsonValue::from(self.source_target.as_str()),
            ),
            ("source_repr", JsonValue::from(self.source_repr.as_str())),
            (
                "schema_fields",
                JsonValue::Array(
                    self.schema_fields
                        .iter()
                        .map(CheckpointFieldSchema::to_json)
                        .collect(),
                ),
            ),
            (
                "canonical_state",
                JsonValue::Array(
                    self.canonical_state
                        .iter()
                        .map(CanonicalStateField::to_json)
                        .collect(),
                ),
            ),
            ("epoch", JsonValue::Uint(self.epoch)),
            ("sequence_num", JsonValue::Uint(self.sequence_num)),
            (
                "pending_outbox",
                JsonValue::Array(
                    self.pending_outbox
                        .iter()
                        .map(OutboxEntry::to_json)
                        .collect(),
                ),
            ),
            ("secret_handoff", self.secret_handoff.to_json()),
        ];
        if let Some(ref cm) = self.clock_monitor {
            fields.push(("clock_monitor", cm.to_json()));
        }
        fields.push((
            "checkpoint_sha256",
            JsonValue::Str(self.checkpoint_sha256.to_hex()),
        ));
        JsonValue::object(fields)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("canonical checkpoint must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "format"
                    | "behavior_id"
                    | "source_receipt_id"
                    | "source_target"
                    | "source_repr"
                    | "schema_fields"
                    | "canonical_state"
                    | "epoch"
                    | "sequence_num"
                    | "pending_outbox"
                    | "secret_handoff"
                    | "clock_monitor"
                    | "checkpoint_sha256"
            ) {
                return Err(format!("unknown key '{k}' in canonical checkpoint"));
            }
        }
        let format = v.req_str("format")?.to_string();
        let behavior_id = BehaviorId::from_hex(v.req_str("behavior_id")?)
            .map_err(|e| format!("invalid checkpoint behavior_id: {e}"))?;
        let source_receipt_id = Digest::from_hex(v.req_str("source_receipt_id")?)
            .map_err(|e| format!("invalid checkpoint source_receipt_id: {e}"))?;
        let source_target = v.req_str("source_target")?.to_string();
        let source_repr = v.req_str("source_repr")?.to_string();
        let schema_fields = v
            .req_array("schema_fields")?
            .iter()
            .map(CheckpointFieldSchema::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let canonical_state = v
            .req_array("canonical_state")?
            .iter()
            .map(CanonicalStateField::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let epoch = v.req_u64("epoch")?;
        let sequence_num = v.req_u64("sequence_num")?;
        let pending_outbox = v
            .req_array("pending_outbox")?
            .iter()
            .map(OutboxEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let secret_handoff = SecretHandoffMeta::from_json(
            v.get("secret_handoff")
                .ok_or("missing 'secret_handoff' in canonical checkpoint")?,
        )?;
        let clock_monitor = match v.get("clock_monitor") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some(ClockMonitorSnapshot::from_json(obj)?),
        };
        let checkpoint_sha256 = Digest::from_hex(v.req_str("checkpoint_sha256")?)
            .map_err(|e| format!("invalid checkpoint_sha256: {e}"))?;

        let cp = Self {
            format,
            behavior_id,
            source_receipt_id,
            source_target,
            source_repr,
            schema_fields,
            canonical_state,
            epoch,
            sequence_num,
            pending_outbox,
            secret_handoff,
            clock_monitor,
            checkpoint_sha256,
        };
        cp.verify_integrity()?;
        Ok(cp)
    }

    pub fn save_atomic(&self, path: &Path, cas_root: &Path) -> Result<(), String> {
        let _ = reject_path_overlapping_cas(path, "checkpoint file", cas_root, false)?;
        let _ = reject_symlink_or_non_regular(path, "checkpoint file")?;
        self.verify_integrity()?;
        atomic_write_private(path, self.to_json().to_pretty_string().as_bytes())
            .map_err(|e| format!("failed to persist canonical checkpoint: {e}"))
    }

    pub fn load_and_verify(path: &Path) -> Result<Self, String> {
        let _ = reject_symlink_or_non_regular(path, "checkpoint file")?;
        Self::from_json(&load_json_verified(path, "canonical checkpoint")?)
    }
}

/// Companion isolated `0600` secret handoff path derived from a checkpoint file path.
pub fn secret_handoff_path(checkpoint_path: &Path) -> PathBuf {
    let mut os: OsString = checkpoint_path.as_os_str().to_os_string();
    os.push(".secret_handoff");
    PathBuf::from(os)
}

pub fn swap_journal_path(state_file: &Path) -> PathBuf {
    let mut os: OsString = state_file.as_os_str().to_os_string();
    os.push(".swap.journal");
    PathBuf::from(os)
}

pub fn swap_meta_path(state_file: &Path) -> PathBuf {
    let mut os: OsString = state_file.as_os_str().to_os_string();
    os.push(".swap.meta");
    PathBuf::from(os)
}

fn swap_backup_path(state_file: &Path, suffix: &str) -> PathBuf {
    let mut os: OsString = state_file.as_os_str().to_os_string();
    os.push(".swap.bak.");
    os.push(suffix);
    PathBuf::from(os)
}

/// Monotonic activation metadata stored beside `<state_file>` to reject stale/replayed checkpoints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplacementMeta {
    pub format: String,
    pub behavior_id: BehaviorId,
    pub active_receipt_id: Digest,
    pub active_target: String,
    pub active_repr: String,
    pub epoch: u64,
    pub sequence_num: u64,
}

impl ReplacementMeta {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("format", JsonValue::from(self.format.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "active_receipt_id",
                JsonValue::Str(self.active_receipt_id.to_hex()),
            ),
            (
                "active_target",
                JsonValue::from(self.active_target.as_str()),
            ),
            ("active_repr", JsonValue::from(self.active_repr.as_str())),
            ("epoch", JsonValue::Uint(self.epoch)),
            ("sequence_num", JsonValue::Uint(self.sequence_num)),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let format = v.req_str("format")?.to_string();
        if format != REPLACEMENT_META_FORMAT {
            return Err(format!("unsupported replacement meta format '{format}'"));
        }
        Ok(Self {
            format,
            behavior_id: BehaviorId::from_hex(v.req_str("behavior_id")?)
                .map_err(|e| format!("invalid replacement meta behavior_id: {e}"))?,
            active_receipt_id: Digest::from_hex(v.req_str("active_receipt_id")?)
                .map_err(|e| format!("invalid replacement meta active_receipt_id: {e}"))?,
            active_target: v.req_str("active_target")?.to_string(),
            active_repr: v.req_str("active_repr")?.to_string(),
            epoch: v.req_u64("epoch")?,
            sequence_num: v.req_u64("sequence_num")?,
        })
    }

    pub fn load_opt(path: &Path) -> Result<Option<Self>, String> {
        if !reject_symlink_or_non_regular(path, "replacement metadata")? {
            return Ok(None);
        }
        Ok(Some(Self::from_json(&load_json_verified(
            path,
            "replacement metadata",
        )?)?))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReplacementPhase {
    Prepared,
    Committed,
}

impl ReplacementPhase {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Prepared => "prepared",
            Self::Committed => "committed",
        }
    }

    fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "prepared" => Ok(Self::Prepared),
            "committed" => Ok(Self::Committed),
            other => Err(format!("invalid replacement journal phase '{other}'")),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ReplacementJournal {
    format: String,
    phase: ReplacementPhase,
    behavior_id: BehaviorId,
    target_receipt_id: Digest,
    target_isa: String,
    from_epoch: u64,
    to_epoch: u64,
    from_seq: u64,
    to_seq: u64,
    had_prior_state: bool,
    had_prior_outbox: bool,
    had_prior_secret: bool,
    had_prior_meta: bool,
    had_prior_clock_monitor: bool,
}

impl ReplacementJournal {
    fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("format", JsonValue::from(self.format.as_str())),
            ("phase", JsonValue::from(self.phase.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "target_receipt_id",
                JsonValue::Str(self.target_receipt_id.to_hex()),
            ),
            ("target_isa", JsonValue::from(self.target_isa.as_str())),
            ("from_epoch", JsonValue::Uint(self.from_epoch)),
            ("to_epoch", JsonValue::Uint(self.to_epoch)),
            ("from_seq", JsonValue::Uint(self.from_seq)),
            ("to_seq", JsonValue::Uint(self.to_seq)),
            ("had_prior_state", JsonValue::Bool(self.had_prior_state)),
            ("had_prior_outbox", JsonValue::Bool(self.had_prior_outbox)),
            ("had_prior_secret", JsonValue::Bool(self.had_prior_secret)),
            ("had_prior_meta", JsonValue::Bool(self.had_prior_meta)),
            (
                "had_prior_clock_monitor",
                JsonValue::Bool(self.had_prior_clock_monitor),
            ),
        ])
    }

    fn from_json(v: &JsonValue) -> Result<Self, String> {
        let format = v.req_str("format")?.to_string();
        if format != REPLACEMENT_JOURNAL_FORMAT {
            return Err(format!("unsupported replacement journal format '{format}'"));
        }
        let req_bool = |k: &str| {
            v.get(k)
                .and_then(JsonValue::as_bool)
                .ok_or_else(|| format!("missing boolean '{k}' in replacement journal"))
        };
        Ok(Self {
            format,
            phase: ReplacementPhase::parse(v.req_str("phase")?)?,
            behavior_id: BehaviorId::from_hex(v.req_str("behavior_id")?)
                .map_err(|e| format!("invalid journal behavior_id: {e}"))?,
            target_receipt_id: Digest::from_hex(v.req_str("target_receipt_id")?)
                .map_err(|e| format!("invalid journal target_receipt_id: {e}"))?,
            target_isa: v.req_str("target_isa")?.to_string(),
            from_epoch: v.req_u64("from_epoch")?,
            to_epoch: v.req_u64("to_epoch")?,
            from_seq: v.req_u64("from_seq")?,
            to_seq: v.req_u64("to_seq")?,
            had_prior_state: req_bool("had_prior_state")?,
            had_prior_outbox: req_bool("had_prior_outbox")?,
            had_prior_secret: req_bool("had_prior_secret")?,
            had_prior_meta: req_bool("had_prior_meta")?,
            had_prior_clock_monitor: v
                .get("had_prior_clock_monitor")
                .and_then(JsonValue::as_bool)
                .unwrap_or(false),
        })
    }
}

/// Deterministic fault-injection points for testing crash-safe interrupted replacement recovery.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum SwapCrashPoint {
    #[default]
    None,
    /// Abort immediately after fsyncing the `Prepared` journal (before overwriting any durable file).
    AfterJournalPrepared,
    /// Abort after atomically writing the new `state_file` but before writing `outbox.wal` / `swap.meta`.
    AfterStateBeforeOutbox,
}

/// Outcome of scanning and recovering `<state_file>.swap.journal`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwapRecoveryOutcome {
    Clean,
    RolledBackInterruptedSwap {
        from_epoch: u64,
        aborted_epoch: u64,
        restored_seq: u64,
        aborted_target_receipt: Digest,
    },
    FinalizedCommittedSwap {
        epoch: u64,
        seq: u64,
        target_receipt: Digest,
    },
}

impl SwapRecoveryOutcome {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Clean => JsonValue::object(vec![("status", JsonValue::from("clean"))]),
            Self::RolledBackInterruptedSwap {
                from_epoch,
                aborted_epoch,
                restored_seq,
                aborted_target_receipt,
            } => JsonValue::object(vec![
                ("status", JsonValue::from("rolled_back_interrupted_swap")),
                ("from_epoch", JsonValue::Uint(*from_epoch)),
                ("aborted_epoch", JsonValue::Uint(*aborted_epoch)),
                ("restored_seq", JsonValue::Uint(*restored_seq)),
                (
                    "aborted_target_receipt",
                    JsonValue::Str(aborted_target_receipt.to_hex()),
                ),
            ]),
            Self::FinalizedCommittedSwap {
                epoch,
                seq,
                target_receipt,
            } => JsonValue::object(vec![
                ("status", JsonValue::from("finalized_committed_swap")),
                ("epoch", JsonValue::Uint(*epoch)),
                ("seq", JsonValue::Uint(*seq)),
                ("target_receipt", JsonValue::Str(target_receipt.to_hex())),
            ]),
        }
    }
}

fn state_parent_dir(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

fn validate_pending_outbox_seqs(
    entries: &[OutboxEntry],
    max_seq: Option<u64>,
) -> Result<(), String> {
    let mut prev_seq: Option<u64> = None;
    for entry in entries {
        if entry.seq == 0 {
            return Err("checkpoint pending_outbox entry must have non-zero seq".into());
        }
        if let Some(prev) = prev_seq
            && entry.seq <= prev
        {
            return Err(format!(
                "checkpoint pending_outbox entries must have strictly ascending unique seq ({prev} followed by {})",
                entry.seq
            ));
        }
        if let Some(limit) = max_seq
            && entry.seq > limit
        {
            return Err(format!(
                "checkpoint pending_outbox entry seq ({}) exceeds checkpoint sequence_num ({limit})",
                entry.seq
            ));
        }
        prev_seq = Some(entry.seq);
    }
    Ok(())
}

fn remove_file_if_exists(path: &Path) -> Result<(), String> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("failed to remove {}: {e}", path.display())),
    }
}

fn copy_private_if_exists(src: &Path, dst: &Path, label: &str) -> Result<bool, String> {
    if !reject_symlink_or_non_regular(src, label)? {
        return Ok(false);
    }
    let bytes =
        fs::read(src).map_err(|e| format!("failed to read {label} {}: {e}", src.display()))?;
    atomic_write_private(dst, &bytes)?;
    Ok(true)
}

fn copy_private_secret_if_exists(src: &Path, dst: &Path) -> Result<bool, String> {
    let Some(blob) = OpaqueSecretBlob::load_private_0600_if_exists(src)? else {
        return Ok(false);
    };
    blob.save_private_0600(dst)?;
    Ok(true)
}

fn restore_or_remove_from_backup(
    had_prior: bool,
    backup: &Path,
    live: &Path,
    label: &str,
) -> Result<(), String> {
    if had_prior {
        if !reject_symlink_or_non_regular(backup, "swap backup")? {
            return Err(format!(
                "interrupted swap recovery failed: missing backup {} for {label}",
                backup.display()
            ));
        }
        let bytes = fs::read(backup)
            .map_err(|e| format!("failed to read swap backup {}: {e}", backup.display()))?;
        atomic_write_private(live, &bytes)?;
    } else {
        remove_file_if_exists(live)?;
    }
    Ok(())
}

fn restore_or_remove_secret_from_backup(
    had_prior: bool,
    backup: &Path,
    live: &Path,
) -> Result<(), String> {
    if had_prior {
        let Some(blob) = OpaqueSecretBlob::load_private_0600_if_exists(backup)? else {
            return Err(format!(
                "interrupted swap recovery failed: missing backup {} for secret state",
                backup.display()
            ));
        };
        blob.save_private_0600(live)?;
    } else {
        remove_file_if_exists(live)?;
    }
    Ok(())
}

fn cleanup_committed_swap_artifacts(state_file: &Path) -> Result<(), String> {
    let parent = state_parent_dir(state_file);
    for suffix in ["state", "outbox", "secret", "meta", "clock_monitor"] {
        remove_file_if_exists(&swap_backup_path(state_file, suffix))?;
    }
    remove_file_if_exists(&swap_journal_path(state_file))?;
    sync_parent_dir(parent)?;
    Ok(())
}

/// Recovers any interrupted cross-target/cross-representation replacement journal when the caller
/// already holds `ExclusiveFileLock` on `state_file`.
pub(crate) fn recover_interrupted_replacement_locked(
    state_file: &Path,
    cas_root: &Path,
) -> Result<SwapRecoveryOutcome, String> {
    let journal_path = swap_journal_path(state_file);
    let _ = reject_path_overlapping_cas(&journal_path, "swap journal", cas_root, false)?;
    if !reject_symlink_or_non_regular(&journal_path, "swap journal")? {
        return Ok(SwapRecoveryOutcome::Clean);
    }
    let journal = ReplacementJournal::from_json(&load_json_verified(
        &journal_path,
        "replacement swap journal",
    )?)?;
    let parent = state_parent_dir(state_file);
    match journal.phase {
        ReplacementPhase::Prepared => {
            let outbox_path = outbox_wal_path(state_file);
            let secret_path = secret_state_path(state_file);
            let meta_path = swap_meta_path(state_file);
            let clock_path = clock_monitor_path(state_file);
            restore_or_remove_from_backup(
                journal.had_prior_state,
                &swap_backup_path(state_file, "state"),
                state_file,
                "state file",
            )?;
            restore_or_remove_from_backup(
                journal.had_prior_outbox,
                &swap_backup_path(state_file, "outbox"),
                &outbox_path,
                "outbox WAL",
            )?;
            restore_or_remove_secret_from_backup(
                journal.had_prior_secret,
                &swap_backup_path(state_file, "secret"),
                &secret_path,
            )?;
            restore_or_remove_from_backup(
                journal.had_prior_meta,
                &swap_backup_path(state_file, "meta"),
                &meta_path,
                "replacement metadata",
            )?;
            restore_or_remove_from_backup(
                journal.had_prior_clock_monitor,
                &swap_backup_path(state_file, "clock_monitor"),
                &clock_path,
                "clock monitor snapshot",
            )?;
            sync_parent_dir(parent)?;
            // Finalize rollback durably by unlinking `.swap.journal` FIRST while backups remain
            // intact for idempotent retry on crash before journal unlink.
            remove_file_if_exists(&journal_path)?;
            sync_parent_dir(parent)?;
            // ONLY THEN unlink backup files and sync the parent directory.
            for suffix in ["state", "outbox", "secret", "meta", "clock_monitor"] {
                remove_file_if_exists(&swap_backup_path(state_file, suffix))?;
            }
            sync_parent_dir(parent)?;
            Ok(SwapRecoveryOutcome::RolledBackInterruptedSwap {
                from_epoch: journal.from_epoch,
                aborted_epoch: journal.to_epoch,
                restored_seq: journal.from_seq,
                aborted_target_receipt: journal.target_receipt_id,
            })
        }
        ReplacementPhase::Committed => {
            cleanup_committed_swap_artifacts(state_file)?;
            Ok(SwapRecoveryOutcome::FinalizedCommittedSwap {
                epoch: journal.to_epoch,
                seq: journal.to_seq,
                target_receipt: journal.target_receipt_id,
            })
        }
    }
}

/// Acquires the exclusive lock on `state_file` and recovers any interrupted replacement journal.
pub fn recover_interrupted_replacement(
    state_file: &Path,
    cas_root: &Path,
) -> Result<SwapRecoveryOutcome, String> {
    let _ = reject_path_overlapping_cas(state_file, "state file", cas_root, false)?;
    let _lock = ExclusiveFileLock::acquire(state_file, "checkpoint recovery")?;
    recover_interrupted_replacement_locked(state_file, cas_root)
}

/// Options governing a fail-closed canonical checkpoint import/replacement.
#[derive(Clone)]
pub struct CheckpointImportRequest<'a> {
    pub state_file: &'a Path,
    pub target_meta: &'a MachineRuntimeMeta,
    pub expected_schema: &'a [CheckpointFieldSchema],
    pub target_codec: &'a dyn RepresentationCodec,
    pub cas: &'a CasStore,
    pub kernel_id: CoreKernelId,
    pub repo_root: Option<&'a Path>,
    pub target_name: Option<&'a str>,
    pub target_id: Option<TargetId>,
    pub pinned_receipt_id: Option<Digest>,
    pub memory_mode: Option<&'a str>,
    pub execution_plan_id: Option<ExecutionPlanId>,
    pub host_capabilities: Option<HostCapabilities>,
    pub allow_budget_mismatch: bool,
    pub secret_handoff_file: Option<&'a Path>,
    pub crash_point: SwapCrashPoint,
}

/// Structured audit report returned on a successful canonical checkpoint import/swap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckpointImportReport {
    pub behavior_id: BehaviorId,
    pub source_receipt_id: Digest,
    pub source_target: String,
    pub source_repr: String,
    pub target_receipt_id: Digest,
    pub target_arch: String,
    pub target_isa: String,
    pub target_repr: String,
    pub new_epoch: u64,
    pub sequence_num: u64,
    pub pending_outbox_entries: usize,
    pub secret_handoff_verified: bool,
    pub checkpoint_sha256: Digest,
    pub prior_recovery: SwapRecoveryOutcome,
}

impl CheckpointImportReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "source_receipt_id",
                JsonValue::Str(self.source_receipt_id.to_hex()),
            ),
            (
                "source_target",
                JsonValue::from(self.source_target.as_str()),
            ),
            ("source_repr", JsonValue::from(self.source_repr.as_str())),
            (
                "target_receipt_id",
                JsonValue::Str(self.target_receipt_id.to_hex()),
            ),
            ("target_arch", JsonValue::from(self.target_arch.as_str())),
            ("target_isa", JsonValue::from(self.target_isa.as_str())),
            ("target_repr", JsonValue::from(self.target_repr.as_str())),
            ("new_epoch", JsonValue::Uint(self.new_epoch)),
            ("sequence_num", JsonValue::Uint(self.sequence_num)),
            (
                "pending_outbox_entries",
                JsonValue::from(self.pending_outbox_entries),
            ),
            (
                "secret_handoff_verified",
                JsonValue::Bool(self.secret_handoff_verified),
            ),
            (
                "checkpoint_sha256",
                JsonValue::Str(self.checkpoint_sha256.to_hex()),
            ),
            ("prior_recovery", self.prior_recovery.to_json()),
        ])
    }
}

fn validate_schema_compatibility(
    checkpoint_schema: &[CheckpointFieldSchema],
    expected_schema: &[CheckpointFieldSchema],
) -> Result<(), String> {
    if checkpoint_schema.len() != expected_schema.len() {
        return Err(format!(
            "incompatible checkpoint schema: field count {} != expected {}",
            checkpoint_schema.len(),
            expected_schema.len()
        ));
    }
    for (idx, (got, want)) in checkpoint_schema
        .iter()
        .zip(expected_schema.iter())
        .enumerate()
    {
        if got.name != want.name
            || got.ty != want.ty
            || got.durability != want.durability
            || got.word_count != want.word_count
        {
            return Err(format!(
                "incompatible checkpoint schema at field {idx}: got ({}: {} [{}w, {}]), expected ({}: {} [{}w, {}])",
                got.name,
                got.ty,
                got.word_count,
                got.durability.as_str(),
                want.name,
                want.ty,
                want.word_count,
                want.durability.as_str()
            ));
        }
    }
    Ok(())
}

/// Public durable word count for `meta` (durable words excluding any secret words).
pub fn public_durable_word_indices(meta: &MachineRuntimeMeta) -> Vec<usize> {
    meta.durable_word_indices
        .iter()
        .copied()
        .filter(|&idx| !meta.secret_mask.is_secret_word(idx))
        .collect()
}

/// Extracts strictly public durable words from `full_or_masked_state`, guaranteeing zero
/// secret words ever enter the returned slice.
pub fn extract_public_durable_words(meta: &MachineRuntimeMeta, state: &[u64]) -> Vec<u64> {
    public_durable_word_indices(meta)
        .into_iter()
        .filter_map(|idx| state.get(idx).copied())
        .collect()
}

/// Re-embeds public durable words into the `DurableStateFile.durable_words` vector
/// (keeping secret durable slots strictly zeroed in the public `state_file` JSON).
fn embed_public_durable_words(
    meta: &MachineRuntimeMeta,
    public_durable: &[u64],
) -> Result<Vec<u64>, String> {
    let pub_indices = public_durable_word_indices(meta);
    if public_durable.len() != pub_indices.len() {
        return Err(format!(
            "decoded public durable word count ({}) does not match target spec public durable word count ({})",
            public_durable.len(),
            pub_indices.len()
        ));
    }
    let mut out = vec![0u64; meta.durable_word_indices.len()];
    let mut pub_iter = public_durable.iter().copied();
    for (slot_pos, &word_idx) in meta.durable_word_indices.iter().enumerate() {
        if meta.secret_mask.is_secret_word(word_idx) {
            out[slot_pos] = 0;
        } else {
            out[slot_pos] = pub_iter
                .next()
                .ok_or("internal public durable word underflow")?;
        }
    }
    Ok(out)
}

/// Exports a `CanonicalCheckpoint` directly from on-disk durable state (`state_file`,
/// `<state_file>.outbox.wal`, optional `<state_file>.secret_state`, and optional
/// `<state_file>.swap.meta`) after verifying the source receipt in `.cas/`.
#[allow(clippy::too_many_arguments)]
pub fn export_checkpoint_from_disk(
    state_file: &Path,
    meta: &MachineRuntimeMeta,
    schema_fields: Vec<CheckpointFieldSchema>,
    codec: &dyn RepresentationCodec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    repo_root: Option<&Path>,
    source_receipt_id: Option<Digest>,
    source_target_name: Option<&str>,
    explicit_epoch: Option<u64>,
    secret_handoff_out: Option<&Path>,
) -> Result<CanonicalCheckpoint, String> {
    let cas_root = cas.root();
    let _ = reject_path_overlapping_cas(state_file, "state file", cas_root, false)?;
    let _lock = ExclusiveFileLock::acquire(state_file, "checkpoint export")?;
    let _ = recover_interrupted_replacement_locked(state_file, cas_root)?;

    let loaded_state = DurableStateFile::load_and_verify(state_file, meta.behavior_id)?;
    let full_public = meta.reconstruct_state_from_durable(&loaded_state.durable_words)?;
    let public_durable = extract_public_durable_words(meta, &full_public);
    let canonical_state = codec.export_public(&public_durable)?;

    let outbox_path = outbox_wal_path(state_file);
    let mut wal = OutboxWal::load_or_empty(&outbox_path, meta.behavior_id)?;
    wal.discard_uncommitted(loaded_state.seq);
    // Ensure every pending effect in the exported checkpoint has secret arguments scrubbed.
    let pending_outbox: Vec<OutboxEntry> = wal
        .entries
        .into_iter()
        .map(|mut e| {
            e.effects = e
                .effects
                .into_iter()
                .map(|eff| {
                    let mask = eff.secret_arg_mask
                        | meta
                            .secret_mask
                            .effect_secret_arg_mask(&eff.port, eff.args.len());
                    eff.redacted_public_copy(mask)
                })
                .collect();
            e
        })
        .collect();

    let prior_meta = ReplacementMeta::load_opt(&swap_meta_path(state_file))?;
    let resolved_receipt =
        source_receipt_id.or_else(|| prior_meta.as_ref().map(|m| m.active_receipt_id));
    let constraints = SelectionConstraints {
        pinned_receipt_id: resolved_receipt,
        target_name: source_target_name.map(ToOwned::to_owned),
        ..SelectionConstraints::default()
    };
    let host_caps = HostCapabilities::rv64_and_wasm_default();
    let verified = cas
        .select_and_load_verified_executable(
            meta.behavior_id,
            &constraints,
            Some(&host_caps),
            kernel_id,
            repo_root,
        )
        .map_err(|e| format!("checkpoint export requires a .cas/-verified source receipt: {e}"))?;

    let epoch = explicit_epoch
        .or_else(|| prior_meta.as_ref().map(|m| m.epoch))
        .unwrap_or(0);

    let secret_indices = meta.secret_mask.secret_word_indices();
    let secret_handoff = if secret_indices.is_empty() {
        SecretHandoffMeta::default()
    } else {
        let sp = secret_state_path(state_file);
        let blob = OpaqueSecretBlob::load_private_0600(&sp, secret_indices.len())?;
        let digest = blob.sha256();
        let handoff_dst = secret_handoff_out.ok_or_else(|| {
            "checkpoint export for secret-bearing state requires an isolated 0600 secret_handoff_out path"
                .to_string()
        })?;
        let _ = reject_path_overlapping_cas(handoff_dst, "secret handoff", cas_root, false)?;
        blob.save_private_0600(handoff_dst)?;
        SecretHandoffMeta {
            has_secret_fields: true,
            secret_word_count: secret_indices.len(),
            secret_blob_sha256: Some(digest),
        }
    };

    let cp = CanonicalCheckpoint::build(
        meta.behavior_id,
        verified.receipt.receipt_id,
        verified.target.isa_profile.clone(),
        codec.repr_name().to_string(),
        schema_fields,
        canonical_state,
        epoch,
        loaded_state.seq,
        pending_outbox,
        secret_handoff,
    )?;
    let cm_path = clock_monitor_path(state_file);
    if reject_symlink_or_non_regular(&cm_path, "clock monitor snapshot")? {
        let cm = ClockMonitorSnapshot::load_and_verify(&cm_path)?;
        return cp.with_clock_monitor(cm);
    }
    Ok(cp)
}

/// Fail-closed, crash-safe atomic checkpoint import & cross-target / cross-representation swap.
pub fn import_checkpoint_atomic<V: FnOnce(&[u64]) -> Result<(), String>>(
    checkpoint: &CanonicalCheckpoint,
    req: &CheckpointImportRequest<'_>,
    validate_state: V,
) -> Result<CheckpointImportReport, String> {
    let cas_root = req.cas.root();
    let _ = reject_path_overlapping_cas(req.state_file, "state file", cas_root, false)?;
    let _ = reject_symlink_or_non_regular(req.state_file, "state file")?;
    let outbox_path = outbox_wal_path(req.state_file);
    let secret_path = secret_state_path(req.state_file);
    let meta_path = swap_meta_path(req.state_file);
    let journal_path = swap_journal_path(req.state_file);
    let clock_path = clock_monitor_path(req.state_file);
    for (p, lbl) in [
        (&outbox_path, "outbox WAL"),
        (&secret_path, "secret state"),
        (&meta_path, "replacement metadata"),
        (&journal_path, "swap journal"),
        (&clock_path, "clock monitor snapshot"),
    ] {
        let _ = reject_path_overlapping_cas(p, lbl, cas_root, false)?;
        let _ = reject_symlink_or_non_regular(p, lbl)?;
    }

    // 1. Verify checkpoint integrity, behavior_id, and logical schema compatibility FIRST.
    checkpoint.verify_integrity()?;
    if checkpoint.behavior_id != req.target_meta.behavior_id {
        return Err(format!(
            "checkpoint behavior_id ({}) does not match target behavior_id ({})",
            checkpoint.behavior_id, req.target_meta.behavior_id
        ));
    }
    validate_schema_compatibility(&checkpoint.schema_fields, req.expected_schema)?;

    // 2. Verify destination target receipt in `.cas/` (6/6 quorum, sandboxed, kernel_id, cone).
    let constraints = SelectionConstraints {
        target_id: req.target_id,
        target_name: req.target_name.map(ToOwned::to_owned),
        memory_mode: req.memory_mode.map(ToOwned::to_owned),
        execution_plan_id: req.execution_plan_id,
        pinned_receipt_id: req.pinned_receipt_id,
        ..SelectionConstraints::default()
    };
    let host_caps = req
        .host_capabilities
        .clone()
        .unwrap_or_else(HostCapabilities::rv64_and_wasm_default);
    let verified = req
        .cas
        .select_and_load_verified_executable(
            req.target_meta.behavior_id,
            &constraints,
            Some(&host_caps),
            req.kernel_id,
            req.repo_root,
        )
        .map_err(|e| format!("target receipt verification failed before checkpoint import: {e}"))?;
    if verified.receipt.body.memory_mode != MemoryMode::Private
        || !verified.execution_plan.is_supported_serial()
    {
        return Err(format!(
            "target receipt {} uses unsupported runtime contract (memory_mode='{}', plan_kind='{}')",
            verified.receipt.receipt_id,
            verified.receipt.body.memory_mode,
            verified.execution_plan.kind
        ));
    }
    if !req.allow_budget_mismatch
        && verified.receipt.body.deploy_id != Some(req.target_meta.deploy_id)
    {
        return Err(format!(
            "target receipt {} deploy_id ({:?}) does not match target deploy_id ({})",
            verified.receipt.receipt_id,
            verified.receipt.body.deploy_id.map(|d| d.to_hex()),
            req.target_meta.deploy_id
        ));
    }

    // 3. Validate pending outbox monotonicity: strictly ascending unique non-zero seq,
    //    and no entry with seq > checkpoint.sequence_num.
    validate_pending_outbox_seqs(&checkpoint.pending_outbox, Some(checkpoint.sequence_num))?;

    // 4. Verify secret handoff (fail closed if secret fields exist without valid 0600 handoff).
    let target_secret_indices = req.target_meta.secret_mask.secret_word_indices();
    let secret_blob_opt = if checkpoint.secret_handoff.has_secret_fields
        || !target_secret_indices.is_empty()
    {
        if !checkpoint.secret_handoff.has_secret_fields {
            return Err(
                "target spec has secret fields, but checkpoint declares has_secret_fields=false"
                    .into(),
            );
        }
        if checkpoint.secret_handoff.secret_word_count != target_secret_indices.len() {
            return Err(format!(
                "checkpoint secret_word_count ({}) does not match target secret word count ({})",
                checkpoint.secret_handoff.secret_word_count,
                target_secret_indices.len()
            ));
        }
        let expected_sha = checkpoint
            .secret_handoff
            .secret_blob_sha256
            .ok_or("checkpoint missing secret_blob_sha256")?;
        let handoff_path = req.secret_handoff_file.ok_or_else(|| {
            "checkpoint carries secret state; refusing import without isolated 0600 --secret-handoff file"
                .to_string()
        })?;
        let _ = reject_path_overlapping_cas(handoff_path, "secret handoff", cas_root, false)?;
        let blob = OpaqueSecretBlob::load_private_0600(handoff_path, target_secret_indices.len())?;
        let actual_sha = blob.sha256();
        if actual_sha != expected_sha {
            return Err(format!(
                "secret handoff digest mismatch: file {} != checkpoint {}",
                actual_sha, expected_sha
            ));
        }
        Some(blob)
    } else {
        None
    };

    // 5. Decode abstract canonical_state through destination RepresentationCodec & validate.
    let expected_public_durable = public_durable_word_indices(req.target_meta).len();
    let decoded_public = req
        .target_codec
        .import_public(&checkpoint.canonical_state, expected_public_durable)?;
    let durable_words = embed_public_durable_words(req.target_meta, &decoded_public)?;
    let mut reconstructed = req
        .target_meta
        .reconstruct_state_from_durable(&durable_words)?;
    if let Some(ref blob) = secret_blob_opt {
        blob.copy_into_in_base(&mut reconstructed, &target_secret_indices)?;
        req.target_meta.reset_ephemeral_words(&mut reconstructed);
    }
    let val_res = validate_state(&reconstructed);
    reconstructed.fill(0);
    val_res?;

    // 6. Acquire exclusive lock on state_file and recover any prior interrupted replacement.
    let _lock = ExclusiveFileLock::acquire(req.state_file, "checkpoint import")?;
    let prior_recovery = recover_interrupted_replacement_locked(req.state_file, cas_root)?;

    // 7. Enforce monotonic epoch & sequence_num against existing on-disk durable state.
    let existing_state = if req.state_file.exists() {
        Some(DurableStateFile::load_and_verify(
            req.state_file,
            req.target_meta.behavior_id,
        )?)
    } else {
        None
    };
    let existing_meta = ReplacementMeta::load_opt(&meta_path)?;
    let (from_epoch, from_seq) = (
        existing_meta.as_ref().map_or(0, |m| m.epoch),
        existing_state.as_ref().map_or(0, |s| s.seq),
    );
    if let Some(ref em) = existing_meta {
        if em.behavior_id != req.target_meta.behavior_id {
            return Err(format!(
                "existing replacement metadata behavior_id ({}) != target ({})",
                em.behavior_id, req.target_meta.behavior_id
            ));
        }
        if checkpoint.epoch < em.epoch {
            return Err(format!(
                "stale checkpoint rejected: checkpoint epoch ({}) < active durable epoch ({})",
                checkpoint.epoch, em.epoch
            ));
        }
    }
    if let Some(ref es) = existing_state
        && checkpoint.sequence_num < es.seq
    {
        return Err(format!(
            "stale checkpoint rejected: checkpoint sequence_num ({}) < active durable seq ({})",
            checkpoint.sequence_num, es.seq
        ));
    }
    let new_epoch = from_epoch
        .max(checkpoint.epoch)
        .checked_add(1)
        .ok_or("replacement epoch overflow")?;

    // 8. Two-phase crash-safe swap: backup existing files -> fsync Prepared journal ->
    //    write new state/secret/outbox/meta -> fsync Committed journal -> cleanup.
    let had_prior_state = copy_private_if_exists(
        req.state_file,
        &swap_backup_path(req.state_file, "state"),
        "state file",
    )?;
    let had_prior_outbox = copy_private_if_exists(
        &outbox_path,
        &swap_backup_path(req.state_file, "outbox"),
        "outbox WAL",
    )?;
    let had_prior_secret =
        copy_private_secret_if_exists(&secret_path, &swap_backup_path(req.state_file, "secret"))?;
    let had_prior_meta = copy_private_if_exists(
        &meta_path,
        &swap_backup_path(req.state_file, "meta"),
        "replacement metadata",
    )?;
    let had_prior_clock_monitor = copy_private_if_exists(
        &clock_path,
        &swap_backup_path(req.state_file, "clock_monitor"),
        "clock monitor snapshot",
    )?;

    let mut journal = ReplacementJournal {
        format: REPLACEMENT_JOURNAL_FORMAT.into(),
        phase: ReplacementPhase::Prepared,
        behavior_id: req.target_meta.behavior_id,
        target_receipt_id: verified.receipt.receipt_id,
        target_isa: verified.target.isa_profile.clone(),
        from_epoch,
        to_epoch: new_epoch,
        from_seq,
        to_seq: checkpoint.sequence_num,
        had_prior_state,
        had_prior_outbox,
        had_prior_secret,
        had_prior_meta,
        had_prior_clock_monitor,
    };
    atomic_write_private(
        &journal_path,
        journal.to_json().to_pretty_string().as_bytes(),
    )?;

    if req.crash_point == SwapCrashPoint::AfterJournalPrepared {
        return Err(
            "simulated crash during replacement (AfterJournalPrepared): journal left in Prepared state for recovery"
                .into(),
        );
    }

    let new_state_file = DurableStateFile {
        schema_version: 1,
        behavior_id: req.target_meta.behavior_id,
        seq: checkpoint.sequence_num,
        durable_words,
    };
    new_state_file.save_atomic(req.state_file)?;

    if req.crash_point == SwapCrashPoint::AfterStateBeforeOutbox {
        return Err(
            "simulated crash during replacement (AfterStateBeforeOutbox): state written before outbox/meta commit; journal left in Prepared state for recovery"
                .into(),
        );
    }

    if let Some(ref blob) = secret_blob_opt {
        blob.save_private_0600(&secret_path)?;
    } else {
        remove_file_if_exists(&secret_path)?;
        sync_parent_dir(state_parent_dir(req.state_file))?;
    }

    let new_wal = OutboxWal {
        schema_version: 1,
        behavior_id: req.target_meta.behavior_id,
        entries: checkpoint.pending_outbox.clone(),
    };
    new_wal.save_atomic(&outbox_path)?;

    if let Some(ref cm) = checkpoint.clock_monitor {
        let _ = cm.save_atomic(&clock_path, cas_root)?;
    } else if had_prior_clock_monitor {
        remove_file_if_exists(&clock_path)?;
        sync_parent_dir(state_parent_dir(req.state_file))?;
    }

    let new_meta = ReplacementMeta {
        format: REPLACEMENT_META_FORMAT.into(),
        behavior_id: req.target_meta.behavior_id,
        active_receipt_id: verified.receipt.receipt_id,
        active_target: verified.target.isa_profile.clone(),
        active_repr: req.target_codec.repr_name().to_string(),
        epoch: new_epoch,
        sequence_num: checkpoint.sequence_num,
    };
    atomic_write_private(&meta_path, new_meta.to_json().to_pretty_string().as_bytes())?;

    journal.phase = ReplacementPhase::Committed;
    atomic_write_private(
        &journal_path,
        journal.to_json().to_pretty_string().as_bytes(),
    )?;
    cleanup_committed_swap_artifacts(req.state_file)?;

    Ok(CheckpointImportReport {
        behavior_id: req.target_meta.behavior_id,
        source_receipt_id: checkpoint.source_receipt_id,
        source_target: checkpoint.source_target.clone(),
        source_repr: checkpoint.source_repr.clone(),
        target_receipt_id: verified.receipt.receipt_id,
        target_arch: verified.target.target_arch.clone(),
        target_isa: verified.target.isa_profile.clone(),
        target_repr: req.target_codec.repr_name().to_string(),
        new_epoch,
        sequence_num: checkpoint.sequence_num,
        pending_outbox_entries: checkpoint.pending_outbox.len(),
        secret_handoff_verified: secret_blob_opt.is_some(),
        checkpoint_sha256: checkpoint.checkpoint_sha256,
        prior_recovery,
    })
}

/// Publicly observable step outcome for cross-target & cross-representation comparison.
/// Explicitly excludes ISA-specific PCs, registers, private memory layouts, and `CostVec`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservedStep {
    pub cmd: u64,
    pub args: [u64; 3],
    pub accepted: bool,
    pub reply: u64,
    pub reply_redacted: bool,
    pub effects: Vec<DispatchedEffect>,
    pub canonical_post_state: Vec<CanonicalStateField>,
}

impl ObservedStep {
    pub fn canonical_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("cmd", JsonValue::Uint(self.cmd)),
            (
                "args",
                JsonValue::Array(self.args.iter().copied().map(JsonValue::Uint).collect()),
            ),
            ("accepted", JsonValue::Bool(self.accepted)),
            (
                "reply",
                JsonValue::Uint(if self.reply_redacted { 0 } else { self.reply }),
            ),
            ("reply_redacted", JsonValue::Bool(self.reply_redacted)),
            (
                "effects",
                JsonValue::Array(
                    self.effects
                        .iter()
                        .map(|e| {
                            JsonValue::object(vec![
                                ("tag", JsonValue::Uint(e.tag)),
                                ("port", JsonValue::from(e.port.as_str())),
                                (
                                    "args",
                                    JsonValue::Array(
                                        e.args
                                            .iter()
                                            .enumerate()
                                            .map(|(i, &a)| {
                                                if i < 8 && ((e.secret_arg_mask >> i) & 1) != 0 {
                                                    JsonValue::Uint(0)
                                                } else {
                                                    JsonValue::Uint(a)
                                                }
                                            })
                                            .collect(),
                                    ),
                                ),
                                (
                                    "secret_arg_mask",
                                    JsonValue::Uint(u64::from(e.secret_arg_mask)),
                                ),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "canonical_post_state",
                JsonValue::Array(
                    self.canonical_post_state
                        .iter()
                        .map(CanonicalStateField::to_json)
                        .collect(),
                ),
            ),
        ])
    }
}

/// Computes a deterministic, ISA-independent projection digest of a public trace
/// (replies, ordered effects, and canonical abstract post-states — NEVER PCs or costs).
pub fn trace_projection_digest(behavior_id: BehaviorId, steps: &[ObservedStep]) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(TRACE_PROJECTION_DOMAIN);
    h.update(behavior_id.as_bytes());
    h.update(&(steps.len() as u64).to_le_bytes());
    for step in steps {
        let s = step.canonical_json().to_canonical_string();
        h.update_len_prefixed(s.as_bytes());
    }
    h.finalize()
}

/// Result of comparing two target/representation traces under deterministic or nondeterministic rules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmissibilityComparison {
    pub steps_compared: usize,
    pub deterministic_exact: bool,
    pub left_projection_sha256: Digest,
    pub right_projection_sha256: Digest,
}

/// Compares two observed public traces for a deterministic machine, requiring exact agreement on
/// acceptance, public reply, effect order, and canonical abstract post-state (never PCs or costs).
pub fn compare_deterministic_traces(
    behavior_id: BehaviorId,
    left: &[ObservedStep],
    right: &[ObservedStep],
) -> Result<AdmissibilityComparison, String> {
    if left.len() != right.len() {
        return Err(format!(
            "deterministic trace length mismatch: left={} != right={}",
            left.len(),
            right.len()
        ));
    }
    for (idx, (l, r)) in left.iter().zip(right.iter()).enumerate() {
        if l.canonical_json() != r.canonical_json() {
            return Err(format!(
                "deterministic trace divergence at step {idx}: left={} != right={}",
                l.canonical_json().to_canonical_string(),
                r.canonical_json().to_canonical_string()
            ));
        }
    }
    let left_sha = trace_projection_digest(behavior_id, left);
    let right_sha = trace_projection_digest(behavior_id, right);
    Ok(AdmissibilityComparison {
        steps_compared: left.len(),
        deterministic_exact: true,
        left_projection_sha256: left_sha,
        right_projection_sha256: right_sha,
    })
}

/// Compares two observed traces for a contract with explicit nondeterministic choice (`choose any`
/// / `tie any`): verifies every step of BOTH traces satisfies the contract's admissibility relation
/// instead of demanding raw output equality across implementations.
pub fn compare_admissible_choice_traces<F>(
    behavior_id: BehaviorId,
    left: &[ObservedStep],
    right: &[ObservedStep],
    mut is_admissible: F,
) -> Result<AdmissibilityComparison, String>
where
    F: FnMut(usize, &ObservedStep) -> Result<(), String>,
{
    if left.len() != right.len() {
        return Err(format!(
            "nondeterministic trace length mismatch: left={} != right={}",
            left.len(),
            right.len()
        ));
    }
    for (idx, (l, r)) in left.iter().zip(right.iter()).enumerate() {
        if l.cmd != r.cmd || l.args != r.args {
            return Err(format!(
                "trace input mismatch at step {idx}: left=({}, {:?}) != right=({}, {:?})",
                l.cmd, l.args, r.cmd, r.args
            ));
        }
        is_admissible(idx, l).map_err(|e| format!("left trace inadmissible at step {idx}: {e}"))?;
        is_admissible(idx, r)
            .map_err(|e| format!("right trace inadmissible at step {idx}: {e}"))?;
    }
    Ok(AdmissibilityComparison {
        steps_compared: left.len(),
        deterministic_exact: false,
        left_projection_sha256: trace_projection_digest(behavior_id, left),
        right_projection_sha256: trace_projection_digest(behavior_id, right),
    })
}

impl ServeCoreRuntime {
    /// Exports a `CanonicalCheckpoint` directly from this live `ServeCoreRuntime` instance.
    /// Public checkpoint JSON NEVER carries secret words or secret effect arguments.
    pub fn export_checkpoint(
        &self,
        codec: &dyn RepresentationCodec,
        schema_fields: Vec<CheckpointFieldSchema>,
        epoch: u64,
        secret_handoff_out: Option<&Path>,
    ) -> Result<CanonicalCheckpoint, String> {
        let public_durable = extract_public_durable_words(self.meta(), self.state());
        let canonical_state = codec.export_public(&public_durable)?;

        let mut pending_outbox: Vec<OutboxEntry> = self
            .pending_outbox_entries()
            .iter()
            .cloned()
            .map(|mut e| {
                e.effects = e
                    .effects
                    .into_iter()
                    .map(|eff| {
                        let mask = eff.secret_arg_mask
                            | self
                                .meta()
                                .secret_mask
                                .effect_secret_arg_mask(&eff.port, eff.args.len());
                        eff.redacted_public_copy(mask)
                    })
                    .collect();
                e
            })
            .collect();
        pending_outbox.sort_by_key(|e| e.seq);

        let secret_indices = self.meta().secret_mask.secret_word_indices();
        let secret_handoff = if secret_indices.is_empty() {
            SecretHandoffMeta::default()
        } else {
            let handoff_dst = secret_handoff_out.ok_or_else(|| {
                "exporting checkpoint for secret-bearing runtime requires an isolated 0600 secret_handoff_out path"
                    .to_string()
            })?;
            let _ =
                reject_path_overlapping_cas(handoff_dst, "secret handoff", self.cas_root(), false)?;
            self.regions().secret_state.save_private_0600(handoff_dst)?;
            let digest = self.regions().secret_state.sha256();
            SecretHandoffMeta {
                has_secret_fields: true,
                secret_word_count: secret_indices.len(),
                secret_blob_sha256: Some(digest),
            }
        };

        let cp = CanonicalCheckpoint::build(
            self.meta().behavior_id,
            self.receipt_id(),
            self.runtime_evidence().isa_profile.clone(),
            codec.repr_name().to_string(),
            schema_fields,
            canonical_state,
            epoch,
            self.durable_seq(),
            pending_outbox,
            secret_handoff,
        )?;
        if let Some(mon) = self.clock_monitor() {
            return cp.with_clock_monitor(mon.to_snapshot());
        }
        Ok(cp)
    }
}

/// Validates that a serialized JSON string does not contain any forbidden secret canary value.
pub fn contains_forbidden_u64_canary(haystack: &str, canary: u64) -> bool {
    let dec = canary.to_string();
    let hex_lo = format!("{canary:x}");
    haystack.contains(&dec) || haystack.to_ascii_lowercase().contains(&hex_lo)
}

/// Helper to validate that a set of `schema_fields` has unique field names.
pub fn validate_unique_schema_field_names(fields: &[CheckpointFieldSchema]) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for f in fields {
        if !seen.insert(f.name.as_str()) {
            return Err(format!("duplicate checkpoint schema field '{}'", f.name));
        }
    }
    Ok(())
}

/// Parses a JSON checkpoint string directly (used by CLI & runtime verification).
pub fn parse_checkpoint_str(raw: &str) -> Result<CanonicalCheckpoint, String> {
    let val = parse_json(raw).map_err(|e| format!("malformed checkpoint JSON: {e}"))?;
    CanonicalCheckpoint::from_json(&val)
}
