#![forbid(unsafe_code)]

//! Tier 1 private resident state, validated delta WAL, crash-safe atomic compaction,
//! and canonical checkpoint reconstruction bridge (`wrela-serve-core`).
//!
//! Matches the formal invariants proved in `WrelaCore.Core.ResidentDelta`:
//! - Strict `ResumeBinding` binding base snapshot and `delta.wal` to
//!   `(behavior_id, target_id, receipt_id, repr_id, core_kernel_id, schema_version, epoch)`.
//!   Refuses raw private state reuse on any binding change; cross-target or cross-receipt
//!   migration MUST reconstruct state through `CanonicalCheckpoint` export/import.
//! - Compact binary `delta.wal` records carrying domain-separated SHA-256 integrity,
//!   strictly monotonic non-zero `seq` (`prev_seq + 1`), exact `epoch` and binding digests,
//!   bounded `O(1)` public delta payloads, and redacted outbox effects.
//! - Fail-closed validation rejecting mid-log corruption, bad checksums (anywhere in the log),
//!   reordered/duplicate/gap sequences, stale/future epochs, mismatched receipt/target/repr
//!   bindings, and secret mutations attempting to enter public delta records, while cleanly
//!   recovering from a single truncated trailing crash-cut record.
//! - Crash-safe atomic compaction with durable journal and injectable `CompactionCrashPoint`
//!   ensuring idempotent recovery across every crash boundary with zero lost committed deltas,
//!   zero duplicated effects, and strict `0600` + `O_NOFOLLOW` secret isolation.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::time::Instant;
use std::{fmt, io};

use wrela_admit::cas::{TargetId, reject_path_overlapping_cas};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{BehaviorId, Digest, Hasher, sha256};

use crate::checkpoint::{
    CanonicalCheckpoint, CanonicalStateField, CanonicalValue, CheckpointFieldDurability,
    CheckpointFieldSchema, SecretHandoffMeta, secret_handoff_path,
};
use crate::outbox::{
    DispatchedEffect, ExclusiveFileLock, OutboxEntry, OutboxWal, atomic_write_private,
    load_json_verified, outbox_wal_path, reject_symlink_or_non_regular, sync_parent_dir,
};
#[cfg(unix)]
use crate::secret::O_NOFOLLOW;
use crate::secret::{OpaqueSecretBlob, secret_state_path};

/// 4-byte little-endian magic (`"WDWL"`) framing every `delta.wal` record.
pub const RESIDENT_DELTA_WAL_MAGIC: u32 = 0x4c57_4457;
/// Byte width of the authenticated `delta.wal` frame header:
/// `[magic:4][frame_len:4][hdr_tag:4]`.
pub const WAL_FRAME_HDR_BYTES: usize = 12;
/// Minimum valid byte length of a `delta.wal` frame body (fixed fields + 32-byte digest).
pub const WAL_FIXED_BODY_MIN: usize = 4 + 8 + 8 + 32 + 32 + 1 + 8 + 8 + 8 + 4 + 4 + 32;
/// Domain tag for the 4-byte truncated SHA-256 WAL frame header authentication tag.
pub const RESIDENT_WAL_HDR_TAG_DOMAIN: &str = "wrela.resident.wal_hdr";
/// 4-byte little-endian magic (`"WRSN"`) framing every resident base snapshot file.
pub const RESIDENT_SNAPSHOT_MAGIC: u32 = 0x4e53_5257;
/// Canonical schema version for resident keyed-map delta and snapshot records.
pub const RESIDENT_DEFAULT_SCHEMA_VERSION: u32 = 1;
/// Exact canonical wire byte width for a `U64 -> U64` put delta (`WrelaCore.Core.ResidentDelta`).
pub const CANONICAL_MAP_DELTA_BYTES: usize = 29;
/// Op tag for `MapDeltaOp.put` matching `WrelaCore.Core.ResidentDelta.encodeMapDeltaBytes`.
pub const MAP_DELTA_OP_PUT: u8 = 1;
/// Op tag for `MapDeltaOp.del` matching `WrelaCore.Core.ResidentDelta.encodeMapDeltaBytes`.
pub const MAP_DELTA_OP_DEL: u8 = 2;
/// Maximum supported keys for bounded direct-indexed resident KV services.
pub const MAX_RESIDENT_KV_KEYS: u64 = 65_536;
/// Strict `O(1)` byte cap on public delta payloads in `delta.wal`.
pub const DEFAULT_MAX_DELTA_PAYLOAD_BYTES: usize = 256;
/// Hard ceiling on a single serialized WAL frame (prevents corrupt length truncation masking).
pub const MAX_WAL_FRAME_BYTES: usize = 64 * 1024;
/// Hard ceiling on canonical KV snapshot bytes (`4 + 16 * 65536 = 1_048_580`).
pub const MAX_CANONICAL_KV_BYTES: usize = 4 + 16 * (MAX_RESIDENT_KV_KEYS as usize);

pub const RESIDENT_BINDING_DIGEST_DOMAIN: &str = "wrela.resident.binding";
pub const RESIDENT_DELTA_RECORD_DIGEST_DOMAIN: &str = "wrela.resident.delta.record";
pub const RESIDENT_SNAPSHOT_DIGEST_DOMAIN: &str = "wrela.resident.snapshot";
pub const RESIDENT_COMPACTION_JOURNAL_FORMAT: &str = "wrela.resident.compaction.journal";
pub const RESIDENT_CANONICAL_STATE_FIELD_NAME: &str = "kv_entries";

/// Path to the append-only validated delta WAL paired with `store_base`.
pub fn delta_wal_path(store_base: &Path) -> PathBuf {
    let mut os: OsString = store_base.as_os_str().to_os_string();
    os.push(".delta.wal");
    PathBuf::from(os)
}

/// Path to the crash-safe atomic compaction journal paired with `store_base`.
pub fn compaction_journal_path(store_base: &Path) -> PathBuf {
    let mut os: OsString = store_base.as_os_str().to_os_string();
    os.push(".compact.journal");
    PathBuf::from(os)
}

fn compaction_tmp_snapshot_path(store_base: &Path) -> PathBuf {
    let mut os: OsString = store_base.as_os_str().to_os_string();
    os.push(".compact.snap.tmp");
    PathBuf::from(os)
}

fn compaction_backup_path(store_base: &Path, suffix: &str) -> PathBuf {
    let mut os: OsString = store_base.as_os_str().to_os_string();
    os.push(".compact.bak.");
    os.push(suffix);
    PathBuf::from(os)
}

fn store_parent_dir(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

fn remove_file_if_exists(path: &Path) -> Result<(), DeltaValidationError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(DeltaValidationError::Io(format!(
            "failed to remove {}: {e}",
            path.display()
        ))),
    }
}

/// Computes the 4-byte truncated SHA-256 authentication tag for a `delta.wal` frame header:
/// `sha256("wrela.resident.wal_hdr" || magic_le || frame_len_le)[0..4]`.
pub fn wal_frame_header_tag(magic: u32, frame_len: u32) -> [u8; 4] {
    let mut h = Hasher::new();
    h.update(RESIDENT_WAL_HDR_TAG_DOMAIN.as_bytes());
    h.update(&magic.to_le_bytes());
    h.update(&frame_len.to_le_bytes());
    let d = h.finalize();
    let b = d.as_bytes();
    [b[0], b[1], b[2], b[3]]
}

fn read_regular_nofollow(path: &Path, label: &str) -> Result<Vec<u8>, DeltaValidationError> {
    let _ = reject_symlink_or_non_regular(path, label).map_err(DeltaValidationError::Io)?;
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    opts.custom_flags(O_NOFOLLOW);
    let mut file = opts.open(path).map_err(|e| {
        DeltaValidationError::Io(format!("failed opening {label} {}: {e}", path.display()))
    })?;
    let meta = file.metadata().map_err(|e| {
        DeltaValidationError::Io(format!("failed statting {label} {}: {e}", path.display()))
    })?;
    if !meta.file_type().is_file() {
        return Err(DeltaValidationError::Io(format!(
            "refusing non-regular file for {label} {}",
            path.display()
        )));
    }
    let mut buf = Vec::new();
    file.read_to_end(&mut buf).map_err(|e| {
        DeltaValidationError::Io(format!("failed reading {label} {}: {e}", path.display()))
    })?;
    Ok(buf)
}

/// Explicit fail-closed error domain for resident binding, delta WAL validation,
/// snapshot verification, compaction, and crash recovery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeltaValidationError {
    BehaviorMismatch {
        expected: BehaviorId,
        actual: BehaviorId,
    },
    ReceiptBindingMismatch {
        expected: Digest,
        actual: Digest,
    },
    TargetBindingMismatch {
        expected: TargetId,
        actual: TargetId,
    },
    ReprBindingMismatch {
        expected: String,
        actual: String,
    },
    KernelBindingMismatch {
        expected: CoreKernelId,
        actual: CoreKernelId,
    },
    SchemaMismatch {
        expected: u32,
        actual: u32,
    },
    StaleOrFutureEpoch {
        expected: u64,
        actual: u64,
    },
    BadSequence {
        expected: u64,
        actual: u64,
    },
    BindingDigestMismatch {
        expected: Digest,
        actual: Digest,
    },
    PayloadTooLarge {
        max_bytes: usize,
        actual: usize,
    },
    CorruptChecksum {
        seq: Option<u64>,
        offset: usize,
    },
    CorruptMagic {
        offset: usize,
        actual: u32,
    },
    MidLogCorruption {
        offset: usize,
        detail: String,
    },
    OldValueMismatch {
        key: u64,
        expected: Option<u64>,
        actual: Option<u64>,
    },
    KeyOutOfBounds {
        key: u64,
        max_keys: u64,
    },
    SecretMutationForbiddenInPublicWal {
        key: u64,
    },
    CanonicalPayloadError(String),
    SnapshotIntegrityFailed(String),
    CompactionAbortedAtCrashPoint(CompactionCrashPoint),
    Io(String),
}

impl fmt::Display for DeltaValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BehaviorMismatch { expected, actual } => write!(
                f,
                "resident binding behavior_id mismatch: expected {expected}, got {actual}"
            ),
            Self::ReceiptBindingMismatch { expected, actual } => write!(
                f,
                "private resume refused: receipt_id mismatch (expected {expected}, got {actual}); use canonical checkpoint migration"
            ),
            Self::TargetBindingMismatch { expected, actual } => write!(
                f,
                "private resume refused: target_id mismatch (expected {expected}, got {actual}); use canonical checkpoint migration"
            ),
            Self::ReprBindingMismatch { expected, actual } => write!(
                f,
                "private resume refused: repr_id mismatch (expected '{expected}', got '{actual}'); use canonical checkpoint migration"
            ),
            Self::KernelBindingMismatch { expected, actual } => write!(
                f,
                "private resume refused: core_kernel_id mismatch (expected {expected}, got {actual})"
            ),
            Self::SchemaMismatch { expected, actual } => write!(
                f,
                "resident delta schema_version mismatch: expected {expected}, got {actual}"
            ),
            Self::StaleOrFutureEpoch { expected, actual } => write!(
                f,
                "resident delta epoch mismatch: active epoch is {expected}, record has {actual}"
            ),
            Self::BadSequence { expected, actual } => write!(
                f,
                "resident delta sequence violation: expected {expected}, got {actual}"
            ),
            Self::BindingDigestMismatch { expected, actual } => write!(
                f,
                "resident delta binding digest mismatch: expected {expected}, got {actual}"
            ),
            Self::PayloadTooLarge { max_bytes, actual } => write!(
                f,
                "resident delta payload too large: {actual} bytes exceeds cap ({max_bytes})"
            ),
            Self::CorruptChecksum { seq, offset } => write!(
                f,
                "corrupt resident delta checksum at offset {offset} (seq={seq:?})"
            ),
            Self::CorruptMagic { offset, actual } => write!(
                f,
                "corrupt resident WAL magic 0x{actual:08x} at offset {offset}"
            ),
            Self::MidLogCorruption { offset, detail } => write!(
                f,
                "mid-log resident WAL corruption at offset {offset}: {detail}"
            ),
            Self::OldValueMismatch {
                key,
                expected,
                actual,
            } => write!(
                f,
                "delta old_val mismatch for key {key}: expected {expected:?}, actual {actual:?}"
            ),
            Self::KeyOutOfBounds { key, max_keys } => {
                write!(f, "resident key {key} exceeds key cap ({max_keys})")
            }
            Self::SecretMutationForbiddenInPublicWal { key } => write!(
                f,
                "secret mutation for key {key} is forbidden in public delta WAL; use isolated 0600 secret store"
            ),
            Self::CanonicalPayloadError(msg) => {
                write!(f, "canonical resident payload error: {msg}")
            }
            Self::SnapshotIntegrityFailed(msg) => {
                write!(f, "resident snapshot integrity check failed: {msg}")
            }
            Self::CompactionAbortedAtCrashPoint(cp) => {
                write!(f, "compaction aborted at injected crash point {cp:?}")
            }
            Self::Io(msg) => write!(f, "resident store I/O error: {msg}"),
        }
    }
}

impl std::error::Error for DeltaValidationError {}

/// Strict implementation & epoch binding for private resident base snapshots and delta logs.
///
/// Any change in `behavior_id`, `target_id`, `receipt_id`, `repr_id`, `core_kernel_id`,
/// `schema_version`, or `epoch` invalidates raw private resume and requires reconstruction
/// through `CanonicalCheckpoint`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResumeBinding {
    pub behavior_id: BehaviorId,
    pub target_id: TargetId,
    pub receipt_id: Digest,
    pub repr_id: String,
    pub core_kernel_id: CoreKernelId,
    pub schema_version: u32,
    pub epoch: u64,
}

impl ResumeBinding {
    pub fn binding_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(RESIDENT_BINDING_DIGEST_DOMAIN);
        h.update(self.behavior_id.0.as_bytes());
        h.update(self.target_id.0.as_bytes());
        h.update(self.receipt_id.as_bytes());
        h.update_len_prefixed(self.repr_id.as_bytes());
        h.update(self.core_kernel_id.0.as_bytes());
        h.update(&self.schema_version.to_le_bytes());
        h.update(&self.epoch.to_le_bytes());
        h.finalize()
    }

    pub fn verify_resume_match(&self, active: &Self) -> Result<(), DeltaValidationError> {
        if self.behavior_id != active.behavior_id {
            return Err(DeltaValidationError::BehaviorMismatch {
                expected: active.behavior_id,
                actual: self.behavior_id,
            });
        }
        if self.receipt_id != active.receipt_id {
            return Err(DeltaValidationError::ReceiptBindingMismatch {
                expected: active.receipt_id,
                actual: self.receipt_id,
            });
        }
        if self.target_id != active.target_id {
            return Err(DeltaValidationError::TargetBindingMismatch {
                expected: active.target_id,
                actual: self.target_id,
            });
        }
        if self.repr_id != active.repr_id {
            return Err(DeltaValidationError::ReprBindingMismatch {
                expected: active.repr_id.clone(),
                actual: self.repr_id.clone(),
            });
        }
        if self.core_kernel_id != active.core_kernel_id {
            return Err(DeltaValidationError::KernelBindingMismatch {
                expected: active.core_kernel_id,
                actual: self.core_kernel_id,
            });
        }
        if self.schema_version != active.schema_version {
            return Err(DeltaValidationError::SchemaMismatch {
                expected: active.schema_version,
                actual: self.schema_version,
            });
        }
        if self.epoch != active.epoch {
            return Err(DeltaValidationError::StaleOrFutureEpoch {
                expected: active.epoch,
                actual: self.epoch,
            });
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("repr_id", JsonValue::from(self.repr_id.as_str())),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "schema_version",
                JsonValue::Uint(u64::from(self.schema_version)),
            ),
            ("epoch", JsonValue::Uint(self.epoch)),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, DeltaValidationError> {
        let obj = v.as_object().ok_or_else(|| {
            DeltaValidationError::SnapshotIntegrityFailed(
                "resume binding must be a JSON object".into(),
            )
        })?;
        for (k, _) in obj {
            if !matches!(
                k.as_str(),
                "behavior_id"
                    | "target_id"
                    | "receipt_id"
                    | "repr_id"
                    | "core_kernel_id"
                    | "schema_version"
                    | "epoch"
            ) {
                return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                    "unknown key '{k}' in resume binding"
                )));
            }
        }
        let req_str = |k: &str| {
            v.req_str(k)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))
        };
        let req_u64 = |k: &str| {
            v.req_u64(k)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))
        };
        let repr_id = req_str("repr_id")?.to_string();
        if repr_id.trim().is_empty() {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(
                "resume binding repr_id must be non-empty".into(),
            ));
        }
        let schema_u64 = req_u64("schema_version")?;
        let schema_version = u32::try_from(schema_u64).map_err(|_| {
            DeltaValidationError::SnapshotIntegrityFailed("schema_version overflows u32".into())
        })?;
        Ok(Self {
            behavior_id: BehaviorId::from_hex(req_str("behavior_id")?)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?,
            target_id: TargetId::from_hex(req_str("target_id")?)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?,
            receipt_id: Digest::from_hex(req_str("receipt_id")?)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?,
            repr_id,
            core_kernel_id: CoreKernelId::from_hex(req_str("core_kernel_id")?)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?,
            schema_version,
            epoch: req_u64("epoch")?,
        })
    }
}

/// Encodes the exact 29-byte canonical `MapDeltaOp.put` wire payload matching
/// `WrelaCore.Core.ResidentDelta.encodeMapDeltaBytes` byte-for-byte.
pub fn encode_canonical_map_delta(
    schema_version: u32,
    epoch: u32,
    seq: u32,
    key: u64,
    val: u64,
) -> [u8; CANONICAL_MAP_DELTA_BYTES] {
    let mut out = [0u8; CANONICAL_MAP_DELTA_BYTES];
    out[0..4].copy_from_slice(&schema_version.to_le_bytes());
    out[4..8].copy_from_slice(&epoch.to_le_bytes());
    out[8..12].copy_from_slice(&seq.to_le_bytes());
    out[12] = MAP_DELTA_OP_PUT;
    out[13..21].copy_from_slice(&key.to_le_bytes());
    out[21..29].copy_from_slice(&val.to_le_bytes());
    out
}

/// Decoded canonical single-key map delta (`WrelaCore.Core.ResidentDelta.decodeMapDeltaBytes`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedMapDelta {
    pub schema_version: u32,
    pub epoch: u32,
    pub seq: u32,
    pub op_tag: u8,
    pub key: u64,
    pub val: Option<u64>,
}

/// Decodes a canonical `MapDeltaOp` wire payload (`29` bytes for put, `21` bytes for delete).
pub fn decode_canonical_map_delta(raw: &[u8]) -> Result<DecodedMapDelta, DeltaValidationError> {
    if raw.len() < 13 {
        return Err(DeltaValidationError::CanonicalPayloadError(format!(
            "canonical delta too short ({} bytes)",
            raw.len()
        )));
    }
    let schema_version = u32::from_le_bytes(raw[0..4].try_into().unwrap());
    let epoch = u32::from_le_bytes(raw[4..8].try_into().unwrap());
    let seq = u32::from_le_bytes(raw[8..12].try_into().unwrap());
    let op_tag = raw[12];
    match op_tag {
        MAP_DELTA_OP_PUT => {
            if raw.len() != CANONICAL_MAP_DELTA_BYTES {
                return Err(DeltaValidationError::CanonicalPayloadError(format!(
                    "canonical put delta must be {CANONICAL_MAP_DELTA_BYTES} bytes, got {}",
                    raw.len()
                )));
            }
            let key = u64::from_le_bytes(raw[13..21].try_into().unwrap());
            let val = u64::from_le_bytes(raw[21..29].try_into().unwrap());
            Ok(DecodedMapDelta {
                schema_version,
                epoch,
                seq,
                op_tag,
                key,
                val: Some(val),
            })
        }
        MAP_DELTA_OP_DEL => {
            if raw.len() != 21 {
                return Err(DeltaValidationError::CanonicalPayloadError(format!(
                    "canonical delete delta must be 21 bytes, got {}",
                    raw.len()
                )));
            }
            let key = u64::from_le_bytes(raw[13..21].try_into().unwrap());
            Ok(DecodedMapDelta {
                schema_version,
                epoch,
                seq,
                op_tag,
                key,
                val: None,
            })
        }
        other => Err(DeltaValidationError::CanonicalPayloadError(format!(
            "unknown canonical map delta op tag {other}"
        ))),
    }
}

/// Encodes a sorted `BTreeMap<u64, u64>` into the canonical `[count:u32_le] || [(k:u64_le, v:u64_le)*]`
/// representation matching `WrelaCore.Core.BoundedValues.BoundedMap.encodeMap` and both
/// RV64 and Wasm guest checkpoint ABIs.
pub fn encode_canonical_kv_bytes(entries: &BTreeMap<u64, u64>) -> Result<Vec<u8>, String> {
    if entries.len() as u64 > MAX_RESIDENT_KV_KEYS {
        return Err(format!(
            "KV map size {} exceeds max keys ({MAX_RESIDENT_KV_KEYS})",
            entries.len()
        ));
    }
    let count = u32::try_from(entries.len()).map_err(|_| "KV count overflow")?;
    let mut out = Vec::with_capacity(4 + entries.len() * 16);
    out.extend_from_slice(&count.to_le_bytes());
    for (&k, &v) in entries {
        if k >= MAX_RESIDENT_KV_KEYS {
            return Err(format!(
                "KV key {k} exceeds max keys ({MAX_RESIDENT_KV_KEYS})"
            ));
        }
        out.extend_from_slice(&k.to_le_bytes());
        out.extend_from_slice(&v.to_le_bytes());
    }
    Ok(out)
}

/// Decodes and validates a canonical sorted `[count:u32_le] || [(k:u64_le, v:u64_le)*]` buffer.
pub fn decode_canonical_kv_bytes(
    raw: &[u8],
    max_keys: u64,
) -> Result<BTreeMap<u64, u64>, DeltaValidationError> {
    if raw.len() < 4 {
        return Err(DeltaValidationError::CanonicalPayloadError(format!(
            "canonical KV payload truncated ({} bytes < 4)",
            raw.len()
        )));
    }
    let count = u32::from_le_bytes(raw[0..4].try_into().unwrap()) as usize;
    if count as u64 > max_keys {
        return Err(DeltaValidationError::CanonicalPayloadError(format!(
            "canonical KV entry count {count} exceeds max keys ({max_keys})"
        )));
    }
    let payload_bytes = count
        .checked_mul(16)
        .ok_or_else(|| DeltaValidationError::CanonicalPayloadError("KV size overflow".into()))?;
    let expected_len = 4usize
        .checked_add(payload_bytes)
        .ok_or_else(|| DeltaValidationError::CanonicalPayloadError("KV size overflow".into()))?;
    if raw.len() != expected_len {
        return Err(DeltaValidationError::CanonicalPayloadError(format!(
            "canonical KV byte length {} != expected {expected_len} for count {count}",
            raw.len()
        )));
    }
    let mut map = BTreeMap::new();
    let mut prev_key: Option<u64> = None;
    for idx in 0..count {
        let entry_off = idx
            .checked_mul(16)
            .and_then(|n| 4usize.checked_add(n))
            .ok_or_else(|| {
                DeltaValidationError::CanonicalPayloadError("KV offset overflow".into())
            })?;
        let k = u64::from_le_bytes(raw[entry_off..entry_off + 8].try_into().unwrap());
        let v = u64::from_le_bytes(raw[entry_off + 8..entry_off + 16].try_into().unwrap());
        if k >= max_keys {
            return Err(DeltaValidationError::KeyOutOfBounds { key: k, max_keys });
        }
        if let Some(prev) = prev_key
            && k <= prev
        {
            return Err(DeltaValidationError::CanonicalPayloadError(format!(
                "non-canonical KV key order or duplicate key ({prev} >= {k})"
            )));
        }
        prev_key = Some(k);
        map.insert(k, v);
    }
    Ok(map)
}

/// Validated, self-authenticating, non-secret delta WAL record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidentDeltaRecord {
    pub schema_version: u32,
    pub epoch: u64,
    pub seq: u64,
    pub receipt_id: Digest,
    pub binding_digest: Digest,
    pub key: u64,
    pub old_val: Option<u64>,
    pub new_val: Option<u64>,
    pub public_delta_bytes: Vec<u8>,
    pub outbox_effects: Vec<DispatchedEffect>,
    pub record_sha256: Digest,
}

impl ResidentDeltaRecord {
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        binding: &ResumeBinding,
        seq: u64,
        key: u64,
        old_val: Option<u64>,
        new_val: Option<u64>,
        public_delta_bytes: Vec<u8>,
        outbox_effects: Vec<DispatchedEffect>,
    ) -> Result<Self, DeltaValidationError> {
        if seq == 0 {
            return Err(DeltaValidationError::BadSequence {
                expected: 1,
                actual: 0,
            });
        }
        let mut rec = Self {
            schema_version: binding.schema_version,
            epoch: binding.epoch,
            seq,
            receipt_id: binding.receipt_id,
            binding_digest: binding.binding_digest(),
            key,
            old_val,
            new_val,
            public_delta_bytes,
            outbox_effects,
            record_sha256: Digest::from_bytes([0u8; 32]),
        };
        rec.record_sha256 = rec.compute_digest();
        Ok(rec)
    }

    pub fn compute_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(RESIDENT_DELTA_RECORD_DIGEST_DOMAIN);
        h.update(&self.schema_version.to_le_bytes());
        h.update(&self.epoch.to_le_bytes());
        h.update(&self.seq.to_le_bytes());
        h.update(self.receipt_id.as_bytes());
        h.update(self.binding_digest.as_bytes());
        h.update(&self.key.to_le_bytes());
        match self.old_val {
            Some(v) => {
                h.update(&[1u8]);
                h.update(&v.to_le_bytes());
            }
            None => {
                h.update(&[0u8]);
                h.update(&0u64.to_le_bytes());
            }
        }
        match self.new_val {
            Some(v) => {
                h.update(&[1u8]);
                h.update(&v.to_le_bytes());
            }
            None => {
                h.update(&[0u8]);
                h.update(&0u64.to_le_bytes());
            }
        }
        h.update_len_prefixed(&self.public_delta_bytes);
        let eff_json = JsonValue::Array(
            self.outbox_effects
                .iter()
                .map(DispatchedEffect::to_wal_json)
                .collect(),
        )
        .to_canonical_string();
        h.update_len_prefixed(eff_json.as_bytes());
        h.finalize()
    }

    /// Validates this record against the active `ResumeBinding`, expected next sequence
    /// `expected_seq`, payload ceiling `max_delta_bytes`, key ceiling `max_keys`, and
    /// forbidden secret keys.
    pub fn validate_against(
        &self,
        binding: &ResumeBinding,
        expected_seq: u64,
        max_delta_bytes: usize,
        max_keys: u64,
        secret_keys: &BTreeSet<u64>,
        offset: usize,
    ) -> Result<(), DeltaValidationError> {
        if self.schema_version != binding.schema_version {
            return Err(DeltaValidationError::SchemaMismatch {
                expected: binding.schema_version,
                actual: self.schema_version,
            });
        }
        if self.receipt_id != binding.receipt_id {
            return Err(DeltaValidationError::ReceiptBindingMismatch {
                expected: binding.receipt_id,
                actual: self.receipt_id,
            });
        }
        let expected_binding_digest = binding.binding_digest();
        if self.binding_digest != expected_binding_digest {
            return Err(DeltaValidationError::BindingDigestMismatch {
                expected: expected_binding_digest,
                actual: self.binding_digest,
            });
        }
        if self.epoch != binding.epoch {
            return Err(DeltaValidationError::StaleOrFutureEpoch {
                expected: binding.epoch,
                actual: self.epoch,
            });
        }
        if self.seq != expected_seq {
            return Err(DeltaValidationError::BadSequence {
                expected: expected_seq,
                actual: self.seq,
            });
        }
        if self.key >= max_keys {
            return Err(DeltaValidationError::KeyOutOfBounds {
                key: self.key,
                max_keys,
            });
        }
        if secret_keys.contains(&self.key) {
            return Err(DeltaValidationError::SecretMutationForbiddenInPublicWal { key: self.key });
        }
        if self.public_delta_bytes.len() > max_delta_bytes {
            return Err(DeltaValidationError::PayloadTooLarge {
                max_bytes: max_delta_bytes,
                actual: self.public_delta_bytes.len(),
            });
        }
        if self.compute_digest() != self.record_sha256 {
            return Err(DeltaValidationError::CorruptChecksum {
                seq: Some(self.seq),
                offset,
            });
        }
        Ok(())
    }

    /// Encodes this record into a compact authenticated binary WAL entry:
    /// `[magic:u32][frame_len:u32][hdr_tag:4][body...][record_sha256:32]`.
    pub fn encode_wal_frame(&self) -> Result<Vec<u8>, DeltaValidationError> {
        let eff_bytes = if self.outbox_effects.is_empty() {
            Vec::new()
        } else {
            JsonValue::Array(
                self.outbox_effects
                    .iter()
                    .map(DispatchedEffect::to_wal_json)
                    .collect(),
            )
            .to_canonical_string()
            .into_bytes()
        };
        let frame_len = WAL_FIXED_BODY_MIN
            .checked_add(self.public_delta_bytes.len())
            .and_then(|n| n.checked_add(eff_bytes.len()))
            .ok_or(DeltaValidationError::PayloadTooLarge {
                max_bytes: MAX_WAL_FRAME_BYTES,
                actual: usize::MAX,
            })?;
        if frame_len > MAX_WAL_FRAME_BYTES {
            return Err(DeltaValidationError::PayloadTooLarge {
                max_bytes: MAX_WAL_FRAME_BYTES,
                actual: frame_len,
            });
        }
        let frame_len_u32 =
            u32::try_from(frame_len).map_err(|_| DeltaValidationError::PayloadTooLarge {
                max_bytes: MAX_WAL_FRAME_BYTES,
                actual: frame_len,
            })?;
        let delta_len_u32 = u32::try_from(self.public_delta_bytes.len()).map_err(|_| {
            DeltaValidationError::PayloadTooLarge {
                max_bytes: MAX_WAL_FRAME_BYTES,
                actual: self.public_delta_bytes.len(),
            }
        })?;
        let eff_len_u32 =
            u32::try_from(eff_bytes.len()).map_err(|_| DeltaValidationError::PayloadTooLarge {
                max_bytes: MAX_WAL_FRAME_BYTES,
                actual: eff_bytes.len(),
            })?;
        let hdr_tag = wal_frame_header_tag(RESIDENT_DELTA_WAL_MAGIC, frame_len_u32);
        let mut out = Vec::with_capacity(WAL_FRAME_HDR_BYTES + frame_len);
        out.extend_from_slice(&RESIDENT_DELTA_WAL_MAGIC.to_le_bytes());
        out.extend_from_slice(&frame_len_u32.to_le_bytes());
        out.extend_from_slice(&hdr_tag);
        out.extend_from_slice(&self.schema_version.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(self.receipt_id.as_bytes());
        out.extend_from_slice(self.binding_digest.as_bytes());
        let mut flags = 0u8;
        if self.old_val.is_some() {
            flags |= 1;
        }
        if self.new_val.is_some() {
            flags |= 2;
        }
        out.push(flags);
        out.extend_from_slice(&self.key.to_le_bytes());
        out.extend_from_slice(&self.old_val.unwrap_or(0).to_le_bytes());
        out.extend_from_slice(&self.new_val.unwrap_or(0).to_le_bytes());
        out.extend_from_slice(&delta_len_u32.to_le_bytes());
        out.extend_from_slice(&self.public_delta_bytes);
        out.extend_from_slice(&eff_len_u32.to_le_bytes());
        out.extend_from_slice(&eff_bytes);
        out.extend_from_slice(self.record_sha256.as_bytes());
        Ok(out)
    }

    fn decode_wal_body(body: &[u8], offset: usize) -> Result<Self, DeltaValidationError> {
        if body.len() < WAL_FIXED_BODY_MIN {
            return Err(DeltaValidationError::MidLogCorruption {
                offset,
                detail: format!(
                    "frame body too short ({} < {WAL_FIXED_BODY_MIN})",
                    body.len()
                ),
            });
        }
        let mut pos = 0usize;
        let schema_version = u32::from_le_bytes(body[pos..pos + 4].try_into().unwrap());
        pos += 4;
        let epoch = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let seq = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let receipt_id = Digest::from_bytes(body[pos..pos + 32].try_into().unwrap());
        pos += 32;
        let binding_digest = Digest::from_bytes(body[pos..pos + 32].try_into().unwrap());
        pos += 32;
        let flags = body[pos];
        pos += 1;
        if (flags & !0x03) != 0 {
            return Err(DeltaValidationError::MidLogCorruption {
                offset,
                detail: format!("invalid delta record flags 0x{flags:02x}"),
            });
        }
        let key = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let old_raw = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let new_raw = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let old_val = if (flags & 1) != 0 {
            Some(old_raw)
        } else {
            if old_raw != 0 {
                return Err(DeltaValidationError::MidLogCorruption {
                    offset,
                    detail: format!(
                        "non-zero old_val field (0x{old_raw:x}) when old_val flag is unset"
                    ),
                });
            }
            None
        };
        let new_val = if (flags & 2) != 0 {
            Some(new_raw)
        } else {
            if new_raw != 0 {
                return Err(DeltaValidationError::MidLogCorruption {
                    offset,
                    detail: format!(
                        "non-zero new_val field (0x{new_raw:x}) when new_val flag is unset"
                    ),
                });
            }
            None
        };
        let delta_len = u32::from_le_bytes(body[pos..pos + 4].try_into().unwrap()) as usize;
        pos += 4;
        let delta_end =
            pos.checked_add(delta_len)
                .ok_or_else(|| DeltaValidationError::MidLogCorruption {
                    offset,
                    detail: "delta payload length overflow".into(),
                })?;
        let min_after_delta = delta_end.checked_add(4 + 32).ok_or_else(|| {
            DeltaValidationError::MidLogCorruption {
                offset,
                detail: "delta payload bounds overflow".into(),
            }
        })?;
        if min_after_delta > body.len() {
            return Err(DeltaValidationError::MidLogCorruption {
                offset,
                detail: "delta payload length exceeds frame bounds".into(),
            });
        }
        let public_delta_bytes = body[pos..delta_end].to_vec();
        pos = delta_end;
        let eff_len = u32::from_le_bytes(body[pos..pos + 4].try_into().unwrap()) as usize;
        pos += 4;
        let eff_end =
            pos.checked_add(eff_len)
                .ok_or_else(|| DeltaValidationError::MidLogCorruption {
                    offset,
                    detail: "effects payload length overflow".into(),
                })?;
        let expected_total =
            eff_end
                .checked_add(32)
                .ok_or_else(|| DeltaValidationError::MidLogCorruption {
                    offset,
                    detail: "effects payload bounds overflow".into(),
                })?;
        if expected_total != body.len() {
            return Err(DeltaValidationError::MidLogCorruption {
                offset,
                detail: "effects payload length does not match frame bounds".into(),
            });
        }
        let outbox_effects = if eff_len == 0 {
            Vec::new()
        } else {
            let eff_str = std::str::from_utf8(&body[pos..eff_end]).map_err(|_| {
                DeltaValidationError::MidLogCorruption {
                    offset,
                    detail: "non-UTF-8 effects payload".into(),
                }
            })?;
            let eff_val =
                parse_json(eff_str).map_err(|e| DeltaValidationError::MidLogCorruption {
                    offset,
                    detail: format!("malformed effects JSON: {e}"),
                })?;
            let arr = eff_val
                .as_array()
                .ok_or_else(|| DeltaValidationError::MidLogCorruption {
                    offset,
                    detail: "effects payload must be a JSON array".into(),
                })?;
            arr.iter()
                .map(|item| {
                    DispatchedEffect::from_json(item).map_err(|e| {
                        DeltaValidationError::MidLogCorruption {
                            offset,
                            detail: format!("invalid effect entry: {e}"),
                        }
                    })
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        pos = eff_end;
        let record_sha256 = Digest::from_bytes(body[pos..pos + 32].try_into().unwrap());
        let rec = Self {
            schema_version,
            epoch,
            seq,
            receipt_id,
            binding_digest,
            key,
            old_val,
            new_val,
            public_delta_bytes,
            outbox_effects,
            record_sha256,
        };
        if rec.compute_digest() != rec.record_sha256 {
            return Err(DeltaValidationError::CorruptChecksum {
                seq: Some(rec.seq),
                offset,
            });
        }
        Ok(rec)
    }
}

/// Decoded scan of a `delta.wal` byte stream distinguishing clean trailing crash truncation
/// from mid-log or checksum corruption.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalScanResult {
    pub records: Vec<ResidentDeltaRecord>,
    pub valid_prefix_bytes: usize,
    pub truncated_tail_bytes: usize,
}

/// Scans `tail` (starting at absolute WAL offset `base_offset`) for any valid subsequent
/// `WDWL` frame whose authenticated header tag and body decode cleanly.
fn find_subsequent_valid_wal_record(tail: &[u8], base_offset: usize) -> Option<usize> {
    let magic_le = RESIDENT_DELTA_WAL_MAGIC.to_le_bytes();
    let mut rel = 0usize;
    while rel + WAL_FRAME_HDR_BYTES <= tail.len() {
        if tail[rel..rel + 4] == magic_le {
            let cand_len_u32 = u32::from_le_bytes(tail[rel + 4..rel + 8].try_into().unwrap());
            let cand_len = cand_len_u32 as usize;
            if (WAL_FIXED_BODY_MIN..=MAX_WAL_FRAME_BYTES).contains(&cand_len) {
                let expected_tag = wal_frame_header_tag(RESIDENT_DELTA_WAL_MAGIC, cand_len_u32);
                if tail[rel + 8..rel + WAL_FRAME_HDR_BYTES] == expected_tag
                    && let Some(body_start) = rel.checked_add(WAL_FRAME_HDR_BYTES)
                    && let Some(body_end) = body_start.checked_add(cand_len)
                    && body_end <= tail.len()
                    && let Some(abs_off) = base_offset.checked_add(rel)
                    && ResidentDeltaRecord::decode_wal_body(&tail[body_start..body_end], abs_off)
                        .is_ok()
                {
                    return Some(abs_off);
                }
            }
        }
        rel += 1;
    }
    None
}

/// Scans a raw `delta.wal` byte slice into validated checksum-verified frames.
///
/// - Cleanly detects a single incomplete trailing record (partial magic/header prefix or
///   truncated frame body with valid authenticated header tag and no subsequent valid records).
/// - Rejects fail-closed on ANY bad magic at a full header boundary, corrupt `frame_len` or
///   header tag, mid-log structural corruption (including any truncated frame followed by a
///   subsequent valid record), or bad SHA-256 checksum on any complete frame.
pub fn scan_delta_wal_bytes(raw: &[u8]) -> Result<WalScanResult, DeltaValidationError> {
    let magic_le = RESIDENT_DELTA_WAL_MAGIC.to_le_bytes();
    let mut records = Vec::new();
    let mut off = 0usize;
    while off < raw.len() {
        let remaining = raw.len() - off;
        if remaining < WAL_FRAME_HDR_BYTES {
            // Only treat a partial trailing header as a crash-cut truncation if the
            // leading magic bytes, frame_len bounds (if present), and partial header tag
            // (if present) all match cleanly; otherwise fail closed.
            let check_len = remaining.min(4);
            if raw[off..off + check_len] != magic_le[..check_len] {
                return Err(DeltaValidationError::MidLogCorruption {
                    offset: off,
                    detail: "trailing partial header does not match WAL magic prefix".into(),
                });
            }
            if remaining >= 8 {
                let frame_len_u32 = u32::from_le_bytes(raw[off + 4..off + 8].try_into().unwrap());
                let frame_len = frame_len_u32 as usize;
                if !(WAL_FIXED_BODY_MIN..=MAX_WAL_FRAME_BYTES).contains(&frame_len) {
                    return Err(DeltaValidationError::MidLogCorruption {
                        offset: off,
                        detail: format!(
                            "invalid trailing WAL frame_len {frame_len} (expected {WAL_FIXED_BODY_MIN}..={MAX_WAL_FRAME_BYTES})"
                        ),
                    });
                }
                if remaining > 8 {
                    let expected_tag =
                        wal_frame_header_tag(RESIDENT_DELTA_WAL_MAGIC, frame_len_u32);
                    let tag_len = remaining - 8;
                    if raw[off + 8..off + remaining] != expected_tag[..tag_len] {
                        return Err(DeltaValidationError::MidLogCorruption {
                            offset: off,
                            detail: "trailing partial WAL header tag mismatch".into(),
                        });
                    }
                }
            }
            return Ok(WalScanResult {
                records,
                valid_prefix_bytes: off,
                truncated_tail_bytes: remaining,
            });
        }
        let magic = u32::from_le_bytes(raw[off..off + 4].try_into().unwrap());
        if magic != RESIDENT_DELTA_WAL_MAGIC {
            return Err(DeltaValidationError::CorruptMagic {
                offset: off,
                actual: magic,
            });
        }
        let frame_len_u32 = u32::from_le_bytes(raw[off + 4..off + 8].try_into().unwrap());
        let frame_len = frame_len_u32 as usize;
        if !(WAL_FIXED_BODY_MIN..=MAX_WAL_FRAME_BYTES).contains(&frame_len) {
            return Err(DeltaValidationError::MidLogCorruption {
                offset: off,
                detail: format!(
                    "invalid WAL frame_len {frame_len} (expected {WAL_FIXED_BODY_MIN}..={MAX_WAL_FRAME_BYTES})"
                ),
            });
        }
        let expected_tag = wal_frame_header_tag(magic, frame_len_u32);
        if raw[off + 8..off + WAL_FRAME_HDR_BYTES] != expected_tag {
            return Err(DeltaValidationError::MidLogCorruption {
                offset: off,
                detail: "WAL frame header authentication tag mismatch".into(),
            });
        }
        let total = WAL_FRAME_HDR_BYTES.checked_add(frame_len).ok_or_else(|| {
            DeltaValidationError::MidLogCorruption {
                offset: off,
                detail: "WAL frame total size overflow".into(),
            }
        })?;
        if remaining < total {
            let tail_start = off + WAL_FRAME_HDR_BYTES;
            if let Some(later_off) =
                find_subsequent_valid_wal_record(&raw[tail_start..], tail_start)
            {
                return Err(DeltaValidationError::MidLogCorruption {
                    offset: off,
                    detail: format!(
                        "incomplete WAL frame at offset {off} precedes valid committed record at offset {later_off}"
                    ),
                });
            }
            // Authentic truncated final trailing record from crash mid-append.
            return Ok(WalScanResult {
                records,
                valid_prefix_bytes: off,
                truncated_tail_bytes: remaining,
            });
        }
        let body_start = off + WAL_FRAME_HDR_BYTES;
        let frame_end =
            off.checked_add(total)
                .ok_or_else(|| DeltaValidationError::MidLogCorruption {
                    offset: off,
                    detail: "WAL offset overflow".into(),
                })?;
        let rec = ResidentDeltaRecord::decode_wal_body(&raw[body_start..frame_end], off)?;
        records.push(rec);
        off = frame_end;
    }
    Ok(WalScanResult {
        records,
        valid_prefix_bytes: off,
        truncated_tail_bytes: 0,
    })
}

/// On-disk self-authenticating resident base snapshot.
///
/// Binary layout: `[magic:u32("WRSN")][header_len:u32][header_json][kv_len:u32][canonical_kv_bytes]`
/// where `header_json` binds `ResumeBinding`, `base_seq`, `pending_outbox`, `kv_sha256`,
/// and `snapshot_sha256` (domain-separated SHA-256 over the header metadata + canonical KV bytes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidentSnapshot {
    pub binding: ResumeBinding,
    pub base_seq: u64,
    pub pending_outbox: Vec<OutboxEntry>,
    pub entries: BTreeMap<u64, u64>,
    pub kv_sha256: Digest,
    pub snapshot_sha256: Digest,
}

impl ResidentSnapshot {
    pub fn build(
        binding: ResumeBinding,
        base_seq: u64,
        mut pending_outbox: Vec<OutboxEntry>,
        entries: BTreeMap<u64, u64>,
    ) -> Result<Self, DeltaValidationError> {
        pending_outbox.sort_by_key(|e| e.seq);
        let kv_bytes = encode_canonical_kv_bytes(&entries)
            .map_err(DeltaValidationError::CanonicalPayloadError)?;
        let kv_sha256 = sha256(&kv_bytes);
        let snapshot_sha256 =
            Self::compute_digest(&binding, base_seq, &pending_outbox, kv_sha256, &kv_bytes);
        Ok(Self {
            binding,
            base_seq,
            pending_outbox,
            entries,
            kv_sha256,
            snapshot_sha256,
        })
    }

    fn compute_digest(
        binding: &ResumeBinding,
        base_seq: u64,
        pending_outbox: &[OutboxEntry],
        kv_sha256: Digest,
        kv_bytes: &[u8],
    ) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(RESIDENT_SNAPSHOT_DIGEST_DOMAIN);
        h.update(binding.binding_digest().as_bytes());
        h.update(&base_seq.to_le_bytes());
        let outbox_str =
            JsonValue::Array(pending_outbox.iter().map(OutboxEntry::to_json).collect())
                .to_canonical_string();
        h.update_len_prefixed(outbox_str.as_bytes());
        h.update(kv_sha256.as_bytes());
        h.update_len_prefixed(kv_bytes);
        h.finalize()
    }

    pub fn encode_bytes(&self) -> Result<Vec<u8>, DeltaValidationError> {
        let kv_bytes = encode_canonical_kv_bytes(&self.entries)
            .map_err(DeltaValidationError::CanonicalPayloadError)?;
        let hdr = JsonValue::object(vec![
            ("binding", self.binding.to_json()),
            ("base_seq", JsonValue::Uint(self.base_seq)),
            (
                "pending_outbox",
                JsonValue::Array(
                    self.pending_outbox
                        .iter()
                        .map(OutboxEntry::to_json)
                        .collect(),
                ),
            ),
            ("kv_sha256", JsonValue::Str(self.kv_sha256.to_hex())),
            (
                "snapshot_sha256",
                JsonValue::Str(self.snapshot_sha256.to_hex()),
            ),
        ])
        .to_canonical_string()
        .into_bytes();
        let mut out = Vec::with_capacity(12 + hdr.len() + kv_bytes.len());
        out.extend_from_slice(&RESIDENT_SNAPSHOT_MAGIC.to_le_bytes());
        out.extend_from_slice(&(hdr.len() as u32).to_le_bytes());
        out.extend_from_slice(&hdr);
        out.extend_from_slice(&(kv_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&kv_bytes);
        Ok(out)
    }

    pub fn decode_bytes(raw: &[u8], max_keys: u64) -> Result<Self, DeltaValidationError> {
        if raw.len() < 12 {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(
                "snapshot file truncated (< 12 bytes)".into(),
            ));
        }
        let magic = u32::from_le_bytes(raw[0..4].try_into().unwrap());
        if magic != RESIDENT_SNAPSHOT_MAGIC {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                "invalid snapshot magic 0x{magic:08x}"
            )));
        }
        let hdr_len = u32::from_le_bytes(raw[4..8].try_into().unwrap()) as usize;
        let hdr_end = 8usize.checked_add(hdr_len).ok_or_else(|| {
            DeltaValidationError::SnapshotIntegrityFailed("snapshot header length overflow".into())
        })?;
        let kv_start = hdr_end.checked_add(4).ok_or_else(|| {
            DeltaValidationError::SnapshotIntegrityFailed("snapshot header bounds overflow".into())
        })?;
        if kv_start > raw.len() {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(
                "snapshot header length exceeds file bounds".into(),
            ));
        }
        let hdr_str = std::str::from_utf8(&raw[8..hdr_end]).map_err(|_| {
            DeltaValidationError::SnapshotIntegrityFailed("non-UTF-8 snapshot header".into())
        })?;
        let hdr_val = parse_json(hdr_str).map_err(|e| {
            DeltaValidationError::SnapshotIntegrityFailed(format!("malformed header JSON: {e}"))
        })?;
        let binding = ResumeBinding::from_json(hdr_val.get("binding").ok_or_else(|| {
            DeltaValidationError::SnapshotIntegrityFailed("missing 'binding' in snapshot".into())
        })?)?;
        let base_seq = hdr_val
            .req_u64("base_seq")
            .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?;
        let mut pending_outbox = hdr_val
            .req_array("pending_outbox")
            .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?
            .iter()
            .map(|item| {
                OutboxEntry::from_json(item).map_err(DeltaValidationError::SnapshotIntegrityFailed)
            })
            .collect::<Result<Vec<_>, _>>()?;
        pending_outbox.sort_by_key(|e| e.seq);
        let stored_kv_sha = Digest::from_hex(
            hdr_val
                .req_str("kv_sha256")
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?,
        )
        .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?;
        let stored_snap_sha = Digest::from_hex(
            hdr_val
                .req_str("snapshot_sha256")
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?,
        )
        .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?;

        let kv_len = u32::from_le_bytes(raw[hdr_end..kv_start].try_into().unwrap()) as usize;
        let expected_end = kv_start.checked_add(kv_len).ok_or_else(|| {
            DeltaValidationError::SnapshotIntegrityFailed("snapshot KV length overflow".into())
        })?;
        if kv_len > MAX_CANONICAL_KV_BYTES || expected_end != raw.len() {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                "snapshot KV byte length {kv_len} mismatches file length {}",
                raw.len()
            )));
        }
        let kv_bytes = &raw[kv_start..];
        let actual_kv_sha = sha256(kv_bytes);
        if actual_kv_sha != stored_kv_sha {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                "snapshot KV digest mismatch: stored {stored_kv_sha} != actual {actual_kv_sha}"
            )));
        }
        let actual_snap_sha =
            Self::compute_digest(&binding, base_seq, &pending_outbox, stored_kv_sha, kv_bytes);
        if actual_snap_sha != stored_snap_sha {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                "snapshot digest mismatch: stored {stored_snap_sha} != actual {actual_snap_sha}"
            )));
        }
        let entries = decode_canonical_kv_bytes(kv_bytes, max_keys)?;
        Ok(Self {
            binding,
            base_seq,
            pending_outbox,
            entries,
            kv_sha256: stored_kv_sha,
            snapshot_sha256: stored_snap_sha,
        })
    }
}

/// Deterministic fault-injection points for proving idempotent crash recovery across
/// EVERY boundary of atomic compaction.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum CompactionCrashPoint {
    #[default]
    None,
    /// Abort immediately after writing and fsyncing `.compact.snap.tmp` (before writing journal).
    AfterTempSnapshot,
    /// Abort immediately after persisting backups and the `Prepared` journal (before swapping snapshot).
    AfterJournalBeforeSwap,
    /// Abort immediately after atomically swapping the new base snapshot in place (before resetting `delta.wal`).
    AfterSnapshotSwapBeforeWalReset,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CompactionJournalStage {
    Prepared,
    SnapshotSwapped,
    Committed,
}

impl CompactionJournalStage {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Prepared => "prepared",
            Self::SnapshotSwapped => "snapshot_swapped",
            Self::Committed => "committed",
        }
    }

    fn parse(raw: &str) -> Result<Self, DeltaValidationError> {
        match raw {
            "prepared" => Ok(Self::Prepared),
            "snapshot_swapped" => Ok(Self::SnapshotSwapped),
            "committed" => Ok(Self::Committed),
            other => Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                "invalid compaction journal stage '{other}'"
            ))),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CompactionJournal {
    format: String,
    stage: CompactionJournalStage,
    binding_digest: Digest,
    old_base_seq: u64,
    new_base_seq: u64,
    new_snapshot_sha256: Digest,
    had_prior_snapshot: bool,
    had_prior_wal: bool,
}

impl CompactionJournal {
    fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("format", JsonValue::from(self.format.as_str())),
            ("stage", JsonValue::from(self.stage.as_str())),
            (
                "binding_digest",
                JsonValue::Str(self.binding_digest.to_hex()),
            ),
            ("old_base_seq", JsonValue::Uint(self.old_base_seq)),
            ("new_base_seq", JsonValue::Uint(self.new_base_seq)),
            (
                "new_snapshot_sha256",
                JsonValue::Str(self.new_snapshot_sha256.to_hex()),
            ),
            (
                "had_prior_snapshot",
                JsonValue::Bool(self.had_prior_snapshot),
            ),
            ("had_prior_wal", JsonValue::Bool(self.had_prior_wal)),
        ])
    }

    fn from_json(v: &JsonValue) -> Result<Self, DeltaValidationError> {
        let req_str = |k: &str| {
            v.req_str(k)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))
        };
        let req_u64 = |k: &str| {
            v.req_u64(k)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))
        };
        let req_bool = |k: &str| {
            v.get(k).and_then(JsonValue::as_bool).ok_or_else(|| {
                DeltaValidationError::SnapshotIntegrityFailed(format!(
                    "missing boolean '{k}' in compaction journal"
                ))
            })
        };
        let format = req_str("format")?.to_string();
        if format != RESIDENT_COMPACTION_JOURNAL_FORMAT {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                "unsupported compaction journal format '{format}'"
            )));
        }
        Ok(Self {
            format,
            stage: CompactionJournalStage::parse(req_str("stage")?)?,
            binding_digest: Digest::from_hex(req_str("binding_digest")?)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?,
            old_base_seq: req_u64("old_base_seq")?,
            new_base_seq: req_u64("new_base_seq")?,
            new_snapshot_sha256: Digest::from_hex(req_str("new_snapshot_sha256")?)
                .map_err(|e| DeltaValidationError::SnapshotIntegrityFailed(e.to_string()))?,
            had_prior_snapshot: req_bool("had_prior_snapshot")?,
            had_prior_wal: req_bool("had_prior_wal")?,
        })
    }
}

/// Summary of crash recovery performed when opening a `ResidentDeltaStore`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompactionRecoveryAction {
    Clean,
    RemovedOrphanTempSnapshot,
    RolledBackPreparedCompaction {
        restored_base_seq: u64,
        aborted_new_seq: u64,
    },
    RolledForwardSwappedCompaction {
        compacted_base_seq: u64,
    },
    FinalizedCommittedCompaction {
        compacted_base_seq: u64,
    },
}

impl CompactionRecoveryAction {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Clean => JsonValue::object(vec![("status", JsonValue::from("clean"))]),
            Self::RemovedOrphanTempSnapshot => JsonValue::object(vec![(
                "status",
                JsonValue::from("removed_orphan_temp_snapshot"),
            )]),
            Self::RolledBackPreparedCompaction {
                restored_base_seq,
                aborted_new_seq,
            } => JsonValue::object(vec![
                ("status", JsonValue::from("rolled_back_prepared_compaction")),
                ("restored_base_seq", JsonValue::Uint(*restored_base_seq)),
                ("aborted_new_seq", JsonValue::Uint(*aborted_new_seq)),
            ]),
            Self::RolledForwardSwappedCompaction { compacted_base_seq } => JsonValue::object(vec![
                (
                    "status",
                    JsonValue::from("rolled_forward_swapped_compaction"),
                ),
                ("compacted_base_seq", JsonValue::Uint(*compacted_base_seq)),
            ]),
            Self::FinalizedCommittedCompaction { compacted_base_seq } => JsonValue::object(vec![
                ("status", JsonValue::from("finalized_committed_compaction")),
                ("compacted_base_seq", JsonValue::Uint(*compacted_base_seq)),
            ]),
        }
    }
}

/// Full recovery report emitted when opening or recovering a `ResidentDeltaStore`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidentRecoveryReport {
    pub compaction_action: CompactionRecoveryAction,
    pub base_seq: u64,
    pub active_seq: u64,
    pub replayed_deltas: usize,
    pub truncated_tail_bytes: usize,
    pub snapshot_bytes_read: usize,
    pub wal_bytes_read: usize,
    pub pending_outbox_entries: usize,
    pub recovery_time_us: u64,
}

impl ResidentRecoveryReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("compaction_action", self.compaction_action.to_json()),
            ("base_seq", JsonValue::Uint(self.base_seq)),
            ("active_seq", JsonValue::Uint(self.active_seq)),
            ("replayed_deltas", JsonValue::from(self.replayed_deltas)),
            (
                "truncated_tail_bytes",
                JsonValue::from(self.truncated_tail_bytes),
            ),
            (
                "snapshot_bytes_read",
                JsonValue::from(self.snapshot_bytes_read),
            ),
            ("wal_bytes_read", JsonValue::from(self.wal_bytes_read)),
            (
                "pending_outbox_entries",
                JsonValue::from(self.pending_outbox_entries),
            ),
            ("recovery_time_us", JsonValue::Uint(self.recovery_time_us)),
        ])
    }
}

/// Accounting returned by a single durable delta append.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeltaAppendReport {
    pub seq: u64,
    pub encoded_delta_bytes: usize,
    pub wal_bytes_persisted: usize,
    pub outbox_bytes_persisted: usize,
}

/// Accounting returned by a completed atomic compaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompactionReport {
    pub old_base_seq: u64,
    pub new_base_seq: u64,
    pub compacted_deltas: usize,
    pub snapshot_bytes_written: usize,
    pub compaction_time_us: u64,
}

impl CompactionReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("old_base_seq", JsonValue::Uint(self.old_base_seq)),
            ("new_base_seq", JsonValue::Uint(self.new_base_seq)),
            ("compacted_deltas", JsonValue::from(self.compacted_deltas)),
            (
                "snapshot_bytes_written",
                JsonValue::from(self.snapshot_bytes_written),
            ),
            (
                "compaction_time_us",
                JsonValue::Uint(self.compaction_time_us),
            ),
        ])
    }
}

fn copy_private_backup_if_exists(
    src: &Path,
    dst: &Path,
    label: &str,
) -> Result<bool, DeltaValidationError> {
    if !reject_symlink_or_non_regular(src, label).map_err(DeltaValidationError::Io)? {
        return Ok(false);
    }
    let bytes = fs::read(src).map_err(|e| {
        DeltaValidationError::Io(format!("failed to read {label} {}: {e}", src.display()))
    })?;
    atomic_write_private(dst, &bytes).map_err(DeltaValidationError::Io)?;
    Ok(true)
}

fn restore_or_remove_backup(
    had_prior: bool,
    backup: &Path,
    live: &Path,
    label: &str,
) -> Result<(), DeltaValidationError> {
    if had_prior {
        if !reject_symlink_or_non_regular(backup, "compaction backup")
            .map_err(DeltaValidationError::Io)?
        {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                "missing compaction backup {} for {label}",
                backup.display()
            )));
        }
        let bytes = fs::read(backup).map_err(|e| {
            DeltaValidationError::Io(format!(
                "failed to read compaction backup {}: {e}",
                backup.display()
            ))
        })?;
        atomic_write_private(live, &bytes).map_err(DeltaValidationError::Io)?;
    } else {
        remove_file_if_exists(live)?;
    }
    Ok(())
}

/// Recovers any interrupted compaction journal while the caller holds `ExclusiveFileLock`.
fn recover_compaction_locked(
    store_base: &Path,
    cas_root: &Path,
    max_keys: u64,
) -> Result<CompactionRecoveryAction, DeltaValidationError> {
    let journal_path = compaction_journal_path(store_base);
    let tmp_snap = compaction_tmp_snapshot_path(store_base);
    let wal_path = delta_wal_path(store_base);
    let parent = store_parent_dir(store_base);

    let _ = reject_path_overlapping_cas(&journal_path, "compaction journal", cas_root, false)
        .map_err(DeltaValidationError::Io)?;
    let has_journal = reject_symlink_or_non_regular(&journal_path, "compaction journal")
        .map_err(DeltaValidationError::Io)?;

    if !has_journal {
        let bak_snap = compaction_backup_path(store_base, "snap");
        let bak_wal = compaction_backup_path(store_base, "wal");
        let had_tmp = reject_symlink_or_non_regular(&tmp_snap, "compaction temp snapshot")
            .map_err(DeltaValidationError::Io)?;
        let had_bak_snap = reject_symlink_or_non_regular(&bak_snap, "compaction backup snapshot")
            .map_err(DeltaValidationError::Io)?;
        let had_bak_wal = reject_symlink_or_non_regular(&bak_wal, "compaction backup WAL")
            .map_err(DeltaValidationError::Io)?;
        if had_tmp || had_bak_snap || had_bak_wal {
            if had_tmp {
                remove_file_if_exists(&tmp_snap)?;
            }
            if had_bak_snap {
                remove_file_if_exists(&bak_snap)?;
            }
            if had_bak_wal {
                remove_file_if_exists(&bak_wal)?;
            }
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            return Ok(CompactionRecoveryAction::RemovedOrphanTempSnapshot);
        }
        return Ok(CompactionRecoveryAction::Clean);
    }

    let journal_val = load_json_verified(&journal_path, "compaction journal")
        .map_err(DeltaValidationError::Io)?;
    let journal = CompactionJournal::from_json(&journal_val)?;

    match journal.stage {
        CompactionJournalStage::Prepared => {
            // Crash occurred before snapshot swap was confirmed: restore prior base snapshot
            // and prior delta.wal from backups, then unlink journal FIRST + sync_parent_dir,
            // and ONLY THEN unlink backups and temp snapshot + sync_parent_dir.
            restore_or_remove_backup(
                journal.had_prior_snapshot,
                &compaction_backup_path(store_base, "snap"),
                store_base,
                "resident base snapshot",
            )?;
            restore_or_remove_backup(
                journal.had_prior_wal,
                &compaction_backup_path(store_base, "wal"),
                &wal_path,
                "resident delta WAL",
            )?;
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            // Unlink journal BEFORE removing backups for idempotent rollback if crash repeats.
            remove_file_if_exists(&journal_path)?;
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            remove_file_if_exists(&tmp_snap)?;
            remove_file_if_exists(&compaction_backup_path(store_base, "snap"))?;
            remove_file_if_exists(&compaction_backup_path(store_base, "wal"))?;
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            Ok(CompactionRecoveryAction::RolledBackPreparedCompaction {
                restored_base_seq: journal.old_base_seq,
                aborted_new_seq: journal.new_base_seq,
            })
        }
        CompactionJournalStage::SnapshotSwapped => {
            // New base snapshot was atomically renamed into place before crash; verify it
            // matches `new_snapshot_sha256` and `new_base_seq`, then atomically reset `delta.wal`
            // and finalize cleanup.
            let snap_bytes = fs::read(store_base).map_err(|e| {
                DeltaValidationError::Io(format!(
                    "failed reading swapped snapshot {}: {e}",
                    store_base.display()
                ))
            })?;
            let snap = ResidentSnapshot::decode_bytes(&snap_bytes, max_keys)?;
            if snap.snapshot_sha256 != journal.new_snapshot_sha256
                || snap.base_seq != journal.new_base_seq
            {
                return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                    "swapped snapshot mismatch during roll-forward (seq {} vs {}, sha {} vs {})",
                    snap.base_seq,
                    journal.new_base_seq,
                    snap.snapshot_sha256,
                    journal.new_snapshot_sha256
                )));
            }
            // Atomically reset delta.wal to empty (all deltas <= new_base_seq are now in snapshot).
            atomic_write_private(&wal_path, &[]).map_err(DeltaValidationError::Io)?;
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            remove_file_if_exists(&journal_path)?;
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            remove_file_if_exists(&tmp_snap)?;
            remove_file_if_exists(&compaction_backup_path(store_base, "snap"))?;
            remove_file_if_exists(&compaction_backup_path(store_base, "wal"))?;
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            Ok(CompactionRecoveryAction::RolledForwardSwappedCompaction {
                compacted_base_seq: journal.new_base_seq,
            })
        }
        CompactionJournalStage::Committed => {
            remove_file_if_exists(&journal_path)?;
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            remove_file_if_exists(&tmp_snap)?;
            remove_file_if_exists(&compaction_backup_path(store_base, "snap"))?;
            remove_file_if_exists(&compaction_backup_path(store_base, "wal"))?;
            sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
            Ok(CompactionRecoveryAction::FinalizedCommittedCompaction {
                compacted_base_seq: journal.new_base_seq,
            })
        }
    }
}

/// Fail-closed Tier 1 Resident Delta Store & Crash-Safe Compaction Engine.
pub struct ResidentDeltaStore {
    store_base: PathBuf,
    wal_path: PathBuf,
    outbox_path: PathBuf,
    secret_path: PathBuf,
    cas_root: PathBuf,
    _lock: ExclusiveFileLock,
    binding: ResumeBinding,
    max_keys: u64,
    max_delta_payload_bytes: usize,
    secret_keys: BTreeSet<u64>,
    base_seq: u64,
    active_seq: u64,
    deltas_since_compaction: usize,
    entries: BTreeMap<u64, u64>,
    outbox_wal: OutboxWal,
    outbox_disk_dirty: bool,
    recovery_report: ResidentRecoveryReport,
}

impl ResidentDeltaStore {
    /// Creates a new resident store bound to `binding` if `store_base` does not exist,
    /// or opens and strictly recovers an existing store (verifying `ResumeBinding`, recovering
    /// any interrupted compaction, repairing a single truncated trailing WAL frame, and replaying
    /// every validated delta record).
    pub fn create_or_open(
        store_base: &Path,
        cas_root: &Path,
        binding: ResumeBinding,
        max_keys: u64,
        secret_keys: BTreeSet<u64>,
    ) -> Result<Self, DeltaValidationError> {
        let _ = reject_path_overlapping_cas(store_base, "resident store", cas_root, false)
            .map_err(DeltaValidationError::Io)?;
        let wal_path = delta_wal_path(store_base);
        let outbox_path = outbox_wal_path(store_base);
        let secret_path = secret_state_path(store_base);
        let _ = reject_path_overlapping_cas(&wal_path, "resident delta WAL", cas_root, false)
            .map_err(DeltaValidationError::Io)?;
        let _ = reject_path_overlapping_cas(&outbox_path, "resident outbox WAL", cas_root, false)
            .map_err(DeltaValidationError::Io)?;
        let _ = reject_path_overlapping_cas(&secret_path, "resident secret state", cas_root, false)
            .map_err(DeltaValidationError::Io)?;

        let lock = ExclusiveFileLock::acquire(store_base, "resident delta store")
            .map_err(DeltaValidationError::Io)?;

        let t0 = Instant::now();
        let compaction_action = recover_compaction_locked(store_base, cas_root, max_keys)?;

        let has_snap = reject_symlink_or_non_regular(store_base, "resident base snapshot")
            .map_err(DeltaValidationError::Io)?;
        if !has_snap {
            // Fresh store initialization: persist empty base snapshot + empty delta WAL atomically.
            let snap = ResidentSnapshot::build(binding.clone(), 0, Vec::new(), BTreeMap::new())?;
            let snap_bytes = snap.encode_bytes()?;
            atomic_write_private(store_base, &snap_bytes).map_err(DeltaValidationError::Io)?;
            atomic_write_private(&wal_path, &[]).map_err(DeltaValidationError::Io)?;
            let outbox_wal = OutboxWal::load_or_empty(&outbox_path, binding.behavior_id)
                .map_err(DeltaValidationError::Io)?;
            outbox_wal
                .save_atomic(&outbox_path)
                .map_err(DeltaValidationError::Io)?;
            let recovery_report = ResidentRecoveryReport {
                compaction_action,
                base_seq: 0,
                active_seq: 0,
                replayed_deltas: 0,
                truncated_tail_bytes: 0,
                snapshot_bytes_read: 0,
                wal_bytes_read: 0,
                pending_outbox_entries: outbox_wal.entries.len(),
                recovery_time_us: t0.elapsed().as_micros() as u64,
            };
            return Ok(Self {
                store_base: store_base.to_path_buf(),
                wal_path,
                outbox_path,
                secret_path,
                cas_root: cas_root.to_path_buf(),
                _lock: lock,
                binding,
                max_keys,
                max_delta_payload_bytes: DEFAULT_MAX_DELTA_PAYLOAD_BYTES,
                secret_keys,
                base_seq: 0,
                active_seq: 0,
                deltas_since_compaction: 0,
                entries: BTreeMap::new(),
                outbox_wal,
                outbox_disk_dirty: false,
                recovery_report,
            });
        }

        Self::open_locked(
            store_base,
            wal_path,
            outbox_path,
            secret_path,
            cas_root,
            lock,
            binding,
            max_keys,
            secret_keys,
            compaction_action,
            t0,
        )
    }

    /// Opens an existing resident store strictly fail-closed (refuses missing base snapshot
    /// and refuses ANY mismatch in `ResumeBinding`).
    pub fn open_existing(
        store_base: &Path,
        cas_root: &Path,
        expected_binding: ResumeBinding,
        max_keys: u64,
        secret_keys: BTreeSet<u64>,
    ) -> Result<Self, DeltaValidationError> {
        let _ = reject_path_overlapping_cas(store_base, "resident store", cas_root, false)
            .map_err(DeltaValidationError::Io)?;
        let wal_path = delta_wal_path(store_base);
        let outbox_path = outbox_wal_path(store_base);
        let secret_path = secret_state_path(store_base);
        let _ = reject_path_overlapping_cas(&wal_path, "resident delta WAL", cas_root, false)
            .map_err(DeltaValidationError::Io)?;
        let _ = reject_path_overlapping_cas(&outbox_path, "resident outbox WAL", cas_root, false)
            .map_err(DeltaValidationError::Io)?;
        let _ = reject_path_overlapping_cas(&secret_path, "resident secret state", cas_root, false)
            .map_err(DeltaValidationError::Io)?;
        let lock = ExclusiveFileLock::acquire(store_base, "resident delta store")
            .map_err(DeltaValidationError::Io)?;

        let t0 = Instant::now();
        let compaction_action = recover_compaction_locked(store_base, cas_root, max_keys)?;
        if !reject_symlink_or_non_regular(store_base, "resident base snapshot")
            .map_err(DeltaValidationError::Io)?
        {
            return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
                "resident base snapshot {} does not exist",
                store_base.display()
            )));
        }

        Self::open_locked(
            store_base,
            wal_path,
            outbox_path,
            secret_path,
            cas_root,
            lock,
            expected_binding,
            max_keys,
            secret_keys,
            compaction_action,
            t0,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn open_locked(
        store_base: &Path,
        wal_path: PathBuf,
        outbox_path: PathBuf,
        secret_path: PathBuf,
        cas_root: &Path,
        lock: ExclusiveFileLock,
        expected_binding: ResumeBinding,
        max_keys: u64,
        secret_keys: BTreeSet<u64>,
        compaction_action: CompactionRecoveryAction,
        t0: Instant,
    ) -> Result<Self, DeltaValidationError> {
        let snap_bytes = read_regular_nofollow(store_base, "resident snapshot")?;
        let snap = ResidentSnapshot::decode_bytes(&snap_bytes, max_keys)?;
        snap.binding.verify_resume_match(&expected_binding)?;
        if let Some(&leaked_key) = snap.entries.keys().find(|k| secret_keys.contains(k)) {
            return Err(DeltaValidationError::SecretMutationForbiddenInPublicWal {
                key: leaked_key,
            });
        }

        let mut entries = snap.entries;
        let base_seq = snap.base_seq;
        let mut active_seq = base_seq;
        let outbox_exists = reject_symlink_or_non_regular(&outbox_path, "resident outbox WAL")
            .map_err(DeltaValidationError::Io)?;
        let mut outbox_wal = OutboxWal::load_or_empty(&outbox_path, expected_binding.behavior_id)
            .map_err(DeltaValidationError::Io)?;

        // `outbox.wal` is the authoritative pending-effect ledger (persisted on both commit
        // and ack). Only restore `snap.pending_outbox` when `outbox.wal` is absent on disk
        // (e.g., snapshot-only restore) so already-acked effects are NEVER resurrected.
        if !outbox_exists {
            for snap_entry in &snap.pending_outbox {
                outbox_wal.upsert_entry(snap_entry.clone());
            }
        }

        let mut wal_bytes_read = 0usize;
        let mut truncated_tail_bytes = 0usize;
        let mut replayed_deltas = 0usize;

        if reject_symlink_or_non_regular(&wal_path, "resident delta WAL")
            .map_err(DeltaValidationError::Io)?
        {
            let wal_bytes = read_regular_nofollow(&wal_path, "resident delta WAL")?;
            wal_bytes_read = wal_bytes.len();
            let scan = scan_delta_wal_bytes(&wal_bytes)?;
            truncated_tail_bytes = scan.truncated_tail_bytes;

            for (idx, rec) in scan.records.iter().enumerate() {
                let expected_seq =
                    active_seq
                        .checked_add(1)
                        .ok_or(DeltaValidationError::BadSequence {
                            expected: u64::MAX,
                            actual: rec.seq,
                        })?;
                rec.validate_against(
                    &expected_binding,
                    expected_seq,
                    DEFAULT_MAX_DELTA_PAYLOAD_BYTES,
                    max_keys,
                    &secret_keys,
                    idx,
                )?;
                if let Some(expected_old) = rec.old_val {
                    let actual_old = entries.get(&rec.key).copied();
                    if actual_old != Some(expected_old) {
                        return Err(DeltaValidationError::OldValueMismatch {
                            key: rec.key,
                            expected: Some(expected_old),
                            actual: actual_old,
                        });
                    }
                }
                match rec.new_val {
                    Some(v) => {
                        entries.insert(rec.key, v);
                    }
                    None => {
                        entries.remove(&rec.key);
                    }
                }
                active_seq = rec.seq;
                replayed_deltas += 1;
            }

            // If a single truncated trailing record was detected on crash cut, durably truncate
            // `delta.wal` to the last valid committed frame boundary + fsync + sync_parent_dir.
            if truncated_tail_bytes > 0 {
                let mut opts = OpenOptions::new();
                opts.write(true);
                #[cfg(unix)]
                opts.custom_flags(O_NOFOLLOW);
                let file = opts.open(&wal_path).map_err(|e| {
                    DeltaValidationError::Io(format!(
                        "failed opening delta WAL for tail repair {}: {e}",
                        wal_path.display()
                    ))
                })?;
                let meta = file.metadata().map_err(|e| {
                    DeltaValidationError::Io(format!(
                        "failed statting delta WAL {}: {e}",
                        wal_path.display()
                    ))
                })?;
                if !meta.file_type().is_file() {
                    return Err(DeltaValidationError::Io(format!(
                        "refusing non-regular delta WAL {}",
                        wal_path.display()
                    )));
                }
                file.set_len(scan.valid_prefix_bytes as u64).map_err(|e| {
                    DeltaValidationError::Io(format!(
                        "failed truncating trailing crash-cut record in {}: {e}",
                        wal_path.display()
                    ))
                })?;
                file.sync_all().map_err(|e| {
                    DeltaValidationError::Io(format!(
                        "failed fsyncing repaired delta WAL {}: {e}",
                        wal_path.display()
                    ))
                })?;
                drop(file);
                sync_parent_dir(store_parent_dir(&wal_path)).map_err(DeltaValidationError::Io)?;
            }
        }

        // Discard any speculative uncommitted outbox entries with seq > active_seq!
        if outbox_wal.discard_uncommitted(active_seq) > 0 {
            outbox_wal
                .save_atomic(&outbox_path)
                .map_err(DeltaValidationError::Io)?;
        }

        let recovery_report = ResidentRecoveryReport {
            compaction_action,
            base_seq,
            active_seq,
            replayed_deltas,
            truncated_tail_bytes,
            snapshot_bytes_read: snap_bytes.len(),
            wal_bytes_read,
            pending_outbox_entries: outbox_wal.entries.len(),
            recovery_time_us: t0.elapsed().as_micros() as u64,
        };

        Ok(Self {
            store_base: store_base.to_path_buf(),
            wal_path,
            outbox_path,
            secret_path,
            cas_root: cas_root.to_path_buf(),
            _lock: lock,
            binding: expected_binding,
            max_keys,
            max_delta_payload_bytes: DEFAULT_MAX_DELTA_PAYLOAD_BYTES,
            secret_keys,
            base_seq,
            active_seq,
            deltas_since_compaction: replayed_deltas,
            entries,
            outbox_wal,
            outbox_disk_dirty: false,
            recovery_report,
        })
    }

    pub fn binding(&self) -> &ResumeBinding {
        &self.binding
    }

    pub fn base_seq(&self) -> u64 {
        self.base_seq
    }

    pub fn active_seq(&self) -> u64 {
        self.active_seq
    }

    pub fn deltas_since_compaction(&self) -> usize {
        self.deltas_since_compaction
    }

    pub fn entries(&self) -> &BTreeMap<u64, u64> {
        &self.entries
    }

    pub fn get(&self, key: u64) -> Option<u64> {
        self.entries.get(&key).copied()
    }

    pub fn pending_outbox(&self) -> &[OutboxEntry] {
        &self.outbox_wal.entries
    }

    pub fn recovery_report(&self) -> &ResidentRecoveryReport {
        &self.recovery_report
    }

    pub fn store_base(&self) -> &Path {
        &self.store_base
    }

    pub fn wal_path(&self) -> &Path {
        &self.wal_path
    }

    pub fn secret_path(&self) -> &Path {
        &self.secret_path
    }

    pub fn set_max_delta_payload_bytes(&mut self, cap: usize) {
        self.max_delta_payload_bytes = cap;
    }

    /// Persists an isolated secret state blob strictly to `<store_base>.secret_state` (`0600`,
    /// atomic rename + `fsync` + `sync_parent_dir`). NEVER writes secret bytes to snapshots,
    /// `delta.wal`, `outbox.wal`, or logs.
    pub fn update_secret_blob(&self, blob: &OpaqueSecretBlob) -> Result<(), String> {
        blob.save_private_0600(&self.secret_path)
    }

    /// Loads the isolated `0600` (`O_NOFOLLOW`) secret state blob if present.
    pub fn load_secret_blob(&self) -> Result<Option<OpaqueSecretBlob>, String> {
        OpaqueSecretBlob::load_private_0600_if_exists(&self.secret_path)
    }

    fn discard_stale_uncommitted_outbox(&mut self) -> Result<(), DeltaValidationError> {
        let pruned = self.outbox_wal.discard_uncommitted(self.active_seq);
        if pruned > 0 || self.outbox_disk_dirty {
            self.outbox_wal
                .save_atomic(&self.outbox_path)
                .map_err(DeltaValidationError::Io)?;
            self.outbox_disk_dirty = false;
        }
        Ok(())
    }

    /// Appends a single validated public delta record to `delta.wal` (and persists any
    /// associated pending effects to `outbox.wal` BEFORE returning, ensuring durable-on-ack).
    pub fn append_delta(
        &mut self,
        key: u64,
        new_val: Option<u64>,
        verify_old_val: Option<u64>,
        public_delta_bytes: Vec<u8>,
        outbox_effects: Vec<DispatchedEffect>,
    ) -> Result<DeltaAppendReport, DeltaValidationError> {
        if key >= self.max_keys {
            return Err(DeltaValidationError::KeyOutOfBounds {
                key,
                max_keys: self.max_keys,
            });
        }
        if self.secret_keys.contains(&key) {
            return Err(DeltaValidationError::SecretMutationForbiddenInPublicWal { key });
        }
        let current_val = self.entries.get(&key).copied();
        if let Some(exp_old) = verify_old_val
            && current_val != Some(exp_old)
        {
            return Err(DeltaValidationError::OldValueMismatch {
                key,
                expected: Some(exp_old),
                actual: current_val,
            });
        }
        let next_seq = self
            .active_seq
            .checked_add(1)
            .ok_or(DeltaValidationError::BadSequence {
                expected: u64::MAX,
                actual: 0,
            })?;
        let record = ResidentDeltaRecord::build(
            &self.binding,
            next_seq,
            key,
            verify_old_val,
            new_val,
            public_delta_bytes,
            outbox_effects.clone(),
        )?;
        record.validate_against(
            &self.binding,
            next_seq,
            self.max_delta_payload_bytes,
            self.max_keys,
            &self.secret_keys,
            0,
        )?;

        let frame = record.encode_wal_frame()?;
        let encoded_delta_bytes = record.public_delta_bytes.len();

        // Always prune any stale uncommitted outbox entries (seq > active_seq) before committing
        // the next delta, even when `outbox_effects` is empty.
        self.discard_stale_uncommitted_outbox()?;

        // Persist pending outbox entry BEFORE committing the delta record so a crash after
        // outbox write but before WAL append discards the uncommitted outbox entry cleanly,
        // while a crash after WAL append guarantees the pending effect is recovered and never lost.
        // Do NOT update `self.outbox_wal` until `delta.wal` write + fsync succeed!
        let mut outbox_bytes_persisted = 0usize;
        let staged_outbox = if !outbox_effects.is_empty() {
            let mut staged = self.outbox_wal.clone();
            staged.upsert_entry(OutboxEntry {
                seq: next_seq,
                effects: outbox_effects,
                out_log_acked: false,
                adapter_acked_count: 0,
                adapters_required: false,
            });
            let outbox_bytes = staged.to_json().to_pretty_string().into_bytes();
            outbox_bytes_persisted = outbox_bytes.len();
            atomic_write_private(&self.outbox_path, &outbox_bytes)
                .map_err(DeltaValidationError::Io)?;
            self.outbox_disk_dirty = true;
            Some(staged)
        } else {
            None
        };

        // Append the compact binary delta record to `delta.wal` (with `O_NOFOLLOW`) and fsync!
        let wal_commit_res: Result<(), DeltaValidationError> = (|| {
            let existed = reject_symlink_or_non_regular(&self.wal_path, "resident delta WAL")
                .map_err(DeltaValidationError::Io)?;
            let mut opts = OpenOptions::new();
            opts.create(true).append(true);
            #[cfg(unix)]
            {
                opts.mode(0o600);
                opts.custom_flags(O_NOFOLLOW);
            }
            let mut file = opts.open(&self.wal_path).map_err(|e| {
                DeltaValidationError::Io(format!(
                    "failed opening delta WAL {}: {e}",
                    self.wal_path.display()
                ))
            })?;
            let meta = file.metadata().map_err(|e| {
                DeltaValidationError::Io(format!(
                    "failed statting delta WAL {}: {e}",
                    self.wal_path.display()
                ))
            })?;
            if !meta.file_type().is_file() {
                return Err(DeltaValidationError::Io(format!(
                    "refusing non-regular delta WAL {}",
                    self.wal_path.display()
                )));
            }
            #[cfg(unix)]
            if !existed {
                let _ = file.set_permissions(fs::Permissions::from_mode(0o600));
            }
            file.write_all(&frame).map_err(|e| {
                DeltaValidationError::Io(format!(
                    "failed appending to delta WAL {}: {e}",
                    self.wal_path.display()
                ))
            })?;
            file.sync_all().map_err(|e| {
                DeltaValidationError::Io(format!(
                    "failed fsyncing delta WAL {}: {e}",
                    self.wal_path.display()
                ))
            })?;
            drop(file);
            if !existed {
                sync_parent_dir(store_parent_dir(&self.wal_path))
                    .map_err(DeltaValidationError::Io)?;
            }
            Ok(())
        })();

        if let Err(err) = wal_commit_res {
            // Best-effort rollback of staged uncommitted outbox entry on disk;
            // `self.outbox_wal` was NOT mutated so memory remains clean.
            let _ = self.outbox_wal.discard_uncommitted(self.active_seq);
            if self.outbox_disk_dirty && self.outbox_wal.save_atomic(&self.outbox_path).is_ok() {
                self.outbox_disk_dirty = false;
            }
            return Err(err);
        }

        if let Some(staged) = staged_outbox {
            self.outbox_wal = staged;
            self.outbox_disk_dirty = false;
        }
        match new_val {
            Some(v) => {
                self.entries.insert(key, v);
            }
            None => {
                self.entries.remove(&key);
            }
        }
        self.active_seq = next_seq;
        self.deltas_since_compaction += 1;

        Ok(DeltaAppendReport {
            seq: next_seq,
            encoded_delta_bytes,
            wal_bytes_persisted: frame.len(),
            outbox_bytes_persisted,
        })
    }

    /// Stages a pending outbox entry at `active_seq + 1` WITHOUT committing the delta WAL,
    /// simulating a crash cut strictly BEFORE durable WAL commit (recovery discards it).
    pub fn stage_uncommitted_outbox_for_test(
        &mut self,
        effects: Vec<DispatchedEffect>,
    ) -> Result<u64, DeltaValidationError> {
        let next_seq = self.active_seq + 1;
        self.outbox_wal.upsert_entry(OutboxEntry {
            seq: next_seq,
            effects,
            out_log_acked: false,
            adapter_acked_count: 0,
            adapters_required: false,
        });
        self.outbox_wal
            .save_atomic(&self.outbox_path)
            .map_err(DeltaValidationError::Io)?;
        self.outbox_disk_dirty = true;
        Ok(next_seq)
    }

    /// Marks all effects at `seq` as dispatched and durably removes them from `outbox.wal`,
    /// guaranteeing idempotent effect dispatch across restarts and compaction.
    pub fn ack_outbox_seq(&mut self, seq: u64) -> Result<bool, DeltaValidationError> {
        let before = self.outbox_wal.entries.len();
        self.outbox_wal.remove_seq(seq);
        if self.outbox_wal.entries.len() == before {
            return Ok(false);
        }
        self.outbox_wal
            .save_atomic(&self.outbox_path)
            .map_err(DeltaValidationError::Io)?;
        Ok(true)
    }

    /// Persists the entire snapshot atomically on every update (honest full-copy persistence
    /// baseline for apples-to-apples comparison against incremental `delta.wal` persistence).
    /// Also persists any attached outbox effects and resets `delta.wal` to empty.
    pub fn persist_full_snapshot_baseline(
        &mut self,
        key: u64,
        new_val: Option<u64>,
        outbox_effects: Vec<DispatchedEffect>,
    ) -> Result<(u64, usize), DeltaValidationError> {
        if key >= self.max_keys {
            return Err(DeltaValidationError::KeyOutOfBounds {
                key,
                max_keys: self.max_keys,
            });
        }
        if self.secret_keys.contains(&key) {
            return Err(DeltaValidationError::SecretMutationForbiddenInPublicWal { key });
        }
        let next_seq = self
            .active_seq
            .checked_add(1)
            .ok_or(DeltaValidationError::BadSequence {
                expected: u64::MAX,
                actual: 0,
            })?;
        self.discard_stale_uncommitted_outbox()?;

        let mut next_entries = self.entries.clone();
        match new_val {
            Some(v) => {
                next_entries.insert(key, v);
            }
            None => {
                next_entries.remove(&key);
            }
        }
        let mut outbox_bytes_persisted = 0usize;
        let staged_outbox = if !outbox_effects.is_empty() {
            let mut staged = self.outbox_wal.clone();
            staged.upsert_entry(OutboxEntry {
                seq: next_seq,
                effects: outbox_effects,
                out_log_acked: false,
                adapter_acked_count: 0,
                adapters_required: false,
            });
            let outbox_bytes = staged.to_json().to_pretty_string().into_bytes();
            outbox_bytes_persisted = outbox_bytes.len();
            atomic_write_private(&self.outbox_path, &outbox_bytes)
                .map_err(DeltaValidationError::Io)?;
            self.outbox_disk_dirty = true;
            Some(staged)
        } else {
            None
        };
        let pending_entries = staged_outbox
            .as_ref()
            .map_or(&self.outbox_wal.entries, |s| &s.entries)
            .clone();
        let snap = ResidentSnapshot::build(
            self.binding.clone(),
            next_seq,
            pending_entries,
            next_entries.clone(),
        )?;
        let bytes = snap.encode_bytes()?;
        let commit_res: Result<(), DeltaValidationError> = (|| {
            atomic_write_private(&self.store_base, &bytes).map_err(DeltaValidationError::Io)?;
            atomic_write_private(&self.wal_path, &[]).map_err(DeltaValidationError::Io)?;
            sync_parent_dir(store_parent_dir(&self.store_base))
                .map_err(DeltaValidationError::Io)?;
            Ok(())
        })();
        if let Err(err) = commit_res {
            let _ = self.outbox_wal.discard_uncommitted(self.active_seq);
            if self.outbox_disk_dirty && self.outbox_wal.save_atomic(&self.outbox_path).is_ok() {
                self.outbox_disk_dirty = false;
            }
            return Err(err);
        }
        if let Some(staged) = staged_outbox {
            self.outbox_wal = staged;
            self.outbox_disk_dirty = false;
        }
        self.entries = next_entries;
        self.base_seq = next_seq;
        self.active_seq = next_seq;
        self.deltas_since_compaction = 0;
        Ok((next_seq, bytes.len() + outbox_bytes_persisted))
    }

    /// Performs crash-safe atomic compaction of base snapshot + validated `delta.wal` into
    /// a fresh base snapshot at `active_seq` and resets `delta.wal` cleanly.
    pub fn compact(&mut self) -> Result<CompactionReport, DeltaValidationError> {
        self.compact_with_crash_point(CompactionCrashPoint::None)
    }

    /// Performs crash-safe atomic compaction with an optional deterministic `CompactionCrashPoint`.
    ///
    /// Protocol:
    /// 1. Build merged `ResidentSnapshot` at `active_seq` (strictly public state + pending outbox;
    ///    never touches `<store_base>.secret_state`), write `.compact.snap.tmp`, `fsync`!
    ///    *(CrashPoint::AfterTempSnapshot aborts here.)*
    /// 2. Write private backups of old base snapshot and `delta.wal` (`fsync`), then write
    ///    `.compact.journal` in `Prepared` stage (`fsync` + `sync_parent_dir`).
    ///    *(CrashPoint::AfterJournalBeforeSwap aborts here.)*
    /// 3. Atomically rename `.compact.snap.tmp -> <store_base>` + `sync_parent_dir`, then
    ///    advance `.compact.journal` to `SnapshotSwapped` (`fsync` + `sync_parent_dir`).
    ///    *(CrashPoint::AfterSnapshotSwapBeforeWalReset aborts here.)*
    /// 4. Atomically reset `delta.wal` to empty + `sync_parent_dir`, advance journal to
    ///    `Committed`, unlink journal + `sync_parent_dir`, unlink backups + `sync_parent_dir`.
    pub fn compact_with_crash_point(
        &mut self,
        crash_point: CompactionCrashPoint,
    ) -> Result<CompactionReport, DeltaValidationError> {
        let t0 = Instant::now();
        self.discard_stale_uncommitted_outbox()?;
        let old_base_seq = self.base_seq;
        let new_base_seq = self.active_seq;
        let compacted_deltas = self.deltas_since_compaction;

        let new_snap = ResidentSnapshot::build(
            self.binding.clone(),
            new_base_seq,
            self.outbox_wal.entries.clone(),
            self.entries.clone(),
        )?;
        let snap_bytes = new_snap.encode_bytes()?;
        let parent = store_parent_dir(&self.store_base);

        // Step 1: Write and fsync `.compact.snap.tmp`.
        let tmp_snap = compaction_tmp_snapshot_path(&self.store_base);
        atomic_write_private(&tmp_snap, &snap_bytes).map_err(DeltaValidationError::Io)?;
        if crash_point == CompactionCrashPoint::AfterTempSnapshot {
            return Err(DeltaValidationError::CompactionAbortedAtCrashPoint(
                crash_point,
            ));
        }

        // Step 2: Persist backups + `Prepared` compaction journal.
        let had_prior_snapshot = copy_private_backup_if_exists(
            &self.store_base,
            &compaction_backup_path(&self.store_base, "snap"),
            "resident base snapshot",
        )?;
        let had_prior_wal = copy_private_backup_if_exists(
            &self.wal_path,
            &compaction_backup_path(&self.store_base, "wal"),
            "resident delta WAL",
        )?;
        let journal_path = compaction_journal_path(&self.store_base);
        let mut journal = CompactionJournal {
            format: RESIDENT_COMPACTION_JOURNAL_FORMAT.into(),
            stage: CompactionJournalStage::Prepared,
            binding_digest: self.binding.binding_digest(),
            old_base_seq,
            new_base_seq,
            new_snapshot_sha256: new_snap.snapshot_sha256,
            had_prior_snapshot,
            had_prior_wal,
        };
        atomic_write_private(
            &journal_path,
            journal.to_json().to_pretty_string().as_bytes(),
        )
        .map_err(DeltaValidationError::Io)?;
        if crash_point == CompactionCrashPoint::AfterJournalBeforeSwap {
            return Err(DeltaValidationError::CompactionAbortedAtCrashPoint(
                crash_point,
            ));
        }

        // Step 3: Atomically swap new compacted base snapshot into place + sync_parent_dir,
        // then record `SnapshotSwapped` in journal.
        let _ = reject_symlink_or_non_regular(&self.store_base, "resident base snapshot")
            .map_err(DeltaValidationError::Io)?;
        fs::rename(&tmp_snap, &self.store_base).map_err(|e| {
            DeltaValidationError::Io(format!(
                "failed swapping compacted snapshot {} -> {}: {e}",
                tmp_snap.display(),
                self.store_base.display()
            ))
        })?;
        sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;

        journal.stage = CompactionJournalStage::SnapshotSwapped;
        atomic_write_private(
            &journal_path,
            journal.to_json().to_pretty_string().as_bytes(),
        )
        .map_err(DeltaValidationError::Io)?;
        if crash_point == CompactionCrashPoint::AfterSnapshotSwapBeforeWalReset {
            return Err(DeltaValidationError::CompactionAbortedAtCrashPoint(
                crash_point,
            ));
        }

        // Step 4: Atomically reset `delta.wal` + sync_parent_dir, mark Committed, and clean up.
        atomic_write_private(&self.wal_path, &[]).map_err(DeltaValidationError::Io)?;
        sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;

        journal.stage = CompactionJournalStage::Committed;
        atomic_write_private(
            &journal_path,
            journal.to_json().to_pretty_string().as_bytes(),
        )
        .map_err(DeltaValidationError::Io)?;

        remove_file_if_exists(&journal_path)?;
        sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;
        remove_file_if_exists(&compaction_backup_path(&self.store_base, "snap"))?;
        remove_file_if_exists(&compaction_backup_path(&self.store_base, "wal"))?;
        sync_parent_dir(parent).map_err(DeltaValidationError::Io)?;

        self.base_seq = new_base_seq;
        self.deltas_since_compaction = 0;

        Ok(CompactionReport {
            old_base_seq,
            new_base_seq,
            compacted_deltas,
            snapshot_bytes_written: snap_bytes.len(),
            compaction_time_us: t0.elapsed().as_micros() as u64,
        })
    }

    /// Exports a target- and implementation-independent `CanonicalCheckpoint` representing the
    /// exact merged logical state (base snapshot + validated `delta.wal`) plus pending outbox,
    /// while isolating any `0600` secret state into a separate SHA-256-bound handoff blob.
    pub fn export_canonical_checkpoint(
        &self,
        source_target: &str,
        checkpoint_out: Option<&Path>,
        secret_handoff_out: Option<&Path>,
    ) -> Result<CanonicalCheckpoint, String> {
        let mut words = Vec::with_capacity(1 + self.entries.len() * 2);
        words.push(self.entries.len() as u64);
        for (&k, &v) in &self.entries {
            words.push(k);
            words.push(v);
        }
        let mut schema_fields = vec![CheckpointFieldSchema {
            name: RESIDENT_CANONICAL_STATE_FIELD_NAME.into(),
            ty: "Map<U64,U64>".into(),
            word_count: 1,
            durability: CheckpointFieldDurability::Durable,
        }];
        let secret_handoff = if let Some(blob) = self.load_secret_blob()? {
            schema_fields.push(CheckpointFieldSchema {
                name: "secret_state".into(),
                ty: "OpaqueSecret".into(),
                word_count: blob.word_len().max(1),
                durability: CheckpointFieldDurability::Secret,
            });
            let handoff_dst = match (secret_handoff_out, checkpoint_out) {
                (Some(p), _) => Some(p.to_path_buf()),
                (None, Some(cp)) => Some(secret_handoff_path(cp)),
                (None, None) => None,
            };
            if let Some(dst) = handoff_dst {
                let _ = reject_path_overlapping_cas(&dst, "secret handoff", &self.cas_root, false)?;
                blob.save_private_0600(&dst)?;
            }
            SecretHandoffMeta {
                has_secret_fields: true,
                secret_word_count: blob.word_len().max(1),
                secret_blob_sha256: Some(blob.sha256()),
            }
        } else {
            SecretHandoffMeta::default()
        };

        let cp = CanonicalCheckpoint::build(
            self.binding.behavior_id,
            self.binding.receipt_id,
            source_target.to_string(),
            self.binding.repr_id.clone(),
            schema_fields,
            vec![CanonicalStateField {
                name: RESIDENT_CANONICAL_STATE_FIELD_NAME.into(),
                value: CanonicalValue::Words(words),
            }],
            self.binding.epoch,
            self.active_seq,
            self.outbox_wal.entries.clone(),
            secret_handoff,
        )?;
        if let Some(out_path) = checkpoint_out {
            cp.save_atomic(out_path, &self.cas_root)?;
        }
        Ok(cp)
    }

    /// Reconstructs a fresh `ResidentDeltaStore` bound to `new_binding` (potentially on a
    /// completely different target ISA, receipt, or representation) strictly from a verified
    /// `CanonicalCheckpoint` and optional `0600` secret handoff blob — never reusing raw
    /// private memory from the source implementation.
    pub fn import_canonical_checkpoint(
        store_base: &Path,
        cas_root: &Path,
        new_binding: ResumeBinding,
        checkpoint: &CanonicalCheckpoint,
        secret_handoff_file: Option<&Path>,
        max_keys: u64,
        secret_keys: BTreeSet<u64>,
    ) -> Result<Self, String> {
        checkpoint.verify_integrity()?;
        if checkpoint.behavior_id != new_binding.behavior_id {
            return Err(format!(
                "canonical checkpoint behavior_id ({}) != destination behavior_id ({})",
                checkpoint.behavior_id, new_binding.behavior_id
            ));
        }
        if new_binding.epoch < checkpoint.epoch {
            return Err(format!(
                "destination epoch ({}) < checkpoint epoch ({})",
                new_binding.epoch, checkpoint.epoch
            ));
        }

        let kv_field = checkpoint
            .canonical_state
            .iter()
            .find(|f| f.name == RESIDENT_CANONICAL_STATE_FIELD_NAME)
            .ok_or_else(|| {
                format!(
                    "canonical checkpoint missing '{RESIDENT_CANONICAL_STATE_FIELD_NAME}' field"
                )
            })?;
        let CanonicalValue::Words(ref words) = kv_field.value else {
            return Err(format!(
                "canonical checkpoint field '{RESIDENT_CANONICAL_STATE_FIELD_NAME}' must have kind 'words'"
            ));
        };
        if words.is_empty() {
            return Err("canonical checkpoint kv_entries word array must not be empty".into());
        }
        let count = usize::try_from(words[0]).map_err(|_| "kv_entries count overflow")?;
        let expected_words = count
            .checked_mul(2)
            .and_then(|n| n.checked_add(1))
            .ok_or("kv_entries word length overflow")?;
        if count as u64 > max_keys || words.len() != expected_words {
            return Err(format!(
                "canonical checkpoint kv_entries length {} inconsistent with count {count} (max {max_keys})",
                words.len()
            ));
        }
        let mut entries = BTreeMap::new();
        let mut prev_key: Option<u64> = None;
        for idx in 0..count {
            let k = words[1 + idx * 2];
            let v = words[1 + idx * 2 + 1];
            if k >= max_keys {
                return Err(format!(
                    "canonical checkpoint key {k} >= max_keys {max_keys}"
                ));
            }
            if secret_keys.contains(&k) {
                return Err(format!(
                    "canonical checkpoint contains forbidden secret key {k} in public state"
                ));
            }
            if let Some(prev) = prev_key
                && k <= prev
            {
                return Err(format!(
                    "canonical checkpoint keys not strictly ascending ({prev} >= {k})"
                ));
            }
            prev_key = Some(k);
            entries.insert(k, v);
        }

        // Verify isolated 0600 secret handoff blob fail-closed before mutating any destination file.
        let secret_blob = if checkpoint.secret_handoff.has_secret_fields {
            let expected_sha = checkpoint
                .secret_handoff
                .secret_blob_sha256
                .ok_or("checkpoint has_secret_fields=true but missing secret_blob_sha256")?;
            let handoff_path = secret_handoff_file.ok_or(
                "checkpoint requires isolated 0600 secret handoff file, but none was provided",
            )?;
            let blob = OpaqueSecretBlob::load_private_0600_any_len(handoff_path)?;
            if blob.sha256() != expected_sha {
                return Err(format!(
                    "secret handoff blob SHA-256 mismatch: expected {expected_sha}, got {}",
                    blob.sha256()
                ));
            }
            Some(blob)
        } else {
            None
        };

        let wal_path = delta_wal_path(store_base);
        let outbox_path = outbox_wal_path(store_base);
        let secret_path = secret_state_path(store_base);
        let journal_path = compaction_journal_path(store_base);
        let tmp_snap_path = compaction_tmp_snapshot_path(store_base);
        let bak_snap_path = compaction_backup_path(store_base, "snap");
        let bak_wal_path = compaction_backup_path(store_base, "wal");

        let _ = reject_path_overlapping_cas(store_base, "resident store", cas_root, false)?;
        let _ = reject_path_overlapping_cas(&journal_path, "compaction journal", cas_root, false)?;
        let _ = reject_path_overlapping_cas(&wal_path, "resident delta WAL", cas_root, false)?;
        let _ = reject_path_overlapping_cas(&outbox_path, "resident outbox WAL", cas_root, false)?;
        let _ =
            reject_path_overlapping_cas(&secret_path, "resident secret state", cas_root, false)?;
        let lock = ExclusiveFileLock::acquire(store_base, "resident checkpoint import")?;

        let snap = ResidentSnapshot::build(
            new_binding.clone(),
            checkpoint.sequence_num,
            checkpoint.pending_outbox.clone(),
            entries.clone(),
        )
        .map_err(|e| e.to_string())?;
        let snap_bytes = snap.encode_bytes().map_err(|e| e.to_string())?;

        // Clean any leftover compaction journal FIRST + sync_parent_dir, then remove any
        // leftover temp snapshot and backup files + sync_parent_dir before committing the
        // imported checkpoint so a subsequent restart can NEVER replay a stale journal!
        let parent = store_parent_dir(store_base);
        remove_file_if_exists(&journal_path).map_err(|e| e.to_string())?;
        if parent.exists() {
            sync_parent_dir(parent)?;
        }
        remove_file_if_exists(&tmp_snap_path).map_err(|e| e.to_string())?;
        remove_file_if_exists(&bak_snap_path).map_err(|e| e.to_string())?;
        remove_file_if_exists(&bak_wal_path).map_err(|e| e.to_string())?;
        if parent.exists() {
            sync_parent_dir(parent)?;
        }

        // Persist secret state first (`0600`), then outbox WAL, then base snapshot, then empty delta WAL.
        if let Some(ref blob) = secret_blob {
            blob.save_private_0600(&secret_path)?;
        } else {
            remove_file_if_exists(&secret_path).map_err(|e| e.to_string())?;
        }
        let mut outbox_wal = OutboxWal::empty(new_binding.behavior_id);
        outbox_wal.entries = checkpoint.pending_outbox.clone();
        outbox_wal.save_atomic(&outbox_path)?;
        atomic_write_private(store_base, &snap_bytes)?;
        atomic_write_private(&wal_path, &[])?;
        sync_parent_dir(parent)?;

        let recovery_report = ResidentRecoveryReport {
            compaction_action: CompactionRecoveryAction::Clean,
            base_seq: checkpoint.sequence_num,
            active_seq: checkpoint.sequence_num,
            replayed_deltas: 0,
            truncated_tail_bytes: 0,
            snapshot_bytes_read: snap_bytes.len(),
            wal_bytes_read: 0,
            pending_outbox_entries: outbox_wal.entries.len(),
            recovery_time_us: 0,
        };

        Ok(Self {
            store_base: store_base.to_path_buf(),
            wal_path,
            outbox_path,
            secret_path,
            cas_root: cas_root.to_path_buf(),
            _lock: lock,
            binding: new_binding,
            max_keys,
            max_delta_payload_bytes: DEFAULT_MAX_DELTA_PAYLOAD_BYTES,
            secret_keys,
            base_seq: checkpoint.sequence_num,
            active_seq: checkpoint.sequence_num,
            deltas_since_compaction: 0,
            entries,
            outbox_wal,
            outbox_disk_dirty: false,
            recovery_report,
        })
    }

    /// Reconstructs the canonical sorted `[count:u32, (k:u64, v:u64)*]` wire bytes for
    /// loading into a warm sandboxed guest runner after startup, restart, or migration.
    pub fn canonical_kv_bytes(&self) -> Result<Vec<u8>, String> {
        encode_canonical_kv_bytes(&self.entries)
    }
}

/// Inspects a resident store's base snapshot header on disk without mutating anything
/// (used by CLI diagnostics and negative binding verification).
pub fn inspect_resident_snapshot(
    store_base: &Path,
    max_keys: u64,
) -> Result<ResidentSnapshot, DeltaValidationError> {
    let _ = reject_symlink_or_non_regular(store_base, "resident base snapshot")
        .map_err(DeltaValidationError::Io)?;
    let raw = fs::read(store_base).map_err(|e| {
        DeltaValidationError::Io(format!(
            "failed reading resident snapshot {}: {e}",
            store_base.display()
        ))
    })?;
    ResidentSnapshot::decode_bytes(&raw, max_keys)
}

/// Standalone recovery helper for CLI (`wrela resident recover`) that recovers any
/// interrupted compaction journal and truncated trailing WAL record under a single
/// exclusive lock, preserving the exact `CompactionRecoveryAction` in the returned report.
pub fn recover_resident_store(
    store_base: &Path,
    cas_root: &Path,
    max_keys: u64,
) -> Result<(ResumeBinding, ResidentRecoveryReport), DeltaValidationError> {
    let _ = reject_path_overlapping_cas(store_base, "resident store", cas_root, false)
        .map_err(DeltaValidationError::Io)?;
    let wal_path = delta_wal_path(store_base);
    let outbox_path = outbox_wal_path(store_base);
    let secret_path = secret_state_path(store_base);
    let _ = reject_path_overlapping_cas(&wal_path, "resident delta WAL", cas_root, false)
        .map_err(DeltaValidationError::Io)?;
    let _ = reject_path_overlapping_cas(&outbox_path, "resident outbox WAL", cas_root, false)
        .map_err(DeltaValidationError::Io)?;
    let _ = reject_path_overlapping_cas(&secret_path, "resident secret state", cas_root, false)
        .map_err(DeltaValidationError::Io)?;

    let lock = ExclusiveFileLock::acquire(store_base, "resident store recover")
        .map_err(DeltaValidationError::Io)?;
    let t0 = Instant::now();
    let compaction_action = recover_compaction_locked(store_base, cas_root, max_keys)?;
    if !reject_symlink_or_non_regular(store_base, "resident base snapshot")
        .map_err(DeltaValidationError::Io)?
    {
        return Err(DeltaValidationError::SnapshotIntegrityFailed(format!(
            "resident base snapshot {} does not exist",
            store_base.display()
        )));
    }
    let snap = inspect_resident_snapshot(store_base, max_keys)?;
    let binding = snap.binding;
    let store = ResidentDeltaStore::open_locked(
        store_base,
        wal_path,
        outbox_path,
        secret_path,
        cas_root,
        lock,
        binding.clone(),
        max_keys,
        BTreeSet::new(),
        compaction_action,
        t0,
    )?;
    let report = store.recovery_report().clone();
    Ok((binding, report))
}

/// Reads the current thread/process CPU time in microseconds on Linux using
/// `/proc/thread-self/schedstat` (falling back to `/proc/self/schedstat`, pure safe Rust,
/// zero `unsafe`), returning `0` on non-Linux hosts.
pub fn read_process_cpu_time_us() -> u64 {
    #[cfg(target_os = "linux")]
    {
        for path in ["/proc/thread-self/schedstat", "/proc/self/schedstat"] {
            if let Ok(mut f) = File::open(path) {
                let mut s = String::new();
                if f.read_to_string(&mut s).is_ok()
                    && let Some(first) = s.split_whitespace().next()
                    && let Ok(ns) = first.parse::<u64>()
                {
                    return ns / 1000;
                }
            }
        }
        0
    }
    #[cfg(not(target_os = "linux"))]
    {
        0
    }
}

/// Helper to read all raw bytes from a file path if it exists (used for secret-canary leak checks).
pub fn read_file_bytes_if_exists(path: &Path) -> io::Result<Option<Vec<u8>>> {
    match fs::read(path) {
        Ok(b) => Ok(Some(b)),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// Returns the companion clock monitor snapshot path associated with a resident state file.
pub fn resident_clock_monitor_path(state_file: &Path) -> PathBuf {
    crate::clock::clock_monitor_path(state_file)
}

/// Inspects and verifies an optional companion clock monitor snapshot alongside a resident store.
pub fn inspect_resident_clock_monitor(
    state_file: &Path,
) -> Result<Option<crate::clock::ClockMonitorSnapshot>, String> {
    let path = resident_clock_monitor_path(state_file);
    if !reject_symlink_or_non_regular(&path, "resident clock monitor snapshot")? {
        return Ok(None);
    }
    Ok(Some(crate::clock::ClockMonitorSnapshot::load_and_verify(
        &path,
    )?))
}
