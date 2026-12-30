//! Crash-safe experimental operational storage strictly OUTSIDE `.cas/`.
//!
//! Enforces Design Contract F ("Two bodies of knowledge"):
//! - Search queues, failure logs, profiles, deduplication indexes, and unverified screening
//!   records live strictly in owner-scoped operational storage outside `.cas/`.
//! - Every directory open and file read/write enforces [`reject_path_overlapping_cas`],
//!   rejects symlinks and path-traversal escapes, and persists state via atomic write +
//!   `fsync` + directory `fsync`.
//! - Deleting or purging this entire store loses ZERO verified `.cas/` artifacts.

use std::fs;
use std::path::{Path, PathBuf};

use wrela_admit::cas::{
    atomic_write, canonicalize_with_existing_ancestor, reject_path_overlapping_cas, sync_dir,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{BehaviorId, Digest};

use crate::search::SearchError;
use crate::search::coordinator::PersistedCoordinatorState;
use crate::search::proposal::{
    KNOWLEDGE_CLASS_EXPERIMENTAL, OfflineProposal, ProposalContentDigest, UnverifiedScreenRecord,
};

pub const EXPERIMENTAL_STORE_MANIFEST_TYPE: &str = "wrela.search.experimental_store_manifest";
pub const COORDINATOR_STATE_SCHEMA_KIND: &str = "wrela.search.coordinator_state";
pub const COORDINATOR_STATE_SCHEMA_VERSION: u64 = 1;
pub const MAX_SCREEN_RECORD_JSON_BYTES: usize = 64 * 1024;

const MANIFEST_FILENAME: &str = "manifest.json";
const STATE_FILENAME: &str = "coordinator_state.json";
const SCREENS_SUBDIR: &str = "screens";
const PROPOSALS_SUBDIR: &str = "proposals";

/// Bounded operational limits for [`ExperimentalJobStore`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExperimentalStoreConfig {
    pub max_screen_records: usize,
    pub max_staged_proposals: usize,
}

impl Default for ExperimentalStoreConfig {
    fn default() -> Self {
        Self {
            max_screen_records: 4096,
            max_staged_proposals: 4096,
        }
    }
}

/// Crash-safe operational job store strictly isolated outside `.cas/`.
///
/// Holds ZERO write authority over `.cas/`: `cas_root` is retained solely to enforce the
/// fail-closed overlap guard on every filesystem operation.
#[derive(Debug, Clone)]
pub struct ExperimentalJobStore {
    root: PathBuf,
    cas_root: PathBuf,
    config: ExperimentalStoreConfig,
}

impl ExperimentalJobStore {
    /// Opens or initializes an experimental search store at `store_root`, strictly rejecting
    /// any path equal to, inside, enclosing, or symlinked into `cas_root`.
    pub fn open(
        store_root: impl AsRef<Path>,
        cas_root: impl AsRef<Path>,
        config: ExperimentalStoreConfig,
    ) -> Result<Self, SearchError> {
        let store_path = store_root.as_ref();
        let cas_path = cas_root.as_ref();

        if let Ok(meta) = fs::symlink_metadata(store_path)
            && meta.file_type().is_symlink()
        {
            return Err(SearchError::CasPathOverlap(format!(
                "refusing symlink experimental store root '{}'",
                store_path.display()
            )));
        }

        let canon_store =
            reject_path_overlapping_cas(store_path, "experimental search store", cas_path, true)
                .map_err(SearchError::CasPathOverlap)?;
        let canon_cas =
            canonicalize_with_existing_ancestor(cas_path).map_err(SearchError::CasPathOverlap)?;

        fs::create_dir_all(&canon_store).map_err(|e| {
            SearchError::StorageIo(format!(
                "failed to create experimental store '{}': {e}",
                canon_store.display()
            ))
        })?;
        for (subdir, label) in [
            (SCREENS_SUBDIR, "screens dir"),
            (PROPOSALS_SUBDIR, "proposals dir"),
        ] {
            let sub_path = canon_store.join(subdir);
            if let Ok(meta) = fs::symlink_metadata(&sub_path)
                && meta.file_type().is_symlink()
            {
                return Err(SearchError::CasPathOverlap(format!(
                    "refusing symlink {label} at '{}'",
                    sub_path.display()
                )));
            }
            let _ = reject_path_overlapping_cas(&sub_path, label, &canon_cas, true)
                .map_err(SearchError::CasPathOverlap)?;
            fs::create_dir_all(&sub_path)
                .map_err(|e| SearchError::StorageIo(format!("failed to create {label}: {e}")))?;
        }

        let store = Self {
            root: canon_store,
            cas_root: canon_cas,
            config,
        };
        store.verify_or_init_manifest()?;
        Ok(store)
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn cas_root_guard(&self) -> &Path {
        &self.cas_root
    }

    pub const fn config(&self) -> ExperimentalStoreConfig {
        self.config
    }

    fn validate_child_path(
        &self,
        path: &Path,
        label: &str,
        is_dir: bool,
    ) -> Result<PathBuf, SearchError> {
        if let Ok(meta) = fs::symlink_metadata(path)
            && meta.file_type().is_symlink()
        {
            return Err(SearchError::CasPathOverlap(format!(
                "refusing symlink {label} at '{}'",
                path.display()
            )));
        }
        let canon = reject_path_overlapping_cas(path, label, &self.cas_root, is_dir)
            .map_err(SearchError::CasPathOverlap)?;
        if !canon.starts_with(&self.root) {
            return Err(SearchError::CasPathOverlap(format!(
                "refusing {label} '{}' escaping experimental store root '{}'",
                path.display(),
                self.root.display()
            )));
        }
        Ok(canon)
    }

    fn verify_or_init_manifest(&self) -> Result<(), SearchError> {
        let manifest_path =
            self.validate_child_path(&self.root.join(MANIFEST_FILENAME), "store manifest", false)?;
        if manifest_path.exists() {
            let raw = fs::read_to_string(&manifest_path).map_err(|e| {
                SearchError::StorageIo(format!(
                    "failed to read manifest '{}': {e}",
                    manifest_path.display()
                ))
            })?;
            let val = parse_json(&raw).map_err(|e| {
                SearchError::CorruptExperimentalState(format!("corrupt manifest JSON: {e}"))
            })?;
            let rtype = val
                .req_str("record_type")
                .map_err(SearchError::CorruptExperimentalState)?;
            let kclass = val
                .req_str("knowledge_class")
                .map_err(SearchError::CorruptExperimentalState)?;
            let ver = val
                .req_u64("schema_version")
                .map_err(SearchError::CorruptExperimentalState)?;
            if rtype != EXPERIMENTAL_STORE_MANIFEST_TYPE
                || kclass != KNOWLEDGE_CLASS_EXPERIMENTAL
                || ver != COORDINATOR_STATE_SCHEMA_VERSION
            {
                return Err(SearchError::CorruptExperimentalState(format!(
                    "incompatible experimental store manifest (type={rtype}, class={kclass}, ver={ver})"
                )));
            }
            return Ok(());
        }
        let manifest = JsonValue::object(vec![
            (
                "record_type",
                JsonValue::from(EXPERIMENTAL_STORE_MANIFEST_TYPE),
            ),
            (
                "knowledge_class",
                JsonValue::from(KNOWLEDGE_CLASS_EXPERIMENTAL),
            ),
            (
                "schema_version",
                JsonValue::Uint(COORDINATOR_STATE_SCHEMA_VERSION),
            ),
        ]);
        atomic_write(&manifest_path, manifest.to_pretty_string().as_bytes())
            .map_err(|e| SearchError::StorageIo(e.to_string()))?;
        sync_dir(&self.root).map_err(|e| SearchError::StorageIo(e.to_string()))?;
        Ok(())
    }

    /// Atomically persists the coordinator state (`fsync` + directory `fsync`).
    pub fn save_coordinator_state(
        &self,
        state: &PersistedCoordinatorState,
    ) -> Result<(), SearchError> {
        let state_path =
            self.validate_child_path(&self.root.join(STATE_FILENAME), "coordinator state", false)?;
        let bytes = state.to_json().to_pretty_string().into_bytes();
        atomic_write(&state_path, &bytes).map_err(|e| SearchError::StorageIo(e.to_string()))?;
        sync_dir(&self.root).map_err(|e| SearchError::StorageIo(e.to_string()))?;
        Ok(())
    }

    /// Loads previously persisted coordinator state, or returns `Ok(None)` on a fresh store.
    pub fn load_coordinator_state(&self) -> Result<Option<PersistedCoordinatorState>, SearchError> {
        let state_path =
            self.validate_child_path(&self.root.join(STATE_FILENAME), "coordinator state", false)?;
        if !state_path.exists() {
            return Ok(None);
        }
        let raw = fs::read_to_string(&state_path).map_err(|e| {
            SearchError::StorageIo(format!(
                "failed to read coordinator state '{}': {e}",
                state_path.display()
            ))
        })?;
        let val = parse_json(&raw).map_err(|e| {
            SearchError::CorruptExperimentalState(format!("malformed coordinator state JSON: {e}"))
        })?;
        PersistedCoordinatorState::from_json(&val).map(Some)
    }

    /// Persists an [`UnverifiedScreenRecord`] strictly inside experimental storage.
    ///
    /// Fail-closed: validates `record.screen_id == record.compute_screen_id()` and enforces
    /// bounded record size BEFORE touching disk.
    pub fn write_screen_record(
        &self,
        record: &UnverifiedScreenRecord,
    ) -> Result<PathBuf, SearchError> {
        let expected_id = record.compute_screen_id();
        if record.screen_id != expected_id {
            return Err(SearchError::CorruptExperimentalState(format!(
                "unverified screen record digest mismatch: expected {expected_id}, found {}",
                record.screen_id
            )));
        }
        let bytes = record.to_json().to_pretty_string().into_bytes();
        if bytes.len() > MAX_SCREEN_RECORD_JSON_BYTES {
            return Err(SearchError::CorruptExperimentalState(format!(
                "unverified screen record byte size {} exceeds limit {MAX_SCREEN_RECORD_JSON_BYTES}",
                bytes.len()
            )));
        }
        let screens_dir =
            self.validate_child_path(&self.root.join(SCREENS_SUBDIR), "screens dir", true)?;
        let dest = self.validate_child_path(
            &screens_dir.join(format!("{}.json", record.screen_id.to_hex())),
            "screen record",
            false,
        )?;
        if !dest.exists() {
            let current_count = count_json_files(&screens_dir)?;
            if current_count >= self.config.max_screen_records {
                return Err(SearchError::GlobalCapacityExceeded {
                    current_jobs: current_count,
                    max_jobs: self.config.max_screen_records,
                });
            }
            atomic_write(&dest, &bytes).map_err(|e| SearchError::StorageIo(e.to_string()))?;
            sync_dir(&screens_dir).map_err(|e| SearchError::StorageIo(e.to_string()))?;
        }
        Ok(dest)
    }

    /// Reads and verifies an [`UnverifiedScreenRecord`] by `screen_id`.
    pub fn read_screen_record(
        &self,
        screen_id: Digest,
    ) -> Result<UnverifiedScreenRecord, SearchError> {
        let screens_dir =
            self.validate_child_path(&self.root.join(SCREENS_SUBDIR), "screens dir", true)?;
        let path = self.validate_child_path(
            &screens_dir.join(format!("{}.json", screen_id.to_hex())),
            "screen record",
            false,
        )?;
        let raw = fs::read_to_string(&path).map_err(|e| {
            SearchError::StorageIo(format!(
                "failed to read screen record '{}': {e}",
                path.display()
            ))
        })?;
        let val = parse_json(&raw).map_err(|e| {
            SearchError::CorruptExperimentalState(format!("corrupt screen record JSON: {e}"))
        })?;
        let rec = UnverifiedScreenRecord::from_json(&val)?;
        if rec.screen_id != screen_id {
            return Err(SearchError::CorruptExperimentalState(format!(
                "screen record filename/digest mismatch: requested {screen_id}, found {}",
                rec.screen_id
            )));
        }
        Ok(rec)
    }

    /// Lists all unverified screen records for `behavior_id` in deterministic `screen_id` order.
    pub fn list_screen_records_for_behavior(
        &self,
        behavior_id: BehaviorId,
    ) -> Result<Vec<UnverifiedScreenRecord>, SearchError> {
        let screens_dir =
            self.validate_child_path(&self.root.join(SCREENS_SUBDIR), "screens dir", true)?;
        if !screens_dir.exists() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for entry in fs::read_dir(&screens_dir)
            .map_err(|e| SearchError::StorageIo(format!("read_dir screens failed: {e}")))?
        {
            let entry = entry.map_err(|e| SearchError::StorageIo(e.to_string()))?;
            let path = entry.path();
            if path.extension().and_then(|s| s.to_str()) != Some("json") {
                continue;
            }
            let valid_path = self.validate_child_path(&path, "screen record", false)?;
            let raw = fs::read_to_string(&valid_path)
                .map_err(|e| SearchError::StorageIo(e.to_string()))?;
            let val = parse_json(&raw).map_err(|e| {
                SearchError::CorruptExperimentalState(format!("corrupt screen record JSON: {e}"))
            })?;
            let rec = UnverifiedScreenRecord::from_json(&val)?;
            if let Some(stem) = valid_path.file_stem().and_then(|s| s.to_str())
                && stem != rec.screen_id.to_hex()
            {
                return Err(SearchError::CorruptExperimentalState(format!(
                    "screen record filename '{stem}.json' does not match screen_id {}",
                    rec.screen_id
                )));
            }
            if rec.behavior_id == behavior_id {
                out.push(rec);
            }
        }
        out.sort_by_key(|r| r.screen_id);
        Ok(out)
    }

    /// Reads and verifies a staged [`OfflineProposal`] by its [`ProposalContentDigest`], or
    /// returns `Ok(None)` if not staged in experimental storage.
    pub fn read_staged_proposal(
        &self,
        content_digest: ProposalContentDigest,
    ) -> Result<Option<OfflineProposal>, SearchError> {
        let proposals_dir = self.validate_child_path(
            &self.root.join(PROPOSALS_SUBDIR),
            "staged proposals dir",
            true,
        )?;
        let path = self.validate_child_path(
            &proposals_dir.join(format!("{}.json", content_digest.to_hex())),
            "staged proposal",
            false,
        )?;
        if !path.exists() {
            return Ok(None);
        }
        let raw = fs::read_to_string(&path).map_err(|e| {
            SearchError::StorageIo(format!(
                "failed to read staged proposal '{}': {e}",
                path.display()
            ))
        })?;
        let val = parse_json(&raw).map_err(|e| {
            SearchError::CorruptExperimentalState(format!("corrupt staged proposal JSON: {e}"))
        })?;
        let prop = OfflineProposal::from_json(&val)
            .map_err(|e| SearchError::CorruptExperimentalState(e.to_string()))?;
        let actual = prop
            .content_digest()
            .map_err(|e| SearchError::CorruptExperimentalState(e.to_string()))?;
        if actual != content_digest {
            return Err(SearchError::CorruptExperimentalState(format!(
                "staged proposal digest mismatch: expected {content_digest}, found {actual}"
            )));
        }
        Ok(Some(prop))
    }

    /// Stages a copy of a validated [`OfflineProposal`] metadata record inside experimental
    /// storage (keyed by [`ProposalContentDigest`]) for audit/dedup inspection.
    pub fn stage_proposal_metadata(
        &self,
        proposal: &OfflineProposal,
    ) -> Result<ProposalContentDigest, SearchError> {
        let content_digest = proposal.content_digest()?;
        let proposals_dir = self.validate_child_path(
            &self.root.join(PROPOSALS_SUBDIR),
            "staged proposals dir",
            true,
        )?;
        let dest = self.validate_child_path(
            &proposals_dir.join(format!("{}.json", content_digest.to_hex())),
            "staged proposal",
            false,
        )?;
        if !dest.exists() {
            let current_count = count_json_files(&proposals_dir)?;
            if current_count >= self.config.max_staged_proposals {
                return Err(SearchError::GlobalCapacityExceeded {
                    current_jobs: current_count,
                    max_jobs: self.config.max_staged_proposals,
                });
            }
            let bytes = proposal.to_json()?.to_pretty_string().into_bytes();
            atomic_write(&dest, &bytes).map_err(|e| SearchError::StorageIo(e.to_string()))?;
            sync_dir(&proposals_dir).map_err(|e| SearchError::StorageIo(e.to_string()))?;
        }
        Ok(content_digest)
    }

    /// Deletes the entire experimental operational store cleanly without touching `.cas/`.
    pub fn purge(self) -> Result<(), SearchError> {
        let _ = reject_path_overlapping_cas(
            &self.root,
            "experimental store purge",
            &self.cas_root,
            true,
        )
        .map_err(SearchError::CasPathOverlap)?;
        if self.root.exists() {
            fs::remove_dir_all(&self.root).map_err(|e| {
                SearchError::StorageIo(format!(
                    "failed to purge experimental store '{}': {e}",
                    self.root.display()
                ))
            })?;
        }
        Ok(())
    }
}

fn count_json_files(dir: &Path) -> Result<usize, SearchError> {
    if !dir.exists() {
        return Ok(0);
    }
    let mut count = 0usize;
    for entry in fs::read_dir(dir).map_err(|e| SearchError::StorageIo(e.to_string()))? {
        let entry = entry.map_err(|e| SearchError::StorageIo(e.to_string()))?;
        if entry.path().extension().and_then(|s| s.to_str()) == Some("json") {
            count += 1;
        }
    }
    Ok(count)
}
