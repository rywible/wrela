//! Clean read-only `CandidatePopulationView` and `RankingFeed` interfaces for `AU-O2`.
//!
//! Enforces Design Contract F:
//! - Only cryptographically verified [`AdmittedCandidateRef`]s loaded from `.cas/` can ever
//!   enter the candidate ranking population.
//! - Unverified experimental screening records ([`UnverifiedScreenRecord`]) are exposed
//!   strictly in a separate optional view; deleting the entire experimental store loses zero
//!   verified candidates and leaves [`RankingFeed`] fully operational.
//! - Zero activation or `.cas/` mutation authority.

use std::collections::{BTreeMap, BTreeSet};

use wrela_admit::cas::{ActiveCandidateScope, CasStore, MemoryMode, TargetId};
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};

use crate::cas_admin::CasAdminExt;
use crate::search::SearchError;
use crate::search::coordinator::DedupOutcome;
use crate::search::proposal::{
    AdmittedCandidateRef, ProposalContentDigest, ScreenOutcome, UnverifiedScreenRecord,
};
use crate::search::storage::ExperimentalJobStore;

/// Immutable verified candidate population snapshot read strictly from `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedPopulationSnapshot {
    pub behavior_id: BehaviorId,
    pub expected_core_kernel_id: Option<CoreKernelId>,
    pub candidates: Vec<AdmittedCandidateRef>,
    pub active_scopes: Vec<ActiveCandidateScope>,
    pub archive_cell_count: usize,
}

impl VerifiedPopulationSnapshot {
    /// Deterministic content digest over the verified candidate receipt IDs in this snapshot.
    pub fn snapshot_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain("wrela.search.verified_population.v1");
        h.update(self.behavior_id.as_bytes());
        h.update(&(self.candidates.len() as u64).to_le_bytes());
        for cand in &self.candidates {
            h.update(cand.receipt_id().as_bytes());
        }
        h.finalize()
    }

    pub fn verified_artifact_digests(&self) -> BTreeSet<Digest> {
        self.candidates
            .iter()
            .map(|c| c.artifact_sha256())
            .collect()
    }
}

/// Explicitly tagged experimental screening observations outside `.cas/`.
/// Deleting the experimental store empties this view without affecting verified candidates.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ExperimentalObservationsView {
    pub behavior_id: Option<BehaviorId>,
    pub screen_records: Vec<UnverifiedScreenRecord>,
}

/// Cheap prefilter / compatibility criteria consumed by `AU-O2` before ranking.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EligibilityFilter {
    pub target_id: Option<TargetId>,
    pub memory_mode: Option<MemoryMode>,
    pub plan_kind: Option<String>,
    pub cost_model: Option<String>,
    pub required_core_kernel_id: Option<CoreKernelId>,
    pub max_code_bytes: Option<u64>,
    pub host_supported_features: Option<BTreeSet<String>>,
}

impl EligibilityFilter {
    pub fn matches(&self, cand: &AdmittedCandidateRef) -> bool {
        if let Some(tid) = self.target_id
            && cand.target_id() != tid
        {
            return false;
        }
        if let Some(mm) = self.memory_mode
            && cand.memory_mode() != mm
        {
            return false;
        }
        if let Some(ref pk) = self.plan_kind
            && cand.plan_kind() != pk
        {
            return false;
        }
        if let Some(ref cm) = self.cost_model
            && cand.cost_model() != cm
        {
            return false;
        }
        if let Some(kid) = self.required_core_kernel_id
            && cand.core_kernel_id() != kid
        {
            return false;
        }
        if let Some(max_bytes) = self.max_code_bytes
            && cand.artifact_len() > max_bytes
        {
            return false;
        }
        if let Some(ref supported) = self.host_supported_features
            && !cand
                .required_engine_features()
                .iter()
                .all(|req| supported.contains(req))
        {
            return false;
        }
        true
    }
}

/// One candidate entry delivered to `AU-O2` ranking.
///
/// The candidate itself is ALWAYS a verified [`AdmittedCandidateRef`]; any empirical screening
/// notes are kept strictly in the separate `experimental_screens` field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RankingFeedEntry {
    pub candidate: AdmittedCandidateRef,
    pub experimental_screens: Vec<UnverifiedScreenRecord>,
}

/// Read-only view of the verified candidate population in `.cas/`.
pub trait CandidatePopulationView {
    fn verified_population(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<VerifiedPopulationSnapshot, SearchError>;

    fn verify_candidate_ref(
        &self,
        receipt_id: Digest,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<AdmittedCandidateRef, SearchError>;
}

/// Concrete read-only [`CandidatePopulationView`] backed strictly by `&CasStore`.
#[derive(Debug, Clone, Copy)]
pub struct CasPopulationView<'a> {
    cas: &'a CasStore,
}

impl<'a> CasPopulationView<'a> {
    pub const fn new(cas: &'a CasStore) -> Self {
        Self { cas }
    }
}

impl CandidatePopulationView for CasPopulationView<'_> {
    fn verified_population(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<VerifiedPopulationSnapshot, SearchError> {
        let mut receipt_ids: BTreeSet<Digest> = BTreeSet::new();
        let mut active_scopes = Vec::new();

        if let Some((_, _, index)) = self.cas.read_candidate_index(behavior_id).map_err(|e| {
            SearchError::VerificationFailed {
                receipt_id: None,
                reason: e.to_string(),
            }
        })? {
            for &rid in index.candidates.keys() {
                receipt_ids.insert(rid);
            }
            active_scopes.extend(index.active_scopes.into_values());
        }

        // Also include verified AppAdmission receipts for this behavior even if never activated
        // into a candidate head (e.g., non-activating search admissions). Fail closed on any
        // corrupt receipt file in `.cas/receipts/`.
        let all_receipts =
            self.cas
                .list_verified_receipts()
                .map_err(|e| SearchError::VerificationFailed {
                    receipt_id: None,
                    reason: e.to_string(),
                })?;
        for r in &all_receipts {
            if r.body.kind == wrela_admit::cas::ReceiptKind::AppAdmission
                && r.body.behavior_id == Some(behavior_id)
            {
                receipt_ids.insert(r.receipt_id);
            }
        }

        let mut candidates = Vec::new();
        for rid in receipt_ids {
            let receipt = self.cas.get_verified_receipt(rid).map_err(|e| {
                SearchError::VerificationFailed {
                    receipt_id: Some(rid),
                    reason: e.to_string(),
                }
            })?;
            if receipt.body.kind != wrela_admit::cas::ReceiptKind::AppAdmission {
                continue;
            }
            if let Some(expected_kid) = expected_core_kernel_id
                && receipt.body.core_kernel_id != expected_kid
            {
                continue;
            }
            let cand = AdmittedCandidateRef::from_verified_cas_receipt(
                self.cas,
                rid,
                expected_core_kernel_id,
            )?;
            if cand.behavior_id() == behavior_id {
                candidates.push(cand);
            }
        }
        candidates.sort_by_key(|c| c.receipt_id());

        let archive_cell_count = self
            .cas
            .read_archive(behavior_id)
            .map_err(|e| SearchError::VerificationFailed {
                receipt_id: None,
                reason: format!("corrupt archive for behavior {behavior_id}: {e}"),
            })?
            .map_or(0, |(_, arch)| arch.cells.len());

        Ok(VerifiedPopulationSnapshot {
            behavior_id,
            expected_core_kernel_id,
            candidates,
            active_scopes,
            archive_cell_count,
        })
    }

    fn verify_candidate_ref(
        &self,
        receipt_id: Digest,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<AdmittedCandidateRef, SearchError> {
        AdmittedCandidateRef::from_verified_cas_receipt(
            self.cas,
            receipt_id,
            expected_core_kernel_id,
        )
    }
}

/// Ranking feed API consumed by `AU-O2` ("Rank by eligibility, then compare within a niche").
pub trait RankingFeed {
    fn eligible_candidates(
        &self,
        behavior_id: BehaviorId,
        filter: &EligibilityFilter,
    ) -> Result<Vec<RankingFeedEntry>, SearchError>;

    fn verified_population(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<VerifiedPopulationSnapshot, SearchError>;

    fn experimental_screens(
        &self,
        behavior_id: BehaviorId,
    ) -> Result<ExperimentalObservationsView, SearchError>;
}

/// Concrete [`RankingFeed`] joining a read-only verified [`CasPopulationView`] with an optional
/// [`ExperimentalJobStore`]. Fully functional even when experimental storage is absent or deleted.
#[derive(Debug, Clone, Copy)]
pub struct SearchRankingFeed<'a> {
    population: CasPopulationView<'a>,
    experimental_store: Option<&'a ExperimentalJobStore>,
}

impl<'a> SearchRankingFeed<'a> {
    pub const fn new(
        cas: &'a CasStore,
        experimental_store: Option<&'a ExperimentalJobStore>,
    ) -> Self {
        Self {
            population: CasPopulationView::new(cas),
            experimental_store,
        }
    }
}

impl RankingFeed for SearchRankingFeed<'_> {
    fn eligible_candidates(
        &self,
        behavior_id: BehaviorId,
        filter: &EligibilityFilter,
    ) -> Result<Vec<RankingFeedEntry>, SearchError> {
        let pop = self
            .population
            .verified_population(behavior_id, filter.required_core_kernel_id)?;
        let screens = self.experimental_screens(behavior_id)?;

        // Map verified candidates strictly to matching proposal content digests from coordinator
        // admission records or staged proposals, never attaching unrelated target-wide rejections.
        let mut admitted_digests_by_receipt: BTreeMap<Digest, BTreeSet<ProposalContentDigest>> =
            BTreeMap::new();
        let mut rejected_digests: BTreeSet<ProposalContentDigest> = BTreeSet::new();
        let mut staged_digests_by_target_artifact: BTreeMap<
            (TargetId, Digest),
            BTreeSet<ProposalContentDigest>,
        > = BTreeMap::new();

        if let Some(store) = self.experimental_store
            && store.root().exists()
        {
            if let Some(state) = store.load_coordinator_state()? {
                for rec in state.dedup_index.values() {
                    if rec.behavior_id != behavior_id {
                        continue;
                    }
                    match rec.outcome {
                        DedupOutcome::Admitted { receipt_id } => {
                            admitted_digests_by_receipt
                                .entry(receipt_id)
                                .or_default()
                                .insert(rec.content_digest);
                        }
                        DedupOutcome::Rejected { .. } => {
                            rejected_digests.insert(rec.content_digest);
                        }
                    }
                }
            }
            let unique_screen_digests: BTreeSet<ProposalContentDigest> = screens
                .screen_records
                .iter()
                .map(|s| s.proposal_content_digest)
                .collect();
            for cd in unique_screen_digests {
                if rejected_digests.contains(&cd) {
                    continue;
                }
                if let Some(prop) = store.read_staged_proposal(cd)?
                    && prop.behavior_id == behavior_id
                {
                    staged_digests_by_target_artifact
                        .entry((prop.target_id, prop.candidate_artifact_sha256))
                        .or_default()
                        .insert(cd);
                }
            }
        }

        let mut entries = Vec::new();
        for cand in pop.candidates {
            if !filter.matches(&cand) {
                continue;
            }
            let by_receipt = admitted_digests_by_receipt.get(&cand.receipt_id());
            let by_artifact =
                staged_digests_by_target_artifact.get(&(cand.target_id(), cand.artifact_sha256()));
            let matching_screens = screens
                .screen_records
                .iter()
                .filter(|s| {
                    if s.behavior_id != cand.behavior_id() || s.target_id != cand.target_id() {
                        return false;
                    }
                    if matches!(
                        s.outcome,
                        ScreenOutcome::RejectedAtAdmission { .. }
                            | ScreenOutcome::MalformedProposal { .. }
                    ) {
                        return false;
                    }
                    let receipt_match =
                        by_receipt.is_some_and(|set| set.contains(&s.proposal_content_digest));
                    let staged_match =
                        by_artifact.is_some_and(|set| set.contains(&s.proposal_content_digest));
                    receipt_match || staged_match
                })
                .cloned()
                .collect();
            entries.push(RankingFeedEntry {
                candidate: cand,
                experimental_screens: matching_screens,
            });
        }
        Ok(entries)
    }

    fn verified_population(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<VerifiedPopulationSnapshot, SearchError> {
        self.population
            .verified_population(behavior_id, expected_core_kernel_id)
    }

    fn experimental_screens(
        &self,
        behavior_id: BehaviorId,
    ) -> Result<ExperimentalObservationsView, SearchError> {
        let Some(store) = self.experimental_store else {
            return Ok(ExperimentalObservationsView {
                behavior_id: Some(behavior_id),
                screen_records: Vec::new(),
            });
        };
        if !store.root().exists() {
            return Ok(ExperimentalObservationsView {
                behavior_id: Some(behavior_id),
                screen_records: Vec::new(),
            });
        }
        let screen_records = store.list_screen_records_for_behavior(behavior_id)?;
        Ok(ExperimentalObservationsView {
            behavior_id: Some(behavior_id),
            screen_records,
        })
    }
}
