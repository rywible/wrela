//! Tier 2A bounded search & evaluation protocol (`AU-O1`, Design Contract F).
//!
//! Enforces strict separation between:
//! - **Verified knowledge (`.cas/`)**: immutable 6-kernel verified receipts and artifacts,
//!   referenced only via cryptographically verified [`AdmittedCandidateRef`]s.
//! - **Experimental knowledge (operational storage strictly outside `.cas/`)**: opt-in
//!   behavior queues, producer job records, content-addressed deduplication indexes,
//!   resource accounting, and [`UnverifiedScreenRecord`]s.
//!
//! Producer independence invariants:
//! - [`OfflineProposal`] v1 is self-contained, deterministic, and versioned.
//! - Producer identity, queue metadata, and search transcripts are strictly optional
//!   attribution fields excluded from [`ProposalContentDigest`] and stripped prior to
//!   ordinary admission ([`PureAdmissionRequest`]).
//! - Neither the search coordinator nor experimental storage holds write authority over
//!   `.cas/` heads or active serving selection.

pub mod coordinator;
pub mod proposal;
pub mod ranking_api;
pub mod storage;

pub use coordinator::{
    BehaviorQueueConfig, BehaviorQueueMetrics, ConcurrentCancelHandle, CoordinatorConfig,
    CoordinatorMetrics, DedupOutcome, DedupRecord, JobStatus, MAX_SCREENING_NOTES_PER_JOB,
    PersistedCoordinatorState, ProducerAccounting, ProducerQuota, ProposalDisposition,
    RegisteredBehavior, SearchCoordinator, SearchJobRecord,
};
pub use proposal::{
    ADMITTED_CANDIDATE_REF_TYPE, AdmissionGateway, AdmissionOutcome, AdmittedCandidateRef,
    CancellationToken, DependencyKind, DirectSubmissionResult, EvidenceRoute, JobResourceLimits,
    KNOWLEDGE_CLASS_EXPERIMENTAL, KNOWLEDGE_CLASS_VERIFIED, MAX_PROPOSAL_DEPENDENCIES,
    MAX_PROPOSAL_JSON_BYTES, MAX_PROPOSAL_PROOF_BYTES, OFFLINE_PROPOSAL_CONTENT_DOMAIN,
    OFFLINE_PROPOSAL_ENVELOPE_DOMAIN, OFFLINE_PROPOSAL_SCHEMA_KIND,
    OFFLINE_PROPOSAL_SCHEMA_VERSION, ObservedScreenMetrics, OfflineProposal, OfflineProposalBundle,
    PINNED_CONTRACT_DOMAIN, PROFILE_SNAPSHOT_DOMAIN, PinnedContractSnapshot, ProducerAdapter,
    ProducerAttributionError, ProducerJobContext, ProducerOutcome, ProducerResourceUsage,
    ProfileSnapshot, ProfileVisibility, ProposalAttribution, ProposalContentDigest,
    ProposalDependency, PureAdmissionRequest, RejectionBoundary, ScreenOutcome,
    UNVERIFIED_SCREEN_RECORD_TYPE, UnverifiedScreenRecord, UnverifiedTag,
    submit_offline_proposal_direct,
};
pub use ranking_api::{
    CandidatePopulationView, CasPopulationView, EligibilityFilter, ExperimentalObservationsView,
    RankingFeed, RankingFeedEntry, SearchRankingFeed, VerifiedPopulationSnapshot,
};
pub use storage::{
    COORDINATOR_STATE_SCHEMA_KIND, COORDINATOR_STATE_SCHEMA_VERSION,
    EXPERIMENTAL_STORE_MANIFEST_TYPE, ExperimentalJobStore, ExperimentalStoreConfig,
    MAX_SCREEN_RECORD_JSON_BYTES,
};

use std::fmt;

use wrela_admit::sha256::{BehaviorId, Digest};

/// Unified error type for Tier 2A search protocol validation, bounded storage,
/// queueing, quotas, and read-only CAS verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SearchError {
    InvalidProposal(String),
    CasPathOverlap(String),
    StorageIo(String),
    CorruptExperimentalState(String),
    BehaviorNotOptedIn(BehaviorId),
    BehaviorAlreadyRegistered(BehaviorId),
    JobNotFound(String),
    ProducerNotFound(String),
    QueueSaturated {
        behavior_id: BehaviorId,
        current_depth: usize,
        max_depth: usize,
    },
    GlobalCapacityExceeded {
        current_jobs: usize,
        max_jobs: usize,
    },
    QuotaExceeded {
        producer_id: String,
        limit: String,
    },
    ContractMismatch(String),
    ResourceLimitExceeded {
        job_id: String,
        limit: String,
    },
    VerificationFailed {
        receipt_id: Option<Digest>,
        reason: String,
    },
    InvalidStateTransition {
        job_id: String,
        detail: String,
    },
    AdmissionGatewayFailed(String),
}

impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidProposal(msg) => write!(f, "invalid offline proposal: {msg}"),
            Self::CasPathOverlap(msg) => {
                write!(f, "experimental storage overlaps verified .cas/: {msg}")
            }
            Self::StorageIo(msg) => write!(f, "experimental storage I/O error: {msg}"),
            Self::CorruptExperimentalState(msg) => {
                write!(f, "corrupt experimental search state: {msg}")
            }
            Self::BehaviorNotOptedIn(bid) => {
                write!(f, "behavior {bid} is not opted in to search coordinator")
            }
            Self::BehaviorAlreadyRegistered(bid) => {
                write!(
                    f,
                    "behavior {bid} is already registered in search coordinator"
                )
            }
            Self::JobNotFound(id) => write!(f, "search job '{id}' not found"),
            Self::ProducerNotFound(id) => write!(f, "producer adapter '{id}' not registered"),
            Self::QueueSaturated {
                behavior_id,
                current_depth,
                max_depth,
            } => write!(
                f,
                "behavior queue {behavior_id} saturated ({current_depth}/{max_depth} active jobs); backpressure rejected enqueue"
            ),
            Self::GlobalCapacityExceeded {
                current_jobs,
                max_jobs,
            } => write!(
                f,
                "coordinator global capacity exceeded ({current_jobs}/{max_jobs} jobs)"
            ),
            Self::QuotaExceeded { producer_id, limit } => {
                write!(f, "producer '{producer_id}' quota exceeded: {limit}")
            }
            Self::ContractMismatch(msg) => write!(f, "pinned contract mismatch: {msg}"),
            Self::ResourceLimitExceeded { job_id, limit } => {
                write!(f, "job '{job_id}' exceeded resource limit: {limit}")
            }
            Self::VerificationFailed { receipt_id, reason } => match receipt_id {
                Some(id) => write!(f, "CAS verification failed for receipt {id}: {reason}"),
                None => write!(f, "CAS verification failed: {reason}"),
            },
            Self::InvalidStateTransition { job_id, detail } => {
                write!(f, "invalid state transition for job '{job_id}': {detail}")
            }
            Self::AdmissionGatewayFailed(msg) => write!(f, "admission gateway error: {msg}"),
        }
    }
}

impl std::error::Error for SearchError {}
