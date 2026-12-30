//! Bounded opt-in behavior queues, content-addressed proposal deduplication,
//! cooperative mid-flight cancellation, bounded retry, crash-safe restart/resume,
//! persistent quota/resource accounting, and zero-activation search coordination.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use wrela_admit::json::JsonValue;
use wrela_admit::sha256::{BehaviorId, Digest};

use crate::search::SearchError;
use crate::search::proposal::{
    AdmissionGateway, AdmissionOutcome, CancellationToken, JobResourceLimits,
    KNOWLEDGE_CLASS_EXPERIMENTAL, ObservedScreenMetrics, OfflineProposalBundle,
    PinnedContractSnapshot, ProducerAdapter, ProducerJobContext, ProducerOutcome,
    ProducerResourceUsage, ProfileSnapshot, ProposalContentDigest, PureAdmissionRequest,
    RejectionBoundary, ScreenOutcome, UnverifiedScreenRecord, validate_bounded_ascii_id,
};
use crate::search::storage::{
    COORDINATOR_STATE_SCHEMA_KIND, COORDINATOR_STATE_SCHEMA_VERSION, ExperimentalJobStore,
};

/// Hard per-job cap on untrusted Tier 3 screening notes persisted to experimental storage.
pub const MAX_SCREENING_NOTES_PER_JOB: usize = 32;
const MAX_JOB_SCREENING_WARNINGS: usize = 16;

fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

/// Hard per-behavior queue limits (enforced fail-closed without dropping committed state).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BehaviorQueueConfig {
    pub max_queue_depth: usize,
    pub max_concurrent_workers: usize,
    pub default_job_limits: JobResourceLimits,
}

impl Default for BehaviorQueueConfig {
    fn default() -> Self {
        Self {
            max_queue_depth: 16,
            max_concurrent_workers: 2,
            default_job_limits: JobResourceLimits::default(),
        }
    }
}

impl BehaviorQueueConfig {
    pub fn validate(&self) -> Result<(), SearchError> {
        if self.max_queue_depth == 0 || self.max_concurrent_workers == 0 {
            return Err(SearchError::InvalidProposal(
                "BehaviorQueueConfig max_queue_depth and max_concurrent_workers must be >= 1"
                    .into(),
            ));
        }
        self.default_job_limits.validate()
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("max_queue_depth", JsonValue::from(self.max_queue_depth)),
            (
                "max_concurrent_workers",
                JsonValue::from(self.max_concurrent_workers),
            ),
            ("default_job_limits", self.default_job_limits.to_json()),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        let cfg = Self {
            max_queue_depth: usize::try_from(
                val.req_u64("max_queue_depth")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(|_| {
                SearchError::CorruptExperimentalState("max_queue_depth exceeds usize".into())
            })?,
            max_concurrent_workers: usize::try_from(
                val.req_u64("max_concurrent_workers")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(|_| {
                SearchError::CorruptExperimentalState("max_concurrent_workers exceeds usize".into())
            })?,
            default_job_limits: JobResourceLimits::from_json(
                val.req_object("default_job_limits")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
        };
        cfg.validate()?;
        Ok(cfg)
    }
}

/// Hard per-producer quotas persisted across restarts (surviving a restart NEVER refills quotas).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProducerQuota {
    pub max_active_jobs: usize,
    pub max_total_submissions: u64,
    pub max_total_wall_ms: u64,
    pub max_total_cpu_ms: u64,
    pub max_dedup_replays: u64,
}

impl Default for ProducerQuota {
    fn default() -> Self {
        Self {
            max_active_jobs: 4,
            max_total_submissions: 64,
            max_total_wall_ms: 120_000,
            max_total_cpu_ms: 120_000,
            max_dedup_replays: 32,
        }
    }
}

impl ProducerQuota {
    pub fn validate(&self) -> Result<(), SearchError> {
        if self.max_active_jobs == 0
            || self.max_total_submissions == 0
            || self.max_total_wall_ms == 0
            || self.max_total_cpu_ms == 0
        {
            return Err(SearchError::InvalidProposal(
                "ProducerQuota active/submission/wall/cpu limits must be >= 1".into(),
            ));
        }
        Ok(())
    }
}

/// Top-level coordinator bounds and quotas.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoordinatorConfig {
    pub max_total_jobs: usize,
    pub max_concurrent_workers: usize,
    pub default_behavior_queue: BehaviorQueueConfig,
    pub default_producer_quota: ProducerQuota,
    pub producer_quotas: BTreeMap<String, ProducerQuota>,
}

impl Default for CoordinatorConfig {
    fn default() -> Self {
        Self {
            max_total_jobs: 256,
            max_concurrent_workers: 4,
            default_behavior_queue: BehaviorQueueConfig::default(),
            default_producer_quota: ProducerQuota::default(),
            producer_quotas: BTreeMap::new(),
        }
    }
}

impl CoordinatorConfig {
    pub fn validate(&self) -> Result<(), SearchError> {
        if self.max_total_jobs == 0 || self.max_concurrent_workers == 0 {
            return Err(SearchError::InvalidProposal(
                "CoordinatorConfig max_total_jobs and max_concurrent_workers must be >= 1".into(),
            ));
        }
        self.default_behavior_queue.validate()?;
        self.default_producer_quota.validate()?;
        for (pid, q) in &self.producer_quotas {
            validate_bounded_ascii_id(pid, "producer quota key")
                .map_err(SearchError::InvalidProposal)?;
            q.validate()?;
        }
        Ok(())
    }

    pub fn quota_for(&self, producer_id: &str) -> ProducerQuota {
        self.producer_quotas
            .get(producer_id)
            .copied()
            .unwrap_or(self.default_producer_quota)
    }
}

/// Persistent lifecycle state of a bounded search job.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JobStatus {
    Queued,
    Running {
        attempt: u32,
        started_unix_secs: u64,
    },
    RetryPending {
        attempts_used: u32,
        last_error: String,
    },
    Completed {
        attempts_used: u32,
        proposals_accepted: usize,
        proposals_deduplicated: usize,
    },
    Cancelled {
        attempts_used: u32,
        reason: String,
    },
    Failed {
        attempts_used: u32,
        reason: String,
    },
}

impl JobStatus {
    pub const fn is_active(&self) -> bool {
        matches!(
            self,
            Self::Queued | Self::Running { .. } | Self::RetryPending { .. }
        )
    }

    pub const fn is_dispatchable(&self) -> bool {
        matches!(self, Self::Queued | Self::RetryPending { .. })
    }

    pub const fn is_terminal(&self) -> bool {
        matches!(
            self,
            Self::Completed { .. } | Self::Cancelled { .. } | Self::Failed { .. }
        )
    }

    pub const fn attempts_used(&self) -> u32 {
        match self {
            Self::Queued => 0,
            Self::Running { attempt, .. } => *attempt,
            Self::RetryPending { attempts_used, .. }
            | Self::Completed { attempts_used, .. }
            | Self::Cancelled { attempts_used, .. }
            | Self::Failed { attempts_used, .. } => *attempts_used,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Queued => JsonValue::object(vec![("state", JsonValue::from("queued"))]),
            Self::Running {
                attempt,
                started_unix_secs,
            } => JsonValue::object(vec![
                ("state", JsonValue::from("running")),
                ("attempt", JsonValue::Uint(u64::from(*attempt))),
                ("started_unix_secs", JsonValue::Uint(*started_unix_secs)),
            ]),
            Self::RetryPending {
                attempts_used,
                last_error,
            } => JsonValue::object(vec![
                ("state", JsonValue::from("retry_pending")),
                ("attempts_used", JsonValue::Uint(u64::from(*attempts_used))),
                ("last_error", JsonValue::from(last_error.as_str())),
            ]),
            Self::Completed {
                attempts_used,
                proposals_accepted,
                proposals_deduplicated,
            } => JsonValue::object(vec![
                ("state", JsonValue::from("completed")),
                ("attempts_used", JsonValue::Uint(u64::from(*attempts_used))),
                ("proposals_accepted", JsonValue::from(*proposals_accepted)),
                (
                    "proposals_deduplicated",
                    JsonValue::from(*proposals_deduplicated),
                ),
            ]),
            Self::Cancelled {
                attempts_used,
                reason,
            } => JsonValue::object(vec![
                ("state", JsonValue::from("cancelled")),
                ("attempts_used", JsonValue::Uint(u64::from(*attempts_used))),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
            Self::Failed {
                attempts_used,
                reason,
            } => JsonValue::object(vec![
                ("state", JsonValue::from("failed")),
                ("attempts_used", JsonValue::Uint(u64::from(*attempts_used))),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        let state = val
            .req_str("state")
            .map_err(SearchError::CorruptExperimentalState)?;
        let req_u32 = |k: &str| -> Result<u32, SearchError> {
            let v = val
                .req_u64(k)
                .map_err(SearchError::CorruptExperimentalState)?;
            u32::try_from(v)
                .map_err(|_| SearchError::CorruptExperimentalState(format!("{k} exceeds u32")))
        };
        let req_usize = |k: &str| -> Result<usize, SearchError> {
            let v = val
                .req_u64(k)
                .map_err(SearchError::CorruptExperimentalState)?;
            usize::try_from(v)
                .map_err(|_| SearchError::CorruptExperimentalState(format!("{k} exceeds usize")))
        };
        match state {
            "queued" => Ok(Self::Queued),
            "running" => Ok(Self::Running {
                attempt: req_u32("attempt")?,
                started_unix_secs: val
                    .req_u64("started_unix_secs")
                    .map_err(SearchError::CorruptExperimentalState)?,
            }),
            "retry_pending" => Ok(Self::RetryPending {
                attempts_used: req_u32("attempts_used")?,
                last_error: val
                    .req_str("last_error")
                    .map_err(SearchError::CorruptExperimentalState)?
                    .to_string(),
            }),
            "completed" => Ok(Self::Completed {
                attempts_used: req_u32("attempts_used")?,
                proposals_accepted: req_usize("proposals_accepted")?,
                proposals_deduplicated: req_usize("proposals_deduplicated")?,
            }),
            "cancelled" => Ok(Self::Cancelled {
                attempts_used: req_u32("attempts_used")?,
                reason: val
                    .req_str("reason")
                    .map_err(SearchError::CorruptExperimentalState)?
                    .to_string(),
            }),
            "failed" => Ok(Self::Failed {
                attempts_used: req_u32("attempts_used")?,
                reason: val
                    .req_str("reason")
                    .map_err(SearchError::CorruptExperimentalState)?
                    .to_string(),
            }),
            other => Err(SearchError::CorruptExperimentalState(format!(
                "unknown job status '{other}'"
            ))),
        }
    }
}

/// Persisted outcome recorded in the content-addressed deduplication index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DedupOutcome {
    Admitted {
        receipt_id: Digest,
    },
    Rejected {
        boundary: RejectionBoundary,
        diagnostic: String,
    },
}

impl DedupOutcome {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Admitted { receipt_id } => JsonValue::object(vec![
                ("kind", JsonValue::from("admitted")),
                ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
            ]),
            Self::Rejected {
                boundary,
                diagnostic,
            } => JsonValue::object(vec![
                ("kind", JsonValue::from("rejected")),
                ("boundary", JsonValue::from(boundary.as_str())),
                ("diagnostic", JsonValue::from(diagnostic.as_str())),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        match val
            .req_str("kind")
            .map_err(SearchError::CorruptExperimentalState)?
        {
            "admitted" => {
                let hex = val
                    .req_str("receipt_id")
                    .map_err(SearchError::CorruptExperimentalState)?;
                let receipt_id = Digest::from_hex(hex)
                    .map_err(|e| SearchError::CorruptExperimentalState(e.to_string()))?;
                Ok(Self::Admitted { receipt_id })
            }
            "rejected" => Ok(Self::Rejected {
                boundary: RejectionBoundary::parse(
                    val.req_str("boundary")
                        .map_err(SearchError::CorruptExperimentalState)?,
                )
                .map_err(SearchError::CorruptExperimentalState)?,
                diagnostic: val
                    .req_str("diagnostic")
                    .map_err(SearchError::CorruptExperimentalState)?
                    .to_string(),
            }),
            other => Err(SearchError::CorruptExperimentalState(format!(
                "unknown dedup outcome kind '{other}'"
            ))),
        }
    }
}

/// Content-addressed deduplication record keyed strictly by [`ProposalContentDigest`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DedupRecord {
    pub content_digest: ProposalContentDigest,
    pub behavior_id: BehaviorId,
    pub first_job_id: String,
    pub outcome: DedupOutcome,
    pub replay_count: u64,
}

impl DedupRecord {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "content_digest",
                JsonValue::Str(self.content_digest.to_hex()),
            ),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("first_job_id", JsonValue::from(self.first_job_id.as_str())),
            ("outcome", self.outcome.to_json()),
            ("replay_count", JsonValue::Uint(self.replay_count)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        let cd = ProposalContentDigest::from_hex(
            val.req_str("content_digest")
                .map_err(SearchError::CorruptExperimentalState)?,
        )
        .map_err(|e| SearchError::CorruptExperimentalState(e.to_string()))?;
        let bid = BehaviorId::from_hex(
            val.req_str("behavior_id")
                .map_err(SearchError::CorruptExperimentalState)?,
        )
        .map_err(|e| SearchError::CorruptExperimentalState(e.to_string()))?;
        Ok(Self {
            content_digest: cd,
            behavior_id: bid,
            first_job_id: val
                .req_str("first_job_id")
                .map_err(SearchError::CorruptExperimentalState)?
                .to_string(),
            outcome: DedupOutcome::from_json(
                val.req_object("outcome")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
            replay_count: val
                .req_u64("replay_count")
                .map_err(SearchError::CorruptExperimentalState)?,
        })
    }
}

/// Disposition returned when evaluating a proposal inside a bounded search job.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProposalDisposition {
    AdmittedNew {
        content_digest: ProposalContentDigest,
        receipt_id: Digest,
    },
    RejectedNew {
        content_digest: ProposalContentDigest,
        boundary: RejectionBoundary,
        diagnostic: String,
        screen_id: Digest,
    },
    Deduplicated {
        content_digest: ProposalContentDigest,
        original_outcome: DedupOutcome,
        replay_count: u64,
    },
}

/// Durable record of one search job with contract and profile snapshots pinned BEFORE dispatch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchJobRecord {
    pub job_id: String,
    pub behavior_id: BehaviorId,
    pub producer_id: String,
    pub pinned_contract: PinnedContractSnapshot,
    pub pinned_profile: ProfileSnapshot,
    pub limits: JobResourceLimits,
    pub status: JobStatus,
    pub cancel_requested: bool,
    pub created_unix_secs: u64,
    pub admitted_receipt_ids: Vec<Digest>,
    pub screen_record_ids: Vec<Digest>,
    pub screening_note_warnings: Vec<String>,
    pub proposal_content_digests: Vec<ProposalContentDigest>,
    pub usage: ProducerResourceUsage,
}

impl SearchJobRecord {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("job_id", JsonValue::from(self.job_id.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("producer_id", JsonValue::from(self.producer_id.as_str())),
            ("pinned_contract", self.pinned_contract.to_json()),
            ("pinned_profile", self.pinned_profile.to_json()),
            ("limits", self.limits.to_json()),
            ("status", self.status.to_json()),
            ("cancel_requested", JsonValue::Bool(self.cancel_requested)),
            ("created_unix_secs", JsonValue::Uint(self.created_unix_secs)),
            (
                "admitted_receipt_ids",
                JsonValue::Array(
                    self.admitted_receipt_ids
                        .iter()
                        .map(|d| JsonValue::Str(d.to_hex()))
                        .collect(),
                ),
            ),
            (
                "screen_record_ids",
                JsonValue::Array(
                    self.screen_record_ids
                        .iter()
                        .map(|d| JsonValue::Str(d.to_hex()))
                        .collect(),
                ),
            ),
            (
                "screening_note_warnings",
                JsonValue::Array(
                    self.screening_note_warnings
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "proposal_content_digests",
                JsonValue::Array(
                    self.proposal_content_digests
                        .iter()
                        .map(|d| JsonValue::Str(d.to_hex()))
                        .collect(),
                ),
            ),
            ("usage", self.usage.to_json()),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        let parse_digests = |key: &str| -> Result<Vec<Digest>, SearchError> {
            let arr = val
                .req_array(key)
                .map_err(SearchError::CorruptExperimentalState)?;
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                let s = item.as_str().ok_or_else(|| {
                    SearchError::CorruptExperimentalState(format!("{key} element must be string"))
                })?;
                out.push(
                    Digest::from_hex(s)
                        .map_err(|e| SearchError::CorruptExperimentalState(e.to_string()))?,
                );
            }
            Ok(out)
        };
        let screening_note_warnings = match val.get("screening_note_warnings") {
            None => Vec::new(),
            Some(v) => {
                let arr = v.as_array().ok_or_else(|| {
                    SearchError::CorruptExperimentalState(
                        "screening_note_warnings must be array".into(),
                    )
                })?;
                let mut out = Vec::with_capacity(arr.len());
                for item in arr {
                    let s = item.as_str().ok_or_else(|| {
                        SearchError::CorruptExperimentalState(
                            "screening_note_warnings element must be string".into(),
                        )
                    })?;
                    out.push(s.to_string());
                }
                out
            }
        };
        let bid = BehaviorId::from_hex(
            val.req_str("behavior_id")
                .map_err(SearchError::CorruptExperimentalState)?,
        )
        .map_err(|e| SearchError::CorruptExperimentalState(e.to_string()))?;
        let proposal_content_digests = parse_digests("proposal_content_digests")?
            .into_iter()
            .map(ProposalContentDigest::new)
            .collect();
        Ok(Self {
            job_id: val
                .req_str("job_id")
                .map_err(SearchError::CorruptExperimentalState)?
                .to_string(),
            behavior_id: bid,
            producer_id: val
                .req_str("producer_id")
                .map_err(SearchError::CorruptExperimentalState)?
                .to_string(),
            pinned_contract: PinnedContractSnapshot::from_json(
                val.req_object("pinned_contract")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
            pinned_profile: ProfileSnapshot::from_json(
                val.req_object("pinned_profile")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
            limits: JobResourceLimits::from_json(
                val.req_object("limits")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
            status: JobStatus::from_json(
                val.req_object("status")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
            cancel_requested: val
                .req_bool("cancel_requested")
                .map_err(SearchError::CorruptExperimentalState)?,
            created_unix_secs: val
                .req_u64("created_unix_secs")
                .map_err(SearchError::CorruptExperimentalState)?,
            admitted_receipt_ids: parse_digests("admitted_receipt_ids")?,
            screen_record_ids: parse_digests("screen_record_ids")?,
            screening_note_warnings,
            proposal_content_digests,
            usage: ProducerResourceUsage::from_json(
                val.req_object("usage")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(SearchError::CorruptExperimentalState)?,
        })
    }
}

/// Persistent cumulative resource accounting per producer (NEVER reset on restart).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ProducerAccounting {
    pub submissions: u64,
    pub completed_jobs: u64,
    pub cancelled_jobs: u64,
    pub failed_jobs: u64,
    pub retries: u64,
    pub total_wall_ms: u64,
    pub total_cpu_ms: u64,
    pub max_peak_rss_kib: u64,
    pub proposals_submitted: u64,
    pub proposals_admitted: u64,
    pub proposals_rejected: u64,
    pub dedup_replays: u64,
    pub total_bytes_emitted: u64,
}

impl ProducerAccounting {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("submissions", JsonValue::Uint(self.submissions)),
            ("completed_jobs", JsonValue::Uint(self.completed_jobs)),
            ("cancelled_jobs", JsonValue::Uint(self.cancelled_jobs)),
            ("failed_jobs", JsonValue::Uint(self.failed_jobs)),
            ("retries", JsonValue::Uint(self.retries)),
            ("total_wall_ms", JsonValue::Uint(self.total_wall_ms)),
            ("total_cpu_ms", JsonValue::Uint(self.total_cpu_ms)),
            ("max_peak_rss_kib", JsonValue::Uint(self.max_peak_rss_kib)),
            (
                "proposals_submitted",
                JsonValue::Uint(self.proposals_submitted),
            ),
            (
                "proposals_admitted",
                JsonValue::Uint(self.proposals_admitted),
            ),
            (
                "proposals_rejected",
                JsonValue::Uint(self.proposals_rejected),
            ),
            ("dedup_replays", JsonValue::Uint(self.dedup_replays)),
            (
                "total_bytes_emitted",
                JsonValue::Uint(self.total_bytes_emitted),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        let req = |k: &str| {
            val.req_u64(k)
                .map_err(SearchError::CorruptExperimentalState)
        };
        Ok(Self {
            submissions: req("submissions")?,
            completed_jobs: req("completed_jobs")?,
            cancelled_jobs: req("cancelled_jobs")?,
            failed_jobs: req("failed_jobs")?,
            retries: req("retries")?,
            total_wall_ms: req("total_wall_ms")?,
            total_cpu_ms: req("total_cpu_ms")?,
            max_peak_rss_kib: req("max_peak_rss_kib")?,
            proposals_submitted: req("proposals_submitted")?,
            proposals_admitted: req("proposals_admitted")?,
            proposals_rejected: req("proposals_rejected")?,
            dedup_replays: req("dedup_replays")?,
            total_bytes_emitted: req("total_bytes_emitted")?,
        })
    }
}

/// Registered opt-in behavior queue entry persisted across restarts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisteredBehavior {
    pub contract: PinnedContractSnapshot,
    pub active_profile: ProfileSnapshot,
    pub queue_config: BehaviorQueueConfig,
}

impl RegisteredBehavior {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("contract", self.contract.to_json()),
            ("active_profile", self.active_profile.to_json()),
            ("queue_config", self.queue_config.to_json()),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        Ok(Self {
            contract: PinnedContractSnapshot::from_json(
                val.req_object("contract")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
            active_profile: ProfileSnapshot::from_json(
                val.req_object("active_profile")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
            queue_config: BehaviorQueueConfig::from_json(
                val.req_object("queue_config")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )?,
        })
    }
}

/// Crash-safe durable coordinator snapshot persisted inside [`ExperimentalJobStore`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedCoordinatorState {
    pub next_job_seq: u64,
    pub behaviors: BTreeMap<BehaviorId, RegisteredBehavior>,
    pub jobs: BTreeMap<String, SearchJobRecord>,
    pub dedup_index: BTreeMap<ProposalContentDigest, DedupRecord>,
    pub producer_accounting: BTreeMap<String, ProducerAccounting>,
    pub queue_backpressure_rejections: u64,
    pub quota_rejections: u64,
    pub restart_recoveries: u64,
}

impl Default for PersistedCoordinatorState {
    fn default() -> Self {
        Self {
            next_job_seq: 1,
            behaviors: BTreeMap::new(),
            jobs: BTreeMap::new(),
            dedup_index: BTreeMap::new(),
            producer_accounting: BTreeMap::new(),
            queue_backpressure_rejections: 0,
            quota_rejections: 0,
            restart_recoveries: 0,
        }
    }
}

impl PersistedCoordinatorState {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_kind",
                JsonValue::from(COORDINATOR_STATE_SCHEMA_KIND),
            ),
            (
                "schema_version",
                JsonValue::Uint(COORDINATOR_STATE_SCHEMA_VERSION),
            ),
            (
                "knowledge_class",
                JsonValue::from(KNOWLEDGE_CLASS_EXPERIMENTAL),
            ),
            ("next_job_seq", JsonValue::Uint(self.next_job_seq)),
            (
                "behaviors",
                JsonValue::Array(
                    self.behaviors
                        .values()
                        .map(RegisteredBehavior::to_json)
                        .collect(),
                ),
            ),
            (
                "jobs",
                JsonValue::Array(self.jobs.values().map(SearchJobRecord::to_json).collect()),
            ),
            (
                "dedup_index",
                JsonValue::Array(
                    self.dedup_index
                        .values()
                        .map(DedupRecord::to_json)
                        .collect(),
                ),
            ),
            (
                "producer_accounting",
                JsonValue::Object(
                    self.producer_accounting
                        .iter()
                        .map(|(k, v)| (k.clone(), v.to_json()))
                        .collect(),
                ),
            ),
            (
                "queue_backpressure_rejections",
                JsonValue::Uint(self.queue_backpressure_rejections),
            ),
            ("quota_rejections", JsonValue::Uint(self.quota_rejections)),
            (
                "restart_recoveries",
                JsonValue::Uint(self.restart_recoveries),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        let kind = val
            .req_str("schema_kind")
            .map_err(SearchError::CorruptExperimentalState)?;
        let ver = val
            .req_u64("schema_version")
            .map_err(SearchError::CorruptExperimentalState)?;
        let kclass = val
            .req_str("knowledge_class")
            .map_err(SearchError::CorruptExperimentalState)?;
        if kind != COORDINATOR_STATE_SCHEMA_KIND
            || ver != COORDINATOR_STATE_SCHEMA_VERSION
            || kclass != KNOWLEDGE_CLASS_EXPERIMENTAL
        {
            return Err(SearchError::CorruptExperimentalState(format!(
                "invalid coordinator state header (kind={kind}, ver={ver}, class={kclass})"
            )));
        }
        let mut behaviors = BTreeMap::new();
        for entry in val
            .req_array("behaviors")
            .map_err(SearchError::CorruptExperimentalState)?
        {
            let rb = RegisteredBehavior::from_json(entry)?;
            behaviors.insert(rb.contract.behavior_id, rb);
        }
        let mut jobs = BTreeMap::new();
        for entry in val
            .req_array("jobs")
            .map_err(SearchError::CorruptExperimentalState)?
        {
            let job = SearchJobRecord::from_json(entry)?;
            jobs.insert(job.job_id.clone(), job);
        }
        let mut dedup_index = BTreeMap::new();
        for entry in val
            .req_array("dedup_index")
            .map_err(SearchError::CorruptExperimentalState)?
        {
            let dr = DedupRecord::from_json(entry)?;
            dedup_index.insert(dr.content_digest, dr);
        }
        let acct_obj = val
            .req_object("producer_accounting")
            .map_err(SearchError::CorruptExperimentalState)?
            .as_object()
            .ok_or_else(|| {
                SearchError::CorruptExperimentalState("producer_accounting must be object".into())
            })?;
        let mut producer_accounting = BTreeMap::new();
        for (pid, v) in acct_obj {
            producer_accounting.insert(pid.clone(), ProducerAccounting::from_json(v)?);
        }
        Ok(Self {
            next_job_seq: val
                .req_u64("next_job_seq")
                .map_err(SearchError::CorruptExperimentalState)?,
            behaviors,
            jobs,
            dedup_index,
            producer_accounting,
            queue_backpressure_rejections: val
                .req_u64("queue_backpressure_rejections")
                .map_err(SearchError::CorruptExperimentalState)?,
            quota_rejections: val
                .req_u64("quota_rejections")
                .map_err(SearchError::CorruptExperimentalState)?,
            restart_recoveries: val
                .req_u64("restart_recoveries")
                .map_err(SearchError::CorruptExperimentalState)?,
        })
    }
}

/// Queue metrics snapshot for one opted-in behavior.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BehaviorQueueMetrics {
    pub behavior_id: BehaviorId,
    pub max_queue_depth: usize,
    pub queued: usize,
    pub running: usize,
    pub retry_pending: usize,
    pub completed: usize,
    pub cancelled: usize,
    pub failed: usize,
}

impl BehaviorQueueMetrics {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("max_queue_depth", JsonValue::from(self.max_queue_depth)),
            ("queued", JsonValue::from(self.queued)),
            ("running", JsonValue::from(self.running)),
            ("retry_pending", JsonValue::from(self.retry_pending)),
            ("completed", JsonValue::from(self.completed)),
            ("cancelled", JsonValue::from(self.cancelled)),
            ("failed", JsonValue::from(self.failed)),
        ])
    }
}

/// Exact coordinator-wide queueing, deduplication, cancellation, retry, and resource metrics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoordinatorMetrics {
    pub registered_behaviors: usize,
    pub total_jobs: usize,
    pub active_jobs: usize,
    pub completed_jobs: usize,
    pub cancelled_jobs: usize,
    pub failed_jobs: usize,
    pub unique_proposals_evaluated: usize,
    pub dedup_replays: u64,
    pub queue_backpressure_rejections: u64,
    pub quota_rejections: u64,
    pub restart_recoveries: u64,
    pub total_worker_wall_ms: u64,
    pub total_worker_cpu_ms: u64,
    pub max_worker_peak_rss_kib: u64,
    pub total_bytes_emitted: u64,
    pub per_behavior: Vec<BehaviorQueueMetrics>,
    pub per_producer: BTreeMap<String, ProducerAccounting>,
}

impl CoordinatorMetrics {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "registered_behaviors",
                JsonValue::from(self.registered_behaviors),
            ),
            ("total_jobs", JsonValue::from(self.total_jobs)),
            ("active_jobs", JsonValue::from(self.active_jobs)),
            ("completed_jobs", JsonValue::from(self.completed_jobs)),
            ("cancelled_jobs", JsonValue::from(self.cancelled_jobs)),
            ("failed_jobs", JsonValue::from(self.failed_jobs)),
            (
                "unique_proposals_evaluated",
                JsonValue::from(self.unique_proposals_evaluated),
            ),
            ("dedup_replays", JsonValue::Uint(self.dedup_replays)),
            (
                "queue_backpressure_rejections",
                JsonValue::Uint(self.queue_backpressure_rejections),
            ),
            ("quota_rejections", JsonValue::Uint(self.quota_rejections)),
            (
                "restart_recoveries",
                JsonValue::Uint(self.restart_recoveries),
            ),
            (
                "total_worker_wall_ms",
                JsonValue::Uint(self.total_worker_wall_ms),
            ),
            (
                "total_worker_cpu_ms",
                JsonValue::Uint(self.total_worker_cpu_ms),
            ),
            (
                "max_worker_peak_rss_kib",
                JsonValue::Uint(self.max_worker_peak_rss_kib),
            ),
            (
                "total_bytes_emitted",
                JsonValue::Uint(self.total_bytes_emitted),
            ),
            (
                "per_behavior",
                JsonValue::Array(
                    self.per_behavior
                        .iter()
                        .map(BehaviorQueueMetrics::to_json)
                        .collect(),
                ),
            ),
            (
                "per_producer",
                JsonValue::Object(
                    self.per_producer
                        .iter()
                        .map(|(k, v)| (k.clone(), v.to_json()))
                        .collect(),
                ),
            ),
        ])
    }
}

/// Thread-safe handle allowing an external caller to cancel running jobs mid-flight during
/// concurrent execution without blocking on the coordinator mutex.
#[derive(Debug, Clone, Default)]
pub struct ConcurrentCancelHandle {
    tokens: Arc<Mutex<BTreeMap<String, CancellationToken>>>,
}

impl ConcurrentCancelHandle {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register(&self, job_id: &str, token: CancellationToken) {
        if let Ok(mut guard) = self.tokens.lock() {
            guard.insert(job_id.to_string(), token);
        }
    }

    pub fn unregister(&self, job_id: &str) {
        if let Ok(mut guard) = self.tokens.lock() {
            guard.remove(job_id);
        }
    }

    pub fn cancel_job(&self, job_id: &str) -> bool {
        if let Ok(guard) = self.tokens.lock()
            && let Some(tok) = guard.get(job_id)
        {
            tok.cancel();
            return true;
        }
        false
    }

    pub fn cancel_all(&self) {
        if let Ok(guard) = self.tokens.lock() {
            for tok in guard.values() {
                tok.cancel();
            }
        }
    }
}

/// Optional Tier 2A bounded search coordinator.
///
/// Architectural guarantees:
/// - Persists all scheduling state strictly in [`ExperimentalJobStore`] outside `.cas/`.
/// - Pins contract + profile snapshots BEFORE job dispatch.
/// - Deduplicates proposals strictly by [`ProposalContentDigest`].
/// - Enforces hard per-behavior queue depth caps, global caps, and persistent per-producer quotas.
/// - Supports mid-flight cancellation, bounded retry, and crash-safe restart/resume.
/// - Holds ZERO activation or `.cas/` head-mutation rights.
#[derive(Debug)]
pub struct SearchCoordinator {
    store: ExperimentalJobStore,
    config: CoordinatorConfig,
    state: PersistedCoordinatorState,
    active_tokens: BTreeMap<String, CancellationToken>,
}

impl SearchCoordinator {
    /// Opens or resumes a coordinator from `store`.
    ///
    /// Any jobs found in `Running` state (interrupted by a prior crash or restart) are
    /// cleanly reconciled:
    /// - `cancel_requested == true` -> `Cancelled`
    /// - `attempt < max_attempts` -> `RetryPending` (resumable within bounded retry cap)
    /// - `attempt >= max_attempts` -> `Failed` (retry budget exhausted)
    ///
    /// Persistent `producer_accounting` and `dedup_index` survive intact so restarting
    /// NEVER refills quotas or duplicates prior admissions.
    pub fn open(
        store: ExperimentalJobStore,
        config: CoordinatorConfig,
    ) -> Result<Self, SearchError> {
        config.validate()?;
        let mut state = store.load_coordinator_state()?.unwrap_or_default();
        let mut recovered = false;

        for job in state.jobs.values_mut() {
            if let JobStatus::Running { attempt, .. } = job.status {
                recovered = true;
                state.restart_recoveries = state.restart_recoveries.saturating_add(1);
                let acct = state
                    .producer_accounting
                    .entry(job.producer_id.clone())
                    .or_default();
                if job.cancel_requested {
                    job.status = JobStatus::Cancelled {
                        attempts_used: attempt,
                        reason: "cancelled before coordinator restart".into(),
                    };
                    acct.cancelled_jobs = acct.cancelled_jobs.saturating_add(1);
                } else if attempt < job.limits.max_attempts {
                    job.status = JobStatus::RetryPending {
                        attempts_used: attempt,
                        last_error: "interrupted by coordinator restart".into(),
                    };
                    acct.retries = acct.retries.saturating_add(1);
                } else {
                    job.status = JobStatus::Failed {
                        attempts_used: attempt,
                        reason: "interrupted by coordinator restart and max_attempts exhausted"
                            .into(),
                    };
                    acct.failed_jobs = acct.failed_jobs.saturating_add(1);
                }
            }
        }

        if recovered {
            store.save_coordinator_state(&state)?;
        }

        Ok(Self {
            store,
            config,
            state,
            active_tokens: BTreeMap::new(),
        })
    }

    pub fn store(&self) -> &ExperimentalJobStore {
        &self.store
    }

    pub fn config(&self) -> &CoordinatorConfig {
        &self.config
    }

    pub fn state(&self) -> &PersistedCoordinatorState {
        &self.state
    }

    /// Opts a pinned behavior into bounded search scheduling.
    pub fn register_behavior(
        &mut self,
        contract: PinnedContractSnapshot,
        profile: ProfileSnapshot,
        queue_config: Option<BehaviorQueueConfig>,
    ) -> Result<(), SearchError> {
        contract.validate()?;
        profile.validate()?;
        let qcfg = queue_config.unwrap_or(self.config.default_behavior_queue);
        qcfg.validate()?;
        let bid = contract.behavior_id;
        if self.state.behaviors.contains_key(&bid) {
            return Err(SearchError::BehaviorAlreadyRegistered(bid));
        }
        self.state.behaviors.insert(
            bid,
            RegisteredBehavior {
                contract,
                active_profile: profile,
                queue_config: qcfg,
            },
        );
        self.store.save_coordinator_state(&self.state)
    }

    /// Updates the default profile snapshot for future jobs on an already-registered behavior.
    /// Already-enqueued jobs retain the exact profile snapshot pinned when they were enqueued.
    pub fn update_behavior_profile(
        &mut self,
        behavior_id: BehaviorId,
        profile: ProfileSnapshot,
    ) -> Result<(), SearchError> {
        profile.validate()?;
        let reg = self
            .state
            .behaviors
            .get_mut(&behavior_id)
            .ok_or(SearchError::BehaviorNotOptedIn(behavior_id))?;
        reg.active_profile = profile;
        self.store.save_coordinator_state(&self.state)
    }

    fn active_depth_for_behavior(&self, behavior_id: BehaviorId) -> usize {
        self.state
            .jobs
            .values()
            .filter(|j| j.behavior_id == behavior_id && j.status.is_active())
            .count()
    }

    fn active_jobs_for_producer(&self, producer_id: &str) -> usize {
        self.state
            .jobs
            .values()
            .filter(|j| j.producer_id == producer_id && j.status.is_active())
            .count()
    }

    /// Enqueues a bounded producer job on an opted-in behavior, pinning both the contract
    /// and current profile snapshot BEFORE dispatch.
    ///
    /// Fails closed on unregistered behavior, queue saturation (without dropping committed state),
    /// global capacity cap, or producer quota exhaustion.
    pub fn enqueue_job(
        &mut self,
        behavior_id: BehaviorId,
        producer_id: &str,
        limits_override: Option<JobResourceLimits>,
    ) -> Result<String, SearchError> {
        validate_bounded_ascii_id(producer_id, "producer_id")
            .map_err(SearchError::InvalidProposal)?;
        let reg = self
            .state
            .behaviors
            .get(&behavior_id)
            .ok_or(SearchError::BehaviorNotOptedIn(behavior_id))?
            .clone();

        if self.state.jobs.len() >= self.config.max_total_jobs {
            return Err(SearchError::GlobalCapacityExceeded {
                current_jobs: self.state.jobs.len(),
                max_jobs: self.config.max_total_jobs,
            });
        }

        let current_depth = self.active_depth_for_behavior(behavior_id);
        if current_depth >= reg.queue_config.max_queue_depth {
            self.state.queue_backpressure_rejections =
                self.state.queue_backpressure_rejections.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::QueueSaturated {
                behavior_id,
                current_depth,
                max_depth: reg.queue_config.max_queue_depth,
            });
        }

        let quota = self.config.quota_for(producer_id);
        let prod_active = self.active_jobs_for_producer(producer_id);
        if prod_active >= quota.max_active_jobs {
            self.state.quota_rejections = self.state.quota_rejections.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::QuotaExceeded {
                producer_id: producer_id.to_string(),
                limit: format!("max_active_jobs ({prod_active}/{})", quota.max_active_jobs),
            });
        }

        let acct = self
            .state
            .producer_accounting
            .get(producer_id)
            .cloned()
            .unwrap_or_default();
        if acct.submissions >= quota.max_total_submissions {
            self.state.quota_rejections = self.state.quota_rejections.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::QuotaExceeded {
                producer_id: producer_id.to_string(),
                limit: format!(
                    "max_total_submissions ({}/{})",
                    acct.submissions, quota.max_total_submissions
                ),
            });
        }
        if acct.total_wall_ms >= quota.max_total_wall_ms {
            self.state.quota_rejections = self.state.quota_rejections.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::QuotaExceeded {
                producer_id: producer_id.to_string(),
                limit: format!(
                    "max_total_wall_ms ({}/{})",
                    acct.total_wall_ms, quota.max_total_wall_ms
                ),
            });
        }
        if acct.total_cpu_ms >= quota.max_total_cpu_ms {
            self.state.quota_rejections = self.state.quota_rejections.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::QuotaExceeded {
                producer_id: producer_id.to_string(),
                limit: format!(
                    "max_total_cpu_ms ({}/{})",
                    acct.total_cpu_ms, quota.max_total_cpu_ms
                ),
            });
        }

        let limits = limits_override.unwrap_or(reg.queue_config.default_job_limits);
        limits.validate()?;

        let seq = self.state.next_job_seq;
        self.state.next_job_seq = seq.saturating_add(1);
        let job_id = format!("job-{seq:06}");

        let record = SearchJobRecord {
            job_id: job_id.clone(),
            behavior_id,
            producer_id: producer_id.to_string(),
            pinned_contract: reg.contract,
            pinned_profile: reg.active_profile,
            limits,
            status: JobStatus::Queued,
            cancel_requested: false,
            created_unix_secs: now_unix_secs(),
            admitted_receipt_ids: Vec::new(),
            screen_record_ids: Vec::new(),
            screening_note_warnings: Vec::new(),
            proposal_content_digests: Vec::new(),
            usage: ProducerResourceUsage::default(),
        };

        self.state.jobs.insert(job_id.clone(), record);
        let entry = self
            .state
            .producer_accounting
            .entry(producer_id.to_string())
            .or_default();
        entry.submissions = entry.submissions.saturating_add(1);
        self.store.save_coordinator_state(&self.state)?;
        Ok(job_id)
    }

    pub fn job(&self, job_id: &str) -> Option<&SearchJobRecord> {
        self.state.jobs.get(job_id)
    }

    /// Cancels a queued, retry-pending, or running job cleanly.
    ///
    /// For a currently `Running` job, sets its active [`CancellationToken`] and persists
    /// `cancel_requested = true` so both cooperative completion and abrupt restart resolve
    /// cleanly to `JobStatus::Cancelled`.
    pub fn cancel_job(&mut self, job_id: &str, reason: &str) -> Result<JobStatus, SearchError> {
        let job = self
            .state
            .jobs
            .get_mut(job_id)
            .ok_or_else(|| SearchError::JobNotFound(job_id.to_string()))?;
        if job.status.is_terminal() {
            return Ok(job.status.clone());
        }
        job.cancel_requested = true;
        if let Some(tok) = self.active_tokens.get(job_id) {
            tok.cancel();
        }
        let status = match &job.status {
            JobStatus::Queued | JobStatus::RetryPending { .. } => {
                let attempts_used = job.status.attempts_used();
                let cancelled = JobStatus::Cancelled {
                    attempts_used,
                    reason: reason.to_string(),
                };
                job.status = cancelled.clone();
                let acct = self
                    .state
                    .producer_accounting
                    .entry(job.producer_id.clone())
                    .or_default();
                acct.cancelled_jobs = acct.cancelled_jobs.saturating_add(1);
                cancelled
            }
            JobStatus::Running { .. } => job.status.clone(),
            terminal => terminal.clone(),
        };
        self.store.save_coordinator_state(&self.state)?;
        Ok(status)
    }

    /// Cancels all non-terminal jobs queued or running for `behavior_id`.
    pub fn cancel_behavior(
        &mut self,
        behavior_id: BehaviorId,
        reason: &str,
    ) -> Result<Vec<String>, SearchError> {
        let ids: Vec<String> = self
            .state
            .jobs
            .values()
            .filter(|j| j.behavior_id == behavior_id && !j.status.is_terminal())
            .map(|j| j.job_id.clone())
            .collect();
        for id in &ids {
            let _ = self.cancel_job(id, reason)?;
        }
        Ok(ids)
    }

    /// Evaluates one [`OfflineProposalBundle`] for `job_id`, performing:
    /// 1. Bundle integrity and pinned-contract verification.
    /// 2. Content-addressed deduplication by [`ProposalContentDigest`] (charging bounded dedup
    ///    accounting and NEVER re-invoking `gateway` on replay).
    /// 3. Attribution stripping into [`PureAdmissionRequest`] before calling `gateway.admit`.
    /// 4. Recording unverified rejections in experimental storage and admitted receipt IDs on the job.
    pub fn evaluate_proposal_for_job(
        &mut self,
        job_id: &str,
        bundle: &OfflineProposalBundle,
        gateway: &dyn AdmissionGateway,
    ) -> Result<ProposalDisposition, SearchError> {
        let (behavior_id, producer_id, pinned_contract, profile_digest) = {
            let job = self
                .state
                .jobs
                .get(job_id)
                .ok_or_else(|| SearchError::JobNotFound(job_id.to_string()))?;
            if job.status.is_terminal() || job.cancel_requested {
                return Err(SearchError::InvalidStateTransition {
                    job_id: job_id.to_string(),
                    detail: format!(
                        "cannot evaluate proposal for terminal or cancelled job (cancel_requested={}, status={:?})",
                        job.cancel_requested, job.status
                    ),
                });
            }
            (
                job.behavior_id,
                job.producer_id.clone(),
                job.pinned_contract.clone(),
                job.pinned_profile.snapshot_digest(),
            )
        };

        let content_digest = bundle.validate()?;
        pinned_contract.verify_proposal_matches(&bundle.proposal)?;
        let _ = self.store.stage_proposal_metadata(&bundle.proposal)?;

        // Check content-addressed deduplication index BEFORE invoking AdmissionGateway.
        if self.state.dedup_index.contains_key(&content_digest) {
            let quota = self.config.quota_for(&producer_id);
            let current_replays = self
                .state
                .producer_accounting
                .get(&producer_id)
                .map_or(0, |a| a.dedup_replays);
            if current_replays >= quota.max_dedup_replays {
                self.state.quota_rejections = self.state.quota_rejections.saturating_add(1);
                self.store.save_coordinator_state(&self.state)?;
                return Err(SearchError::QuotaExceeded {
                    producer_id,
                    limit: format!(
                        "max_dedup_replays ({current_replays}/{})",
                        quota.max_dedup_replays
                    ),
                });
            }
            let existing = self.state.dedup_index.get_mut(&content_digest).unwrap();
            existing.replay_count = existing.replay_count.saturating_add(1);
            let replay_count = existing.replay_count;
            let original_outcome = existing.outcome.clone();
            let acct = self
                .state
                .producer_accounting
                .entry(producer_id)
                .or_default();
            acct.dedup_replays = acct.dedup_replays.saturating_add(1);
            acct.proposals_submitted = acct.proposals_submitted.saturating_add(1);
            if let Some(job) = self.state.jobs.get_mut(job_id)
                && !job.proposal_content_digests.contains(&content_digest)
            {
                job.proposal_content_digests.push(content_digest);
            }
            self.store.save_coordinator_state(&self.state)?;
            return Ok(ProposalDisposition::Deduplicated {
                content_digest,
                original_outcome,
                replay_count,
            });
        }

        // Strip all producer/queue/transcript metadata before crossing into Tier 0 admission.
        let pure_req = PureAdmissionRequest::from_bundle(bundle)?;
        let started = Instant::now();
        let outcome = gateway.admit(&pure_req)?;
        let elapsed_us = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);

        let acct = self
            .state
            .producer_accounting
            .entry(producer_id)
            .or_default();
        acct.proposals_submitted = acct.proposals_submitted.saturating_add(1);

        let disposition = match outcome {
            AdmissionOutcome::Admitted(admitted_ref) => {
                let receipt_id = admitted_ref.receipt_id();
                if admitted_ref.behavior_id() != behavior_id
                    || admitted_ref.target_id() != pinned_contract.target_id
                {
                    return Err(SearchError::VerificationFailed {
                        receipt_id: Some(receipt_id),
                        reason: format!(
                            "admitted receipt {receipt_id} does not match pinned contract"
                        ),
                    });
                }
                acct.proposals_admitted = acct.proposals_admitted.saturating_add(1);
                self.state.dedup_index.insert(
                    content_digest,
                    DedupRecord {
                        content_digest,
                        behavior_id,
                        first_job_id: job_id.to_string(),
                        outcome: DedupOutcome::Admitted { receipt_id },
                        replay_count: 0,
                    },
                );
                if let Some(job) = self.state.jobs.get_mut(job_id) {
                    if !job.admitted_receipt_ids.contains(&receipt_id) {
                        job.admitted_receipt_ids.push(receipt_id);
                    }
                    if !job.proposal_content_digests.contains(&content_digest) {
                        job.proposal_content_digests.push(content_digest);
                    }
                }
                ProposalDisposition::AdmittedNew {
                    content_digest,
                    receipt_id,
                }
            }
            AdmissionOutcome::Rejected {
                boundary,
                diagnostic,
            } => {
                acct.proposals_rejected = acct.proposals_rejected.saturating_add(1);
                let screen = UnverifiedScreenRecord::new(
                    content_digest,
                    behavior_id,
                    pinned_contract.target_id,
                    Some(profile_digest),
                    ScreenOutcome::RejectedAtAdmission {
                        boundary,
                        reason: diagnostic.clone(),
                    },
                    ObservedScreenMetrics {
                        elapsed_us,
                        peak_rss_kib: 0,
                        sample_count: 1,
                        estimated_cost: None,
                    },
                    now_unix_secs(),
                );
                self.store.write_screen_record(&screen)?;
                self.state.dedup_index.insert(
                    content_digest,
                    DedupRecord {
                        content_digest,
                        behavior_id,
                        first_job_id: job_id.to_string(),
                        outcome: DedupOutcome::Rejected {
                            boundary,
                            diagnostic: diagnostic.clone(),
                        },
                        replay_count: 0,
                    },
                );
                if let Some(job) = self.state.jobs.get_mut(job_id) {
                    if !job.screen_record_ids.contains(&screen.screen_id) {
                        job.screen_record_ids.push(screen.screen_id);
                    }
                    if !job.proposal_content_digests.contains(&content_digest) {
                        job.proposal_content_digests.push(content_digest);
                    }
                }
                ProposalDisposition::RejectedNew {
                    content_digest,
                    boundary,
                    diagnostic,
                    screen_id: screen.screen_id,
                }
            }
        };

        self.store.save_coordinator_state(&self.state)?;
        Ok(disposition)
    }

    fn check_persistent_producer_resource_quota(
        &mut self,
        producer_id: &str,
    ) -> Result<(), SearchError> {
        let quota = self.config.quota_for(producer_id);
        let acct = self
            .state
            .producer_accounting
            .get(producer_id)
            .cloned()
            .unwrap_or_default();
        if acct.total_wall_ms >= quota.max_total_wall_ms {
            self.state.quota_rejections = self.state.quota_rejections.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::QuotaExceeded {
                producer_id: producer_id.to_string(),
                limit: format!(
                    "max_total_wall_ms ({}/{})",
                    acct.total_wall_ms, quota.max_total_wall_ms
                ),
            });
        }
        if acct.total_cpu_ms >= quota.max_total_cpu_ms {
            self.state.quota_rejections = self.state.quota_rejections.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::QuotaExceeded {
                producer_id: producer_id.to_string(),
                limit: format!(
                    "max_total_cpu_ms ({}/{})",
                    acct.total_cpu_ms, quota.max_total_cpu_ms
                ),
            });
        }
        Ok(())
    }

    fn check_cumulative_job_limits(
        usage: ProducerResourceUsage,
        limits: JobResourceLimits,
    ) -> Option<String> {
        if usage.wall_ms > limits.max_wall_ms {
            Some(format!(
                "cumulative wall_ms {} exceeded limit {}",
                usage.wall_ms, limits.max_wall_ms
            ))
        } else if usage.cpu_ms > limits.max_cpu_ms {
            Some(format!(
                "cumulative cpu_ms {} exceeded limit {}",
                usage.cpu_ms, limits.max_cpu_ms
            ))
        } else if usage.peak_rss_kib > limits.max_peak_rss_kib {
            Some(format!(
                "peak_rss_kib {} exceeded limit {}",
                usage.peak_rss_kib, limits.max_peak_rss_kib
            ))
        } else if usage.proposals_emitted > limits.max_proposals_per_job as u64 {
            Some(format!(
                "cumulative proposals_emitted {} exceeded limit {}",
                usage.proposals_emitted, limits.max_proposals_per_job
            ))
        } else if usage.bytes_emitted > limits.max_proposal_bytes {
            Some(format!(
                "cumulative bytes_emitted {} exceeded limit {}",
                usage.bytes_emitted, limits.max_proposal_bytes
            ))
        } else {
            None
        }
    }

    /// Transitions `job_id` to `Running`, persists state BEFORE invoking the producer, and
    /// returns the pinned [`ProducerJobContext`] and [`CancellationToken`].
    pub fn begin_job_attempt(
        &mut self,
        job_id: &str,
        existing_verified_artifact_digests: BTreeSet<Digest>,
    ) -> Result<(ProducerJobContext, CancellationToken), SearchError> {
        let (producer_id, cancel_requested, status, limits, usage) = {
            let job = self
                .state
                .jobs
                .get(job_id)
                .ok_or_else(|| SearchError::JobNotFound(job_id.to_string()))?;
            (
                job.producer_id.clone(),
                job.cancel_requested,
                job.status.clone(),
                job.limits,
                job.usage,
            )
        };

        if cancel_requested {
            let attempts_used = status.attempts_used();
            if !status.is_terminal() {
                if let Some(job) = self.state.jobs.get_mut(job_id) {
                    job.status = JobStatus::Cancelled {
                        attempts_used,
                        reason: "cancelled before dispatch".into(),
                    };
                }
                let acct = self
                    .state
                    .producer_accounting
                    .entry(producer_id)
                    .or_default();
                acct.cancelled_jobs = acct.cancelled_jobs.saturating_add(1);
                self.store.save_coordinator_state(&self.state)?;
            }
            return Err(SearchError::InvalidStateTransition {
                job_id: job_id.to_string(),
                detail: "job was cancelled before dispatch".into(),
            });
        }
        if !status.is_dispatchable() {
            return Err(SearchError::InvalidStateTransition {
                job_id: job_id.to_string(),
                detail: format!("job is not dispatchable (status={status:?})"),
            });
        }
        let next_attempt = status.attempts_used().saturating_add(1);
        let max_attempts = limits.max_attempts;
        if next_attempt > max_attempts {
            if let Some(job) = self.state.jobs.get_mut(job_id) {
                job.status = JobStatus::Failed {
                    attempts_used: status.attempts_used(),
                    reason: "max_attempts exhausted".into(),
                };
            }
            let acct = self
                .state
                .producer_accounting
                .entry(producer_id)
                .or_default();
            acct.failed_jobs = acct.failed_jobs.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::ResourceLimitExceeded {
                job_id: job_id.to_string(),
                limit: format!("max_attempts ({max_attempts})"),
            });
        }
        if let Some(violation) = Self::check_cumulative_job_limits(usage, limits) {
            if let Some(job) = self.state.jobs.get_mut(job_id) {
                job.status = JobStatus::Failed {
                    attempts_used: status.attempts_used(),
                    reason: violation.clone(),
                };
            }
            let acct = self
                .state
                .producer_accounting
                .entry(producer_id)
                .or_default();
            acct.failed_jobs = acct.failed_jobs.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Err(SearchError::ResourceLimitExceeded {
                job_id: job_id.to_string(),
                limit: violation,
            });
        }

        // Re-check persistent producer resource quotas BEFORE transitioning to Running.
        self.check_persistent_producer_resource_quota(&producer_id)?;

        let job = self
            .state
            .jobs
            .get_mut(job_id)
            .ok_or_else(|| SearchError::JobNotFound(job_id.to_string()))?;
        job.status = JobStatus::Running {
            attempt: next_attempt,
            started_unix_secs: now_unix_secs(),
        };
        let ctx = ProducerJobContext {
            job_id: job.job_id.clone(),
            producer_id: job.producer_id.clone(),
            attempt: next_attempt,
            contract: job.pinned_contract.clone(),
            profile: job.pinned_profile.clone(),
            limits: job.limits,
            existing_verified_artifact_digests,
        };
        let token = CancellationToken::new();
        self.active_tokens.insert(job_id.to_string(), token.clone());
        self.store.save_coordinator_state(&self.state)?;
        Ok((ctx, token))
    }

    /// Reconciles the [`ProducerOutcome`] of a running job attempt, enforcing resource limits,
    /// charging measured + reported worker resources, deduplicating & admitting proposals, and
    /// persisting durable state.
    pub fn finish_job_attempt(
        &mut self,
        job_id: &str,
        measured_wall_ms: u64,
        outcome: ProducerOutcome,
        gateway: &dyn AdmissionGateway,
    ) -> Result<JobStatus, SearchError> {
        let token_cancelled = self
            .active_tokens
            .remove(job_id)
            .is_some_and(|t| t.is_cancelled());

        let (attempt, producer_id, behavior_id, target_id, profile_digest, limits, cancel_req) = {
            let job = self
                .state
                .jobs
                .get(job_id)
                .ok_or_else(|| SearchError::JobNotFound(job_id.to_string()))?;
            let attempt = match job.status {
                JobStatus::Running { attempt, .. } => attempt,
                ref other => {
                    return Err(SearchError::InvalidStateTransition {
                        job_id: job_id.to_string(),
                        detail: format!("expected Running job, found {other:?}"),
                    });
                }
            };
            (
                attempt,
                job.producer_id.clone(),
                job.behavior_id,
                job.pinned_contract.target_id,
                job.pinned_profile.snapshot_digest(),
                job.limits,
                job.cancel_requested || token_cancelled,
            )
        };

        let raw_usage = match &outcome {
            ProducerOutcome::Produced { usage, .. }
            | ProducerOutcome::NoCandidateFound { usage, .. }
            | ProducerOutcome::Cancelled { usage }
            | ProducerOutcome::Failed { usage, .. } => *usage,
        };
        // Untrusted producers cannot under-report wall time, proposal count, or emitted bytes.
        let (actual_proposals_emitted, actual_bytes_emitted) = match &outcome {
            ProducerOutcome::Produced { bundles, .. } => (
                bundles.len() as u64,
                bundles
                    .iter()
                    .fold(0u64, |acc, b| acc.saturating_add(b.total_payload_bytes())),
            ),
            _ => (0, 0),
        };
        let effective_wall_ms = raw_usage.wall_ms.max(measured_wall_ms);
        let effective_proposals = raw_usage.proposals_emitted.max(actual_proposals_emitted);
        let effective_bytes = raw_usage.bytes_emitted.max(actual_bytes_emitted);

        // Charge worker resource usage unconditionally (even on cancellation or failure!).
        let cumulative_usage = {
            let job = self.state.jobs.get_mut(job_id).unwrap();
            job.usage.wall_ms = job.usage.wall_ms.saturating_add(effective_wall_ms);
            job.usage.cpu_ms = job.usage.cpu_ms.saturating_add(raw_usage.cpu_ms);
            job.usage.peak_rss_kib = job.usage.peak_rss_kib.max(raw_usage.peak_rss_kib);
            job.usage.proposals_emitted = job
                .usage
                .proposals_emitted
                .saturating_add(effective_proposals);
            job.usage.bytes_emitted = job.usage.bytes_emitted.saturating_add(effective_bytes);
            let snapshot = job.usage;

            let acct = self
                .state
                .producer_accounting
                .entry(producer_id.clone())
                .or_default();
            acct.total_wall_ms = acct.total_wall_ms.saturating_add(effective_wall_ms);
            acct.total_cpu_ms = acct.total_cpu_ms.saturating_add(raw_usage.cpu_ms);
            acct.max_peak_rss_kib = acct.max_peak_rss_kib.max(raw_usage.peak_rss_kib);
            acct.total_bytes_emitted = acct.total_bytes_emitted.saturating_add(effective_bytes);
            snapshot
        };

        // Handle cancellation FIRST — before persisting any untrusted screening_notes!
        if cancel_req || matches!(outcome, ProducerOutcome::Cancelled { .. }) {
            let status = JobStatus::Cancelled {
                attempts_used: attempt,
                reason: "cancelled mid-flight".into(),
            };
            if let Some(job) = self.state.jobs.get_mut(job_id) {
                job.cancel_requested = true;
                job.status = status.clone();
            }
            let acct = self
                .state
                .producer_accounting
                .entry(producer_id)
                .or_default();
            acct.cancelled_jobs = acct.cancelled_jobs.saturating_add(1);
            self.store.save_coordinator_state(&self.state)?;
            return Ok(status);
        }

        // Enforce cumulative per-job hard resource ceilings SECOND — before persisting any
        // untrusted screening_notes or admitting any proposal.
        if let Some(reason) = Self::check_cumulative_job_limits(cumulative_usage, limits) {
            let screen = UnverifiedScreenRecord::new(
                ProposalContentDigest::new(Digest::from_bytes([0u8; 32])),
                behavior_id,
                target_id,
                Some(profile_digest),
                ScreenOutcome::ResourceLimitExceeded {
                    reason: reason.clone(),
                },
                ObservedScreenMetrics {
                    elapsed_us: effective_wall_ms.saturating_mul(1000),
                    peak_rss_kib: raw_usage.peak_rss_kib,
                    sample_count: 1,
                    estimated_cost: None,
                },
                now_unix_secs(),
            );
            let mut io_propagate: Option<SearchError> = None;
            match self.store.write_screen_record(&screen) {
                Ok(_) => {
                    if let Some(job) = self.state.jobs.get_mut(job_id)
                        && !job.screen_record_ids.contains(&screen.screen_id)
                    {
                        job.screen_record_ids.push(screen.screen_id);
                    }
                }
                Err(SearchError::GlobalCapacityExceeded {
                    current_jobs,
                    max_jobs,
                }) => {
                    if let Some(job) = self.state.jobs.get_mut(job_id)
                        && job.screening_note_warnings.len() < MAX_JOB_SCREENING_WARNINGS
                    {
                        job.screening_note_warnings.push(format!(
                            "resource-limit diagnostic screen dropped: store capacity {current_jobs}/{max_jobs}"
                        ));
                    }
                }
                Err(e) => {
                    io_propagate = Some(e);
                }
            }
            let status = JobStatus::Failed {
                attempts_used: attempt,
                reason,
            };
            if let Some(job) = self.state.jobs.get_mut(job_id) {
                job.status = status.clone();
            }
            let acct = self
                .state
                .producer_accounting
                .entry(producer_id)
                .or_default();
            acct.failed_jobs = acct.failed_jobs.saturating_add(1);
            let save_res = self.store.save_coordinator_state(&self.state);
            if let Some(err) = io_propagate {
                return Err(err);
            }
            save_res?;
            return Ok(status);
        }

        // Validate and persist untrusted Tier 3 screening_notes outside .cas/, enforcing
        // behavior/target pinning, per-job cap, and digest integrity. NEVER return early on
        // note validation/capacity errors before reconciling and persisting terminal job state!
        let notes = match &outcome {
            ProducerOutcome::Produced {
                screening_notes, ..
            }
            | ProducerOutcome::NoCandidateFound {
                screening_notes, ..
            } => screening_notes.as_slice(),
            _ => &[],
        };
        if !notes.is_empty() {
            let mut accepted_notes = self
                .state
                .jobs
                .get(job_id)
                .map_or(0, |j| j.screen_record_ids.len());
            let mut rejected_note_count = 0usize;
            let mut first_rejection_reason: Option<String> = None;

            for (idx, note) in notes.iter().enumerate() {
                if accepted_notes >= MAX_SCREENING_NOTES_PER_JOB {
                    rejected_note_count += notes.len().saturating_sub(idx);
                    if first_rejection_reason.is_none() {
                        first_rejection_reason = Some(format!(
                            "screening_notes exceeded per-job cap ({MAX_SCREENING_NOTES_PER_JOB})"
                        ));
                    }
                    break;
                }
                if note.behavior_id != behavior_id {
                    rejected_note_count += 1;
                    if first_rejection_reason.is_none() {
                        first_rejection_reason = Some(format!(
                            "untrusted screening note behavior_id {} != pinned behavior_id {behavior_id}",
                            note.behavior_id
                        ));
                    }
                    continue;
                }
                if note.target_id != target_id {
                    rejected_note_count += 1;
                    if first_rejection_reason.is_none() {
                        first_rejection_reason = Some(format!(
                            "untrusted screening note target_id {} != pinned target_id {target_id}",
                            note.target_id
                        ));
                    }
                    continue;
                }
                match self.store.write_screen_record(note) {
                    Ok(_) => {
                        if let Some(job) = self.state.jobs.get_mut(job_id)
                            && !job.screen_record_ids.contains(&note.screen_id)
                        {
                            job.screen_record_ids.push(note.screen_id);
                            accepted_notes += 1;
                        }
                    }
                    Err(SearchError::CorruptExperimentalState(msg)) => {
                        rejected_note_count += 1;
                        if first_rejection_reason.is_none() {
                            first_rejection_reason = Some(format!(
                                "untrusted screening note rejected (integrity): {msg}"
                            ));
                        }
                    }
                    Err(SearchError::GlobalCapacityExceeded {
                        current_jobs,
                        max_jobs,
                    }) => {
                        rejected_note_count += notes.len().saturating_sub(idx);
                        if first_rejection_reason.is_none() {
                            first_rejection_reason = Some(format!(
                                "untrusted screening note dropped: store screen capacity {current_jobs}/{max_jobs}"
                            ));
                        }
                        break;
                    }
                    Err(other) => {
                        rejected_note_count += notes.len().saturating_sub(idx);
                        if first_rejection_reason.is_none() {
                            first_rejection_reason = Some(format!(
                                "untrusted screening note persistence warning: {other}"
                            ));
                        }
                        break;
                    }
                }
            }

            if rejected_note_count > 0 {
                let warning_reason = format!(
                    "rejected/dropped {rejected_note_count} untrusted screening note(s): {}",
                    first_rejection_reason
                        .unwrap_or_else(|| "validation or capacity error".to_string())
                );
                if let Some(job) = self.state.jobs.get_mut(job_id)
                    && job.screening_note_warnings.len() < MAX_JOB_SCREENING_WARNINGS
                {
                    job.screening_note_warnings.push(warning_reason.clone());
                }
                let warning_screen = UnverifiedScreenRecord::new(
                    ProposalContentDigest::new(Digest::from_bytes([0u8; 32])),
                    behavior_id,
                    target_id,
                    Some(profile_digest),
                    ScreenOutcome::FailedHeuristicScreen {
                        reason: warning_reason,
                    },
                    ObservedScreenMetrics::default(),
                    now_unix_secs(),
                );
                if self.store.write_screen_record(&warning_screen).is_ok()
                    && let Some(job) = self.state.jobs.get_mut(job_id)
                    && !job.screen_record_ids.contains(&warning_screen.screen_id)
                {
                    job.screen_record_ids.push(warning_screen.screen_id);
                }
            }
        }

        let mut propagate_err: Option<SearchError> = None;
        let final_status = match outcome {
            ProducerOutcome::Produced { bundles, .. } => {
                let mut accepted = 0usize;
                let mut deduped = 0usize;
                let mut fatal_err: Option<String> = None;
                for bundle in &bundles {
                    match self.evaluate_proposal_for_job(job_id, bundle, gateway) {
                        Ok(ProposalDisposition::AdmittedNew { .. }) => accepted += 1,
                        Ok(ProposalDisposition::Deduplicated { .. }) => deduped += 1,
                        Ok(ProposalDisposition::RejectedNew { .. }) => {}
                        Err(e @ SearchError::InvalidProposal(_))
                        | Err(e @ SearchError::ContractMismatch(_)) => {
                            let acct = self
                                .state
                                .producer_accounting
                                .entry(producer_id.clone())
                                .or_default();
                            acct.proposals_submitted = acct.proposals_submitted.saturating_add(1);
                            acct.proposals_rejected = acct.proposals_rejected.saturating_add(1);
                            // Record malformed/mismatched proposal strictly as unverified screen.
                            let screen = UnverifiedScreenRecord::new(
                                ProposalContentDigest::new(Digest::from_bytes([0u8; 32])),
                                behavior_id,
                                target_id,
                                Some(profile_digest),
                                ScreenOutcome::MalformedProposal {
                                    reason: e.to_string(),
                                },
                                ObservedScreenMetrics::default(),
                                now_unix_secs(),
                            );
                            match self.store.write_screen_record(&screen) {
                                Ok(_) => {
                                    if let Some(job) = self.state.jobs.get_mut(job_id)
                                        && !job.screen_record_ids.contains(&screen.screen_id)
                                    {
                                        job.screen_record_ids.push(screen.screen_id);
                                    }
                                }
                                Err(cap @ SearchError::GlobalCapacityExceeded { .. }) => {
                                    fatal_err = Some(cap.to_string());
                                    break;
                                }
                                Err(io_err) => {
                                    fatal_err = Some(io_err.to_string());
                                    propagate_err = Some(io_err);
                                    break;
                                }
                            }
                        }
                        Err(e @ SearchError::QuotaExceeded { .. })
                        | Err(e @ SearchError::AdmissionGatewayFailed(_))
                        | Err(e @ SearchError::VerificationFailed { .. })
                        | Err(e @ SearchError::GlobalCapacityExceeded { .. }) => {
                            fatal_err = Some(e.to_string());
                            break;
                        }
                        Err(e) => {
                            // StorageIo, CasPathOverlap, CorruptExperimentalState, etc.:
                            // transition job to Failed (never strand in Running!) and propagate.
                            fatal_err = Some(e.to_string());
                            propagate_err = Some(e);
                            break;
                        }
                    }
                }
                if let Some(reason) = fatal_err {
                    let acct = self
                        .state
                        .producer_accounting
                        .entry(producer_id)
                        .or_default();
                    acct.failed_jobs = acct.failed_jobs.saturating_add(1);
                    JobStatus::Failed {
                        attempts_used: attempt,
                        reason,
                    }
                } else {
                    let acct = self
                        .state
                        .producer_accounting
                        .entry(producer_id)
                        .or_default();
                    acct.completed_jobs = acct.completed_jobs.saturating_add(1);
                    JobStatus::Completed {
                        attempts_used: attempt,
                        proposals_accepted: accepted,
                        proposals_deduplicated: deduped,
                    }
                }
            }
            ProducerOutcome::NoCandidateFound { .. } => {
                let acct = self
                    .state
                    .producer_accounting
                    .entry(producer_id)
                    .or_default();
                acct.completed_jobs = acct.completed_jobs.saturating_add(1);
                JobStatus::Completed {
                    attempts_used: attempt,
                    proposals_accepted: 0,
                    proposals_deduplicated: 0,
                }
            }
            ProducerOutcome::Failed {
                retryable, reason, ..
            } => {
                let acct = self
                    .state
                    .producer_accounting
                    .entry(producer_id)
                    .or_default();
                if retryable && attempt < limits.max_attempts {
                    acct.retries = acct.retries.saturating_add(1);
                    JobStatus::RetryPending {
                        attempts_used: attempt,
                        last_error: reason,
                    }
                } else {
                    acct.failed_jobs = acct.failed_jobs.saturating_add(1);
                    JobStatus::Failed {
                        attempts_used: attempt,
                        reason,
                    }
                }
            }
            ProducerOutcome::Cancelled { .. } => unreachable!("handled above"),
        };

        if let Some(job) = self.state.jobs.get_mut(job_id) {
            job.status = final_status.clone();
        }
        let save_res = self.store.save_coordinator_state(&self.state);
        if let Some(err) = propagate_err {
            return Err(err);
        }
        save_res?;
        Ok(final_status)
    }

    /// Executes one queued or retry-pending job synchronously using `producer` and `gateway`.
    pub fn execute_job(
        &mut self,
        job_id: &str,
        producer: &dyn ProducerAdapter,
        gateway: &dyn AdmissionGateway,
        existing_verified_artifact_digests: BTreeSet<Digest>,
    ) -> Result<JobStatus, SearchError> {
        let expected_producer_id = self
            .state
            .jobs
            .get(job_id)
            .ok_or_else(|| SearchError::JobNotFound(job_id.to_string()))?
            .producer_id
            .clone();
        if producer.producer_id() != expected_producer_id {
            return Err(SearchError::ProducerNotFound(format!(
                "job '{job_id}' bound to producer '{expected_producer_id}', got '{}'",
                producer.producer_id()
            )));
        }
        let (ctx, token) = self.begin_job_attempt(job_id, existing_verified_artifact_digests)?;
        let started = Instant::now();
        let outcome = producer.run_job(&ctx, &token);
        let measured_wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        self.finish_job_attempt(job_id, measured_wall_ms, outcome, gateway)
    }

    /// Dispatches the next queued or retry-pending job for `behavior_id` in deterministic FIFO
    /// (`job_id`) order. Returns `Ok(None)` when no dispatchable jobs remain.
    pub fn dispatch_next_for_behavior(
        &mut self,
        behavior_id: BehaviorId,
        producers: &BTreeMap<String, Arc<dyn ProducerAdapter>>,
        gateway: &dyn AdmissionGateway,
        existing_verified_artifact_digests: BTreeSet<Digest>,
    ) -> Result<Option<(String, JobStatus)>, SearchError> {
        if !self.state.behaviors.contains_key(&behavior_id) {
            return Err(SearchError::BehaviorNotOptedIn(behavior_id));
        }
        let next = self
            .state
            .jobs
            .values()
            .find(|j| j.behavior_id == behavior_id && j.status.is_dispatchable())
            .map(|j| (j.job_id.clone(), j.producer_id.clone()));
        let Some((job_id, producer_id)) = next else {
            return Ok(None);
        };
        let producer = producers
            .get(&producer_id)
            .ok_or_else(|| SearchError::ProducerNotFound(producer_id.clone()))?
            .clone();
        let status = self.execute_job(
            &job_id,
            producer.as_ref(),
            gateway,
            existing_verified_artifact_digests,
        )?;
        Ok(Some((job_id, status)))
    }

    /// Runs a bounded concurrent batch of dispatchable jobs across up to
    /// `min(config.max_concurrent_workers, behavior.max_concurrent_workers)` worker threads.
    ///
    /// Persists `Running` state BEFORE launching threads so an abrupt drop/restart recovers
    /// any interrupted jobs cleanly, and registers every worker's [`CancellationToken`] into
    /// `cancel_handle` for live mid-flight cancellation.
    pub fn run_concurrent_batch(
        &mut self,
        job_ids: &[String],
        producers: &BTreeMap<String, Arc<dyn ProducerAdapter>>,
        gateway: &dyn AdmissionGateway,
        existing_verified_artifact_digests: &BTreeSet<Digest>,
        cancel_handle: &ConcurrentCancelHandle,
    ) -> Result<Vec<(String, JobStatus)>, SearchError> {
        // Pre-validate every job_id up front (uniqueness, existence, dispatchability, registered
        // producer identity match) so a malformed batch never leaves any job half-transitioned to Running.
        let mut seen_ids = BTreeSet::new();
        for job_id in job_ids {
            if !seen_ids.insert(job_id.clone()) {
                return Err(SearchError::InvalidStateTransition {
                    job_id: job_id.clone(),
                    detail: "duplicate job_id in concurrent batch".into(),
                });
            }
            let job = self
                .state
                .jobs
                .get(job_id)
                .ok_or_else(|| SearchError::JobNotFound(job_id.clone()))?;
            if job.cancel_requested || !job.status.is_dispatchable() {
                return Err(SearchError::InvalidStateTransition {
                    job_id: job_id.clone(),
                    detail: format!(
                        "job is not dispatchable (cancel_requested={}, status={:?})",
                        job.cancel_requested, job.status
                    ),
                });
            }
        }
        for job_id in job_ids {
            let expected_producer_id = self
                .state
                .jobs
                .get(job_id)
                .ok_or_else(|| SearchError::JobNotFound(job_id.clone()))?
                .producer_id
                .clone();
            let producer = producers
                .get(&expected_producer_id)
                .ok_or_else(|| SearchError::ProducerNotFound(expected_producer_id.clone()))?;
            if producer.producer_id() != expected_producer_id {
                return Err(SearchError::ProducerNotFound(format!(
                    "job '{job_id}' bound to producer '{expected_producer_id}', got '{}'",
                    producer.producer_id()
                )));
            }
        }

        let mut results = Vec::new();
        let global_cap = self.config.max_concurrent_workers.max(1);
        let mut remaining: Vec<String> = job_ids.to_vec();

        while !remaining.is_empty() {
            // Form the next bounded wave respecting BOTH global and per-behavior concurrency caps.
            let mut wave = Vec::new();
            let mut deferred = Vec::new();
            let mut per_behavior_counts: BTreeMap<BehaviorId, usize> = BTreeMap::new();

            for job_id in remaining {
                let bid = self
                    .state
                    .jobs
                    .get(&job_id)
                    .ok_or_else(|| SearchError::JobNotFound(job_id.clone()))?
                    .behavior_id;
                let beh_cap = self
                    .state
                    .behaviors
                    .get(&bid)
                    .map_or(1, |r| r.queue_config.max_concurrent_workers.max(1));
                let cur_beh = per_behavior_counts.get(&bid).copied().unwrap_or(0);
                if wave.len() < global_cap && cur_beh < beh_cap {
                    per_behavior_counts.insert(bid, cur_beh + 1);
                    wave.push(job_id);
                } else {
                    deferred.push(job_id);
                }
            }
            remaining = deferred;

            // Pre-check wave eligibility and persistent quotas before transitioning ANY job in
            // this wave to Running so a quota/limit error on job k never strands jobs 0..k-1.
            for job_id in &wave {
                let (producer_id, cancel_requested, status, limits, usage) = {
                    let job = self
                        .state
                        .jobs
                        .get(job_id)
                        .ok_or_else(|| SearchError::JobNotFound(job_id.clone()))?;
                    (
                        job.producer_id.clone(),
                        job.cancel_requested,
                        job.status.clone(),
                        job.limits,
                        job.usage,
                    )
                };
                if cancel_requested || !status.is_dispatchable() {
                    return Err(SearchError::InvalidStateTransition {
                        job_id: job_id.clone(),
                        detail: format!(
                            "job is not dispatchable (cancel_requested={cancel_requested}, status={status:?})"
                        ),
                    });
                }
                if status.attempts_used().saturating_add(1) > limits.max_attempts {
                    return Err(SearchError::ResourceLimitExceeded {
                        job_id: job_id.clone(),
                        limit: format!("max_attempts ({})", limits.max_attempts),
                    });
                }
                if let Some(violation) = Self::check_cumulative_job_limits(usage, limits) {
                    return Err(SearchError::ResourceLimitExceeded {
                        job_id: job_id.clone(),
                        limit: violation,
                    });
                }
                self.check_persistent_producer_resource_quota(&producer_id)?;
            }

            let mut launched: Vec<(
                String,
                ProducerJobContext,
                CancellationToken,
                Arc<dyn ProducerAdapter>,
            )> = Vec::new();

            for job_id in &wave {
                let producer_id = self
                    .state
                    .jobs
                    .get(job_id)
                    .ok_or_else(|| SearchError::JobNotFound(job_id.clone()))?
                    .producer_id
                    .clone();
                let producer = producers
                    .get(&producer_id)
                    .ok_or_else(|| SearchError::ProducerNotFound(producer_id.clone()))?
                    .clone();
                let (ctx, token) =
                    self.begin_job_attempt(job_id, existing_verified_artifact_digests.clone())?;
                cancel_handle.register(job_id, token.clone());
                launched.push((job_id.clone(), ctx, token, producer));
            }

            // Keep `(jid, started, handle)` outside the spawned closure so a panicking Tier 3
            // worker STILL reconciles through `finish_job_attempt`, releasing `active_tokens`,
            // freeing queue/quota slots, persisting terminal Failed status, and returning its outcome.
            let outcomes: Vec<(String, u64, ProducerOutcome)> = thread::scope(|s| {
                let handles: Vec<_> = launched
                    .into_iter()
                    .map(|(jid, ctx, tok, prod)| {
                        let started = Instant::now();
                        let handle = s.spawn(move || {
                            let t0 = Instant::now();
                            let out = prod.run_job(&ctx, &tok);
                            let wall_ms =
                                u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);
                            (wall_ms, out)
                        });
                        (jid, started, handle)
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|(jid, started, handle)| match handle.join() {
                        Ok((wall_ms, out)) => (jid, wall_ms, out),
                        Err(panic_payload) => {
                            let elapsed_ms =
                                u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
                            let detail = if let Some(msg) = panic_payload.downcast_ref::<&str>() {
                                format!("worker thread panicked: {msg}")
                            } else if let Some(msg) = panic_payload.downcast_ref::<String>() {
                                format!("worker thread panicked: {msg}")
                            } else {
                                "worker thread panicked".to_string()
                            };
                            (
                                jid,
                                elapsed_ms,
                                ProducerOutcome::Failed {
                                    retryable: false,
                                    reason: detail,
                                    usage: ProducerResourceUsage::default(),
                                },
                            )
                        }
                    })
                    .collect()
            });

            let mut first_err: Option<SearchError> = None;
            for (jid, wall_ms, outcome) in outcomes {
                cancel_handle.unregister(&jid);
                match self.finish_job_attempt(&jid, wall_ms, outcome, gateway) {
                    Ok(st) => results.push((jid, st)),
                    Err(e) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                    }
                }
            }
            if let Some(err) = first_err {
                return Err(err);
            }
        }

        Ok(results)
    }

    /// Computes exact queueing, dedup, cancellation, retry, and worker resource metrics.
    pub fn metrics(&self) -> CoordinatorMetrics {
        let mut active_jobs = 0usize;
        let mut completed_jobs = 0usize;
        let mut cancelled_jobs = 0usize;
        let mut failed_jobs = 0usize;

        for job in self.state.jobs.values() {
            match job.status {
                JobStatus::Queued | JobStatus::Running { .. } | JobStatus::RetryPending { .. } => {
                    active_jobs += 1;
                }
                JobStatus::Completed { .. } => completed_jobs += 1,
                JobStatus::Cancelled { .. } => cancelled_jobs += 1,
                JobStatus::Failed { .. } => failed_jobs += 1,
            }
        }

        let mut per_behavior = Vec::with_capacity(self.state.behaviors.len());
        for (bid, reg) in &self.state.behaviors {
            let mut m = BehaviorQueueMetrics {
                behavior_id: *bid,
                max_queue_depth: reg.queue_config.max_queue_depth,
                queued: 0,
                running: 0,
                retry_pending: 0,
                completed: 0,
                cancelled: 0,
                failed: 0,
            };
            for job in self.state.jobs.values().filter(|j| j.behavior_id == *bid) {
                match job.status {
                    JobStatus::Queued => m.queued += 1,
                    JobStatus::Running { .. } => m.running += 1,
                    JobStatus::RetryPending { .. } => m.retry_pending += 1,
                    JobStatus::Completed { .. } => m.completed += 1,
                    JobStatus::Cancelled { .. } => m.cancelled += 1,
                    JobStatus::Failed { .. } => m.failed += 1,
                }
            }
            per_behavior.push(m);
        }

        let mut total_worker_wall_ms = 0u64;
        let mut total_worker_cpu_ms = 0u64;
        let mut max_worker_peak_rss_kib = 0u64;
        let mut total_bytes_emitted = 0u64;
        let mut dedup_replays = 0u64;
        for acct in self.state.producer_accounting.values() {
            total_worker_wall_ms = total_worker_wall_ms.saturating_add(acct.total_wall_ms);
            total_worker_cpu_ms = total_worker_cpu_ms.saturating_add(acct.total_cpu_ms);
            max_worker_peak_rss_kib = max_worker_peak_rss_kib.max(acct.max_peak_rss_kib);
            total_bytes_emitted = total_bytes_emitted.saturating_add(acct.total_bytes_emitted);
            dedup_replays = dedup_replays.saturating_add(acct.dedup_replays);
        }

        CoordinatorMetrics {
            registered_behaviors: self.state.behaviors.len(),
            total_jobs: self.state.jobs.len(),
            active_jobs,
            completed_jobs,
            cancelled_jobs,
            failed_jobs,
            unique_proposals_evaluated: self.state.dedup_index.len(),
            dedup_replays,
            queue_backpressure_rejections: self.state.queue_backpressure_rejections,
            quota_rejections: self.state.quota_rejections,
            restart_recoveries: self.state.restart_recoveries,
            total_worker_wall_ms,
            total_worker_cpu_ms,
            max_worker_peak_rss_kib,
            total_bytes_emitted,
            per_behavior,
            per_producer: self.state.producer_accounting.clone(),
        }
    }
}
