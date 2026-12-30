//! Tier 2A private fleet mining coordinator, expiring disjoint search-range leases,
//! pre-work anti-DoS gate, out-of-CAS quarantine, isolated worker client, and
//! independent installation local verification (`AU-M4`, Design Contract G).
//!
//! Strictly excluded from `CoreKernelId` and `RuntimeId`:
//! - Coordinator authority is strictly limited to scheduling disjoint expiring ranges,
//!   bounding credit reservations, and deduplicating discoveries by content digest.
//! - Coordinator holds ZERO `.cas/` write authority, ZERO activation rights, ZERO
//!   installation rights, and ZERO grant-widening authority.
//! - Each independent installation validates scope, generation, input privacy, target,
//!   local budget, and actual 6/6 sandboxed receipts locally against its own `.cas/`
//!   without sharing writable stores, production profiles, or host credentials.

pub mod anti_dos;
pub mod coordinator;
pub mod lease;
pub mod worker_client;

pub use anti_dos::{
    ANTI_DOS_POLICY_DOMAIN, AntiDosConfig, AntiDosGate, AntiDosMetricsSnapshot,
    MAX_QUARANTINE_FILES_DEFAULT, MAX_RAW_JSON_ELEMENTS, OwnerQuotaSnapshot,
    PreWorkProposalEnvelope, ProposalComplexityMetrics, QUARANTINE_MANIFEST_TYPE, QuarantineConfig,
    QuarantineReceipt, QuarantineStore, QuotaChargeRecord, WorkerQuotaSnapshot,
    inspect_json_complexity, precheck_raw_json_bounds, precheck_raw_json_bounds_with_elements,
};
pub use coordinator::{
    COORDINATOR_STATE_SCHEMA_KIND as FLEET_COORDINATOR_STATE_SCHEMA_KIND,
    COORDINATOR_STATE_SCHEMA_VERSION as FLEET_COORDINATOR_STATE_SCHEMA_VERSION,
    DEFAULT_BODY_READ_DEADLINE_MS, DEFAULT_PRE_AUTH_DEADLINE_MS, FLEET_WIRE_MAGIC,
    FleetCoordinatorConfig, FleetCoordinatorMetrics, FleetCoordinatorStore, FleetDedupEntry,
    FleetGlobalAllowance, FleetProposalSubmission, FleetResultVerdict, FleetRpcErrorResponse,
    FleetStatusSnapshot, FleetTcpServer, FleetTcpServerHandle, LeaseIssueRequest,
    MAX_PER_WORKER_TCP_CONNECTIONS, MAX_UNAUTHENTICATED_TCP_CONNECTIONS,
    PersistedFleetCoordinatorState, PrivateFleetCoordinator, ReconcileSummary,
    RegisteredWorkerCredential, WFL1_AUTH_MAC_DOMAIN, WFL1_MAX_CLOCK_SKEW_SECS,
    compute_wfl1_request_mac, derive_worker_credential_digest,
};
pub use lease::{
    CreditReservation, LeaseLifecycle, LeaseRecord, LeaseScope, MAX_LEASE_RANGE_SPAN,
    MAX_LEASE_TTL_SECS, NewLeaseParams, ProfileExportMode, RangePartitionKey, RangePartitioner,
    SCOPE_DIGEST_DOMAIN, SEARCH_RANGE_LEASE_DOMAIN, SEARCH_RANGE_LEASE_SCHEMA_KIND,
    SEARCH_RANGE_LEASE_SCHEMA_VERSION, SearchRangeLease,
};
pub use worker_client::{
    FleetDiscoveryRecord, FleetLoopbackTimingReport, IndependentInstallation,
    InstallationActivePin, InstallationPolicy, IsolatedWorkerNode, LOOPBACK_TIMING_SCOPE_LABEL,
    LocalServingReceipt, LocalVerificationReport, ProfileExportPolicy, ProfilePrivacyGuard,
    WORKER_STORE_SCHEMA_KIND, WORKER_STORE_SCHEMA_VERSION, WorkerExecutionSummary,
    WorkerLocalSpendConfig, WorkerLocalSpendState, WorkerLocalStore, WorkerNodeConfig,
    WorkerTcpClient, check_rpc_ok,
};

use std::fmt;

use wrela_admit::json::JsonValue;
use wrela_admit::sha256::Digest;

use crate::search::SearchError;

pub const MAX_FLEET_ID_LEN: usize = 128;

/// First boundary that rejected an invalid, stale, hostile, or unauthorized fleet operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FleetRejectionBoundary {
    LeaseFormat,
    LeaseOverlap,
    LeaseExpired,
    FencingEpochStale,
    CreditAllowanceExhausted,
    PreWorkRateLimit,
    PreWorkPayloadLimit,
    PreWorkComplexityLimit,
    QuarantineIsolation,
    DuplicateResult,
    CoordinatorAuthorityViolation,
    ProfilePrivacyViolation,
    LocalScopeMismatch,
    LocalReceiptVerification,
    LocalSpendLimitExceeded,
    AuthenticationFailed,
    TransportFraming,
    StorageIntegrity,
}

impl FleetRejectionBoundary {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LeaseFormat => "lease_format",
            Self::LeaseOverlap => "lease_overlap",
            Self::LeaseExpired => "lease_expired",
            Self::FencingEpochStale => "fencing_epoch_stale",
            Self::CreditAllowanceExhausted => "credit_allowance_exhausted",
            Self::PreWorkRateLimit => "pre_work_rate_limit",
            Self::PreWorkPayloadLimit => "pre_work_payload_limit",
            Self::PreWorkComplexityLimit => "pre_work_complexity_limit",
            Self::QuarantineIsolation => "quarantine_isolation",
            Self::DuplicateResult => "duplicate_result",
            Self::CoordinatorAuthorityViolation => "coordinator_authority_violation",
            Self::ProfilePrivacyViolation => "profile_privacy_violation",
            Self::LocalScopeMismatch => "local_scope_mismatch",
            Self::LocalReceiptVerification => "local_receipt_verification",
            Self::LocalSpendLimitExceeded => "local_spend_limit_exceeded",
            Self::AuthenticationFailed => "authentication_failed",
            Self::TransportFraming => "transport_framing",
            Self::StorageIntegrity => "storage_integrity",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "lease_format" => Ok(Self::LeaseFormat),
            "lease_overlap" => Ok(Self::LeaseOverlap),
            "lease_expired" => Ok(Self::LeaseExpired),
            "fencing_epoch_stale" => Ok(Self::FencingEpochStale),
            "credit_allowance_exhausted" => Ok(Self::CreditAllowanceExhausted),
            "pre_work_rate_limit" => Ok(Self::PreWorkRateLimit),
            "pre_work_payload_limit" => Ok(Self::PreWorkPayloadLimit),
            "pre_work_complexity_limit" => Ok(Self::PreWorkComplexityLimit),
            "quarantine_isolation" => Ok(Self::QuarantineIsolation),
            "duplicate_result" => Ok(Self::DuplicateResult),
            "coordinator_authority_violation" => Ok(Self::CoordinatorAuthorityViolation),
            "profile_privacy_violation" => Ok(Self::ProfilePrivacyViolation),
            "local_scope_mismatch" => Ok(Self::LocalScopeMismatch),
            "local_receipt_verification" => Ok(Self::LocalReceiptVerification),
            "local_spend_limit_exceeded" => Ok(Self::LocalSpendLimitExceeded),
            "authentication_failed" => Ok(Self::AuthenticationFailed),
            "transport_framing" => Ok(Self::TransportFraming),
            "storage_integrity" => Ok(Self::StorageIntegrity),
            other => Err(format!("unknown fleet rejection boundary '{other}'")),
        }
    }
}

impl fmt::Display for FleetRejectionBoundary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Unified fail-closed error type for private fleet scheduling, leases, anti-DoS,
/// quarantine, transport, and local installation verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FleetError {
    LeaseFormat(String),
    LeaseOverlap {
        requested_start: u64,
        requested_end: u64,
        existing_lease_id: String,
        existing_start: u64,
        existing_end: u64,
    },
    LeaseExpired {
        lease_id: String,
        expires_at_unix: u64,
        observed_unix: u64,
    },
    FencingEpochStale {
        lease_id: String,
        presented_epoch: u64,
        expected_epoch: u64,
        reason: String,
    },
    CreditAllowanceExhausted {
        subject: String,
        needed_units: u64,
        available_units: u64,
        detail: String,
    },
    PreWorkRateLimit {
        subject: String,
        limit_per_window: u64,
        observed_count: u64,
    },
    PreWorkPayloadLimit {
        limit_name: String,
        observed: u64,
        limit: u64,
    },
    PreWorkComplexityLimit {
        limit_name: String,
        observed: u64,
        limit: u64,
    },
    QuarantineIsolation(String),
    DuplicateResult {
        content_digest: Digest,
        first_lease_id: String,
    },
    CoordinatorAuthorityViolation(String),
    ProfilePrivacyViolation(String),
    LocalScopeMismatch(String),
    LocalReceiptVerification(String),
    LocalSpendLimitExceeded {
        worker_id: String,
        spent_units: u64,
        limit_units: u64,
    },
    AuthenticationFailed(String),
    TransportFraming(String),
    StorageIo(String),
    CorruptState(String),
}

impl FleetError {
    pub const fn boundary(&self) -> FleetRejectionBoundary {
        match self {
            Self::LeaseFormat(_) => FleetRejectionBoundary::LeaseFormat,
            Self::LeaseOverlap { .. } => FleetRejectionBoundary::LeaseOverlap,
            Self::LeaseExpired { .. } => FleetRejectionBoundary::LeaseExpired,
            Self::FencingEpochStale { .. } => FleetRejectionBoundary::FencingEpochStale,
            Self::CreditAllowanceExhausted { .. } => {
                FleetRejectionBoundary::CreditAllowanceExhausted
            }
            Self::PreWorkRateLimit { .. } => FleetRejectionBoundary::PreWorkRateLimit,
            Self::PreWorkPayloadLimit { .. } => FleetRejectionBoundary::PreWorkPayloadLimit,
            Self::PreWorkComplexityLimit { .. } => FleetRejectionBoundary::PreWorkComplexityLimit,
            Self::QuarantineIsolation(_) => FleetRejectionBoundary::QuarantineIsolation,
            Self::DuplicateResult { .. } => FleetRejectionBoundary::DuplicateResult,
            Self::CoordinatorAuthorityViolation(_) => {
                FleetRejectionBoundary::CoordinatorAuthorityViolation
            }
            Self::ProfilePrivacyViolation(_) => FleetRejectionBoundary::ProfilePrivacyViolation,
            Self::LocalScopeMismatch(_) => FleetRejectionBoundary::LocalScopeMismatch,
            Self::LocalReceiptVerification(_) => FleetRejectionBoundary::LocalReceiptVerification,
            Self::LocalSpendLimitExceeded { .. } => FleetRejectionBoundary::LocalSpendLimitExceeded,
            Self::AuthenticationFailed(_) => FleetRejectionBoundary::AuthenticationFailed,
            Self::TransportFraming(_) => FleetRejectionBoundary::TransportFraming,
            Self::StorageIo(_) | Self::CorruptState(_) => FleetRejectionBoundary::StorageIntegrity,
        }
    }
}

impl fmt::Display for FleetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LeaseFormat(msg) => write!(f, "invalid fleet lease format: {msg}"),
            Self::LeaseOverlap {
                requested_start,
                requested_end,
                existing_lease_id,
                existing_start,
                existing_end,
            } => write!(
                f,
                "overlapping search range [{requested_start}, {requested_end}) conflicts with lease '{existing_lease_id}' [{existing_start}, {existing_end})"
            ),
            Self::LeaseExpired {
                lease_id,
                expires_at_unix,
                observed_unix,
            } => write!(
                f,
                "lease '{lease_id}' expired at unix={expires_at_unix} (observed unix={observed_unix})"
            ),
            Self::FencingEpochStale {
                lease_id,
                presented_epoch,
                expected_epoch,
                reason,
            } => write!(
                f,
                "stale fencing epoch for lease '{lease_id}': presented={presented_epoch}, expected={expected_epoch} ({reason})"
            ),
            Self::CreditAllowanceExhausted {
                subject,
                needed_units,
                available_units,
                detail,
            } => write!(
                f,
                "credit allowance exhausted for '{subject}': needed={needed_units}, available={available_units} ({detail})"
            ),
            Self::PreWorkRateLimit {
                subject,
                limit_per_window,
                observed_count,
            } => write!(
                f,
                "pre-work rate limit exceeded for '{subject}': count={observed_count} > limit={limit_per_window}"
            ),
            Self::PreWorkPayloadLimit {
                limit_name,
                observed,
                limit,
            } => write!(
                f,
                "pre-work payload limit '{limit_name}' exceeded: observed={observed} > limit={limit}"
            ),
            Self::PreWorkComplexityLimit {
                limit_name,
                observed,
                limit,
            } => write!(
                f,
                "pre-work complexity limit '{limit_name}' exceeded: observed={observed} > limit={limit}"
            ),
            Self::QuarantineIsolation(msg) => write!(f, "quarantine isolation violation: {msg}"),
            Self::DuplicateResult {
                content_digest,
                first_lease_id,
            } => write!(
                f,
                "duplicate result content_digest {content_digest} already recorded under lease '{first_lease_id}'"
            ),
            Self::CoordinatorAuthorityViolation(msg) => {
                write!(f, "coordinator authority violation: {msg}")
            }
            Self::ProfilePrivacyViolation(msg) => write!(f, "profile privacy violation: {msg}"),
            Self::LocalScopeMismatch(msg) => write!(f, "local installation scope mismatch: {msg}"),
            Self::LocalReceiptVerification(msg) => {
                write!(f, "local installation receipt verification failed: {msg}")
            }
            Self::LocalSpendLimitExceeded {
                worker_id,
                spent_units,
                limit_units,
            } => write!(
                f,
                "worker '{worker_id}' exceeded local spend limit: spent={spent_units} >= limit={limit_units}"
            ),
            Self::AuthenticationFailed(msg) => write!(f, "fleet authentication failed: {msg}"),
            Self::TransportFraming(msg) => write!(f, "fleet loopback transport error: {msg}"),
            Self::StorageIo(msg) => write!(f, "fleet storage I/O error: {msg}"),
            Self::CorruptState(msg) => write!(f, "corrupt persisted fleet state: {msg}"),
        }
    }
}

impl std::error::Error for FleetError {}

impl From<SearchError> for FleetError {
    fn from(err: SearchError) -> Self {
        match err {
            SearchError::CasPathOverlap(msg) => Self::QuarantineIsolation(msg),
            SearchError::ContractMismatch(msg) => Self::LocalScopeMismatch(msg),
            SearchError::VerificationFailed { reason, .. } => {
                Self::LocalReceiptVerification(reason)
            }
            SearchError::StorageIo(msg) => Self::StorageIo(msg),
            SearchError::CorruptExperimentalState(msg) => Self::CorruptState(msg),
            other => Self::LeaseFormat(other.to_string()),
        }
    }
}

pub(crate) fn validate_fleet_id(value: &str, label: &str) -> Result<(), String> {
    if value.is_empty() || value.len() > MAX_FLEET_ID_LEN {
        return Err(format!(
            "{label} length {} outside valid range 1..={MAX_FLEET_ID_LEN}",
            value.len()
        ));
    }
    if value != value.trim() {
        return Err(format!(
            "{label} '{value}' must not contain leading or trailing whitespace"
        ));
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':' | b'/'))
    {
        return Err(format!(
            "{label} '{value}' contains disallowed non-identifier characters"
        ));
    }
    Ok(())
}

pub(crate) fn check_allowed_keys(
    val: &JsonValue,
    allowed: &[&str],
    ctx: &str,
) -> Result<(), String> {
    let entries = val
        .as_object()
        .ok_or_else(|| format!("{ctx} must be a JSON object"))?;
    for (k, _) in entries {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("unknown field '{k}' in {ctx} (fail-closed)"));
        }
    }
    Ok(())
}

pub(crate) fn req_digest(val: &JsonValue, key: &str) -> Result<Digest, String> {
    let s = val.req_str(key)?;
    Digest::from_hex(s).map_err(|e| format!("invalid hex digest field '{key}': {e}"))
}

pub(crate) fn opt_digest(val: &JsonValue, key: &str) -> Result<Option<Digest>, String> {
    match val.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => Digest::from_hex(s)
            .map(Some)
            .map_err(|e| format!("invalid optional hex digest field '{key}': {e}")),
        Some(_) => Err(format!("field '{key}' must be hex string or null")),
    }
}

pub(crate) fn req_u32(val: &JsonValue, key: &str) -> Result<u32, String> {
    let v = val.req_u64(key)?;
    u32::try_from(v).map_err(|_| format!("field '{key}' value {v} exceeds u32"))
}
