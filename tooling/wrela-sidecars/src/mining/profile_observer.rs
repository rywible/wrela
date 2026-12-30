#![forbid(unsafe_code)]

//! Privacy-scoped production profile observation sidecar (`AU-M2`, Design Contract G).
//!
//! # Core Invariants
//! 1. **Default OFF (zero data export):** [`ProfileOptInPolicy::default`] disables all sampling,
//!    file writes, worker snapshots, fleet exports, and public summaries.
//! 2. **Production data guides search, NEVER correctness:** Profiles are pinned to
//!    `(service_id, activation_id, behavior_id, realization_id, target_id, plan_id, host_class)`
//!    with a strictly monotonic `profile_revision`, and NEVER enter `BehaviorId` or proof truth.
//! 3. **Strict feature authorization & k-anonymity:** Only explicitly opted-in, coarse public
//!    aggregate features with explicit [`FeatureReleaseRule`]s are allowed. Unauthorized features,
//!    secret-correlated fields, identifying per-entity cohort keys, raw requests, credentials,
//!    entropy, and uncleared private derivatives are rejected fail-closed — even if no raw secret
//!    value would appear in the output. Buckets below `min_cohort_size` are suppressed fail-closed.
//! 4. **Nonblocking bounded ingest:** [`NonBlockingProfileRing`] and [`ProfileSidecarSink`] never
//!    block the primary serving path, accounting every overflow explicitly in `dropped_samples`.
//! 5. **Strict handoff window splitting:** [`ProfileObserver::on_handoff`] drains and seals the
//!    incumbent window before opening a fresh window for the incoming realization (resetting
//!    accumulators and op-sequence context) so incumbent work is never credited to an incoming
//!    realization.
//! 6. **Float-free deterministic drift detection:** Exact integer (`u128`) L1 and Total Variation
//!    (TV) distance scaled to parts-per-million (`PPM_SCALE = 1_000_000`) over normalized public
//!    histogram families. Drift emits a [`DriftReport`] that invalidates ranking, NEVER proofs or
//!    `BehaviorId`.
//! 7. **Multi-surface canary auditing:** [`SecretCanaryScanner`] audits stored files, worker
//!    inputs, fleet exports, and public summaries for decimal, hex, raw little/big-endian, and
//!    UTF-8 representations of secret canaries.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_admit::cas::{
    ExecutionPlanId, TargetId, atomic_write, canonicalize_with_existing_ancestor,
    reject_path_overlapping_cas,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};
use wrela_serve_core::{SecretMask, SidecarEventFrame, SidecarFrame, SidecarSink};

/// Canonical schema kind for sealed production profile windows.
pub const PROFILE_SCHEMA_KIND: &str = "wrela.mining.production_profile";
/// Current schema version for production profile windows and reports.
pub const PROFILE_SCHEMA_VERSION: u64 = 1;
/// Exact domain separator matching `wrela_policy::search::PROFILE_SNAPSHOT_DOMAIN`.
pub const PROFILE_SNAPSHOT_DOMAIN: &str = "wrela.search.profile_snapshot.v1";
/// Domain separator for canonical `ProfileWindowRecord` digests.
pub const PROFILE_WINDOW_DIGEST_DOMAIN: &str = "wrela.mining.profile_window.v1";
/// Domain separator for canonical `ProfileOptInPolicy` digests.
pub const PROFILE_POLICY_DIGEST_DOMAIN: &str = "wrela.mining.profile_policy.v1";
/// Domain separator for canonical `DriftReport` digests.
pub const PROFILE_DRIFT_REPORT_DOMAIN: &str = "wrela.mining.drift_report.v1";

/// Exact integer fixed-point scale for normalized frequencies and TV/L1 drift (1.0 == 1_000_000).
pub const PPM_SCALE: u64 = 1_000_000;
/// Default frozen distribution-shift TV threshold (200_000 ppm == 0.20 TV == 0.40 L1).
pub const DEFAULT_DRIFT_THRESHOLD_PPM: u64 = 200_000;
/// Default minimum total comparable samples per feature family before flagging drift.
pub const DEFAULT_MIN_SAMPLES_FOR_DRIFT: u64 = 10;

/// Maximum bounded ASCII identifier length (matches `wrela_policy::search::MAX_IDENTIFIER_LEN`).
pub const MAX_IDENTIFIER_LEN: usize = 128;
/// Maximum public feature buckets per snapshot (matches `wrela_policy::search::MAX_PROFILE_BUCKETS`).
pub const MAX_PROFILE_BUCKETS: usize = 256;
/// Default bounded nonblocking ring capacity.
pub const DEFAULT_RING_CAPACITY: usize = 4096;
/// Hard ceiling for ring buffer capacity.
pub const MAX_RING_CAPACITY: usize = 65_536;
/// Minimum allowed k-anonymity cohort size for local storage/worker profiles.
pub const MIN_LOCAL_COHORT_SIZE: u64 = 2;
/// Minimum allowed k-anonymity cohort size for private fleet exports or public summaries.
pub const MIN_FLEET_OR_PUBLIC_COHORT_SIZE: u64 = 5;
/// Default k-anonymity cohort size when opting into profiling.
pub const DEFAULT_MIN_COHORT_SIZE: u64 = 5;
/// Hard ceiling for profile retention (30 days in seconds).
pub const MAX_RETENTION_SECS: u64 = 30 * 24 * 3600;
/// Maximum retained window files in a local profile directory.
pub const MAX_STORED_WINDOWS: usize = 1024;
/// Maximum distinct public handler keys tracked in a single window.
pub const MAX_TRACKED_HANDLERS: usize = 64;
/// Maximum distinct operation-sequence bigrams tracked in a single window.
pub const MAX_TRACKED_OP_SEQUENCES: usize = 64;
/// Maximum tolerated forward clock skew (seconds) before flagging a window stale.
const MAX_FUTURE_SKEW_SECS: u64 = 60;
/// Reserved bucket name when a handler name is unrecognized or cardinality overflows.
const UNKNOWN_HANDLER_LABEL: &str = "unknown";

/// Closed coarse bucket vocabularies (exact allowlist; arbitrary suffixes rejected fail-closed).
const ALLOWED_SIZE_BUCKETS: &[&str] = &[
    "size:0",
    "size:1_4",
    "size:5_16",
    "size:17_64",
    "size:65_256",
    "size:257_plus",
];
const ALLOWED_OCCUPANCY_BUCKETS: &[&str] = &[
    "occ:0pct",
    "occ:1_25pct",
    "occ:26_50pct",
    "occ:51_75pct",
    "occ:76_100pct",
];
const ALLOWED_DELTA_BUCKETS: &[&str] = &["delta:0", "delta:1", "delta:2_4", "delta:5_plus"];
const ALLOWED_DECISION_BUCKETS: &[&str] = &[
    "decision:ok",
    "decision:reject",
    "decision:capability_denied",
];
const ALLOWED_COST_ALU_BUCKETS: &[&str] = &[
    "cost_alu:0_64",
    "cost_alu:65_256",
    "cost_alu:257_1024",
    "cost_alu:1025_plus",
];
const ALLOWED_LATENCY_US_BUCKETS: &[&str] = &[
    "lat_us:0_100",
    "lat_us:101_1000",
    "lat_us:1001_10000",
    "lat_us:10001_100000",
    "lat_us:100001_plus",
];

/// Closed per-`AllowedFeature` public `source_fields` allowlists.
const ALLOWED_SOURCE_FIELDS_SIZE: &[&str] = &[
    "public_size_units",
    "public_arg_count",
    "public_effect_count",
    "public_state_word_count",
    "public_state_word",
];
const ALLOWED_SOURCE_FIELDS_HANDLER: &[&str] = &["handler_name", "decision"];
const ALLOWED_SOURCE_FIELDS_OCCUPANCY: &[&str] = &[
    "occupancy_ratio_ppm",
    "public_count_word",
    "public_capacity_word",
    "public_fixed_capacity",
];
const ALLOWED_SOURCE_FIELDS_DELTA: &[&str] = &["public_delta_words"];
const ALLOWED_SOURCE_FIELDS_OPSEQ: &[&str] = &["handler_name", "prev_handler_name"];
const ALLOWED_SOURCE_FIELDS_STATIC_COST: &[&str] = &["static_cost_alu"];
const ALLOWED_SOURCE_FIELDS_WALL_LATENCY: &[&str] = &[
    "wall_latency_us",
    "primary_exec_us",
    "total_latency_us",
    "fsync_us",
];

/// Normalized (lowercase, stripped of `_`, `-`, `.`, `:`, `/`) timing/latency indicator tokens.
const NORMALIZED_TIMING_FIELD_TOKENS: &[&str] = &[
    "walllatency",
    "latencyus",
    "primaryexecus",
    "totallatencyus",
    "fsyncus",
    "elapsedus",
    "elapsedns",
    "elapsedms",
    "walltime",
    "timing",
];

/// Normalized private derivative tokens (rejects `learnedWeights`, `model_weights`,
/// `proposed-constants`, `tuned_constants`, `rankerWeights`, etc. regardless of punctuation/case).
const NORMALIZED_PRIVATE_DERIVATIVE_TOKENS: &[&str] = &[
    "learnedweight",
    "modelweight",
    "rankerweight",
    "policyweight",
    "featureweight",
    "neuralweight",
    "proposedconstant",
    "tunedconstant",
    "learnedconstant",
    "calibratedconstant",
    "privatederivative",
    "modelparam",
    "gradient",
    "embedding",
];

/// Normalized secret, raw-request, credential, or entropy tokens (defense in depth on IDs).
const NORMALIZED_SECRET_TOKENS: &[&str] = &[
    "secret",
    "private",
    "bidval",
    "bidamount",
    "bid0",
    "bid1",
    "bid2",
    "bid3",
    "credential",
    "password",
    "passwd",
    "token",
    "apikey",
    "authheader",
    "authorization",
    "bearer",
    "entropy",
    "rngseed",
    "rawrequest",
    "rawpayload",
    "rawreplay",
    "rawarg",
    "rawreply",
    "rawstate",
    "opaquesecret",
    "cookie",
    "sessionkey",
    "privatekey",
];

/// Normalized identifying cohort tokens screened on `feature_id` and unlisted handler labels.
const NORMALIZED_IDENTIFYING_COHORT_TOKENS: &[&str] = &[
    "perbidder",
    "bidder",
    "userid",
    "peruser",
    "accountid",
    "peraccount",
    "buyerid",
    "perbuyer",
    "customerid",
    "percustomer",
    "tenantid",
    "pertenant",
    "walletaddr",
    "walletid",
    "principal",
    "sessionid",
    "requestid",
    "clientip",
    "ipaddr",
    "tenantsecret",
    "entityid",
    "exactarg",
    "exactbid",
];

/// Short word-bounded identifying cohort tokens (checked on ASCII-alphanumeric word splits).
const IDENTIFYING_COHORT_WORDS: &[&str] = &["uid", "cid", "tid", "ip"];

fn normalize_screening_id(raw: &str) -> String {
    raw.bytes()
        .filter(|b| !matches!(b, b'_' | b'-' | b'.' | b':' | b'/' | b' '))
        .map(|b| b.to_ascii_lowercase() as char)
        .collect()
}

fn has_identifying_cohort_token(raw: &str) -> bool {
    let norm = normalize_screening_id(raw);
    if NORMALIZED_IDENTIFYING_COHORT_TOKENS
        .iter()
        .any(|tok| norm.contains(tok))
    {
        return true;
    }
    let lower = raw.to_ascii_lowercase();
    lower
        .split(|c: char| !c.is_ascii_alphanumeric())
        .any(|w| IDENTIFYING_COHORT_WORDS.contains(&w))
}

fn has_private_derivative_token(raw: &str) -> bool {
    let norm = normalize_screening_id(raw);
    NORMALIZED_PRIVATE_DERIVATIVE_TOKENS
        .iter()
        .any(|tok| norm.contains(tok))
}

fn has_secret_token(raw: &str) -> bool {
    let norm = normalize_screening_id(raw);
    NORMALIZED_SECRET_TOKENS
        .iter()
        .any(|tok| norm.contains(tok))
}

fn is_timing_source_field(raw: &str) -> bool {
    let trimmed = raw.trim();
    if ALLOWED_SOURCE_FIELDS_WALL_LATENCY
        .iter()
        .any(|f| f.eq_ignore_ascii_case(trimmed))
    {
        return true;
    }
    let norm = normalize_screening_id(trimmed);
    NORMALIZED_TIMING_FIELD_TOKENS
        .iter()
        .any(|tok| norm.contains(tok))
}

fn is_valid_handler_label(raw: &str) -> bool {
    !raw.is_empty()
        && raw.len() <= 48
        && raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
}

fn atomic_saturating_inc(counter: &AtomicU64) {
    let mut cur = counter.load(Ordering::Acquire);
    while let Some(next) = cur.checked_add(1) {
        match counter.compare_exchange_weak(cur, next, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => break,
            Err(observed) => cur = observed,
        }
    }
}

// ---------------------------------------------------------------------------
// Error Type (Fail-Closed with First-Rejection Boundary Classification)
// ---------------------------------------------------------------------------

/// Typed fail-closed error returned by the AU-M2 privacy-scoped profile observer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProfileError {
    /// Profiling is disabled by default (`enabled == false`) and refused export/emission.
    ProfilingDisabled,
    /// Invalid or malformed opt-in policy configuration.
    InvalidPolicy(String),
    /// Requested derived feature is not in the closed public allowlist.
    UnauthorizedFeatureKind(String),
    /// Known public feature was requested without explicit opt-in in `allowed_features`.
    FeatureNotOptedIn(String),
    /// Opted-in feature is missing its mandatory explicit [`FeatureReleaseRule`].
    MissingReleaseRule(String),
    /// Derived feature references or correlates with protected/secret/credential/entropy/raw data.
    SecretCorrelatedFeature { feature_id: String, detail: String },
    /// Derived feature attempts per-entity or identifying cohort bucketing.
    IdentifyingCohortKey { feature_id: String, key: String },
    /// Wall-clock latency export requested for a secret-bearing service without timing clearance.
    SecretTimingChannelNotCleared(String),
    /// Learned weights or proposed constants rejected as private derivatives unless expressly cleared.
    UnapprovedPrivateDerivative(String),
    /// Cohort size below minimum k-anonymity threshold for the target export surface.
    InsufficientCohortSize {
        surface: ExportSurface,
        required: u64,
        configured: u64,
    },
    /// Window or sample is stale and ineligible for ranking/export.
    StaleProfile {
        age_secs: u64,
        max_staleness_secs: u64,
        reason: String,
    },
    /// Destination path overlaps verified `.cas/` or is a symlink/non-directory.
    UnsafeDestinationPath(String),
    /// Secret canary detected in an output buffer or export surface.
    CanaryLeakDetected(CanaryViolation),
    /// Invalid schema, unknown JSON field, digest mismatch, or malformed input.
    MalformedRecord(String),
    /// Filesystem I/O failure.
    Io(String),
}

impl ProfileError {
    /// Stable boundary name matching AU-M2 negative fixture classification.
    pub const fn boundary(&self) -> &'static str {
        match self {
            Self::ProfilingDisabled => "opt_in_gate",
            Self::InvalidPolicy(_) => "policy_validation",
            Self::UnauthorizedFeatureKind(_)
            | Self::FeatureNotOptedIn(_)
            | Self::MissingReleaseRule(_)
            | Self::SecretCorrelatedFeature { .. }
            | Self::IdentifyingCohortKey { .. }
            | Self::SecretTimingChannelNotCleared(_)
            | Self::UnapprovedPrivateDerivative(_) => "feature_authorization",
            Self::InsufficientCohortSize { .. } => "k_anonymity_suppression",
            Self::StaleProfile { .. } => "staleness_gate",
            Self::UnsafeDestinationPath(_) => "storage_isolation",
            Self::CanaryLeakDetected(_) => "canary_audit",
            Self::MalformedRecord(_) => "profile_schema",
            Self::Io(_) => "storage_io",
        }
    }
}

impl fmt::Display for ProfileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ProfilingDisabled => {
                f.write_str("production profiling is disabled (default no-export mode)")
            }
            Self::InvalidPolicy(msg) => write!(f, "invalid profile opt-in policy: {msg}"),
            Self::UnauthorizedFeatureKind(kind) => write!(
                f,
                "unauthorized derived feature kind '{kind}': not in closed public allowlist"
            ),
            Self::FeatureNotOptedIn(feat) => {
                write!(f, "feature '{feat}' is not opted-in under active policy")
            }
            Self::MissingReleaseRule(feat) => write!(
                f,
                "feature '{feat}' lacks a required explicit FeatureReleaseRule"
            ),
            Self::SecretCorrelatedFeature { feature_id, detail } => write!(
                f,
                "unauthorized secret-correlated derived feature '{feature_id}': {detail}"
            ),
            Self::IdentifyingCohortKey { feature_id, key } => write!(
                f,
                "unauthorized identifying cohort key '{key}' in feature '{feature_id}'"
            ),
            Self::SecretTimingChannelNotCleared(msg) => {
                write!(f, "secret timing channel not cleared: {msg}")
            }
            Self::UnapprovedPrivateDerivative(kind) => write!(
                f,
                "unapproved private derivative '{kind}': learned weights and proposed constants require explicit clearance and are forbidden from fleet/public exports"
            ),
            Self::InsufficientCohortSize {
                surface,
                required,
                configured,
            } => write!(
                f,
                "min_cohort_size {configured} is below required k-anonymity minimum {required} for {}",
                surface.as_str()
            ),
            Self::StaleProfile {
                age_secs,
                max_staleness_secs,
                reason,
            } => write!(
                f,
                "profile is stale (age={age_secs}s > max={max_staleness_secs}s): {reason}"
            ),
            Self::UnsafeDestinationPath(msg) => write!(f, "unsafe profile destination: {msg}"),
            Self::CanaryLeakDetected(v) => write!(
                f,
                "secret canary '{}' ({}) leaked on surface {}",
                v.canary_label,
                v.representation,
                v.surface.as_str()
            ),
            Self::MalformedRecord(msg) => write!(f, "malformed profile record: {msg}"),
            Self::Io(msg) => write!(f, "profile storage I/O error: {msg}"),
        }
    }
}

impl std::error::Error for ProfileError {}

// ---------------------------------------------------------------------------
// Bounded Validation Helpers
// ---------------------------------------------------------------------------

fn validate_bounded_ascii_id(value: &str, label: &str) -> Result<(), ProfileError> {
    if value.is_empty() || value.len() > MAX_IDENTIFIER_LEN {
        return Err(ProfileError::InvalidPolicy(format!(
            "{label} length {} outside valid range 1..={MAX_IDENTIFIER_LEN}",
            value.len()
        )));
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':' | b'/'))
    {
        return Err(ProfileError::InvalidPolicy(format!(
            "{label} '{value}' contains disallowed non-identifier characters"
        )));
    }
    Ok(())
}

fn sanitize_handler_label(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.len() > 48 {
        return UNKNOWN_HANDLER_LABEL.to_string();
    }
    if trimmed
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
    {
        trimmed.to_string()
    } else {
        UNKNOWN_HANDLER_LABEL.to_string()
    }
}

fn check_allowed_keys(val: &JsonValue, allowed: &[&str], ctx: &str) -> Result<(), ProfileError> {
    let entries = val
        .as_object()
        .ok_or_else(|| ProfileError::MalformedRecord(format!("{ctx} must be a JSON object")))?;
    for (k, _) in entries {
        if !allowed.contains(&k.as_str()) {
            return Err(ProfileError::MalformedRecord(format!(
                "unknown field '{k}' in {ctx} (fail-closed)"
            )));
        }
    }
    Ok(())
}

fn req_digest(val: &JsonValue, key: &str) -> Result<Digest, ProfileError> {
    let raw = val.req_str(key).map_err(ProfileError::MalformedRecord)?;
    Digest::from_hex(raw)
        .map_err(|e| ProfileError::MalformedRecord(format!("invalid digest field '{key}': {e}")))
}

fn unix_now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

// ---------------------------------------------------------------------------
// Policy Enums & Structures (Opt-In, Default OFF)
// ---------------------------------------------------------------------------

/// Permitted production-profile purpose (strictly search/sizing guidance, NEVER correctness).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum ProfilePurpose {
    #[default]
    LocalSearchGuidance,
    OfflineReplaySizing,
    FleetAggregateGuidance,
}

impl ProfilePurpose {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LocalSearchGuidance => "local_search_guidance",
            Self::OfflineReplaySizing => "offline_replay_sizing",
            Self::FleetAggregateGuidance => "fleet_aggregate_guidance",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, ProfileError> {
        match raw.trim() {
            "local_search_guidance" => Ok(Self::LocalSearchGuidance),
            "offline_replay_sizing" => Ok(Self::OfflineReplaySizing),
            "fleet_aggregate_guidance" => Ok(Self::FleetAggregateGuidance),
            other => Err(ProfileError::InvalidPolicy(format!(
                "unsupported profile purpose '{other}' (production data may only guide search/sizing, never correctness)"
            ))),
        }
    }
}

/// Export surface classification used for k-anonymity floors and secret-canary auditing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExportSurface {
    StoredFile,
    WorkerInput,
    FleetExport,
    PublicSummary,
}

impl ExportSurface {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StoredFile => "stored_file",
            Self::WorkerInput => "worker_input",
            Self::FleetExport => "fleet_export",
            Self::PublicSummary => "public_summary",
        }
    }

    pub const fn min_cohort_floor(self) -> u64 {
        match self {
            Self::StoredFile | Self::WorkerInput => MIN_LOCAL_COHORT_SIZE,
            Self::FleetExport | Self::PublicSummary => MIN_FLEET_OR_PUBLIC_COHORT_SIZE,
        }
    }
}

/// Permitted destination for opted-in production profile exports.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum ProfileDestination {
    /// Default when profiling is OFF: emits zero files and zero network/worker payloads.
    #[default]
    None,
    /// Local filesystem directory strictly outside `.cas/` (non-symlink, atomic writes).
    LocalDirectory(PathBuf),
    /// In-memory / local search worker aggregate snapshot feed (`ProfileSnapshot`).
    LocalWorkerFeed,
    /// Portable private-fleet aggregate export (requires `min_cohort_size >= 5`).
    PrivateFleetExport,
    /// Strictest public summary projection (requires `min_cohort_size >= 5`).
    PublicSummary,
}

impl ProfileDestination {
    pub fn to_config_string(&self) -> String {
        match self {
            Self::None => "none".to_string(),
            Self::LocalDirectory(p) => format!("local_dir:{}", p.display()),
            Self::LocalWorkerFeed => "local_worker_feed".to_string(),
            Self::PrivateFleetExport => "private_fleet_export".to_string(),
            Self::PublicSummary => "public_summary".to_string(),
        }
    }

    pub fn parse(raw: &str) -> Result<Self, ProfileError> {
        let trimmed = raw.trim();
        if trimmed == "none" {
            return Ok(Self::None);
        }
        if trimmed == "local_worker_feed" {
            return Ok(Self::LocalWorkerFeed);
        }
        if trimmed == "private_fleet_export" {
            return Ok(Self::PrivateFleetExport);
        }
        if trimmed == "public_summary" {
            return Ok(Self::PublicSummary);
        }
        if let Some(p) = trimmed.strip_prefix("local_dir:") {
            if p.trim().is_empty() {
                return Err(ProfileError::InvalidPolicy(
                    "local_dir:<path> destination requires a non-empty path".into(),
                ));
            }
            return Ok(Self::LocalDirectory(PathBuf::from(p)));
        }
        Err(ProfileError::InvalidPolicy(format!(
            "unsupported profile destination '{trimmed}'"
        )))
    }

    pub const fn min_cohort_floor(&self) -> u64 {
        match self {
            Self::None => 0,
            Self::LocalDirectory(_) | Self::LocalWorkerFeed => MIN_LOCAL_COHORT_SIZE,
            Self::PrivateFleetExport | Self::PublicSummary => MIN_FLEET_OR_PUBLIC_COHORT_SIZE,
        }
    }
}

/// Closed allowlist of coarse public aggregate features permitted in production profiles.
///
/// Raw requests, private state, credentials, entropy, per-entity identifiers, and uncleared
/// learned weights/constants are excluded by type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AllowedFeature {
    /// Coarse log-scale buckets of public working-set / non-secret input size.
    PublicSizeBuckets,
    /// Public handler invocation frequencies and public decision classes.
    HandlerFrequencies,
    /// Coarse occupancy percentage bands over declared PUBLIC `(count, cap)` fields.
    OccupancyBuckets,
    /// Coarse count of mutated NON-SECRET state words per step.
    DeltaBuckets,
    /// Bounded bigrams of consecutive allowed public handler names within one window.
    AllowedOpSequences,
    /// Coarse static cost tier and (when timing-cleared) coarse latency bands.
    AggregateCostLatency,
}

impl AllowedFeature {
    pub const ALL: [Self; 6] = [
        Self::PublicSizeBuckets,
        Self::HandlerFrequencies,
        Self::OccupancyBuckets,
        Self::DeltaBuckets,
        Self::AllowedOpSequences,
        Self::AggregateCostLatency,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PublicSizeBuckets => "public_size_buckets",
            Self::HandlerFrequencies => "handler_frequencies",
            Self::OccupancyBuckets => "occupancy_buckets",
            Self::DeltaBuckets => "delta_buckets",
            Self::AllowedOpSequences => "allowed_op_sequences",
            Self::AggregateCostLatency => "aggregate_cost_latency",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, ProfileError> {
        match raw.trim() {
            "public_size_buckets" => Ok(Self::PublicSizeBuckets),
            "handler_frequencies" => Ok(Self::HandlerFrequencies),
            "occupancy_buckets" => Ok(Self::OccupancyBuckets),
            "delta_buckets" => Ok(Self::DeltaBuckets),
            "allowed_op_sequences" => Ok(Self::AllowedOpSequences),
            "aggregate_cost_latency" => Ok(Self::AggregateCostLatency),
            other => Err(ProfileError::UnauthorizedFeatureKind(other.to_string())),
        }
    }

    pub const fn bucket_prefixes(self) -> &'static [&'static str] {
        match self {
            Self::PublicSizeBuckets => &["size:"],
            Self::HandlerFrequencies => &["handler:", "decision:"],
            Self::OccupancyBuckets => &["occ:"],
            Self::DeltaBuckets => &["delta:"],
            Self::AllowedOpSequences => &["opseq:"],
            Self::AggregateCostLatency => &["cost_alu:", "lat_us:"],
        }
    }
}

/// Coarsening granularity declared in a [`FeatureReleaseRule`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum BucketGranularity {
    /// Coarse fixed bands (power-of-two size/delta/latency or 25% occupancy quartiles).
    #[default]
    CoarseFixed,
    /// Constant static cost-model buckets only (suppresses wall-clock timing variance).
    ConstantCostModelOnly,
}

impl BucketGranularity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CoarseFixed => "coarse_fixed",
            Self::ConstantCostModelOnly => "constant_cost_model_only",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, ProfileError> {
        match raw.trim() {
            "coarse_fixed" => Ok(Self::CoarseFixed),
            "constant_cost_model_only" => Ok(Self::ConstantCostModelOnly),
            other => Err(ProfileError::InvalidPolicy(format!(
                "unsupported bucket granularity '{other}'"
            ))),
        }
    }
}

/// Explicit release authorization rule required for EACH opted-in derived feature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeatureReleaseRule {
    /// Stable bounded ASCII identifier of the approved observation/release rule.
    pub release_rule_id: String,
    /// Per-feature k-anonymity floor (effective floor is `max(policy.min_cohort_size, rule.min_cohort_size)`).
    pub min_cohort_size: u64,
    /// Coarsening granularity enforced on this feature.
    pub granularity: BucketGranularity,
    /// Whether wall-clock latency bucketing is allowed for `AggregateCostLatency`.
    pub allow_wall_latency: bool,
    /// Explicit attestation that wall-clock timing is cleared even on secret-bearing services.
    pub timing_channel_cleared: bool,
}

impl FeatureReleaseRule {
    /// Standard public-observation release rule (no secret timing channel exposed).
    pub fn public_coarse(release_rule_id: impl Into<String>, min_cohort_size: u64) -> Self {
        Self {
            release_rule_id: release_rule_id.into(),
            min_cohort_size,
            granularity: BucketGranularity::CoarseFixed,
            allow_wall_latency: false,
            timing_channel_cleared: false,
        }
    }

    /// Public coarse latency + static cost release rule for non-secret services.
    pub fn public_cost_and_latency(
        release_rule_id: impl Into<String>,
        min_cohort_size: u64,
    ) -> Self {
        Self {
            release_rule_id: release_rule_id.into(),
            min_cohort_size,
            granularity: BucketGranularity::CoarseFixed,
            allow_wall_latency: true,
            timing_channel_cleared: false,
        }
    }

    /// Deterministic static cost-model-only rule safe for secret-bearing services (zero timing leak).
    pub fn secret_safe_constant_cost(
        release_rule_id: impl Into<String>,
        min_cohort_size: u64,
    ) -> Self {
        Self {
            release_rule_id: release_rule_id.into(),
            min_cohort_size,
            granularity: BucketGranularity::ConstantCostModelOnly,
            allow_wall_latency: false,
            timing_channel_cleared: false,
        }
    }

    pub fn validate(&self, feature: AllowedFeature) -> Result<(), ProfileError> {
        validate_bounded_ascii_id(&self.release_rule_id, "release_rule_id")?;
        if self.min_cohort_size < MIN_LOCAL_COHORT_SIZE {
            return Err(ProfileError::InsufficientCohortSize {
                surface: ExportSurface::StoredFile,
                required: MIN_LOCAL_COHORT_SIZE,
                configured: self.min_cohort_size,
            });
        }
        if feature != AllowedFeature::AggregateCostLatency && self.allow_wall_latency {
            return Err(ProfileError::InvalidPolicy(format!(
                "allow_wall_latency=true is only meaningful for aggregate_cost_latency (got {})",
                feature.as_str()
            )));
        }
        if self.granularity == BucketGranularity::ConstantCostModelOnly && self.allow_wall_latency {
            return Err(ProfileError::InvalidPolicy(
                "constant_cost_model_only granularity cannot set allow_wall_latency=true".into(),
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "release_rule_id",
                JsonValue::from(self.release_rule_id.as_str()),
            ),
            ("min_cohort_size", JsonValue::Uint(self.min_cohort_size)),
            ("granularity", JsonValue::from(self.granularity.as_str())),
            (
                "allow_wall_latency",
                JsonValue::Bool(self.allow_wall_latency),
            ),
            (
                "timing_channel_cleared",
                JsonValue::Bool(self.timing_channel_cleared),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(
            val,
            &[
                "release_rule_id",
                "min_cohort_size",
                "granularity",
                "allow_wall_latency",
                "timing_channel_cleared",
            ],
            "feature release rule",
        )?;
        Ok(Self {
            release_rule_id: val
                .req_str("release_rule_id")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            min_cohort_size: val
                .req_u64("min_cohort_size")
                .map_err(ProfileError::MalformedRecord)?,
            granularity: BucketGranularity::parse(
                val.req_str("granularity")
                    .map_err(ProfileError::MalformedRecord)?,
            )?,
            allow_wall_latency: val
                .req_bool("allow_wall_latency")
                .map_err(ProfileError::MalformedRecord)?,
            timing_channel_cleared: val
                .req_bool("timing_channel_cleared")
                .map_err(ProfileError::MalformedRecord)?,
        })
    }
}

/// Source for the denominator when computing public occupancy buckets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapacitySource {
    /// Read public capacity from a declared NON-SECRET state word index.
    WordIndex(usize),
    /// Fixed public capacity ceiling (> 0).
    FixedMax(u64),
}

/// Declarative specification of PUBLIC state words used for occupancy ratio bucketing.
/// Verified fail-closed to be strictly disjoint from `SecretMask`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PublicOccupancyFieldSpec {
    pub count_word_index: usize,
    pub capacity_source: CapacitySource,
}

impl PublicOccupancyFieldSpec {
    pub fn validate(&self, secret_mask: Option<&SecretMask>) -> Result<(), ProfileError> {
        if let Some(mask) = secret_mask {
            if mask.is_secret_word(self.count_word_index) {
                return Err(ProfileError::SecretCorrelatedFeature {
                    feature_id: "occupancy_buckets".into(),
                    detail: format!(
                        "count_word_index {} is marked secret in SecretMask",
                        self.count_word_index
                    ),
                });
            }
            if let CapacitySource::WordIndex(cap_idx) = self.capacity_source
                && mask.is_secret_word(cap_idx)
            {
                return Err(ProfileError::SecretCorrelatedFeature {
                    feature_id: "occupancy_buckets".into(),
                    detail: format!("capacity word index {cap_idx} is marked secret in SecretMask"),
                });
            }
        }
        if let CapacitySource::FixedMax(0) = self.capacity_source {
            return Err(ProfileError::InvalidPolicy(
                "public_occupancy_spec FixedMax capacity must be > 0".into(),
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let (cap_kind, cap_val) = match self.capacity_source {
            CapacitySource::WordIndex(idx) => ("word_index", idx as u64),
            CapacitySource::FixedMax(v) => ("fixed_max", v),
        };
        JsonValue::object(vec![
            ("count_word_index", JsonValue::from(self.count_word_index)),
            ("capacity_kind", JsonValue::from(cap_kind)),
            ("capacity_value", JsonValue::Uint(cap_val)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(
            val,
            &["count_word_index", "capacity_kind", "capacity_value"],
            "public_occupancy_spec",
        )?;
        let count_word_index = usize::try_from(
            val.req_u64("count_word_index")
                .map_err(ProfileError::MalformedRecord)?,
        )
        .map_err(|_| ProfileError::MalformedRecord("count_word_index overflow".into()))?;
        let cap_kind = val
            .req_str("capacity_kind")
            .map_err(ProfileError::MalformedRecord)?;
        let cap_val = val
            .req_u64("capacity_value")
            .map_err(ProfileError::MalformedRecord)?;
        let capacity_source = match cap_kind {
            "word_index" => CapacitySource::WordIndex(usize::try_from(cap_val).map_err(|_| {
                ProfileError::MalformedRecord("capacity word_index overflow".into())
            })?),
            "fixed_max" => CapacitySource::FixedMax(cap_val),
            other => {
                return Err(ProfileError::MalformedRecord(format!(
                    "unsupported capacity_kind '{other}'"
                )));
            }
        };
        Ok(Self {
            count_word_index,
            capacity_source,
        })
    }
}

/// Declarative PUBLIC source for `PublicSizeBuckets`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PublicSizeFieldSpec {
    /// Default safest mode: count of non-secret input args + public effect count (never reads state values).
    #[default]
    PublicArgAndEffectCount,
    /// Reads one explicitly declared NON-SECRET state word (e.g., public active seat count).
    PublicStateWordIndex(usize),
    /// Number of non-secret state words in the machine state.
    PublicStateWordCount,
}

impl PublicSizeFieldSpec {
    pub fn validate(&self, secret_mask: Option<&SecretMask>) -> Result<(), ProfileError> {
        if let Self::PublicStateWordIndex(idx) = *self
            && let Some(mask) = secret_mask
            && mask.is_secret_word(idx)
        {
            return Err(ProfileError::SecretCorrelatedFeature {
                feature_id: "public_size_buckets".into(),
                detail: format!("size state word index {idx} is marked secret in SecretMask"),
            });
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        match *self {
            Self::PublicArgAndEffectCount => JsonValue::object(vec![(
                "kind",
                JsonValue::from("public_arg_and_effect_count"),
            )]),
            Self::PublicStateWordIndex(idx) => JsonValue::object(vec![
                ("kind", JsonValue::from("public_state_word_index")),
                ("word_index", JsonValue::from(idx)),
            ]),
            Self::PublicStateWordCount => {
                JsonValue::object(vec![("kind", JsonValue::from("public_state_word_count"))])
            }
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(val, &["kind", "word_index"], "public_size_spec")?;
        match val.req_str("kind").map_err(ProfileError::MalformedRecord)? {
            "public_arg_and_effect_count" => Ok(Self::PublicArgAndEffectCount),
            "public_state_word_index" => {
                let idx = usize::try_from(
                    val.req_u64("word_index")
                        .map_err(ProfileError::MalformedRecord)?,
                )
                .map_err(|_| ProfileError::MalformedRecord("word_index overflow".into()))?;
                Ok(Self::PublicStateWordIndex(idx))
            }
            "public_state_word_count" => Ok(Self::PublicStateWordCount),
            other => Err(ProfileError::MalformedRecord(format!(
                "unsupported public_size_spec kind '{other}'"
            ))),
        }
    }
}

/// Opt-in privacy policy governing production profile collection, suppression, retention,
/// drift detection, and export.
///
/// **`Default::default()` is strictly DISABLED (`enabled = false`, zero export).**
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileOptInPolicy {
    pub enabled: bool,
    pub service_id: String,
    pub owner_id: String,
    pub purpose: ProfilePurpose,
    pub allowed_features: BTreeSet<AllowedFeature>,
    pub release_rules: BTreeMap<AllowedFeature, FeatureReleaseRule>,
    pub min_cohort_size: u64,
    pub retention_secs: u64,
    pub max_staleness_secs: u64,
    pub destination: ProfileDestination,
    pub ring_capacity: usize,
    pub drift_threshold_ppm: u64,
    pub min_samples_for_drift: u64,
    pub public_occupancy_spec: Option<PublicOccupancyFieldSpec>,
    pub public_size_spec: PublicSizeFieldSpec,
    pub allowed_handlers: BTreeSet<String>,
    /// Learned weights and proposed constants are private derivatives unless expressly cleared.
    /// Even if cleared locally, they are NEVER permitted in fleet or public profile exports.
    pub clear_private_derivatives: bool,
}

impl Default for ProfileOptInPolicy {
    fn default() -> Self {
        Self::disabled()
    }
}

impl ProfileOptInPolicy {
    /// Default fail-closed no-export policy (`enabled = false`).
    pub fn disabled() -> Self {
        Self {
            enabled: false,
            service_id: "disabled".to_string(),
            owner_id: "none".to_string(),
            purpose: ProfilePurpose::LocalSearchGuidance,
            allowed_features: BTreeSet::new(),
            release_rules: BTreeMap::new(),
            min_cohort_size: DEFAULT_MIN_COHORT_SIZE,
            retention_secs: 0,
            max_staleness_secs: 0,
            destination: ProfileDestination::None,
            ring_capacity: DEFAULT_RING_CAPACITY,
            drift_threshold_ppm: DEFAULT_DRIFT_THRESHOLD_PPM,
            min_samples_for_drift: DEFAULT_MIN_SAMPLES_FOR_DRIFT,
            public_occupancy_spec: None,
            public_size_spec: PublicSizeFieldSpec::PublicArgAndEffectCount,
            allowed_handlers: BTreeSet::new(),
            clear_private_derivatives: false,
        }
    }

    /// Validates all opt-in privacy, destination, `.cas/` isolation, release-rule,
    /// k-anonymity, retention, staleness, and `SecretMask` non-overlap invariants.
    pub fn validate(
        &self,
        cas_root: Option<&Path>,
        secret_mask: Option<&SecretMask>,
    ) -> Result<(), ProfileError> {
        if !self.enabled {
            if self.destination != ProfileDestination::None {
                return Err(ProfileError::InvalidPolicy(
                    "disabled profiling policy must set destination = none".into(),
                ));
            }
            if !self.allowed_features.is_empty() || !self.release_rules.is_empty() {
                return Err(ProfileError::InvalidPolicy(
                    "disabled profiling policy must have empty allowed_features and release_rules"
                        .into(),
                ));
            }
            return Ok(());
        }

        validate_bounded_ascii_id(&self.service_id, "service_id")?;
        validate_bounded_ascii_id(&self.owner_id, "owner_id")?;
        if self.destination == ProfileDestination::None {
            return Err(ProfileError::InvalidPolicy(
                "enabled profiling policy requires an explicit non-none destination".into(),
            ));
        }
        if self.allowed_features.is_empty() {
            return Err(ProfileError::InvalidPolicy(
                "enabled profiling policy must opt into at least one AllowedFeature".into(),
            ));
        }

        // Every opted-in feature MUST have an explicit FeatureReleaseRule; no stray rules allowed.
        for &feat in &self.allowed_features {
            let rule = self
                .release_rules
                .get(&feat)
                .ok_or_else(|| ProfileError::MissingReleaseRule(feat.as_str().to_string()))?;
            rule.validate(feat)?;
            if feat == AllowedFeature::AggregateCostLatency
                && rule.allow_wall_latency
                && secret_mask.is_some_and(|m| !m.is_empty())
                && !rule.timing_channel_cleared
            {
                return Err(ProfileError::SecretTimingChannelNotCleared(
                    "wall-clock latency bucketing on a secret-bearing service requires timing_channel_cleared=true (or use constant_cost_model_only)".into(),
                ));
            }
        }
        for &rule_feat in self.release_rules.keys() {
            if !self.allowed_features.contains(&rule_feat) {
                return Err(ProfileError::InvalidPolicy(format!(
                    "release_rule configured for non-opted-in feature '{}'",
                    rule_feat.as_str()
                )));
            }
        }

        let floor = self.destination.min_cohort_floor();
        if self.min_cohort_size < floor {
            let surface = match self.destination {
                ProfileDestination::PrivateFleetExport => ExportSurface::FleetExport,
                ProfileDestination::PublicSummary => ExportSurface::PublicSummary,
                ProfileDestination::LocalWorkerFeed => ExportSurface::WorkerInput,
                ProfileDestination::LocalDirectory(_) | ProfileDestination::None => {
                    ExportSurface::StoredFile
                }
            };
            return Err(ProfileError::InsufficientCohortSize {
                surface,
                required: floor,
                configured: self.min_cohort_size,
            });
        }

        if self.retention_secs == 0 || self.retention_secs > MAX_RETENTION_SECS {
            return Err(ProfileError::InvalidPolicy(format!(
                "retention_secs {} outside valid range 1..={MAX_RETENTION_SECS}",
                self.retention_secs
            )));
        }
        if self.max_staleness_secs == 0 || self.max_staleness_secs > self.retention_secs {
            return Err(ProfileError::InvalidPolicy(format!(
                "max_staleness_secs {} must be in 1..=retention_secs ({})",
                self.max_staleness_secs, self.retention_secs
            )));
        }
        if self.ring_capacity == 0 || self.ring_capacity > MAX_RING_CAPACITY {
            return Err(ProfileError::InvalidPolicy(format!(
                "ring_capacity {} outside valid range 1..={MAX_RING_CAPACITY}",
                self.ring_capacity
            )));
        }
        if self.drift_threshold_ppm == 0 || self.drift_threshold_ppm > PPM_SCALE {
            return Err(ProfileError::InvalidPolicy(format!(
                "drift_threshold_ppm {} outside valid range 1..={PPM_SCALE}",
                self.drift_threshold_ppm
            )));
        }
        if self.min_samples_for_drift < self.min_cohort_size {
            return Err(ProfileError::InvalidPolicy(format!(
                "min_samples_for_drift {} must be >= min_cohort_size {}",
                self.min_samples_for_drift, self.min_cohort_size
            )));
        }

        if let Some(occ) = self.public_occupancy_spec {
            occ.validate(secret_mask)?;
        }
        self.public_size_spec.validate(secret_mask)?;

        for h in &self.allowed_handlers {
            validate_bounded_ascii_id(h, "allowed_handler")?;
        }
        if self.allowed_handlers.len() > MAX_TRACKED_HANDLERS {
            return Err(ProfileError::InvalidPolicy(format!(
                "allowed_handlers count {} exceeds maximum {MAX_TRACKED_HANDLERS}",
                self.allowed_handlers.len()
            )));
        }

        if self.clear_private_derivatives
            && matches!(
                self.destination,
                ProfileDestination::PrivateFleetExport | ProfileDestination::PublicSummary
            )
        {
            return Err(ProfileError::UnapprovedPrivateDerivative(
                "clear_private_derivatives=true is forbidden for private_fleet_export or public_summary destinations".into(),
            ));
        }

        if let ProfileDestination::LocalDirectory(ref dir) = self.destination {
            validate_profile_directory(dir, cas_root)?;
        }

        Ok(())
    }

    /// Effective minimum cohort size for a given opted-in feature and export surface.
    pub fn effective_min_cohort_size(
        &self,
        feature: AllowedFeature,
        surface: ExportSurface,
    ) -> u64 {
        let rule_min = self
            .release_rules
            .get(&feature)
            .map_or(MIN_LOCAL_COHORT_SIZE, |r| r.min_cohort_size);
        self.min_cohort_size
            .max(rule_min)
            .max(surface.min_cohort_floor())
    }

    /// Domain-separated canonical SHA-256 digest of the policy.
    pub fn policy_digest(&self) -> Digest {
        let canon = self.to_json().to_canonical_string();
        let mut h = Hasher::new();
        h.update_domain(PROFILE_POLICY_DIGEST_DOMAIN);
        h.update_len_prefixed(canon.as_bytes());
        h.finalize()
    }

    pub fn to_json(&self) -> JsonValue {
        let features = self
            .allowed_features
            .iter()
            .map(|f| JsonValue::from(f.as_str()))
            .collect();
        let rules = self
            .release_rules
            .iter()
            .map(|(f, r)| (f.as_str().to_string(), r.to_json()))
            .collect();
        let handlers = self
            .allowed_handlers
            .iter()
            .map(|h| JsonValue::from(h.as_str()))
            .collect();
        JsonValue::object(vec![
            ("enabled", JsonValue::Bool(self.enabled)),
            ("service_id", JsonValue::from(self.service_id.as_str())),
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("purpose", JsonValue::from(self.purpose.as_str())),
            ("allowed_features", JsonValue::Array(features)),
            ("release_rules", JsonValue::Object(rules)),
            ("min_cohort_size", JsonValue::Uint(self.min_cohort_size)),
            ("retention_secs", JsonValue::Uint(self.retention_secs)),
            (
                "max_staleness_secs",
                JsonValue::Uint(self.max_staleness_secs),
            ),
            (
                "destination",
                JsonValue::Str(self.destination.to_config_string()),
            ),
            ("ring_capacity", JsonValue::from(self.ring_capacity)),
            (
                "drift_threshold_ppm",
                JsonValue::Uint(self.drift_threshold_ppm),
            ),
            (
                "min_samples_for_drift",
                JsonValue::Uint(self.min_samples_for_drift),
            ),
            (
                "public_occupancy_spec",
                self.public_occupancy_spec
                    .map_or(JsonValue::Null, |s| s.to_json()),
            ),
            ("public_size_spec", self.public_size_spec.to_json()),
            ("allowed_handlers", JsonValue::Array(handlers)),
            (
                "clear_private_derivatives",
                JsonValue::Bool(self.clear_private_derivatives),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(
            val,
            &[
                "enabled",
                "service_id",
                "owner_id",
                "purpose",
                "allowed_features",
                "release_rules",
                "min_cohort_size",
                "retention_secs",
                "max_staleness_secs",
                "destination",
                "ring_capacity",
                "drift_threshold_ppm",
                "min_samples_for_drift",
                "public_occupancy_spec",
                "public_size_spec",
                "allowed_handlers",
                "clear_private_derivatives",
            ],
            "ProfileOptInPolicy",
        )?;
        let mut allowed_features = BTreeSet::new();
        for item in val
            .req_array("allowed_features")
            .map_err(ProfileError::MalformedRecord)?
        {
            let s = item.as_str().ok_or_else(|| {
                ProfileError::MalformedRecord("allowed_features entries must be strings".into())
            })?;
            allowed_features.insert(AllowedFeature::parse(s)?);
        }
        let rules_obj = val
            .req_object("release_rules")
            .map_err(ProfileError::MalformedRecord)?
            .as_object()
            .ok_or_else(|| {
                ProfileError::MalformedRecord("release_rules must be a JSON object".into())
            })?;
        let mut release_rules = BTreeMap::new();
        for (k, v) in rules_obj {
            let feat = AllowedFeature::parse(k)?;
            let rule = FeatureReleaseRule::from_json(v)?;
            release_rules.insert(feat, rule);
        }
        let mut allowed_handlers = BTreeSet::new();
        for item in val
            .req_array("allowed_handlers")
            .map_err(ProfileError::MalformedRecord)?
        {
            let s = item.as_str().ok_or_else(|| {
                ProfileError::MalformedRecord("allowed_handlers entries must be strings".into())
            })?;
            allowed_handlers.insert(s.to_string());
        }
        let public_occupancy_spec = match val.get("public_occupancy_spec") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(PublicOccupancyFieldSpec::from_json(v)?),
        };
        let public_size_spec = match val.get("public_size_spec") {
            None | Some(JsonValue::Null) => PublicSizeFieldSpec::PublicArgAndEffectCount,
            Some(v) => PublicSizeFieldSpec::from_json(v)?,
        };
        let ring_capacity = usize::try_from(
            val.req_u64("ring_capacity")
                .map_err(ProfileError::MalformedRecord)?,
        )
        .map_err(|_| ProfileError::MalformedRecord("ring_capacity overflow".into()))?;
        Ok(Self {
            enabled: val
                .req_bool("enabled")
                .map_err(ProfileError::MalformedRecord)?,
            service_id: val
                .req_str("service_id")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            owner_id: val
                .req_str("owner_id")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            purpose: ProfilePurpose::parse(
                val.req_str("purpose")
                    .map_err(ProfileError::MalformedRecord)?,
            )?,
            allowed_features,
            release_rules,
            min_cohort_size: val
                .req_u64("min_cohort_size")
                .map_err(ProfileError::MalformedRecord)?,
            retention_secs: val
                .req_u64("retention_secs")
                .map_err(ProfileError::MalformedRecord)?,
            max_staleness_secs: val
                .req_u64("max_staleness_secs")
                .map_err(ProfileError::MalformedRecord)?,
            destination: ProfileDestination::parse(
                val.req_str("destination")
                    .map_err(ProfileError::MalformedRecord)?,
            )?,
            ring_capacity,
            drift_threshold_ppm: val
                .req_u64("drift_threshold_ppm")
                .map_err(ProfileError::MalformedRecord)?,
            min_samples_for_drift: val
                .req_u64("min_samples_for_drift")
                .map_err(ProfileError::MalformedRecord)?,
            public_occupancy_spec,
            public_size_spec,
            allowed_handlers,
            clear_private_derivatives: val
                .req_bool("clear_private_derivatives")
                .map_err(ProfileError::MalformedRecord)?,
        })
    }
}

fn validate_profile_directory(dir: &Path, cas_root: Option<&Path>) -> Result<(), ProfileError> {
    if dir.as_os_str().is_empty() {
        return Err(ProfileError::UnsafeDestinationPath(
            "profile destination directory must be non-empty".into(),
        ));
    }
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(ProfileError::UnsafeDestinationPath(format!(
                    "refusing symlink for profile directory {}",
                    dir.display()
                )));
            }
            if !meta.file_type().is_dir() {
                return Err(ProfileError::UnsafeDestinationPath(format!(
                    "profile destination {} is not a directory",
                    dir.display()
                )));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => {
            return Err(ProfileError::UnsafeDestinationPath(format!(
                "failed to inspect profile directory {}: {e}",
                dir.display()
            )));
        }
    }
    if let Some(cas) = cas_root {
        reject_path_overlapping_cas(dir, "profile destination directory", cas, true)
            .map_err(ProfileError::UnsafeDestinationPath)?;
    }
    let canon =
        canonicalize_with_existing_ancestor(dir).map_err(ProfileError::UnsafeDestinationPath)?;
    if canon.components().any(|c| c.as_os_str() == ".cas") {
        return Err(ProfileError::UnsafeDestinationPath(format!(
            "refusing profile destination '{}' inside .cas/ store",
            dir.display()
        )));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Strict Feature Authorization Gate
// ---------------------------------------------------------------------------

/// Candidate derived-feature request evaluated by [`FeatureAuthGate`] BEFORE collection or export.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DerivedFeatureRequest {
    pub feature_id: String,
    pub feature_kind: String,
    pub source_fields: Vec<String>,
    pub source_word_indices: Vec<usize>,
    pub source_handler_args: Vec<(String, usize)>,
    pub release_rule_id: Option<String>,
    pub cohort_key: Option<String>,
    pub is_private_derivative: bool,
}

impl DerivedFeatureRequest {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("feature_id", JsonValue::from(self.feature_id.as_str())),
            ("feature_kind", JsonValue::from(self.feature_kind.as_str())),
            (
                "source_fields",
                JsonValue::Array(
                    self.source_fields
                        .iter()
                        .map(|s| JsonValue::from(s.as_str()))
                        .collect(),
                ),
            ),
            (
                "source_word_indices",
                JsonValue::Array(
                    self.source_word_indices
                        .iter()
                        .copied()
                        .map(JsonValue::from)
                        .collect(),
                ),
            ),
            (
                "source_handler_args",
                JsonValue::Array(
                    self.source_handler_args
                        .iter()
                        .map(|(h, idx)| {
                            JsonValue::Array(vec![
                                JsonValue::from(h.as_str()),
                                JsonValue::from(*idx),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "release_rule_id",
                self.release_rule_id
                    .as_deref()
                    .map_or(JsonValue::Null, JsonValue::from),
            ),
            (
                "cohort_key",
                self.cohort_key
                    .as_deref()
                    .map_or(JsonValue::Null, JsonValue::from),
            ),
            (
                "is_private_derivative",
                JsonValue::Bool(self.is_private_derivative),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(
            val,
            &[
                "feature_id",
                "feature_kind",
                "source_fields",
                "source_word_indices",
                "source_handler_args",
                "release_rule_id",
                "cohort_key",
                "is_private_derivative",
            ],
            "DerivedFeatureRequest",
        )?;
        let mut source_fields = Vec::new();
        for item in val
            .req_array("source_fields")
            .map_err(ProfileError::MalformedRecord)?
        {
            source_fields.push(
                item.as_str()
                    .ok_or_else(|| {
                        ProfileError::MalformedRecord(
                            "source_fields entries must be strings".into(),
                        )
                    })?
                    .to_string(),
            );
        }
        let mut source_word_indices = Vec::new();
        for item in val
            .req_array("source_word_indices")
            .map_err(ProfileError::MalformedRecord)?
        {
            let u = item.as_u64().ok_or_else(|| {
                ProfileError::MalformedRecord("source_word_indices entries must be integers".into())
            })?;
            source_word_indices.push(usize::try_from(u).map_err(|_| {
                ProfileError::MalformedRecord("source_word_indices overflow".into())
            })?);
        }
        let mut source_handler_args = Vec::new();
        for item in val
            .req_array("source_handler_args")
            .map_err(ProfileError::MalformedRecord)?
        {
            let pair = item.as_array().ok_or_else(|| {
                ProfileError::MalformedRecord(
                    "source_handler_args entries must be [handler, arg_idx]".into(),
                )
            })?;
            if pair.len() != 2 {
                return Err(ProfileError::MalformedRecord(
                    "source_handler_args pair must have length 2".into(),
                ));
            }
            let h = pair[0]
                .as_str()
                .ok_or_else(|| {
                    ProfileError::MalformedRecord("handler name in pair must be string".into())
                })?
                .to_string();
            let idx = usize::try_from(pair[1].as_u64().ok_or_else(|| {
                ProfileError::MalformedRecord("arg index in pair must be integer".into())
            })?)
            .map_err(|_| ProfileError::MalformedRecord("handler arg index overflow".into()))?;
            source_handler_args.push((h, idx));
        }
        let release_rule_id = match val.get("release_rule_id") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) => Some(s.clone()),
            Some(_) => {
                return Err(ProfileError::MalformedRecord(
                    "release_rule_id must be string or null".into(),
                ));
            }
        };
        let cohort_key = match val.get("cohort_key") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) => Some(s.clone()),
            Some(_) => {
                return Err(ProfileError::MalformedRecord(
                    "cohort_key must be string or null".into(),
                ));
            }
        };
        Ok(Self {
            feature_id: val
                .req_str("feature_id")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            feature_kind: val
                .req_str("feature_kind")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            source_fields,
            source_word_indices,
            source_handler_args,
            release_rule_id,
            cohort_key,
            is_private_derivative: val
                .req_bool("is_private_derivative")
                .map_err(ProfileError::MalformedRecord)?,
        })
    }
}

/// Fail-closed feature authorization gate.
///
/// Rejects unauthorized feature kinds, missing opt-ins, missing/mismatched release rules,
/// secret-correlated fields (even if no raw secret value appears in the derived bucket),
/// identifying cohort keys (e.g. `per_bidder`, `user_id`), and uncleared private derivatives.
pub struct FeatureAuthGate;

impl FeatureAuthGate {
    /// Fail-closed authorization of a derived-feature request using closed allowlists.
    pub fn authorize_request(
        policy: &ProfileOptInPolicy,
        secret_mask: &SecretMask,
        req: &DerivedFeatureRequest,
        target_surface: ExportSurface,
    ) -> Result<AllowedFeature, ProfileError> {
        if !policy.enabled {
            return Err(ProfileError::ProfilingDisabled);
        }
        validate_bounded_ascii_id(&req.feature_id, "feature_id")?;

        // Screen private derivatives both via explicit flag and normalized identifiers
        // (`learnedWeights`, `model_weights`, `proposed-constants`, `tuned_constants`, etc.).
        let implies_private_derivative = req.is_private_derivative
            || has_private_derivative_token(&req.feature_id)
            || req
                .source_fields
                .iter()
                .any(|f| has_private_derivative_token(f));
        if implies_private_derivative
            && (!policy.clear_private_derivatives
                || matches!(
                    target_surface,
                    ExportSurface::FleetExport | ExportSurface::PublicSummary
                ))
        {
            return Err(ProfileError::UnapprovedPrivateDerivative(
                req.feature_id.clone(),
            ));
        }

        // Closed cohort-key rule: reject ANY `Some(cohort_key)` fail-closed (windows are pinned
        // strictly by `ProfilePin`; sub-cohort keys like `per-user`, `customer_id`, `tenant_id`,
        // `per_buyer`, `wallet_addr`, `uid`, `per_bidder` are never permitted).
        if let Some(ref ck) = req.cohort_key {
            return Err(ProfileError::IdentifyingCohortKey {
                feature_id: req.feature_id.clone(),
                key: ck.clone(),
            });
        }
        if has_identifying_cohort_token(&req.feature_id) {
            return Err(ProfileError::IdentifyingCohortKey {
                feature_id: req.feature_id.clone(),
                key: req.feature_id.clone(),
            });
        }

        // Check feature kind against the strict closed public allowlist.
        let allowed_feat = AllowedFeature::parse(&req.feature_kind)?;
        if !policy.allowed_features.contains(&allowed_feat) {
            return Err(ProfileError::FeatureNotOptedIn(
                allowed_feat.as_str().to_string(),
            ));
        }

        // Verify explicit FeatureReleaseRule matches policy.
        let rule = policy
            .release_rules
            .get(&allowed_feat)
            .ok_or_else(|| ProfileError::MissingReleaseRule(allowed_feat.as_str().to_string()))?;
        let req_rule_id = req.release_rule_id.as_deref().ok_or_else(|| {
            ProfileError::MissingReleaseRule(format!(
                "{} (request omitted release_rule_id)",
                req.feature_id
            ))
        })?;
        if req_rule_id != rule.release_rule_id {
            return Err(ProfileError::MissingReleaseRule(format!(
                "{} (release_rule_id '{}' does not match policy rule '{}')",
                req.feature_id, req_rule_id, rule.release_rule_id
            )));
        }

        // Reject any source state word index in SecretMask.
        for &word_idx in &req.source_word_indices {
            if secret_mask.is_secret_word(word_idx) {
                return Err(ProfileError::SecretCorrelatedFeature {
                    feature_id: req.feature_id.clone(),
                    detail: format!(
                        "source_word_index {word_idx} is secret-classified in SecretMask"
                    ),
                });
            }
        }

        // Check `source_handler_args` case-insensitively against SecretMask AND forbid ALL raw
        // handler-argument sources fail-closed (coarse aggregates never read raw handler args).
        for (hname, arg_idx) in &req.source_handler_args {
            let matches_secret_arg = secret_mask
                .handler_name_args
                .iter()
                .any(|(sh, sidx)| *sidx == *arg_idx && sh.eq_ignore_ascii_case(hname))
                || secret_mask
                    .handler_args
                    .iter()
                    .any(|(_, sidx)| *sidx == *arg_idx);
            if matches_secret_arg {
                return Err(ProfileError::SecretCorrelatedFeature {
                    feature_id: req.feature_id.clone(),
                    detail: format!(
                        "handler '{hname}' arg {arg_idx} is secret-classified in SecretMask"
                    ),
                });
            }
        }
        if let Some((hname, arg_idx)) = req.source_handler_args.first() {
            return Err(ProfileError::SecretCorrelatedFeature {
                feature_id: req.feature_id.clone(),
                detail: format!(
                    "raw handler argument source ('{hname}', arg {arg_idx}) is forbidden: only closed public aggregates are allowed"
                ),
            });
        }

        // Reject any source field attempting to read a secret-classified reply.
        if (!secret_mask.secret_reply_cmds.is_empty()
            || !secret_mask.secret_reply_handlers.is_empty())
            && req
                .source_fields
                .iter()
                .any(|f| normalize_screening_id(f).contains("reply"))
        {
            return Err(ProfileError::SecretCorrelatedFeature {
                feature_id: req.feature_id.clone(),
                detail: "source_fields references reply on a secret-reply machine".into(),
            });
        }

        // Require non-empty `source_fields` belonging strictly to the closed per-`AllowedFeature`
        // public source-field allowlist, with strict timing-channel gating on latency fields.
        if req.source_fields.is_empty() {
            return Err(ProfileError::SecretCorrelatedFeature {
                feature_id: req.feature_id.clone(),
                detail: "source_fields must declare at least one allowlisted public source field"
                    .into(),
            });
        }
        let wall_latency_permitted = allowed_feat == AllowedFeature::AggregateCostLatency
            && rule.allow_wall_latency
            && rule.granularity != BucketGranularity::ConstantCostModelOnly
            && (secret_mask.is_empty() || rule.timing_channel_cleared);

        for field in &req.source_fields {
            if is_timing_source_field(field) && !wall_latency_permitted {
                return Err(ProfileError::SecretTimingChannelNotCleared(format!(
                    "timing/latency source field '{field}' is forbidden when wall latency is disabled or secret timing channel is not cleared"
                )));
            }
            let allowed = match allowed_feat {
                AllowedFeature::PublicSizeBuckets => {
                    ALLOWED_SOURCE_FIELDS_SIZE.contains(&field.as_str())
                }
                AllowedFeature::HandlerFrequencies => {
                    ALLOWED_SOURCE_FIELDS_HANDLER.contains(&field.as_str())
                }
                AllowedFeature::OccupancyBuckets => {
                    ALLOWED_SOURCE_FIELDS_OCCUPANCY.contains(&field.as_str())
                }
                AllowedFeature::DeltaBuckets => {
                    ALLOWED_SOURCE_FIELDS_DELTA.contains(&field.as_str())
                }
                AllowedFeature::AllowedOpSequences => {
                    ALLOWED_SOURCE_FIELDS_OPSEQ.contains(&field.as_str())
                }
                AllowedFeature::AggregateCostLatency => {
                    ALLOWED_SOURCE_FIELDS_STATIC_COST.contains(&field.as_str())
                        || (wall_latency_permitted
                            && ALLOWED_SOURCE_FIELDS_WALL_LATENCY.contains(&field.as_str()))
                }
            };
            if !allowed {
                return Err(ProfileError::SecretCorrelatedFeature {
                    feature_id: req.feature_id.clone(),
                    detail: format!(
                        "source field '{field}' is not in closed public source-field allowlist for '{}'",
                        allowed_feat.as_str()
                    ),
                });
            }
        }

        // Defense-in-depth normalized secret-name screening on `feature_id`.
        if has_secret_token(&req.feature_id) {
            return Err(ProfileError::SecretCorrelatedFeature {
                feature_id: req.feature_id.clone(),
                detail: format!(
                    "feature_id '{}' correlates with protected/secret/raw/entropy data",
                    req.feature_id
                ),
            });
        }

        // Enforce surface k-anonymity floor.
        let floor = target_surface.min_cohort_floor();
        if policy.min_cohort_size < floor {
            return Err(ProfileError::InsufficientCohortSize {
                surface: target_surface,
                required: floor,
                configured: policy.min_cohort_size,
            });
        }

        Ok(allowed_feat)
    }

    /// Validates that a raw bucket key belongs strictly to an opted-in feature family,
    /// matches closed coarse bucket vocabularies, obeys timing-channel clearance for `lat_us:*`,
    /// enforces `allowed_handlers` membership for `handler:*` / `opseq:*`, and passes
    /// `wrela_policy::search::ProfileSnapshot` identifier rules.
    pub fn validate_bucket_key(
        policy: &ProfileOptInPolicy,
        secret_mask: &SecretMask,
        key: &str,
    ) -> Result<AllowedFeature, ProfileError> {
        validate_bounded_ascii_id(key, "profile bucket key")?;
        if has_identifying_cohort_token(key) {
            return Err(ProfileError::IdentifyingCohortKey {
                feature_id: key.to_string(),
                key: key.to_string(),
            });
        }
        if has_private_derivative_token(key) {
            return Err(ProfileError::UnapprovedPrivateDerivative(key.to_string()));
        }

        let ensure_opted_in = |feat: AllowedFeature| -> Result<&FeatureReleaseRule, ProfileError> {
            if !policy.allowed_features.contains(&feat) {
                return Err(ProfileError::FeatureNotOptedIn(feat.as_str().to_string()));
            }
            policy
                .release_rules
                .get(&feat)
                .ok_or_else(|| ProfileError::MissingReleaseRule(feat.as_str().to_string()))
        };

        if key.starts_with("size:") {
            let _ = ensure_opted_in(AllowedFeature::PublicSizeBuckets)?;
            if ALLOWED_SIZE_BUCKETS.contains(&key) {
                return Ok(AllowedFeature::PublicSizeBuckets);
            }
            return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
        }
        if key.starts_with("occ:") {
            let _ = ensure_opted_in(AllowedFeature::OccupancyBuckets)?;
            if ALLOWED_OCCUPANCY_BUCKETS.contains(&key) {
                return Ok(AllowedFeature::OccupancyBuckets);
            }
            return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
        }
        if key.starts_with("delta:") {
            let _ = ensure_opted_in(AllowedFeature::DeltaBuckets)?;
            if ALLOWED_DELTA_BUCKETS.contains(&key) {
                return Ok(AllowedFeature::DeltaBuckets);
            }
            return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
        }
        if key.starts_with("decision:") {
            let _ = ensure_opted_in(AllowedFeature::HandlerFrequencies)?;
            if ALLOWED_DECISION_BUCKETS.contains(&key) {
                return Ok(AllowedFeature::HandlerFrequencies);
            }
            return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
        }
        if key.starts_with("cost_alu:") {
            let _ = ensure_opted_in(AllowedFeature::AggregateCostLatency)?;
            if ALLOWED_COST_ALU_BUCKETS.contains(&key) {
                return Ok(AllowedFeature::AggregateCostLatency);
            }
            return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
        }
        if key.starts_with("lat_us:") {
            let rule = ensure_opted_in(AllowedFeature::AggregateCostLatency)?;
            if !rule.allow_wall_latency
                || rule.granularity == BucketGranularity::ConstantCostModelOnly
                || (!secret_mask.is_empty() && !rule.timing_channel_cleared)
            {
                return Err(ProfileError::SecretTimingChannelNotCleared(format!(
                    "bucket key '{key}' is forbidden when wall latency is disabled or secret timing channel is not cleared"
                )));
            }
            if ALLOWED_LATENCY_US_BUCKETS.contains(&key) {
                return Ok(AllowedFeature::AggregateCostLatency);
            }
            return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
        }
        if let Some(h) = key.strip_prefix("handler:") {
            let _ = ensure_opted_in(AllowedFeature::HandlerFrequencies)?;
            if !is_valid_handler_label(h) {
                return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
            }
            if !policy.allowed_handlers.is_empty() {
                if h == UNKNOWN_HANDLER_LABEL || policy.allowed_handlers.contains(h) {
                    return Ok(AllowedFeature::HandlerFrequencies);
                }
                return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
            }
            if has_secret_token(h) {
                return Err(ProfileError::SecretCorrelatedFeature {
                    feature_id: key.to_string(),
                    detail: format!("bucket key '{key}' contains forbidden secret/raw token"),
                });
            }
            return Ok(AllowedFeature::HandlerFrequencies);
        }
        if let Some(rest) = key.strip_prefix("opseq:") {
            let _ = ensure_opted_in(AllowedFeature::AllowedOpSequences)?;
            let Some((h1, h2)) = rest.split_once(':') else {
                return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
            };
            if h2.contains(':')
                || !is_valid_handler_label(h1)
                || !is_valid_handler_label(h2)
                || h1 == UNKNOWN_HANDLER_LABEL
                || h2 == UNKNOWN_HANDLER_LABEL
            {
                return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
            }
            if !policy.allowed_handlers.is_empty() {
                if policy.allowed_handlers.contains(h1) && policy.allowed_handlers.contains(h2) {
                    return Ok(AllowedFeature::AllowedOpSequences);
                }
                return Err(ProfileError::UnauthorizedFeatureKind(key.to_string()));
            }
            if has_secret_token(h1) || has_secret_token(h2) {
                return Err(ProfileError::SecretCorrelatedFeature {
                    feature_id: key.to_string(),
                    detail: format!("bucket key '{key}' contains forbidden secret/raw token"),
                });
            }
            return Ok(AllowedFeature::AllowedOpSequences);
        }

        if has_secret_token(key) {
            return Err(ProfileError::SecretCorrelatedFeature {
                feature_id: key.to_string(),
                detail: format!("bucket key '{key}' contains forbidden secret/raw token"),
            });
        }
        Err(ProfileError::UnauthorizedFeatureKind(key.to_string()))
    }
}

// ---------------------------------------------------------------------------
// Profile Pin & Handoff Boundary Attribution (NEVER in BehaviorId!)
// ---------------------------------------------------------------------------

/// Attribution pin for a production profile window.
///
/// Binds every sample and window strictly to
/// `(service_id, activation_id, behavior_id, realization_id, target_id, plan_id, host_class)`.
/// NEVER hashed into `BehaviorId`!
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProfilePin {
    pub service_id: String,
    pub activation_id: String,
    pub behavior_id: BehaviorId,
    pub realization_id: Digest,
    pub target_id: TargetId,
    pub plan_id: ExecutionPlanId,
    pub host_class: String,
}

impl ProfilePin {
    pub fn validate(&self) -> Result<(), ProfileError> {
        validate_bounded_ascii_id(&self.service_id, "service_id")?;
        validate_bounded_ascii_id(&self.activation_id, "activation_id")?;
        validate_bounded_ascii_id(&self.host_class, "host_class")?;
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("service_id", JsonValue::from(self.service_id.as_str())),
            (
                "activation_id",
                JsonValue::from(self.activation_id.as_str()),
            ),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "realization_id",
                JsonValue::Str(self.realization_id.to_hex()),
            ),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("plan_id", JsonValue::Str(self.plan_id.to_hex())),
            ("host_class", JsonValue::from(self.host_class.as_str())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(
            val,
            &[
                "service_id",
                "activation_id",
                "behavior_id",
                "realization_id",
                "target_id",
                "plan_id",
                "host_class",
            ],
            "ProfilePin",
        )?;
        let pin = Self {
            service_id: val
                .req_str("service_id")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            activation_id: val
                .req_str("activation_id")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            behavior_id: BehaviorId::new(req_digest(val, "behavior_id")?),
            realization_id: req_digest(val, "realization_id")?,
            target_id: TargetId::new(req_digest(val, "target_id")?),
            plan_id: ExecutionPlanId::new(req_digest(val, "plan_id")?),
            host_class: val
                .req_str("host_class")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
        };
        pin.validate()?;
        Ok(pin)
    }
}

/// Reason a production profile window was sealed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WindowCloseReason {
    ScheduledRollover,
    HandoffBoundary {
        incoming_activation_id: String,
        incoming_realization_id: Digest,
        incoming_target_id: TargetId,
        incoming_plan_id: ExecutionPlanId,
    },
    ManualFlush,
    Shutdown,
}

impl WindowCloseReason {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::ScheduledRollover => {
                JsonValue::object(vec![("kind", JsonValue::from("scheduled_rollover"))])
            }
            Self::HandoffBoundary {
                incoming_activation_id,
                incoming_realization_id,
                incoming_target_id,
                incoming_plan_id,
            } => JsonValue::object(vec![
                ("kind", JsonValue::from("handoff_boundary")),
                (
                    "incoming_activation_id",
                    JsonValue::from(incoming_activation_id.as_str()),
                ),
                (
                    "incoming_realization_id",
                    JsonValue::Str(incoming_realization_id.to_hex()),
                ),
                (
                    "incoming_target_id",
                    JsonValue::Str(incoming_target_id.to_hex()),
                ),
                (
                    "incoming_plan_id",
                    JsonValue::Str(incoming_plan_id.to_hex()),
                ),
            ]),
            Self::ManualFlush => JsonValue::object(vec![("kind", JsonValue::from("manual_flush"))]),
            Self::Shutdown => JsonValue::object(vec![("kind", JsonValue::from("shutdown"))]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(
            val,
            &[
                "kind",
                "incoming_activation_id",
                "incoming_realization_id",
                "incoming_target_id",
                "incoming_plan_id",
            ],
            "WindowCloseReason",
        )?;
        match val.req_str("kind").map_err(ProfileError::MalformedRecord)? {
            "scheduled_rollover" => Ok(Self::ScheduledRollover),
            "handoff_boundary" => {
                let incoming_activation_id = val
                    .req_str("incoming_activation_id")
                    .map_err(ProfileError::MalformedRecord)?
                    .to_string();
                validate_bounded_ascii_id(&incoming_activation_id, "incoming_activation_id")?;
                Ok(Self::HandoffBoundary {
                    incoming_activation_id,
                    incoming_realization_id: req_digest(val, "incoming_realization_id")?,
                    incoming_target_id: TargetId::new(req_digest(val, "incoming_target_id")?),
                    incoming_plan_id: ExecutionPlanId::new(req_digest(val, "incoming_plan_id")?),
                })
            }
            "manual_flush" => Ok(Self::ManualFlush),
            "shutdown" => Ok(Self::Shutdown),
            other => Err(ProfileError::MalformedRecord(format!(
                "unsupported WindowCloseReason kind '{other}'"
            ))),
        }
    }
}

// ---------------------------------------------------------------------------
// Strictly Public Observation Sample (Type-Level Exclusion of Secrets)
// ---------------------------------------------------------------------------

/// Coarse public decision outcome class for a handled event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PublicDecisionKind {
    Ok,
    Reject,
    CapabilityDenied,
}

impl PublicDecisionKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Ok => "ok",
            Self::Reject => "reject",
            Self::CapabilityDenied => "capability_denied",
        }
    }

    pub fn from_decision_str(raw: &str) -> Self {
        match raw.trim() {
            "ok" | "accepted" => Self::Ok,
            "capability_denied" => Self::CapabilityDenied,
            _ => Self::Reject,
        }
    }
}

/// Strictly public observation sample extracted from a `SidecarEventFrame`.
///
/// By construction, this type CANNOT hold raw request argument values, secret state words,
/// secret replies, effect arguments, credentials, or explicit entropy seeds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicObservationSample {
    pub observed_unix_secs: u64,
    pub service_id: String,
    pub activation_id: String,
    pub behavior_id: BehaviorId,
    pub realization_id: Digest,
    pub target_id: TargetId,
    pub plan_id: ExecutionPlanId,
    pub host_class: String,
    pub handler_name: String,
    pub decision: PublicDecisionKind,
    /// Public working-set / non-secret size units (NEVER secret-derived).
    pub public_size_units: u64,
    /// Count of NON-SECRET state words mutated by this step.
    pub public_delta_words: u64,
    /// Exact integer occupancy ratio in `[0, PPM_SCALE]` over declared PUBLIC `(count, cap)`.
    pub occupancy_ratio_ppm: Option<u64>,
    /// Verified static representative ALU cost (deterministic, secret-independent).
    pub static_cost_alu: u64,
    /// Wall-clock execution latency in microseconds (`None` whenever timing is suppressed).
    pub wall_latency_us: Option<u64>,
}

impl PublicObservationSample {
    /// Checks exact equality across ALL 7 `ProfilePin` fields.
    pub fn matches_pin(&self, pin: &ProfilePin) -> bool {
        self.service_id == pin.service_id
            && self.activation_id == pin.activation_id
            && self.behavior_id == pin.behavior_id
            && self.realization_id == pin.realization_id
            && self.target_id == pin.target_id
            && self.plan_id == pin.plan_id
            && self.host_class == pin.host_class
    }

    /// Extracts ONLY strictly public aggregate signals from a `SidecarEventFrame`.
    ///
    /// Ignores `public_args` raw values, `reply` raw values, `effects` raw arguments,
    /// `explicit_entropy_seed`, and every state word index marked secret in `secret_mask` or
    /// `frame.redacted_word_indices`.
    pub fn from_sidecar_event(
        frame: &SidecarEventFrame,
        pin: &ProfilePin,
        policy: &ProfileOptInPolicy,
        secret_mask: &SecretMask,
        static_cost_alu: u64,
        observed_unix_secs: u64,
    ) -> Self {
        let redacted_words: BTreeSet<usize> = secret_mask
            .word_indices
            .iter()
            .copied()
            .chain(frame.redacted_word_indices.iter().copied())
            .collect();

        // Count ONLY non-secret state word mutations.
        let max_len = frame
            .public_pre_state
            .len()
            .max(frame.public_post_state.len());
        let mut public_delta_words = 0u64;
        let mut public_state_words = 0u64;
        for idx in 0..max_len {
            if redacted_words.contains(&idx) {
                continue;
            }
            public_state_words += 1;
            let pre = frame.public_pre_state.get(idx).copied().unwrap_or(0);
            let post = frame.public_post_state.get(idx).copied().unwrap_or(0);
            if pre != post {
                public_delta_words += 1;
            }
        }

        // Compute public size units strictly from non-secret inputs/state (defense in depth:
        // take the union of frame-reported redacted arg indices and SecretMask arg indices).
        let mut redacted_args: BTreeSet<usize> =
            frame.redacted_arg_indices.iter().copied().collect();
        for arg_idx in 0..frame.handler_arity {
            if secret_mask.is_secret_handler_arg_for(frame.cmd, &frame.handler_name, arg_idx) {
                redacted_args.insert(arg_idx);
            }
        }
        let non_secret_args = frame.handler_arity.saturating_sub(redacted_args.len()) as u64;
        let public_size_units = match policy.public_size_spec {
            PublicSizeFieldSpec::PublicArgAndEffectCount => {
                non_secret_args.saturating_add(frame.effects.len() as u64)
            }
            PublicSizeFieldSpec::PublicStateWordIndex(idx) => {
                if redacted_words.contains(&idx) {
                    0
                } else {
                    frame.public_post_state.get(idx).copied().unwrap_or(0)
                }
            }
            PublicSizeFieldSpec::PublicStateWordCount => public_state_words,
        };

        // Compute public occupancy ratio strictly from declared non-secret words.
        let occupancy_ratio_ppm = policy.public_occupancy_spec.and_then(|spec| {
            if redacted_words.contains(&spec.count_word_index) {
                return None;
            }
            let count = frame
                .public_post_state
                .get(spec.count_word_index)
                .copied()?;
            let cap = match spec.capacity_source {
                CapacitySource::WordIndex(cap_idx) => {
                    if redacted_words.contains(&cap_idx) {
                        return None;
                    }
                    frame.public_post_state.get(cap_idx).copied()?
                }
                CapacitySource::FixedMax(max) => max,
            };
            compute_occupancy_ppm(count, cap)
        });

        // Suppress wall-clock latency unless explicitly permitted and timing-safe.
        // Treat non-empty frame redaction metadata as secret-bearing even if `secret_mask` is empty.
        let secret_bearing = !secret_mask.is_empty()
            || !frame.redacted_word_indices.is_empty()
            || !frame.redacted_arg_indices.is_empty()
            || frame.reply_redacted;
        let allow_wall = policy
            .release_rules
            .get(&AllowedFeature::AggregateCostLatency)
            .is_some_and(|rule| {
                rule.allow_wall_latency
                    && rule.granularity != BucketGranularity::ConstantCostModelOnly
                    && (!secret_bearing || rule.timing_channel_cleared)
            });
        let wall_latency_us = if allow_wall {
            let lat = if frame.total_latency_us > 0 {
                frame.total_latency_us
            } else {
                frame.primary_exec_us
            };
            Some(lat)
        } else {
            None
        };

        Self {
            observed_unix_secs,
            service_id: pin.service_id.clone(),
            activation_id: pin.activation_id.clone(),
            behavior_id: pin.behavior_id,
            realization_id: pin.realization_id,
            target_id: pin.target_id,
            plan_id: pin.plan_id,
            host_class: pin.host_class.clone(),
            handler_name: sanitize_handler_label(&frame.handler_name),
            decision: PublicDecisionKind::from_decision_str(&frame.decision),
            public_size_units,
            public_delta_words,
            occupancy_ratio_ppm,
            static_cost_alu,
            wall_latency_us,
        }
    }
}

/// Exact integer occupancy ratio in `[0, PPM_SCALE]` (returns `None` when `cap == 0`).
pub fn compute_occupancy_ppm(count: u64, cap: u64) -> Option<u64> {
    if cap == 0 {
        return None;
    }
    let clamped = count.min(cap) as u128;
    let ppm = (clamped * u128::from(PPM_SCALE)) / u128::from(cap);
    Some(ppm as u64)
}

// ---------------------------------------------------------------------------
// Deterministic Float-Free Coarse Bucketing Rules
// ---------------------------------------------------------------------------

pub const fn size_bucket_key(units: u64) -> &'static str {
    match units {
        0 => "size:0",
        1..=4 => "size:1_4",
        5..=16 => "size:5_16",
        17..=64 => "size:17_64",
        65..=256 => "size:65_256",
        _ => "size:257_plus",
    }
}

pub const fn occupancy_bucket_key(ratio_ppm: u64) -> &'static str {
    match ratio_ppm {
        0 => "occ:0pct",
        1..=250_000 => "occ:1_25pct",
        250_001..=500_000 => "occ:26_50pct",
        500_001..=750_000 => "occ:51_75pct",
        _ => "occ:76_100pct",
    }
}

pub const fn delta_bucket_key(mutated_public_words: u64) -> &'static str {
    match mutated_public_words {
        0 => "delta:0",
        1 => "delta:1",
        2..=4 => "delta:2_4",
        _ => "delta:5_plus",
    }
}

pub const fn cost_alu_bucket_key(static_cost_alu: u64) -> &'static str {
    match static_cost_alu {
        0..=64 => "cost_alu:0_64",
        65..=256 => "cost_alu:65_256",
        257..=1024 => "cost_alu:257_1024",
        _ => "cost_alu:1025_plus",
    }
}

pub const fn latency_us_bucket_key(lat_us: u64) -> &'static str {
    match lat_us {
        0..=100 => "lat_us:0_100",
        101..=1_000 => "lat_us:101_1000",
        1_001..=10_000 => "lat_us:1001_10000",
        10_001..=100_000 => "lat_us:10001_100000",
        _ => "lat_us:100001_plus",
    }
}

pub fn bucket_family_name(bucket_key: &str) -> Option<&'static str> {
    if bucket_key.starts_with("size:") {
        Some("size")
    } else if bucket_key.starts_with("handler:") {
        Some("handler")
    } else if bucket_key.starts_with("decision:") {
        Some("decision")
    } else if bucket_key.starts_with("occ:") {
        Some("occ")
    } else if bucket_key.starts_with("delta:") {
        Some("delta")
    } else if bucket_key.starts_with("opseq:") {
        Some("opseq")
    } else if bucket_key.starts_with("cost_alu:") {
        Some("cost_alu")
    } else if bucket_key.starts_with("lat_us:") {
        Some("lat_us")
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Bounded Nonblocking Ring & `SidecarSink` Adapter
// ---------------------------------------------------------------------------

/// Bounded nonblocking FIFO ring buffer for [`PublicObservationSample`]s.
///
/// Primary serving threads call [`NonBlockingProfileRing::try_push`] using `try_lock`:
/// if the queue is full OR contended, the sample is dropped immediately in O(1) with
/// exact `dropped_samples` accounting and ZERO backpressure on primary execution.
#[derive(Clone)]
pub struct NonBlockingProfileRing {
    capacity: usize,
    queue: Arc<Mutex<VecDeque<PublicObservationSample>>>,
    accepted_total: Arc<AtomicU64>,
    dropped_since_drain: Arc<AtomicU64>,
    dropped_total: Arc<AtomicU64>,
}

impl NonBlockingProfileRing {
    pub fn new(capacity: usize) -> Self {
        let cap = capacity.clamp(1, MAX_RING_CAPACITY);
        Self {
            capacity: cap,
            queue: Arc::new(Mutex::new(VecDeque::with_capacity(cap.min(1024)))),
            accepted_total: Arc::new(AtomicU64::new(0)),
            dropped_since_drain: Arc::new(AtomicU64::new(0)),
            dropped_total: Arc::new(AtomicU64::new(0)),
        }
    }

    pub const fn capacity(&self) -> usize {
        self.capacity
    }

    /// Nonblocking push: returns `true` if enqueued, `false` if saturated or contended.
    pub fn try_push(&self, sample: PublicObservationSample) -> bool {
        match self.queue.try_lock() {
            Ok(mut q) => {
                if q.len() >= self.capacity {
                    atomic_saturating_inc(&self.dropped_since_drain);
                    atomic_saturating_inc(&self.dropped_total);
                    false
                } else {
                    q.push_back(sample);
                    atomic_saturating_inc(&self.accepted_total);
                    true
                }
            }
            Err(_) => {
                atomic_saturating_inc(&self.dropped_since_drain);
                atomic_saturating_inc(&self.dropped_total);
                false
            }
        }
    }

    /// Records an explicit nonblocking drop (e.g. contention on sink metadata lock).
    pub fn record_drop(&self) {
        atomic_saturating_inc(&self.dropped_since_drain);
        atomic_saturating_inc(&self.dropped_total);
    }

    /// Drains all currently queued samples and atomically collects any drops since the last drain.
    pub fn drain_with_drops(&self) -> (Vec<PublicObservationSample>, u64) {
        let mut samples = Vec::new();
        if let Ok(mut q) = self.queue.lock() {
            samples.reserve(q.len());
            while let Some(s) = q.pop_front() {
                samples.push(s);
            }
        }
        let drops = self.dropped_since_drain.swap(0, Ordering::AcqRel);
        (samples, drops)
    }

    pub fn queued_len(&self) -> usize {
        self.queue.lock().map_or(0, |q| q.len())
    }

    pub fn accepted_total(&self) -> u64 {
        self.accepted_total.load(Ordering::Acquire)
    }

    pub fn dropped_total(&self) -> u64 {
        self.dropped_total.load(Ordering::Acquire)
    }
}

/// Nonblocking [`SidecarSink`] adapter that plugs directly into Tier 1
/// `ServeCoreRuntime::add_sidecar_sink`.
///
/// When profiling is disabled (`!policy.enabled`), emits zero samples and writes zero bytes.
/// When enabled, projects each `SidecarEventFrame` into a strictly public
/// [`PublicObservationSample`] and pushes it into [`NonBlockingProfileRing`] without blocking.
pub struct ProfileSidecarSink {
    policy: ProfileOptInPolicy,
    pin: Arc<Mutex<ProfilePin>>,
    secret_mask: SecretMask,
    ring: NonBlockingProfileRing,
    static_cost_alu: Arc<AtomicU64>,
    clock_override_unix_secs: Arc<AtomicU64>,
    emitted: u64,
    dropped: u64,
}

impl ProfileSidecarSink {
    pub fn new(
        policy: ProfileOptInPolicy,
        pin: ProfilePin,
        secret_mask: SecretMask,
        ring: NonBlockingProfileRing,
        static_cost_alu: u64,
    ) -> Self {
        Self {
            policy,
            pin: Arc::new(Mutex::new(pin)),
            secret_mask,
            ring,
            static_cost_alu: Arc::new(AtomicU64::new(static_cost_alu)),
            clock_override_unix_secs: Arc::new(AtomicU64::new(0)),
            emitted: 0,
            dropped: 0,
        }
    }

    /// Attaches a shared deterministic clock handle (`0` means use `SystemTime::now()`).
    pub fn with_clock_handle(mut self, clock_unix_secs: Arc<AtomicU64>) -> Self {
        self.clock_override_unix_secs = clock_unix_secs;
        self
    }

    /// Returns a handle allowing the caller to update the active `ProfilePin` at handoff boundaries.
    pub fn pin_handle(&self) -> Arc<Mutex<ProfilePin>> {
        Arc::clone(&self.pin)
    }

    /// Returns a handle allowing the caller to update deterministic timestamps in tests.
    pub fn clock_handle(&self) -> Arc<AtomicU64> {
        Arc::clone(&self.clock_override_unix_secs)
    }

    fn current_unix_secs(&self) -> u64 {
        let ov = self.clock_override_unix_secs.load(Ordering::Acquire);
        if ov > 0 { ov } else { unix_now_secs() }
    }
}

impl SidecarSink for ProfileSidecarSink {
    fn try_emit(&mut self, frame: &SidecarFrame) -> bool {
        if !self.policy.enabled {
            return true;
        }
        match frame {
            SidecarFrame::RunStart(meta) => {
                if meta.representative_cost.alu > 0 {
                    self.static_cost_alu
                        .store(meta.representative_cost.alu, Ordering::Release);
                }
                self.emitted = self.emitted.saturating_add(1);
                true
            }
            SidecarFrame::RunEnd { .. } => {
                self.emitted = self.emitted.saturating_add(1);
                true
            }
            SidecarFrame::Event(ev) => {
                let pin_guard = match self.pin.try_lock() {
                    Ok(g) => g.clone(),
                    Err(_) => {
                        self.ring.record_drop();
                        self.dropped = self.dropped.saturating_add(1);
                        return false;
                    }
                };
                let sample = PublicObservationSample::from_sidecar_event(
                    ev,
                    &pin_guard,
                    &self.policy,
                    &self.secret_mask,
                    self.static_cost_alu.load(Ordering::Acquire),
                    self.current_unix_secs(),
                );
                if self.ring.try_push(sample) {
                    self.emitted = self.emitted.saturating_add(1);
                    true
                } else {
                    self.dropped = self.dropped.saturating_add(1);
                    false
                }
            }
        }
    }

    fn emitted_count(&self) -> u64 {
        self.emitted
    }

    fn dropped_count(&self) -> u64 {
        self.dropped
    }
}

// ---------------------------------------------------------------------------
// Sealed Profile Window Record, Freshness, and Drift Reports
// ---------------------------------------------------------------------------

/// Sealed, privacy-scoped production profile window pinned to one activation/realization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileWindowRecord {
    pub schema_kind: String,
    pub schema_version: u64,
    pub profile_id: String,
    pub profile_revision: u64,
    pub window_seq: u64,
    pub pin: ProfilePin,
    pub policy_digest: Digest,
    pub window_start_unix_secs: u64,
    pub window_end_unix_secs: u64,
    pub close_reason: WindowCloseReason,
    pub total_observed_samples: u64,
    pub accepted_samples: u64,
    pub dropped_samples: u64,
    pub stale_samples_rejected: u64,
    pub mismatched_pin_samples_rejected: u64,
    pub suppressed_cohort_buckets: u64,
    pub public_buckets: BTreeMap<String, u64>,
    pub window_digest: Digest,
}

impl ProfileWindowRecord {
    pub fn compute_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(PROFILE_WINDOW_DIGEST_DOMAIN);
        h.update_len_prefixed(self.schema_kind.as_bytes());
        h.update(&self.schema_version.to_le_bytes());
        h.update_len_prefixed(self.profile_id.as_bytes());
        h.update(&self.profile_revision.to_le_bytes());
        h.update(&self.window_seq.to_le_bytes());
        h.update_len_prefixed(self.pin.to_json().to_canonical_string().as_bytes());
        h.update(self.policy_digest.as_bytes());
        h.update(&self.window_start_unix_secs.to_le_bytes());
        h.update(&self.window_end_unix_secs.to_le_bytes());
        h.update_len_prefixed(self.close_reason.to_json().to_canonical_string().as_bytes());
        h.update(&self.total_observed_samples.to_le_bytes());
        h.update(&self.accepted_samples.to_le_bytes());
        h.update(&self.dropped_samples.to_le_bytes());
        h.update(&self.stale_samples_rejected.to_le_bytes());
        h.update(&self.mismatched_pin_samples_rejected.to_le_bytes());
        h.update(&self.suppressed_cohort_buckets.to_le_bytes());
        h.update(&(self.public_buckets.len() as u64).to_le_bytes());
        for (k, v) in &self.public_buckets {
            h.update_len_prefixed(k.as_bytes());
            h.update(&v.to_le_bytes());
        }
        h.finalize()
    }

    pub fn verify_integrity(&self) -> Result<(), ProfileError> {
        if self.schema_kind != PROFILE_SCHEMA_KIND {
            return Err(ProfileError::MalformedRecord(format!(
                "unsupported profile schema_kind '{}'",
                self.schema_kind
            )));
        }
        if self.schema_version != PROFILE_SCHEMA_VERSION {
            return Err(ProfileError::MalformedRecord(format!(
                "unsupported profile schema_version {} (expected {PROFILE_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        validate_bounded_ascii_id(&self.profile_id, "profile_id")?;
        self.pin.validate()?;
        if self.window_start_unix_secs > self.window_end_unix_secs {
            return Err(ProfileError::MalformedRecord(format!(
                "window_start_unix_secs ({}) exceeds window_end_unix_secs ({})",
                self.window_start_unix_secs, self.window_end_unix_secs
            )));
        }
        if self.accepted_samples > self.total_observed_samples {
            return Err(ProfileError::MalformedRecord(format!(
                "accepted_samples ({}) exceeds total_observed_samples ({})",
                self.accepted_samples, self.total_observed_samples
            )));
        }
        if self.public_buckets.len() > MAX_PROFILE_BUCKETS {
            return Err(ProfileError::MalformedRecord(format!(
                "public_buckets len {} exceeds MAX_PROFILE_BUCKETS ({MAX_PROFILE_BUCKETS})",
                self.public_buckets.len()
            )));
        }
        let mut family_sums: BTreeMap<&'static str, u128> = BTreeMap::new();
        for (k, &v) in &self.public_buckets {
            validate_bounded_ascii_id(k, "public bucket key")?;
            if let Some(fam) = bucket_family_name(k) {
                *family_sums.entry(fam).or_insert(0) += u128::from(v);
            }
        }
        let max_transitions = u128::from(self.accepted_samples.saturating_sub(1));
        let max_samples = u128::from(self.accepted_samples);
        for (fam, sum) in family_sums {
            let cap = if fam == "opseq" {
                max_transitions
            } else {
                max_samples
            };
            if sum > cap {
                return Err(ProfileError::MalformedRecord(format!(
                    "public_buckets family '{fam}' sum ({sum}) exceeds window capacity ({cap})"
                )));
            }
        }
        let expected = self.compute_digest();
        if self.window_digest != expected {
            return Err(ProfileError::MalformedRecord(format!(
                "window_digest mismatch: stored {}, computed {}",
                self.window_digest.to_hex(),
                expected.to_hex()
            )));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let buckets = self
            .public_buckets
            .iter()
            .map(|(k, &v)| (k.clone(), JsonValue::Uint(v)))
            .collect();
        JsonValue::object(vec![
            ("schema_kind", JsonValue::from(self.schema_kind.as_str())),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("profile_id", JsonValue::from(self.profile_id.as_str())),
            ("profile_revision", JsonValue::Uint(self.profile_revision)),
            ("window_seq", JsonValue::Uint(self.window_seq)),
            ("pin", self.pin.to_json()),
            ("policy_digest", JsonValue::Str(self.policy_digest.to_hex())),
            (
                "window_start_unix_secs",
                JsonValue::Uint(self.window_start_unix_secs),
            ),
            (
                "window_end_unix_secs",
                JsonValue::Uint(self.window_end_unix_secs),
            ),
            ("close_reason", self.close_reason.to_json()),
            (
                "total_observed_samples",
                JsonValue::Uint(self.total_observed_samples),
            ),
            ("accepted_samples", JsonValue::Uint(self.accepted_samples)),
            ("dropped_samples", JsonValue::Uint(self.dropped_samples)),
            (
                "stale_samples_rejected",
                JsonValue::Uint(self.stale_samples_rejected),
            ),
            (
                "mismatched_pin_samples_rejected",
                JsonValue::Uint(self.mismatched_pin_samples_rejected),
            ),
            (
                "suppressed_cohort_buckets",
                JsonValue::Uint(self.suppressed_cohort_buckets),
            ),
            ("public_buckets", JsonValue::Object(buckets)),
            ("window_digest", JsonValue::Str(self.window_digest.to_hex())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(
            val,
            &[
                "schema_kind",
                "schema_version",
                "profile_id",
                "profile_revision",
                "window_seq",
                "pin",
                "policy_digest",
                "window_start_unix_secs",
                "window_end_unix_secs",
                "close_reason",
                "total_observed_samples",
                "accepted_samples",
                "dropped_samples",
                "stale_samples_rejected",
                "mismatched_pin_samples_rejected",
                "suppressed_cohort_buckets",
                "public_buckets",
                "window_digest",
            ],
            "ProfileWindowRecord",
        )?;
        let buckets_obj = val
            .req_object("public_buckets")
            .map_err(ProfileError::MalformedRecord)?
            .as_object()
            .ok_or_else(|| {
                ProfileError::MalformedRecord("public_buckets must be a JSON object".into())
            })?;
        let mut public_buckets = BTreeMap::new();
        for (k, v) in buckets_obj {
            let n = v.as_u64().ok_or_else(|| {
                ProfileError::MalformedRecord(format!(
                    "public_buckets['{k}'] must be an unsigned integer"
                ))
            })?;
            public_buckets.insert(k.clone(), n);
        }
        let rec = Self {
            schema_kind: val
                .req_str("schema_kind")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            schema_version: val
                .req_u64("schema_version")
                .map_err(ProfileError::MalformedRecord)?,
            profile_id: val
                .req_str("profile_id")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            profile_revision: val
                .req_u64("profile_revision")
                .map_err(ProfileError::MalformedRecord)?,
            window_seq: val
                .req_u64("window_seq")
                .map_err(ProfileError::MalformedRecord)?,
            pin: ProfilePin::from_json(
                val.req_object("pin")
                    .map_err(ProfileError::MalformedRecord)?,
            )?,
            policy_digest: req_digest(val, "policy_digest")?,
            window_start_unix_secs: val
                .req_u64("window_start_unix_secs")
                .map_err(ProfileError::MalformedRecord)?,
            window_end_unix_secs: val
                .req_u64("window_end_unix_secs")
                .map_err(ProfileError::MalformedRecord)?,
            close_reason: WindowCloseReason::from_json(
                val.req_object("close_reason")
                    .map_err(ProfileError::MalformedRecord)?,
            )?,
            total_observed_samples: val
                .req_u64("total_observed_samples")
                .map_err(ProfileError::MalformedRecord)?,
            accepted_samples: val
                .req_u64("accepted_samples")
                .map_err(ProfileError::MalformedRecord)?,
            dropped_samples: val
                .req_u64("dropped_samples")
                .map_err(ProfileError::MalformedRecord)?,
            stale_samples_rejected: val
                .req_u64("stale_samples_rejected")
                .map_err(ProfileError::MalformedRecord)?,
            mismatched_pin_samples_rejected: val
                .req_u64("mismatched_pin_samples_rejected")
                .map_err(ProfileError::MalformedRecord)?,
            suppressed_cohort_buckets: val
                .req_u64("suppressed_cohort_buckets")
                .map_err(ProfileError::MalformedRecord)?,
            public_buckets,
            window_digest: req_digest(val, "window_digest")?,
        };
        rec.verify_integrity()?;
        Ok(rec)
    }
}

/// Deterministic freshness & ranking-eligibility verdict for a [`ProfileWindowRecord`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FreshnessAssessment {
    pub evaluated_at_unix_secs: u64,
    pub age_secs: u64,
    pub max_staleness_secs: u64,
    pub retention_secs: u64,
    pub stale: bool,
    pub expired: bool,
    pub eligible_for_ranking: bool,
    pub reason: Option<String>,
}

impl FreshnessAssessment {
    pub fn evaluate(
        window: &ProfileWindowRecord,
        now_unix_secs: u64,
        policy: &ProfileOptInPolicy,
        drift_invalidated: bool,
    ) -> Self {
        if !policy.enabled {
            return Self {
                evaluated_at_unix_secs: now_unix_secs,
                age_secs: 0,
                max_staleness_secs: 0,
                retention_secs: 0,
                stale: true,
                expired: false,
                eligible_for_ranking: false,
                reason: Some("profiling_disabled".into()),
            };
        }
        if window.window_end_unix_secs > now_unix_secs.saturating_add(MAX_FUTURE_SKEW_SECS) {
            return Self {
                evaluated_at_unix_secs: now_unix_secs,
                age_secs: 0,
                max_staleness_secs: policy.max_staleness_secs,
                retention_secs: policy.retention_secs,
                stale: true,
                expired: false,
                eligible_for_ranking: false,
                reason: Some("clock_skew_future_window".into()),
            };
        }
        let age_secs = now_unix_secs.saturating_sub(window.window_end_unix_secs);
        let expired = age_secs > policy.retention_secs;
        let stale = window.window_end_unix_secs == 0
            || window.accepted_samples == 0
            || age_secs > policy.max_staleness_secs
            || expired;
        let (eligible_for_ranking, reason) = if expired {
            (false, Some("window_expired_past_retention".into()))
        } else if window.accepted_samples == 0 {
            (false, Some("empty_window_zero_accepted_samples".into()))
        } else if stale {
            (
                false,
                Some(format!(
                    "stale_window_age_{age_secs}s_exceeds_max_{}s",
                    policy.max_staleness_secs
                )),
            )
        } else if window.public_buckets.is_empty() {
            (
                false,
                Some("all_cohorts_suppressed_below_min_cohort_size".into()),
            )
        } else if drift_invalidated {
            (
                false,
                Some("ranking_invalidated_by_distribution_drift".into()),
            )
        } else {
            (true, None)
        };
        Self {
            evaluated_at_unix_secs: now_unix_secs,
            age_secs,
            max_staleness_secs: policy.max_staleness_secs,
            retention_secs: policy.retention_secs,
            stale,
            expired,
            eligible_for_ranking,
            reason,
        }
    }
}

/// Exact integer drift metrics for one public feature family (zero floating point).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FamilyDriftMetrics {
    pub baseline_samples: u64,
    pub current_samples: u64,
    pub comparable: bool,
    /// Exact integer L1 distance scaled by `PPM_SCALE` (`0..=2_000_000`).
    pub l1_distance_ppm: u64,
    /// Exact integer Total Variation distance `L1 / 2` scaled by `PPM_SCALE` (`0..=1_000_000`).
    pub tv_distance_ppm: u64,
    pub exceeded_threshold: bool,
}

impl FamilyDriftMetrics {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("baseline_samples", JsonValue::Uint(self.baseline_samples)),
            ("current_samples", JsonValue::Uint(self.current_samples)),
            ("comparable", JsonValue::Bool(self.comparable)),
            ("l1_distance_ppm", JsonValue::Uint(self.l1_distance_ppm)),
            ("tv_distance_ppm", JsonValue::Uint(self.tv_distance_ppm)),
            (
                "exceeded_threshold",
                JsonValue::Bool(self.exceeded_threshold),
            ),
        ])
    }
}

/// Deterministic distribution-shift / drift report comparing two windows for the same `BehaviorId`.
///
/// Invariant: drift invalidates ranking ONLY (`invalidates_proofs` and `changes_behavior_id` are
/// unconditionally `false`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DriftReport {
    pub schema_kind: String,
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub baseline_revision: u64,
    pub current_revision: u64,
    pub baseline_window_digest: Digest,
    pub current_window_digest: Digest,
    pub drift_threshold_ppm: u64,
    pub min_samples_for_drift: u64,
    pub max_l1_distance_ppm: u64,
    pub max_tv_distance_ppm: u64,
    pub per_family_distances: BTreeMap<String, FamilyDriftMetrics>,
    pub drift_detected: bool,
    pub invalidates_ranking: bool,
    pub invalidates_proofs: bool,
    pub changes_behavior_id: bool,
    pub report_digest: Digest,
}

impl DriftReport {
    /// Computes exact float-free L1 and Total Variation distance across all public histogram
    /// families shared between `baseline` and `current`.
    ///
    /// Exact integer identity (zero intermediate rounding error):
    /// `L1_ppm = floor(PPM_SCALE * sum_b |c_A(b)*N_B - c_B(b)*N_A| / (N_A * N_B))`
    /// `TV_ppm = floor(PPM_SCALE * sum_b |c_A(b)*N_B - c_B(b)*N_A| / (2 * N_A * N_B))`
    pub fn detect(
        baseline: &ProfileWindowRecord,
        current: &ProfileWindowRecord,
        drift_threshold_ppm: u64,
        min_samples_for_drift: u64,
    ) -> Result<Self, ProfileError> {
        if baseline.pin.behavior_id != current.pin.behavior_id {
            return Err(ProfileError::MalformedRecord(format!(
                "cannot compare drift across distinct behavior_ids: {} vs {}",
                baseline.pin.behavior_id.to_hex(),
                current.pin.behavior_id.to_hex()
            )));
        }
        if drift_threshold_ppm == 0 || drift_threshold_ppm > PPM_SCALE {
            return Err(ProfileError::InvalidPolicy(format!(
                "drift_threshold_ppm {drift_threshold_ppm} outside 1..={PPM_SCALE}"
            )));
        }
        if min_samples_for_drift == 0 {
            return Err(ProfileError::InvalidPolicy(
                "min_samples_for_drift must be >= 1".into(),
            ));
        }

        let mut base_by_fam: BTreeMap<String, BTreeMap<&str, u64>> = BTreeMap::new();
        let mut curr_by_fam: BTreeMap<String, BTreeMap<&str, u64>> = BTreeMap::new();
        let mut families: BTreeSet<String> = BTreeSet::new();

        for (k, &v) in &baseline.public_buckets {
            if let Some(fam) = bucket_family_name(k) {
                families.insert(fam.to_string());
                base_by_fam
                    .entry(fam.to_string())
                    .or_default()
                    .insert(k.as_str(), v);
            }
        }
        for (k, &v) in &current.public_buckets {
            if let Some(fam) = bucket_family_name(k) {
                families.insert(fam.to_string());
                curr_by_fam
                    .entry(fam.to_string())
                    .or_default()
                    .insert(k.as_str(), v);
            }
        }

        let mut per_family_distances = BTreeMap::new();
        let mut max_l1_distance_ppm = 0u64;
        let mut max_tv_distance_ppm = 0u64;
        let mut drift_detected = false;

        for fam in families {
            let empty_map = BTreeMap::new();
            let bm = base_by_fam.get(&fam).unwrap_or(&empty_map);
            let cm = curr_by_fam.get(&fam).unwrap_or(&empty_map);
            let n_a_u128: u128 = bm
                .values()
                .copied()
                .fold(0u128, |acc, v| acc + u128::from(v));
            let n_b_u128: u128 = cm
                .values()
                .copied()
                .fold(0u128, |acc, v| acc + u128::from(v));
            let n_a_sat = u64::try_from(n_a_u128).unwrap_or(u64::MAX);
            let n_b_sat = u64::try_from(n_b_u128).unwrap_or(u64::MAX);
            if n_a_u128 == 0
                || n_b_u128 == 0
                || n_a_u128 < u128::from(min_samples_for_drift)
                || n_b_u128 < u128::from(min_samples_for_drift)
            {
                per_family_distances.insert(
                    fam,
                    FamilyDriftMetrics {
                        baseline_samples: n_a_sat,
                        current_samples: n_b_sat,
                        comparable: false,
                        l1_distance_ppm: 0,
                        tv_distance_ppm: 0,
                        exceeded_threshold: false,
                    },
                );
                continue;
            }
            let (l1_ppm, tv_ppm) = exact_integer_l1_tv_ppm_u128(bm, n_a_u128, cm, n_b_u128);
            let exceeded = tv_ppm >= drift_threshold_ppm;
            if exceeded {
                drift_detected = true;
            }
            if l1_ppm > max_l1_distance_ppm {
                max_l1_distance_ppm = l1_ppm;
            }
            if tv_ppm > max_tv_distance_ppm {
                max_tv_distance_ppm = tv_ppm;
            }
            per_family_distances.insert(
                fam,
                FamilyDriftMetrics {
                    baseline_samples: n_a_sat,
                    current_samples: n_b_sat,
                    comparable: true,
                    l1_distance_ppm: l1_ppm,
                    tv_distance_ppm: tv_ppm,
                    exceeded_threshold: exceeded,
                },
            );
        }

        let mut report = Self {
            schema_kind: "wrela.mining.drift_report".to_string(),
            schema_version: PROFILE_SCHEMA_VERSION,
            behavior_id: baseline.pin.behavior_id,
            baseline_revision: baseline.profile_revision,
            current_revision: current.profile_revision,
            baseline_window_digest: baseline.window_digest,
            current_window_digest: current.window_digest,
            drift_threshold_ppm,
            min_samples_for_drift,
            max_l1_distance_ppm,
            max_tv_distance_ppm,
            per_family_distances,
            drift_detected,
            invalidates_ranking: drift_detected,
            invalidates_proofs: false,
            changes_behavior_id: false,
            report_digest: Digest([0u8; 32]),
        };
        report.report_digest = report.compute_digest();
        Ok(report)
    }

    pub fn compute_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(PROFILE_DRIFT_REPORT_DOMAIN);
        h.update(self.behavior_id.as_bytes());
        h.update(&self.baseline_revision.to_le_bytes());
        h.update(&self.current_revision.to_le_bytes());
        h.update(self.baseline_window_digest.as_bytes());
        h.update(self.current_window_digest.as_bytes());
        h.update(&self.drift_threshold_ppm.to_le_bytes());
        h.update(&self.max_l1_distance_ppm.to_le_bytes());
        h.update(&self.max_tv_distance_ppm.to_le_bytes());
        h.update(&[u8::from(self.drift_detected)]);
        h.update(&[u8::from(self.invalidates_ranking)]);
        h.update(&[u8::from(self.invalidates_proofs)]);
        h.update(&[u8::from(self.changes_behavior_id)]);
        h.update(&(self.per_family_distances.len() as u64).to_le_bytes());
        for (fam, m) in &self.per_family_distances {
            h.update_len_prefixed(fam.as_bytes());
            h.update(&m.baseline_samples.to_le_bytes());
            h.update(&m.current_samples.to_le_bytes());
            h.update(&[u8::from(m.comparable)]);
            h.update(&m.l1_distance_ppm.to_le_bytes());
            h.update(&m.tv_distance_ppm.to_le_bytes());
            h.update(&[u8::from(m.exceeded_threshold)]);
        }
        h.finalize()
    }

    pub fn to_json(&self) -> JsonValue {
        let fams = self
            .per_family_distances
            .iter()
            .map(|(k, v)| (k.clone(), v.to_json()))
            .collect();
        JsonValue::object(vec![
            ("schema_kind", JsonValue::from(self.schema_kind.as_str())),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("baseline_revision", JsonValue::Uint(self.baseline_revision)),
            ("current_revision", JsonValue::Uint(self.current_revision)),
            (
                "baseline_window_digest",
                JsonValue::Str(self.baseline_window_digest.to_hex()),
            ),
            (
                "current_window_digest",
                JsonValue::Str(self.current_window_digest.to_hex()),
            ),
            (
                "drift_threshold_ppm",
                JsonValue::Uint(self.drift_threshold_ppm),
            ),
            (
                "min_samples_for_drift",
                JsonValue::Uint(self.min_samples_for_drift),
            ),
            (
                "max_l1_distance_ppm",
                JsonValue::Uint(self.max_l1_distance_ppm),
            ),
            (
                "max_tv_distance_ppm",
                JsonValue::Uint(self.max_tv_distance_ppm),
            ),
            ("per_family_distances", JsonValue::Object(fams)),
            ("drift_detected", JsonValue::Bool(self.drift_detected)),
            (
                "invalidates_ranking",
                JsonValue::Bool(self.invalidates_ranking),
            ),
            (
                "invalidates_proofs",
                JsonValue::Bool(self.invalidates_proofs),
            ),
            (
                "changes_behavior_id",
                JsonValue::Bool(self.changes_behavior_id),
            ),
            ("report_digest", JsonValue::Str(self.report_digest.to_hex())),
        ])
    }
}

/// Exact 320-bit unsigned integer (5 little-endian `u64` limbs) for overflow-free
/// integer L1 / Total Variation drift math without floating point or third-party crates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct U320([u64; 5]);

impl U320 {
    const ZERO: Self = Self([0; 5]);

    fn is_zero(self) -> bool {
        self.0 == [0; 5]
    }

    fn cmp_val(self, other: Self) -> std::cmp::Ordering {
        for i in (0..5).rev() {
            match self.0[i].cmp(&other.0[i]) {
                std::cmp::Ordering::Equal => continue,
                ord => return ord,
            }
        }
        std::cmp::Ordering::Equal
    }

    fn saturating_add(self, rhs: Self) -> Self {
        let mut out = [0u64; 5];
        let mut carry = 0u128;
        for i in 0..5 {
            let sum = u128::from(self.0[i]) + u128::from(rhs.0[i]) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        if carry == 0 {
            Self(out)
        } else {
            Self([u64::MAX; 5])
        }
    }

    fn sub(self, rhs: Self) -> Self {
        let mut out = [0u64; 5];
        let mut borrow = 0u128;
        for i in 0..5 {
            let a = u128::from(self.0[i]);
            let b = u128::from(rhs.0[i]) + borrow;
            if a >= b {
                out[i] = (a - b) as u64;
                borrow = 0;
            } else {
                out[i] = ((1u128 << 64) + a - b) as u64;
                borrow = 1;
            }
        }
        Self(out)
    }

    fn abs_diff(self, rhs: Self) -> Self {
        if self.cmp_val(rhs) == std::cmp::Ordering::Less {
            rhs.sub(self)
        } else {
            self.sub(rhs)
        }
    }

    fn mul_u64(self, rhs: u64) -> Self {
        let mut out = [0u64; 5];
        let mut carry = 0u128;
        let r = u128::from(rhs);
        for i in 0..5 {
            let prod = u128::from(self.0[i]) * r + carry;
            out[i] = prod as u64;
            carry = prod >> 64;
        }
        if carry == 0 {
            Self(out)
        } else {
            Self([u64::MAX; 5])
        }
    }

    fn mul_u128(a: u128, b: u128) -> Self {
        let a_limbs = [a as u64, (a >> 64) as u64];
        let b_limbs = [b as u64, (b >> 64) as u64];
        let mut out = [0u64; 5];
        for (i, &al) in a_limbs.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &bl) in b_limbs.iter().enumerate() {
                let idx = i + j;
                let prod = u128::from(al) * u128::from(bl) + u128::from(out[idx]) + carry;
                out[idx] = prod as u64;
                carry = prod >> 64;
            }
            let mut k = i + b_limbs.len();
            while carry > 0 && k < 5 {
                let sum = u128::from(out[k]) + carry;
                out[k] = sum as u64;
                carry = sum >> 64;
                k += 1;
            }
        }
        Self(out)
    }

    fn bit(self, idx: usize) -> bool {
        ((self.0[idx / 64] >> (idx % 64)) & 1) != 0
    }

    fn shl1(self) -> Self {
        let mut out = [0u64; 5];
        let mut carry = 0u64;
        for i in 0..5 {
            let next_carry = self.0[i] >> 63;
            out[i] = (self.0[i] << 1) | carry;
            carry = next_carry;
        }
        Self(out)
    }

    fn div_floor(self, denom: Self) -> Self {
        if denom.is_zero() {
            return Self::ZERO;
        }
        let mut q = [0u64; 5];
        let mut r = Self::ZERO;
        for bit_idx in (0..320).rev() {
            r = r.shl1();
            if self.bit(bit_idx) {
                r.0[0] |= 1;
            }
            if r.cmp_val(denom) != std::cmp::Ordering::Less {
                r = r.sub(denom);
                q[bit_idx / 64] |= 1u64 << (bit_idx % 64);
            }
        }
        Self(q)
    }

    fn to_u64_saturating(self) -> u64 {
        if self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0 && self.0[4] == 0 {
            self.0[0]
        } else {
            u64::MAX
        }
    }
}

/// Overflow-free exact integer L1 and TV distance in parts-per-million (`PPM_SCALE = 1_000_000`)
/// accepting full `u128` histogram totals (never panics or wraps even for `u64::MAX` bucket counts).
pub fn exact_integer_l1_tv_ppm_u128(
    a: &BTreeMap<&str, u64>,
    total_a: u128,
    b: &BTreeMap<&str, u64>,
    total_b: u128,
) -> (u64, u64) {
    if total_a == 0 || total_b == 0 {
        return (0, 0);
    }
    let mut keys: BTreeSet<&str> = BTreeSet::new();
    keys.extend(a.keys().copied());
    keys.extend(b.keys().copied());

    let mut abs_diff_sum = U320::ZERO;
    for k in keys {
        let ca = u128::from(a.get(k).copied().unwrap_or(0));
        let cb = u128::from(b.get(k).copied().unwrap_or(0));
        let lhs = U320::mul_u128(ca, total_b);
        let rhs = U320::mul_u128(cb, total_a);
        abs_diff_sum = abs_diff_sum.saturating_add(lhs.abs_diff(rhs));
    }
    let denom = U320::mul_u128(total_a, total_b);
    let denom2 = denom.mul_u64(2);
    let scaled = abs_diff_sum.mul_u64(PPM_SCALE);
    let l1_ppm = scaled.div_floor(denom).to_u64_saturating();
    let tv_ppm = scaled.div_floor(denom2).to_u64_saturating();
    (l1_ppm, tv_ppm)
}

/// Exact integer L1 and TV distance in parts-per-million (`PPM_SCALE = 1_000_000`).
pub fn exact_integer_l1_tv_ppm(
    a: &BTreeMap<&str, u64>,
    total_a: u64,
    b: &BTreeMap<&str, u64>,
    total_b: u64,
) -> (u64, u64) {
    let sum_a: u128 = a
        .values()
        .copied()
        .fold(0u128, |acc, v| acc + u128::from(v));
    let sum_b: u128 = b
        .values()
        .copied()
        .fold(0u128, |acc, v| acc + u128::from(v));
    let eff_a = if total_a == 0 {
        0
    } else {
        sum_a.max(u128::from(total_a))
    };
    let eff_b = if total_b == 0 {
        0
    } else {
        sum_b.max(u128::from(total_b))
    };
    exact_integer_l1_tv_ppm_u128(a, eff_a, b, eff_b)
}

// ---------------------------------------------------------------------------
// Four Privacy-Scoped Export Projections
// ---------------------------------------------------------------------------

/// Visibility scope matching `wrela_policy::search::ProfileVisibility` byte-for-byte.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WorkerProfileVisibility {
    NoProfile,
    PublicAggregatesOnly,
}

impl WorkerProfileVisibility {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoProfile => "no_profile",
            Self::PublicAggregatesOnly => "public_aggregates_only",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, ProfileError> {
        match raw.trim() {
            "no_profile" => Ok(Self::NoProfile),
            "public_aggregates_only" => Ok(Self::PublicAggregatesOnly),
            other => Err(ProfileError::MalformedRecord(format!(
                "unsupported profile visibility '{other}'"
            ))),
        }
    }
}

/// Portable worker-input profile snapshot matching `wrela_policy::search::ProfileSnapshot`
/// field-for-field and digest-for-digest (`PROFILE_SNAPSHOT_DOMAIN`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerProfileSnapshot {
    pub profile_id: String,
    pub revision: u64,
    pub visibility_scope: WorkerProfileVisibility,
    pub host_class: String,
    pub feature_buckets: BTreeMap<String, u64>,
    pub captured_unix_secs: u64,
}

impl WorkerProfileSnapshot {
    pub fn empty(host_class: impl Into<String>) -> Self {
        Self {
            profile_id: "none".to_string(),
            revision: 0,
            visibility_scope: WorkerProfileVisibility::NoProfile,
            host_class: host_class.into(),
            feature_buckets: BTreeMap::new(),
            captured_unix_secs: 0,
        }
    }

    pub fn validate(&self) -> Result<(), ProfileError> {
        validate_bounded_ascii_id(&self.profile_id, "profile_id")?;
        validate_bounded_ascii_id(&self.host_class, "host_class")?;
        if self.feature_buckets.len() > MAX_PROFILE_BUCKETS {
            return Err(ProfileError::MalformedRecord(format!(
                "feature_buckets count {} exceeds MAX_PROFILE_BUCKETS ({MAX_PROFILE_BUCKETS})",
                self.feature_buckets.len()
            )));
        }
        if self.visibility_scope == WorkerProfileVisibility::NoProfile
            && !self.feature_buckets.is_empty()
        {
            return Err(ProfileError::MalformedRecord(
                "profile with visibility 'no_profile' must have empty feature_buckets".into(),
            ));
        }
        for k in self.feature_buckets.keys() {
            validate_bounded_ascii_id(k, "profile bucket key")?;
        }
        Ok(())
    }

    /// Exact digest identical to `wrela_policy::search::ProfileSnapshot::snapshot_digest`.
    pub fn snapshot_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(PROFILE_SNAPSHOT_DOMAIN);
        h.update_len_prefixed(self.profile_id.as_bytes());
        h.update(&self.revision.to_le_bytes());
        h.update_len_prefixed(self.visibility_scope.as_str().as_bytes());
        h.update_len_prefixed(self.host_class.as_bytes());
        h.update(&(self.feature_buckets.len() as u64).to_le_bytes());
        for (k, v) in &self.feature_buckets {
            h.update_len_prefixed(k.as_bytes());
            h.update(&v.to_le_bytes());
        }
        h.update(&self.captured_unix_secs.to_le_bytes());
        h.finalize()
    }

    pub fn to_json(&self) -> JsonValue {
        let buckets = self
            .feature_buckets
            .iter()
            .map(|(k, &v)| (k.clone(), JsonValue::Uint(v)))
            .collect();
        JsonValue::object(vec![
            ("profile_id", JsonValue::from(self.profile_id.as_str())),
            ("revision", JsonValue::Uint(self.revision)),
            (
                "visibility_scope",
                JsonValue::from(self.visibility_scope.as_str()),
            ),
            ("host_class", JsonValue::from(self.host_class.as_str())),
            ("feature_buckets", JsonValue::Object(buckets)),
            (
                "captured_unix_secs",
                JsonValue::Uint(self.captured_unix_secs),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, ProfileError> {
        check_allowed_keys(
            val,
            &[
                "profile_id",
                "revision",
                "visibility_scope",
                "host_class",
                "feature_buckets",
                "captured_unix_secs",
            ],
            "WorkerProfileSnapshot",
        )?;
        let buckets_obj = val
            .req_object("feature_buckets")
            .map_err(ProfileError::MalformedRecord)?
            .as_object()
            .ok_or_else(|| {
                ProfileError::MalformedRecord("feature_buckets must be object".into())
            })?;
        let mut feature_buckets = BTreeMap::new();
        for (k, v) in buckets_obj {
            let n = v.as_u64().ok_or_else(|| {
                ProfileError::MalformedRecord(format!("bucket '{k}' must be unsigned integer"))
            })?;
            feature_buckets.insert(k.clone(), n);
        }
        let snap = Self {
            profile_id: val
                .req_str("profile_id")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            revision: val
                .req_u64("revision")
                .map_err(ProfileError::MalformedRecord)?,
            visibility_scope: WorkerProfileVisibility::parse(
                val.req_str("visibility_scope")
                    .map_err(ProfileError::MalformedRecord)?,
            )?,
            host_class: val
                .req_str("host_class")
                .map_err(ProfileError::MalformedRecord)?
                .to_string(),
            feature_buckets,
            captured_unix_secs: val
                .req_u64("captured_unix_secs")
                .map_err(ProfileError::MalformedRecord)?,
        };
        snap.validate()?;
        Ok(snap)
    }
}

/// Stored local window artifact (persisted strictly outside `.cas/`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredProfileArtifact {
    pub path: Option<PathBuf>,
    pub window: ProfileWindowRecord,
    pub drift_report: Option<DriftReport>,
}

impl StoredProfileArtifact {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("window", self.window.to_json()),
            (
                "drift_report",
                self.drift_report
                    .as_ref()
                    .map_or(JsonValue::Null, DriftReport::to_json),
            ),
        ])
    }
}

/// Private-fleet portable export (enforces `min_cohort_size >= 5`, strips local paths & owner IDs).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetProfileExport {
    pub schema_kind: String,
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub target_id: TargetId,
    pub plan_id: ExecutionPlanId,
    pub host_class: String,
    pub profile_revision: u64,
    pub captured_unix_secs: u64,
    pub min_cohort_size_applied: u64,
    pub suppressed_any: bool,
    pub stale: bool,
    pub drift_invalidates_ranking: bool,
    pub public_buckets: BTreeMap<String, u64>,
}

impl FleetProfileExport {
    pub fn to_json(&self) -> JsonValue {
        let buckets = self
            .public_buckets
            .iter()
            .map(|(k, &v)| (k.clone(), JsonValue::Uint(v)))
            .collect();
        JsonValue::object(vec![
            ("schema_kind", JsonValue::from(self.schema_kind.as_str())),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("plan_id", JsonValue::Str(self.plan_id.to_hex())),
            ("host_class", JsonValue::from(self.host_class.as_str())),
            ("profile_revision", JsonValue::Uint(self.profile_revision)),
            (
                "captured_unix_secs",
                JsonValue::Uint(self.captured_unix_secs),
            ),
            (
                "min_cohort_size_applied",
                JsonValue::Uint(self.min_cohort_size_applied),
            ),
            ("suppressed_any", JsonValue::Bool(self.suppressed_any)),
            ("stale", JsonValue::Bool(self.stale)),
            (
                "drift_invalidates_ranking",
                JsonValue::Bool(self.drift_invalidates_ranking),
            ),
            ("contains_raw_requests", JsonValue::Bool(false)),
            ("contains_private_state", JsonValue::Bool(false)),
            ("contains_private_derivatives", JsonValue::Bool(false)),
            ("public_buckets", JsonValue::Object(buckets)),
        ])
    }
}

/// Strictest public summary projection (enforces `min_cohort_size >= 5`, strips service/owner/activation/realization IDs).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicProfileSummary {
    pub schema_kind: String,
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub target_id: TargetId,
    pub host_class: String,
    pub profile_revision: u64,
    pub min_cohort_size_applied: u64,
    pub suppressed_any: bool,
    pub dropped_samples: u64,
    pub stale: bool,
    pub drift_detected: bool,
    pub public_buckets: BTreeMap<String, u64>,
}

impl PublicProfileSummary {
    pub fn to_json(&self) -> JsonValue {
        let buckets = self
            .public_buckets
            .iter()
            .map(|(k, &v)| (k.clone(), JsonValue::Uint(v)))
            .collect();
        JsonValue::object(vec![
            ("schema_kind", JsonValue::from(self.schema_kind.as_str())),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("host_class", JsonValue::from(self.host_class.as_str())),
            ("profile_revision", JsonValue::Uint(self.profile_revision)),
            (
                "min_cohort_size_applied",
                JsonValue::Uint(self.min_cohort_size_applied),
            ),
            ("suppressed_any", JsonValue::Bool(self.suppressed_any)),
            ("dropped_samples", JsonValue::Uint(self.dropped_samples)),
            ("stale", JsonValue::Bool(self.stale)),
            ("drift_detected", JsonValue::Bool(self.drift_detected)),
            ("public_buckets", JsonValue::Object(buckets)),
        ])
    }
}

// ---------------------------------------------------------------------------
// Retention Pruning Report
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ProfileRetentionReport {
    pub scanned_files: usize,
    pub deleted_expired: usize,
    pub deleted_over_cap: usize,
    pub retained_files: usize,
}

// ---------------------------------------------------------------------------
// Secret Canary Scanner (Stored, Worker, Fleet, and Public Surfaces)
// ---------------------------------------------------------------------------

/// Concrete secret canary violation discovered on an export surface.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanaryViolation {
    pub surface: ExportSurface,
    pub canary_label: String,
    pub representation: String,
}

/// Complete multi-surface secret-canary audit result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanaryAuditReport {
    pub clean: bool,
    pub canaries_checked: usize,
    pub bytes_scanned_by_surface: BTreeMap<String, usize>,
    pub violations: Vec<CanaryViolation>,
}

impl CanaryAuditReport {
    pub fn to_json(&self) -> JsonValue {
        let bytes_map = self
            .bytes_scanned_by_surface
            .iter()
            .map(|(k, &v)| (k.clone(), JsonValue::from(v)))
            .collect();
        let viols = self
            .violations
            .iter()
            .map(|v| {
                JsonValue::object(vec![
                    ("surface", JsonValue::from(v.surface.as_str())),
                    ("canary_label", JsonValue::from(v.canary_label.as_str())),
                    ("representation", JsonValue::from(v.representation.as_str())),
                ])
            })
            .collect();
        JsonValue::object(vec![
            ("clean", JsonValue::Bool(self.clean)),
            ("canaries_checked", JsonValue::from(self.canaries_checked)),
            ("bytes_scanned_by_surface", JsonValue::Object(bytes_map)),
            ("violations", JsonValue::Array(viols)),
        ])
    }
}

/// Multi-representation secret-canary scanner auditing stored files, worker inputs,
/// fleet exports, and public summaries.
#[derive(Debug, Clone, Default)]
pub struct SecretCanaryScanner {
    u64_canaries: Vec<(String, u64)>,
    raw_canaries: Vec<(String, Vec<u8>)>,
}

impl SecretCanaryScanner {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_u64_canary(&mut self, label: impl Into<String>, value: u64) {
        self.u64_canaries.push((label.into(), value));
    }

    pub fn add_str_canary(&mut self, label: impl Into<String>, secret: impl Into<String>) {
        self.raw_canaries
            .push((label.into(), secret.into().into_bytes()));
    }

    pub fn add_bytes_canary(&mut self, label: impl Into<String>, bytes: Vec<u8>) {
        self.raw_canaries.push((label.into(), bytes));
    }

    pub fn canary_count(&self) -> usize {
        self.u64_canaries.len() + self.raw_canaries.len()
    }

    /// Scans one byte payload for every representation of every registered canary.
    pub fn scan_bytes(&self, surface: ExportSurface, payload: &[u8]) -> Vec<CanaryViolation> {
        let mut violations = Vec::new();
        let lower_text = String::from_utf8_lossy(payload).to_ascii_lowercase();

        for (label, val) in &self.u64_canaries {
            let dec = val.to_string();
            if lower_text.contains(&dec) {
                violations.push(CanaryViolation {
                    surface,
                    canary_label: label.clone(),
                    representation: "decimal_ascii".into(),
                });
            }
            let hex_short = format!("{val:x}");
            let hex_pad = format!("{val:016x}");
            let hex_grouped = format!(
                "{:04x}_{:04x}_{:04x}_{:04x}",
                (val >> 48) & 0xffff,
                (val >> 32) & 0xffff,
                (val >> 16) & 0xffff,
                val & 0xffff
            );
            if (hex_short.len() >= 4 && lower_text.contains(&hex_short))
                || lower_text.contains(&hex_pad)
                || lower_text.contains(&hex_grouped)
            {
                violations.push(CanaryViolation {
                    surface,
                    canary_label: label.clone(),
                    representation: "hex_ascii".into(),
                });
            }
            let le = val.to_le_bytes();
            if contains_subslice(payload, &le) {
                violations.push(CanaryViolation {
                    surface,
                    canary_label: label.clone(),
                    representation: "raw_u64_le".into(),
                });
            }
            let be = val.to_be_bytes();
            if contains_subslice(payload, &be) {
                violations.push(CanaryViolation {
                    surface,
                    canary_label: label.clone(),
                    representation: "raw_u64_be".into(),
                });
            }
        }

        for (label, raw) in &self.raw_canaries {
            if raw.is_empty() {
                continue;
            }
            if contains_subslice(payload, raw) {
                violations.push(CanaryViolation {
                    surface,
                    canary_label: label.clone(),
                    representation: "raw_bytes".into(),
                });
            }
            if let Ok(s) = std::str::from_utf8(raw)
                && !s.is_empty()
                && lower_text.contains(&s.to_ascii_lowercase())
            {
                violations.push(CanaryViolation {
                    surface,
                    canary_label: label.clone(),
                    representation: "utf8_ci".into(),
                });
            }
            let hex = encode_hex_lower(raw);
            if hex.len() >= 6 && lower_text.contains(&hex) {
                violations.push(CanaryViolation {
                    surface,
                    canary_label: label.clone(),
                    representation: "hex_bytes".into(),
                });
            }
        }

        violations
    }

    /// Scans all 4 required export surfaces (stored files, worker inputs, fleet exports,
    /// and public summaries) and produces a deterministic [`CanaryAuditReport`].
    pub fn audit_surfaces(&self, surfaces: &[(ExportSurface, &[u8])]) -> CanaryAuditReport {
        let mut bytes_scanned_by_surface = BTreeMap::new();
        let mut violations = Vec::new();
        for &(surface, payload) in surfaces {
            *bytes_scanned_by_surface
                .entry(surface.as_str().to_string())
                .or_insert(0) += payload.len();
            violations.extend(self.scan_bytes(surface, payload));
        }
        CanaryAuditReport {
            clean: violations.is_empty(),
            canaries_checked: self.canary_count(),
            bytes_scanned_by_surface,
            violations,
        }
    }

    /// Fail-closed wrapper returning `Err(ProfileError::CanaryLeakDetected)` if ANY canary leaks.
    pub fn verify_no_canaries(
        &self,
        surfaces: &[(ExportSurface, &[u8])],
    ) -> Result<CanaryAuditReport, ProfileError> {
        let report = self.audit_surfaces(surfaces);
        if let Some(first) = report.violations.first() {
            return Err(ProfileError::CanaryLeakDetected(first.clone()));
        }
        Ok(report)
    }

    /// Scans every regular file in a stored profile directory tree.
    pub fn audit_directory(&self, dir: &Path) -> Result<CanaryAuditReport, ProfileError> {
        let mut all_bytes = Vec::new();
        if dir.exists() {
            collect_dir_bytes(dir, &mut all_bytes)?;
        }
        let report = self.audit_surfaces(&[(ExportSurface::StoredFile, &all_bytes)]);
        Ok(report)
    }
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || needle.len() > haystack.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

fn encode_hex_lower(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn collect_dir_bytes(dir: &Path, out: &mut Vec<u8>) -> Result<(), ProfileError> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| ProfileError::Io(format!("read_dir {}: {e}", dir.display())))?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .collect();
    entries.sort();
    for path in entries {
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| ProfileError::Io(format!("metadata {}: {e}", path.display())))?;
        if meta.file_type().is_symlink() {
            return Err(ProfileError::UnsafeDestinationPath(format!(
                "refusing symlink {} during canary audit",
                path.display()
            )));
        }
        if meta.is_dir() {
            collect_dir_bytes(&path, out)?;
        } else if meta.is_file() {
            let bytes = fs::read(&path)
                .map_err(|e| ProfileError::Io(format!("read {}: {e}", path.display())))?;
            out.extend_from_slice(&bytes);
            out.push(b'\n');
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Active Window Accumulator & Main `ProfileObserver` Engine
// ---------------------------------------------------------------------------

#[derive(Debug, Default)]
struct ActiveWindowAccumulator {
    window_start_unix_secs: u64,
    last_sample_unix_secs: u64,
    total_observed_samples: u64,
    accepted_samples: u64,
    dropped_samples: u64,
    stale_samples_rejected: u64,
    mismatched_pin_samples_rejected: u64,
    raw_buckets: BTreeMap<String, u64>,
    tracked_handlers: BTreeSet<String>,
    tracked_opseqs: BTreeSet<String>,
    last_handler: Option<String>,
}

impl ActiveWindowAccumulator {
    fn reset(&mut self, start_unix_secs: u64) {
        self.window_start_unix_secs = start_unix_secs;
        self.last_sample_unix_secs = 0;
        self.total_observed_samples = 0;
        self.accepted_samples = 0;
        self.dropped_samples = 0;
        self.stale_samples_rejected = 0;
        self.mismatched_pin_samples_rejected = 0;
        self.raw_buckets.clear();
        self.tracked_handlers.clear();
        self.tracked_opseqs.clear();
        self.last_handler = None;
    }

    fn inc_bucket(&mut self, key: String) {
        if self.raw_buckets.contains_key(&key) || self.raw_buckets.len() < MAX_PROFILE_BUCKETS {
            let entry = self.raw_buckets.entry(key).or_insert(0);
            *entry = entry.saturating_add(1);
        }
    }
}

struct SuppressionOutcome {
    kept: BTreeMap<String, u64>,
    suppressed_count: u64,
}

/// Applies deterministic primary + complementary k-anonymity suppression per bucket family,
/// together with `opseq`-to-`handler` coupling across ALL export surfaces.
///
/// Invariants guaranteed for EVERY exported bucket family `F` on the output:
/// 1. Every kept bucket satisfies `count >= eff_min(F)`.
/// 2. Let `R = family_total(F) - sum(kept_F)` (`family_total = accepted_samples` for non-`opseq`,
///    `accepted_samples.saturating_sub(1)` for `opseq`). Either `kept_F` is empty, `R == 0`, or
///    `R >= eff_min(F)` — NEVER `0 < R < eff_min(F)`.
/// 3. Whenever `HandlerFrequencies` is enabled, `opseq_eff_min = max(opseq_eff_min, handler_eff_min)`
///    and any `opseq:<h1>:<h2>` whose `handler:<h1>` or `handler:<h2>` is not in the final kept
///    `handler` set is suppressed before complementary suppression over `total_transitions`.
fn suppress_buckets_for_surface(
    policy: &ProfileOptInPolicy,
    secret_mask: &SecretMask,
    surface: ExportSurface,
    accepted_samples: u64,
    input_buckets: &BTreeMap<String, u64>,
) -> Result<SuppressionOutcome, ProfileError> {
    let mut by_family: BTreeMap<&'static str, BTreeMap<String, u64>> = BTreeMap::new();
    for (key, &count) in input_buckets {
        let _feat = FeatureAuthGate::validate_bucket_key(policy, secret_mask, key)?;
        let fam = bucket_family_name(key)
            .ok_or_else(|| ProfileError::UnauthorizedFeatureKind(key.clone()))?;
        by_family.entry(fam).or_default().insert(key.clone(), count);
    }

    let handler_enabled = policy
        .allowed_features
        .contains(&AllowedFeature::HandlerFrequencies);
    let handler_eff_min =
        policy.effective_min_cohort_size(AllowedFeature::HandlerFrequencies, surface);
    let opseq_eff_min = if handler_enabled {
        policy
            .effective_min_cohort_size(AllowedFeature::AllowedOpSequences, surface)
            .max(handler_eff_min)
    } else {
        policy.effective_min_cohort_size(AllowedFeature::AllowedOpSequences, surface)
    };

    let apply_complementary = |fam_buckets: &BTreeMap<String, u64>,
                               eff_min: u64,
                               expected_total: u64,
                               pred_keep: &dyn Fn(&str, u64) -> bool|
     -> (BTreeMap<String, u64>, u64) {
        let raw_sum = fam_buckets
            .values()
            .copied()
            .fold(0u64, u64::saturating_add);
        let family_total = expected_total.max(raw_sum);

        let mut kept = BTreeMap::new();
        let mut suppressed = 0u64;
        for (k, &v) in fam_buckets {
            if v >= eff_min && pred_keep(k, v) {
                kept.insert(k.clone(), v);
            } else {
                suppressed = suppressed.saturating_add(1);
            }
        }

        loop {
            let kept_sum = kept.values().copied().fold(0u64, u64::saturating_add);
            let residual = family_total.saturating_sub(kept_sum);
            if residual == 0 || residual >= eff_min || kept.is_empty() {
                break;
            }
            // Deterministic complementary suppression: smallest kept bucket, lexicographical key tie-break.
            let Some(victim_key) = kept
                .iter()
                .min_by(|(k1, v1), (k2, v2)| v1.cmp(v2).then_with(|| k1.cmp(k2)))
                .map(|(k, _)| k.clone())
            else {
                break;
            };
            kept.remove(&victim_key);
            suppressed = suppressed.saturating_add(1);
        }

        (kept, suppressed)
    };

    let mut final_kept = BTreeMap::new();
    let mut total_suppressed = 0u64;

    // 1. Suppress `handler` family first so `opseq` can couple strictly to the surviving handlers.
    let mut kept_handler_names: BTreeSet<String> = BTreeSet::new();
    if let Some(handler_map) = by_family.get("handler") {
        let (kept_h, sup_h) =
            apply_complementary(handler_map, handler_eff_min, accepted_samples, &|_, _| true);
        total_suppressed = total_suppressed.saturating_add(sup_h);
        for (k, v) in kept_h {
            if let Some(h) = k.strip_prefix("handler:") {
                kept_handler_names.insert(h.to_string());
            }
            final_kept.insert(k, v);
        }
    }

    // 2. Suppress `opseq` with handler coupling + `max(opseq_eff_min, handler_eff_min)` +
    //    complementary suppression over total window transitions.
    if let Some(opseq_map) = by_family.get("opseq") {
        let total_transitions = accepted_samples.saturating_sub(1);
        let (kept_o, sup_o) =
            apply_complementary(opseq_map, opseq_eff_min, total_transitions, &|k, _| {
                if !handler_enabled {
                    return true;
                }
                let Some(rest) = k.strip_prefix("opseq:") else {
                    return false;
                };
                let Some((h1, h2)) = rest.split_once(':') else {
                    return false;
                };
                kept_handler_names.contains(h1) && kept_handler_names.contains(h2)
            });
        total_suppressed = total_suppressed.saturating_add(sup_o);
        final_kept.extend(kept_o);
    }

    // 3. Suppress the remaining 6 bucket families independently against `accepted_samples`.
    for (fam, feat) in [
        ("size", AllowedFeature::PublicSizeBuckets),
        ("decision", AllowedFeature::HandlerFrequencies),
        ("occ", AllowedFeature::OccupancyBuckets),
        ("delta", AllowedFeature::DeltaBuckets),
        ("cost_alu", AllowedFeature::AggregateCostLatency),
        ("lat_us", AllowedFeature::AggregateCostLatency),
    ] {
        if let Some(fam_map) = by_family.get(fam) {
            let eff_min = policy.effective_min_cohort_size(feat, surface);
            let (kept_f, sup_f) =
                apply_complementary(fam_map, eff_min, accepted_samples, &|_, _| true);
            total_suppressed = total_suppressed.saturating_add(sup_f);
            final_kept.extend(kept_f);
        }
    }

    Ok(SuppressionOutcome {
        kept: final_kept,
        suppressed_count: total_suppressed,
    })
}

/// Privacy-scoped production profile observer sidecar.
///
/// Consumes strictly public [`PublicObservationSample`]s from a bounded nonblocking
/// [`NonBlockingProfileRing`], enforces opt-in policy + [`FeatureAuthGate`] + k-anonymity
/// cohort suppression + strict handoff window splits + staleness + retention + float-free drift
/// detection, and projects cleanly to stored, worker (`ProfileSnapshot`), fleet, and public
/// summaries.
pub struct ProfileObserver {
    policy: ProfileOptInPolicy,
    policy_digest: Digest,
    active_pin: ProfilePin,
    secret_mask: SecretMask,
    cas_root: Option<PathBuf>,
    ring: NonBlockingProfileRing,
    next_revision: u64,
    next_window_seq: u64,
    active: ActiveWindowAccumulator,
    sealed_windows: Vec<ProfileWindowRecord>,
    drift_reports: Vec<DriftReport>,
}

impl ProfileObserver {
    /// Creates a new `ProfileObserver`, validating policy, `.cas/` isolation, release rules,
    /// and `SecretMask` non-overlap fail-closed.
    pub fn new(
        policy: ProfileOptInPolicy,
        initial_pin: ProfilePin,
        secret_mask: SecretMask,
        cas_root: Option<PathBuf>,
        start_unix_secs: u64,
    ) -> Result<Self, ProfileError> {
        policy.validate(cas_root.as_deref(), Some(&secret_mask))?;
        initial_pin.validate()?;
        if policy.enabled && initial_pin.service_id != policy.service_id {
            return Err(ProfileError::InvalidPolicy(format!(
                "initial_pin.service_id '{}' does not match policy.service_id '{}'",
                initial_pin.service_id, policy.service_id
            )));
        }
        let policy_digest = policy.policy_digest();
        let ring = NonBlockingProfileRing::new(policy.ring_capacity);
        let mut active = ActiveWindowAccumulator::default();
        active.reset(start_unix_secs);
        Ok(Self {
            policy,
            policy_digest,
            active_pin: initial_pin,
            secret_mask,
            cas_root,
            ring,
            next_revision: 1,
            next_window_seq: 1,
            active,
            sealed_windows: Vec::new(),
            drift_reports: Vec::new(),
        })
    }

    pub fn policy(&self) -> &ProfileOptInPolicy {
        &self.policy
    }

    pub fn policy_digest(&self) -> Digest {
        self.policy_digest
    }

    pub fn active_pin(&self) -> &ProfilePin {
        &self.active_pin
    }

    pub fn secret_mask(&self) -> &SecretMask {
        &self.secret_mask
    }

    pub fn ring(&self) -> NonBlockingProfileRing {
        self.ring.clone()
    }

    pub fn sealed_windows(&self) -> &[ProfileWindowRecord] {
        &self.sealed_windows
    }

    pub fn drift_reports(&self) -> &[DriftReport] {
        &self.drift_reports
    }

    /// Creates a nonblocking [`ProfileSidecarSink`] wired to this observer's bounded ring.
    pub fn make_sidecar_sink(&self, static_cost_alu: u64) -> ProfileSidecarSink {
        ProfileSidecarSink::new(
            self.policy.clone(),
            self.active_pin.clone(),
            self.secret_mask.clone(),
            self.ring.clone(),
            static_cost_alu,
        )
    }

    /// Nonblocking sample enqueue (returns `false` when disabled or ring is saturated).
    pub fn try_enqueue_sample(&self, sample: PublicObservationSample) -> bool {
        if !self.policy.enabled {
            return false;
        }
        self.ring.try_push(sample)
    }

    /// Explicitly checks a derived-feature request through [`FeatureAuthGate`].
    pub fn authorize_feature(
        &self,
        req: &DerivedFeatureRequest,
        surface: ExportSurface,
    ) -> Result<AllowedFeature, ProfileError> {
        FeatureAuthGate::authorize_request(&self.policy, &self.secret_mask, req, surface)
    }

    /// Drains all currently queued samples from the bounded ring into the active window.
    ///
    /// Samples older than `now_unix_secs - max_staleness_secs` are counted as stale and never
    /// mixed into fresh buckets. Samples whose pin does not match `active_pin` are rejected
    /// without polluting the active window.
    pub fn drain_ring(&mut self, now_unix_secs: u64) -> usize {
        if !self.policy.enabled {
            return 0;
        }
        let (samples, drops) = self.ring.drain_with_drops();
        self.active.dropped_samples = self.active.dropped_samples.saturating_add(drops);
        self.active.total_observed_samples =
            self.active.total_observed_samples.saturating_add(drops);

        let mut ingested = 0usize;
        for sample in samples {
            self.active.total_observed_samples =
                self.active.total_observed_samples.saturating_add(1);
            if !self.sample_matches_active_pin(&sample) {
                self.active.mismatched_pin_samples_rejected = self
                    .active
                    .mismatched_pin_samples_rejected
                    .saturating_add(1);
                continue;
            }
            if self.is_sample_stale(sample.observed_unix_secs, now_unix_secs) {
                self.active.stale_samples_rejected =
                    self.active.stale_samples_rejected.saturating_add(1);
                continue;
            }
            self.accumulate_sample(&sample);
            ingested += 1;
        }
        ingested
    }

    fn sample_matches_active_pin(&self, sample: &PublicObservationSample) -> bool {
        sample.matches_pin(&self.active_pin)
    }

    fn is_sample_stale(&self, sample_ts: u64, now_unix_secs: u64) -> bool {
        if sample_ts == 0 {
            return true;
        }
        if sample_ts > now_unix_secs.saturating_add(MAX_FUTURE_SKEW_SECS) {
            return true;
        }
        now_unix_secs.saturating_sub(sample_ts) > self.policy.max_staleness_secs
    }

    fn accumulate_sample(&mut self, sample: &PublicObservationSample) {
        self.active.accepted_samples = self.active.accepted_samples.saturating_add(1);
        if self.active.window_start_unix_secs == 0
            || sample.observed_unix_secs < self.active.window_start_unix_secs
        {
            self.active.window_start_unix_secs = sample.observed_unix_secs;
        }
        if sample.observed_unix_secs > self.active.last_sample_unix_secs {
            self.active.last_sample_unix_secs = sample.observed_unix_secs;
        }

        if self
            .policy
            .allowed_features
            .contains(&AllowedFeature::PublicSizeBuckets)
        {
            self.active
                .inc_bucket(size_bucket_key(sample.public_size_units).to_string());
        }

        let clean_handler = sanitize_handler_label(&sample.handler_name);
        let handler_allowed = self.policy.allowed_handlers.is_empty()
            || self.policy.allowed_handlers.contains(&clean_handler);
        let handler_label = if handler_allowed
            && (self.active.tracked_handlers.contains(&clean_handler)
                || self.active.tracked_handlers.len() < MAX_TRACKED_HANDLERS)
        {
            self.active.tracked_handlers.insert(clean_handler.clone());
            clean_handler
        } else {
            UNKNOWN_HANDLER_LABEL.to_string()
        };

        if self
            .policy
            .allowed_features
            .contains(&AllowedFeature::HandlerFrequencies)
        {
            self.active.inc_bucket(format!("handler:{handler_label}"));
            self.active
                .inc_bucket(format!("decision:{}", sample.decision.as_str()));
        }

        if self
            .policy
            .allowed_features
            .contains(&AllowedFeature::OccupancyBuckets)
            && let Some(occ_ppm) = sample.occupancy_ratio_ppm
        {
            self.active
                .inc_bucket(occupancy_bucket_key(occ_ppm).to_string());
        }

        if self
            .policy
            .allowed_features
            .contains(&AllowedFeature::DeltaBuckets)
        {
            self.active
                .inc_bucket(delta_bucket_key(sample.public_delta_words).to_string());
        }

        if self
            .policy
            .allowed_features
            .contains(&AllowedFeature::AllowedOpSequences)
        {
            if let Some(ref prev) = self.active.last_handler
                && handler_allowed
                && prev != UNKNOWN_HANDLER_LABEL
                && handler_label != UNKNOWN_HANDLER_LABEL
            {
                let seq_key = format!("opseq:{prev}:{handler_label}");
                if self.active.tracked_opseqs.contains(&seq_key)
                    || self.active.tracked_opseqs.len() < MAX_TRACKED_OP_SEQUENCES
                {
                    self.active.tracked_opseqs.insert(seq_key.clone());
                    self.active.inc_bucket(seq_key);
                }
            }
            self.active.last_handler = if handler_allowed {
                Some(handler_label)
            } else {
                None
            };
        }

        if self
            .policy
            .allowed_features
            .contains(&AllowedFeature::AggregateCostLatency)
        {
            self.active
                .inc_bucket(cost_alu_bucket_key(sample.static_cost_alu).to_string());
            if let Some(lat_us) = sample.wall_latency_us {
                let rule_permits = self
                    .policy
                    .release_rules
                    .get(&AllowedFeature::AggregateCostLatency)
                    .is_some_and(|r| {
                        r.allow_wall_latency
                            && (self.secret_mask.is_empty() || r.timing_channel_cleared)
                    });
                if rule_permits {
                    self.active
                        .inc_bucket(latency_us_bucket_key(lat_us).to_string());
                }
            }
        }
    }

    /// Seals the current window, applies k-anonymity cohort suppression, computes drift against
    /// the prior sealed window for the same `BehaviorId` (if any), optionally persists to
    /// `ProfileDestination::LocalDirectory`, and opens a fresh empty window with monotonic
    /// `profile_revision`.
    pub fn seal_window(
        &mut self,
        now_unix_secs: u64,
        close_reason: WindowCloseReason,
    ) -> Result<(Option<StoredProfileArtifact>, Option<DriftReport>), ProfileError> {
        if !self.policy.enabled {
            return Ok((None, None));
        }
        self.drain_ring(now_unix_secs);
        self.seal_current_accumulator(now_unix_secs, close_reason)
    }

    fn seal_current_accumulator(
        &mut self,
        now_unix_secs: u64,
        close_reason: WindowCloseReason,
    ) -> Result<(Option<StoredProfileArtifact>, Option<DriftReport>), ProfileError> {
        let rev = self.next_revision;
        let seq = self.next_window_seq;
        self.next_revision = self.next_revision.saturating_add(1);
        self.next_window_seq = self.next_window_seq.saturating_add(1);

        let surface = match self.policy.destination {
            ProfileDestination::PrivateFleetExport => ExportSurface::FleetExport,
            ProfileDestination::PublicSummary => ExportSurface::PublicSummary,
            ProfileDestination::LocalWorkerFeed => ExportSurface::WorkerInput,
            ProfileDestination::LocalDirectory(_) | ProfileDestination::None => {
                ExportSurface::StoredFile
            }
        };

        let suppression = suppress_buckets_for_surface(
            &self.policy,
            &self.secret_mask,
            surface,
            self.active.accepted_samples,
            &self.active.raw_buckets,
        )?;
        let public_buckets = suppression.kept;
        let suppressed_cohort_buckets = suppression.suppressed_count;

        let bid_hex = self.active_pin.behavior_id.to_hex();
        let profile_id = format!("{}:{}:r{}", self.active_pin.service_id, &bid_hex[..12], rev);
        // Never advance `window_end` to a later `now_unix_secs` when samples were observed
        // earlier — prevents staleness/retention clock laundering via delayed `seal_window`.
        let window_end = if self.active.last_sample_unix_secs > 0 {
            self.active.last_sample_unix_secs
        } else {
            now_unix_secs
        };
        let window_start = if self.active.window_start_unix_secs > 0 {
            self.active.window_start_unix_secs.min(window_end)
        } else {
            window_end
        };

        let mut rec = ProfileWindowRecord {
            schema_kind: PROFILE_SCHEMA_KIND.to_string(),
            schema_version: PROFILE_SCHEMA_VERSION,
            profile_id,
            profile_revision: rev,
            window_seq: seq,
            pin: self.active_pin.clone(),
            policy_digest: self.policy_digest,
            window_start_unix_secs: window_start,
            window_end_unix_secs: window_end,
            close_reason,
            total_observed_samples: self.active.total_observed_samples,
            accepted_samples: self.active.accepted_samples,
            dropped_samples: self.active.dropped_samples,
            stale_samples_rejected: self.active.stale_samples_rejected,
            mismatched_pin_samples_rejected: self.active.mismatched_pin_samples_rejected,
            suppressed_cohort_buckets,
            public_buckets,
            window_digest: Digest([0u8; 32]),
        };
        rec.window_digest = rec.compute_digest();

        // Compute deterministic drift against the most recent sealed window for the same behavior.
        let drift_report = self
            .sealed_windows
            .iter()
            .rev()
            .find(|prev| prev.pin.behavior_id == rec.pin.behavior_id)
            .map(|prev| {
                DriftReport::detect(
                    prev,
                    &rec,
                    self.policy.drift_threshold_ppm,
                    self.policy.min_samples_for_drift,
                )
            })
            .transpose()?;

        if let Some(ref dr) = drift_report {
            self.drift_reports.push(dr.clone());
        }

        let written_path = if let ProfileDestination::LocalDirectory(ref dir) =
            self.policy.destination
        {
            validate_profile_directory(dir, self.cas_root.as_deref())?;
            fs::create_dir_all(dir)
                .map_err(|e| ProfileError::Io(format!("create_dir_all {}: {e}", dir.display())))?;
            let filename = format!(
                "window_rev{:06}_{}.json",
                rec.profile_revision,
                &rec.window_digest.to_hex()[..16]
            );
            let target_path = dir.join(filename);
            if let Some(ref cas) = self.cas_root {
                reject_path_overlapping_cas(&target_path, "profile window file", cas, false)
                    .map_err(ProfileError::UnsafeDestinationPath)?;
            }
            let canon_target = canonicalize_with_existing_ancestor(&target_path)
                .map_err(ProfileError::UnsafeDestinationPath)?;
            if canon_target.components().any(|c| c.as_os_str() == ".cas") {
                return Err(ProfileError::UnsafeDestinationPath(format!(
                    "refusing profile window file '{}' inside .cas/ store",
                    target_path.display()
                )));
            }
            let artifact_json = StoredProfileArtifact {
                path: None,
                window: rec.clone(),
                drift_report: drift_report.clone(),
            }
            .to_json()
            .to_canonical_string();
            atomic_write(&target_path, artifact_json.as_bytes())
                .map_err(|e| ProfileError::Io(e.to_string()))?;
            Some(target_path)
        } else {
            None
        };

        self.sealed_windows.push(rec.clone());
        self.active.reset(now_unix_secs);

        let artifact = StoredProfileArtifact {
            path: written_path,
            window: rec,
            drift_report: drift_report.clone(),
        };
        Ok((Some(artifact), drift_report))
    }

    /// Splits the active window strictly at a live handoff boundary.
    ///
    /// Drains the bounded ring once, attributes incumbent samples strictly to the incumbent
    /// [`ProfilePin`], preserves any already-enqueued incoming-pin samples without mixing them
    /// into the incumbent window, seals the incumbent window with `HandoffBoundary`, resets
    /// accumulators and op-sequence context (`last_handler = None`) so ZERO incumbent work or
    /// cross-handoff bigrams leak into the incoming realization, switches `active_pin`, and
    /// opens a clean incoming window with monotonic `profile_revision`.
    pub fn on_handoff(
        &mut self,
        incoming_pin: ProfilePin,
        handoff_unix_secs: u64,
    ) -> Result<(Option<StoredProfileArtifact>, Option<DriftReport>), ProfileError> {
        incoming_pin.validate()?;
        if !self.policy.enabled {
            self.active_pin = incoming_pin;
            return Ok((None, None));
        }
        if incoming_pin.service_id != self.policy.service_id {
            return Err(ProfileError::InvalidPolicy(format!(
                "incoming_pin.service_id '{}' does not match policy.service_id '{}'",
                incoming_pin.service_id, self.policy.service_id
            )));
        }

        // Partition any buffered samples so incumbent work stays strictly with the incumbent
        // while any already-flipped incoming samples wait cleanly for the fresh incoming window.
        let (samples, drops) = self.ring.drain_with_drops();
        self.active.dropped_samples = self.active.dropped_samples.saturating_add(drops);
        self.active.total_observed_samples =
            self.active.total_observed_samples.saturating_add(drops);

        let mut pending_incoming = Vec::new();
        for sample in samples {
            if self.sample_matches_active_pin(&sample) {
                self.active.total_observed_samples =
                    self.active.total_observed_samples.saturating_add(1);
                if self.is_sample_stale(sample.observed_unix_secs, handoff_unix_secs) {
                    self.active.stale_samples_rejected =
                        self.active.stale_samples_rejected.saturating_add(1);
                } else {
                    self.accumulate_sample(&sample);
                }
            } else if sample.matches_pin(&incoming_pin) {
                pending_incoming.push(sample);
            } else {
                self.active.total_observed_samples =
                    self.active.total_observed_samples.saturating_add(1);
                self.active.mismatched_pin_samples_rejected = self
                    .active
                    .mismatched_pin_samples_rejected
                    .saturating_add(1);
            }
        }

        let close_reason = WindowCloseReason::HandoffBoundary {
            incoming_activation_id: incoming_pin.activation_id.clone(),
            incoming_realization_id: incoming_pin.realization_id,
            incoming_target_id: incoming_pin.target_id,
            incoming_plan_id: incoming_pin.plan_id,
        };
        let sealed = self.seal_current_accumulator(handoff_unix_secs, close_reason)?;
        self.active_pin = incoming_pin;
        self.active.reset(handoff_unix_secs);

        for sample in pending_incoming {
            self.active.total_observed_samples =
                self.active.total_observed_samples.saturating_add(1);
            if self.is_sample_stale(sample.observed_unix_secs, handoff_unix_secs) {
                self.active.stale_samples_rejected =
                    self.active.stale_samples_rejected.saturating_add(1);
            } else {
                self.accumulate_sample(&sample);
            }
        }

        Ok(sealed)
    }

    /// Evaluates freshness and ranking eligibility for a sealed window at `now_unix_secs`.
    pub fn assess_freshness(
        &self,
        window: &ProfileWindowRecord,
        now_unix_secs: u64,
        drift_report: Option<&DriftReport>,
    ) -> FreshnessAssessment {
        let drift_invalidated = drift_report.is_some_and(|d| d.invalidates_ranking);
        FreshnessAssessment::evaluate(window, now_unix_secs, &self.policy, drift_invalidated)
    }

    /// Converts a sealed window into a portable [`WorkerProfileSnapshot`] compatible with
    /// `wrela_policy::search::ProfileSnapshot`.
    ///
    /// Fail-closed: returns `Err(ProfileError::ProfilingDisabled)` when disabled, returns
    /// `Err(ProfileError::StaleProfile)` if stale when `require_fresh == true` (or returns
    /// `WorkerProfileVisibility::NoProfile` with empty buckets when ineligible).
    pub fn export_worker_snapshot(
        &self,
        window: &ProfileWindowRecord,
        now_unix_secs: u64,
        drift_report: Option<&DriftReport>,
        require_fresh: bool,
    ) -> Result<WorkerProfileSnapshot, ProfileError> {
        if !self.policy.enabled {
            return Err(ProfileError::ProfilingDisabled);
        }
        window.verify_integrity()?;
        let fresh = self.assess_freshness(window, now_unix_secs, drift_report);
        if require_fresh && fresh.stale {
            return Err(ProfileError::StaleProfile {
                age_secs: fresh.age_secs,
                max_staleness_secs: fresh.max_staleness_secs,
                reason: fresh
                    .reason
                    .unwrap_or_else(|| "stale_profile_window".into()),
            });
        }
        if !fresh.eligible_for_ranking {
            return Ok(WorkerProfileSnapshot::empty(&window.pin.host_class));
        }

        let suppression = suppress_buckets_for_surface(
            &self.policy,
            &self.secret_mask,
            ExportSurface::WorkerInput,
            window.accepted_samples,
            &window.public_buckets,
        )?;
        if suppression.kept.is_empty() {
            return Ok(WorkerProfileSnapshot::empty(&window.pin.host_class));
        }
        let snap = WorkerProfileSnapshot {
            profile_id: window.profile_id.clone(),
            revision: window.profile_revision,
            visibility_scope: WorkerProfileVisibility::PublicAggregatesOnly,
            host_class: window.pin.host_class.clone(),
            feature_buckets: suppression.kept,
            captured_unix_secs: window.window_end_unix_secs,
        };
        snap.validate()?;
        Ok(snap)
    }

    /// Exports a portable private-fleet summary enforcing `min_cohort_size >= 5`.
    pub fn export_fleet_summary(
        &self,
        window: &ProfileWindowRecord,
        now_unix_secs: u64,
        drift_report: Option<&DriftReport>,
    ) -> Result<FleetProfileExport, ProfileError> {
        if !self.policy.enabled {
            return Err(ProfileError::ProfilingDisabled);
        }
        window.verify_integrity()?;
        if self.policy.min_cohort_size < MIN_FLEET_OR_PUBLIC_COHORT_SIZE {
            return Err(ProfileError::InsufficientCohortSize {
                surface: ExportSurface::FleetExport,
                required: MIN_FLEET_OR_PUBLIC_COHORT_SIZE,
                configured: self.policy.min_cohort_size,
            });
        }
        let fresh = self.assess_freshness(window, now_unix_secs, drift_report);
        let suppression = suppress_buckets_for_surface(
            &self.policy,
            &self.secret_mask,
            ExportSurface::FleetExport,
            window.accepted_samples,
            &window.public_buckets,
        )?;
        let suppressed_any =
            window.suppressed_cohort_buckets > 0 || suppression.suppressed_count > 0;
        Ok(FleetProfileExport {
            schema_kind: "wrela.mining.fleet_profile_export".to_string(),
            schema_version: PROFILE_SCHEMA_VERSION,
            behavior_id: window.pin.behavior_id,
            target_id: window.pin.target_id,
            plan_id: window.pin.plan_id,
            host_class: window.pin.host_class.clone(),
            profile_revision: window.profile_revision,
            captured_unix_secs: window.window_end_unix_secs,
            min_cohort_size_applied: self
                .policy
                .min_cohort_size
                .max(MIN_FLEET_OR_PUBLIC_COHORT_SIZE),
            suppressed_any,
            stale: fresh.stale,
            drift_invalidates_ranking: drift_report.is_some_and(|d| d.invalidates_ranking),
            public_buckets: suppression.kept,
        })
    }

    /// Exports the strictest public summary projection enforcing `min_cohort_size >= 5`.
    pub fn export_public_summary(
        &self,
        window: &ProfileWindowRecord,
        now_unix_secs: u64,
        drift_report: Option<&DriftReport>,
    ) -> Result<PublicProfileSummary, ProfileError> {
        if !self.policy.enabled {
            return Err(ProfileError::ProfilingDisabled);
        }
        window.verify_integrity()?;
        if self.policy.min_cohort_size < MIN_FLEET_OR_PUBLIC_COHORT_SIZE {
            return Err(ProfileError::InsufficientCohortSize {
                surface: ExportSurface::PublicSummary,
                required: MIN_FLEET_OR_PUBLIC_COHORT_SIZE,
                configured: self.policy.min_cohort_size,
            });
        }
        let fresh = self.assess_freshness(window, now_unix_secs, drift_report);
        let suppression = suppress_buckets_for_surface(
            &self.policy,
            &self.secret_mask,
            ExportSurface::PublicSummary,
            window.accepted_samples,
            &window.public_buckets,
        )?;
        let suppressed_any =
            window.suppressed_cohort_buckets > 0 || suppression.suppressed_count > 0;
        Ok(PublicProfileSummary {
            schema_kind: "wrela.mining.public_profile_summary".to_string(),
            schema_version: PROFILE_SCHEMA_VERSION,
            behavior_id: window.pin.behavior_id,
            target_id: window.pin.target_id,
            host_class: window.pin.host_class.clone(),
            profile_revision: window.profile_revision,
            min_cohort_size_applied: self
                .policy
                .min_cohort_size
                .max(MIN_FLEET_OR_PUBLIC_COHORT_SIZE),
            suppressed_any,
            dropped_samples: window.dropped_samples,
            stale: fresh.stale,
            drift_detected: drift_report.is_some_and(|d| d.drift_detected),
            public_buckets: suppression.kept,
        })
    }

    /// Enforces `retention_secs` and `MAX_STORED_WINDOWS` on a local profile directory.
    pub fn prune_expired_storage(
        &self,
        now_unix_secs: u64,
    ) -> Result<ProfileRetentionReport, ProfileError> {
        if !self.policy.enabled {
            return Ok(ProfileRetentionReport::default());
        }
        let ProfileDestination::LocalDirectory(ref dir) = self.policy.destination else {
            return Ok(ProfileRetentionReport::default());
        };
        if !dir.exists() {
            return Ok(ProfileRetentionReport::default());
        }
        validate_profile_directory(dir, self.cas_root.as_deref())?;

        let mut report = ProfileRetentionReport::default();
        let mut live_files: Vec<(u64, PathBuf)> = Vec::new();
        for entry in fs::read_dir(dir)
            .map_err(|e| ProfileError::Io(format!("read_dir {}: {e}", dir.display())))?
        {
            let entry =
                entry.map_err(|e| ProfileError::Io(format!("dir entry {}: {e}", dir.display())))?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| ProfileError::Io(format!("metadata {}: {e}", path.display())))?;
            if meta.file_type().is_symlink() {
                return Err(ProfileError::UnsafeDestinationPath(format!(
                    "refusing symlink {} in profile storage directory",
                    path.display()
                )));
            }
            if !meta.is_file() {
                continue;
            }
            report.scanned_files += 1;
            let raw = fs::read_to_string(&path)
                .map_err(|e| ProfileError::Io(format!("read {}: {e}", path.display())))?;
            let parsed = parse_json(&raw)
                .map_err(|e| ProfileError::MalformedRecord(format!("{}: {e}", path.display())))?;
            let win_val = parsed
                .req_object("window")
                .map_err(ProfileError::MalformedRecord)?;
            let win = ProfileWindowRecord::from_json(win_val)?;
            let age = now_unix_secs.saturating_sub(win.window_end_unix_secs);
            if age > self.policy.retention_secs {
                fs::remove_file(&path).map_err(|e| {
                    ProfileError::Io(format!("remove expired {}: {e}", path.display()))
                })?;
                report.deleted_expired += 1;
            } else {
                live_files.push((win.profile_revision, path));
            }
        }

        // Enforce MAX_STORED_WINDOWS by evicting oldest revisions first.
        live_files.sort_by_key(|(rev, _)| *rev);
        while live_files.len() > MAX_STORED_WINDOWS {
            let (_, oldest) = live_files.remove(0);
            fs::remove_file(&oldest).map_err(|e| {
                ProfileError::Io(format!("remove over-cap {}: {e}", oldest.display()))
            })?;
            report.deleted_over_cap += 1;
        }
        report.retained_files = live_files.len();
        Ok(report)
    }
}
