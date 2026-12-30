#![forbid(unsafe_code)]

//! Tier 2A production mining sidecar modules (`tooling/wrela-sidecars/src/mining/`).
//!
//! Strictly excluded from Tier 0A (`CoreKernelId`), Tier 0B (`TargetConeId`), and
//! Tier 1 (`RuntimeId`).

pub mod profile_observer;

pub use profile_observer::{
    AllowedFeature, BucketGranularity, CanaryAuditReport, CanaryViolation, CapacitySource,
    DEFAULT_DRIFT_THRESHOLD_PPM, DEFAULT_MIN_COHORT_SIZE, DEFAULT_MIN_SAMPLES_FOR_DRIFT,
    DEFAULT_RING_CAPACITY, DerivedFeatureRequest, DriftReport, ExportSurface, FamilyDriftMetrics,
    FeatureAuthGate, FeatureReleaseRule, FleetProfileExport, FreshnessAssessment,
    MAX_IDENTIFIER_LEN, MAX_PROFILE_BUCKETS, MAX_RETENTION_SECS, MAX_RING_CAPACITY,
    MAX_STORED_WINDOWS, MAX_TRACKED_HANDLERS, MAX_TRACKED_OP_SEQUENCES,
    MIN_FLEET_OR_PUBLIC_COHORT_SIZE, MIN_LOCAL_COHORT_SIZE, NonBlockingProfileRing, PPM_SCALE,
    PROFILE_DRIFT_REPORT_DOMAIN, PROFILE_POLICY_DIGEST_DOMAIN, PROFILE_SCHEMA_KIND,
    PROFILE_SCHEMA_VERSION, PROFILE_SNAPSHOT_DOMAIN, PROFILE_WINDOW_DIGEST_DOMAIN,
    ProfileDestination, ProfileError, ProfileObserver, ProfileOptInPolicy, ProfilePin,
    ProfilePurpose, ProfileRetentionReport, ProfileSidecarSink, ProfileWindowRecord,
    PublicDecisionKind, PublicObservationSample, PublicOccupancyFieldSpec, PublicProfileSummary,
    PublicSizeFieldSpec, SecretCanaryScanner, StoredProfileArtifact, WindowCloseReason,
    WorkerProfileSnapshot, WorkerProfileVisibility,
};
