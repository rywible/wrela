#![forbid(unsafe_code)]

//! Tier 2A OS-isolated sidecars library (`tooling/wrela-sidecars/`).
//! Strictly excluded from BOTH Tier 0A `CoreKernelId` and Tier 1 `RuntimeId`.

pub mod adapters;
pub mod domain;
pub mod mining;
pub mod profiles;
pub mod runtime;
pub mod shadow;
pub mod telemetry;
pub mod topology;

// Re-export Tier 1 primitives from `wrela-serve-core` alongside Tier 2A sidecar modules.
pub use wrela_serve_core::{
    CapabilityManifest, ChannelSidecarSink, DispatchedEffect, DurableStateFile, EffectDesc,
    EffectDispatcher, EventOutcome, ExclusiveFileLock, HandlerDesc, MAX_CONCURRENT_TCP_CONNECTIONS,
    MAX_CONSECUTIVE_BLANK_LINES, MAX_EVENTS_LINE_BYTES, MAX_SIDECAR_FRAME_BYTES,
    MAX_TCP_LINE_BYTES, MachineRuntimeMeta, NonBlockingStreamSink, NonBlockingTcpSink,
    OpaqueSecretBlob, OutboxEntry, OutboxWal, PUBLIC_OUT_BASE, PublicOutSlice,
    REDACTED_SECRET_MARKER, SECRET_STATE_BASE, SIDECAR_FRAME_SCHEMA_VERSION, SecretMask,
    ServeCoreConfig, ServeCoreRuntime, ServeCoreSummary, ServeRunRegions, SidecarEventFrame,
    SidecarFrame, SidecarRunMeta, SidecarSink, SidecarSinkHub,
    TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT, TCP_LINE_READ_TIMEOUT, advisory_lock_path,
    atomic_write_private, atomic_write_private_pair, atomic_write_private_unsynced,
    outbox_wal_path, parse_loopback_addr, parse_secret_fields_csv, secret_state_path,
};
#[cfg(unix)]
pub use wrela_serve_core::{NonBlockingPipeSink, NonBlockingUnixSink};

pub use adapters::{
    AdapterReceipt, AdapterRegistry, ExternAdapter, LoopbackTcpAdapter, MAX_ACKED_DELIVERIES_RING,
    PostgresAdapter, RabbitMqAdapter, encode_amqp_basic_ack_frame, encode_amqp_basic_nack_frame,
    encode_amqp_basic_publish_frame, encode_amqp_protocol_header, encode_pgwire_simple_query,
    encode_pgwire_startup_message, encode_pgwire_terminate,
};
pub use domain::{
    PersistedShadowState, SecretScrubber, ShadowStateFile, SidecarInputSource,
    consume_sidecar_reader, default_init_state, derive_deterministic_seed, extract_durable_words,
    machine_meta_from_checked, machine_meta_to_json, parse_sidecar_frame,
    reconstruct_state_from_durable, run_sidecar_input_loop, secret_mask_to_json, shadow_state_path,
    validate_sidecar_input_source, validate_state_domain, validate_state_domain_with_scrubber,
};
pub use runtime::{
    DEFAULT_TELEMETRY_DIR, ServeCliExtFlags, ServeConfig, ServeOptions, ServeRuntime, ServeSummary,
    build_content_addressed_replay_slice, build_per_event_record, default_telemetry_dir,
};
pub use shadow::{
    CapturedEffect, CriticComparison, CriticContext, EffectSequenceDiff, FnCritic,
    PrimaryExecutionSnapshot, SHADOW_CAPTURE_ONLY_MODE, SHADOW_QUEUE_CAPACITY, ShadowArg,
    ShadowCritic, ShadowDiffRecord, ShadowInstance, ShadowInstanceSummary, ShadowRuntime,
    ShadowStepOutput, ShadowTarget, StateWordDiff,
};
pub use telemetry::{
    CostHeadroom, DEFAULT_TELEMETRY_FLUSH_BATCH_SIZE, DEFAULT_TELEMETRY_MAX_SIZE_BYTES,
    DEFAULT_TELEMETRY_RETENTION_SECS, HandlerMetrics, HandlerOutcomeKind, LatencyHistogram,
    MAX_IN_MEMORY_TELEMETRY_RECORDS, MAX_TELEMETRY_HANDLERS, PrimaryTelemetryMeta,
    ReplayCapturePolicy, TelemetryInitConfig, TelemetryPolicy, TelemetryPruneReport, TelemetrySink,
    TelemetryWriter, UNKNOWN_HANDLER_BUCKET, UNKNOWN_HANDLER_CMD_ID, enforce_telemetry_bounds,
    enforce_telemetry_bounds_at, enforce_telemetry_bounds_at_with_cas, nearest_rank_percentile,
    prom_escape, read_replay_slice, read_zst_ndjson, telemetry_dir_size_bytes,
    validate_telemetry_tree,
};
pub use topology::{
    FailureDomainPolicy, PlacementRule, TopologyBinding, TransportBinding, TransportKind,
};
