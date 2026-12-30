#![forbid(unsafe_code)]

//! Minimal Tier 1 Execution Micro-Runner (`runtime/wrela-serve-core/`, hashed into `RuntimeId`).
//! Strictly isolated from Tier 0 (`core_kernel_id`) and Tier 2 crates (`wrela-spec`, `wrela-sidecars`, etc.).

pub mod checkpoint;
pub mod clock;
pub mod handoff;
pub mod outbox;
pub mod parallel;
pub mod profiles;
pub mod resident;
pub mod resident_runner;
pub mod secret;
pub mod shared_regions;
pub mod sidecar;
pub mod wasm_runner;

pub use clock::{
    CLOCK_MONITOR_DIGEST_DOMAIN, CLOCK_MONITOR_SNAPSHOT_FORMAT, ClockMonitorEvent,
    ClockMonitorSnapshot, ClockPolicy, ClockPolicyMode, ClockSample, ClockStepError, ClockStepKind,
    DEFAULT_DEADLINE_TICKS, DEFAULT_MAX_PENDING_DEADLINES, DEFAULT_MAX_SKEW_TICKS,
    DEFAULT_MAX_STALL_TICKS, DEFAULT_MAX_STEP_DELTA, DurableClockState, EnvironmentAssumptionFault,
    EpochRevalidationEvidence, PendingObligation, TemporalMonitor, TemporalMonitorDiagnostics,
    TemporalOutcome, ViolationWitness, clock_monitor_path,
};
pub use resident::{
    CANONICAL_MAP_DELTA_BYTES, CompactionCrashPoint, CompactionRecoveryAction, CompactionReport,
    DEFAULT_MAX_DELTA_PAYLOAD_BYTES, DecodedMapDelta, DeltaAppendReport, DeltaValidationError,
    MAP_DELTA_OP_DEL, MAP_DELTA_OP_PUT, MAX_CANONICAL_KV_BYTES, MAX_RESIDENT_KV_KEYS,
    MAX_WAL_FRAME_BYTES, RESIDENT_BINDING_DIGEST_DOMAIN, RESIDENT_CANONICAL_STATE_FIELD_NAME,
    RESIDENT_COMPACTION_JOURNAL_FORMAT, RESIDENT_DEFAULT_SCHEMA_VERSION,
    RESIDENT_DELTA_RECORD_DIGEST_DOMAIN, RESIDENT_DELTA_WAL_MAGIC, RESIDENT_SNAPSHOT_DIGEST_DOMAIN,
    RESIDENT_SNAPSHOT_MAGIC, RESIDENT_WAL_HDR_TAG_DOMAIN, ResidentDeltaRecord, ResidentDeltaStore,
    ResidentRecoveryReport, ResidentSnapshot, ResumeBinding, WAL_FIXED_BODY_MIN,
    WAL_FRAME_HDR_BYTES, WalScanResult, compaction_journal_path, decode_canonical_kv_bytes,
    decode_canonical_map_delta, delta_wal_path, encode_canonical_kv_bytes,
    encode_canonical_map_delta, inspect_resident_clock_monitor, inspect_resident_snapshot,
    read_file_bytes_if_exists, read_process_cpu_time_us, recover_resident_store,
    resident_clock_monitor_path, scan_delta_wal_bytes, wal_frame_header_tag,
};
pub use resident_runner::{
    CallByteAccounting, RESIDENT_OP_EXPORT_CHECKPOINT, RESIDENT_OP_GET_KEY,
    RESIDENT_OP_IMPORT_CHECKPOINT, RESIDENT_OP_REPLACE_KEY, RESIDENT_OP_SET_SECRET_CANARY,
    RESIDENT_WIRE_HDR_BYTES, RESIDENT_WIRE_MAGIC, RESIDENT_WIRE_MAX_DELTA_BYTES,
    RESIDENT_WIRE_MAX_IN_BYTES, RESIDENT_WIRE_MAX_OUT_BYTES, ResidentExecutionMode,
    ResidentMetrics, ResidentPutOutcome, ResidentRunnerConfig, ResidentRunnerError,
    ResidentServiceSession, ResidentStepResult, ResidentTarget, ResidentWireReply,
    WarmResidentRunner, build_qemu_seccomp_bpf, build_warm_wsc1_rv64_elf,
    default_max_resident_keys, local_rv64_resident_engine_available,
    local_wasm_resident_engine_available,
};

pub use checkpoint::{
    AdmissibilityComparison, BuiltinReprCodec, CANONICAL_CHECKPOINT_DIGEST_DOMAIN,
    CANONICAL_CHECKPOINT_FORMAT, CanonicalCheckpoint, CanonicalStateField, CanonicalValue,
    CheckpointFieldDurability, CheckpointFieldSchema, CheckpointImportReport,
    CheckpointImportRequest, ObservedStep, REPLACEMENT_JOURNAL_FORMAT, REPLACEMENT_META_FORMAT,
    ReplacementMeta, RepresentationCodec, SecretHandoffMeta, SwapCrashPoint, SwapRecoveryOutcome,
    TRACE_PROJECTION_DOMAIN, compare_admissible_choice_traces, compare_deterministic_traces,
    contains_forbidden_u64_canary, export_checkpoint_from_disk, extract_public_durable_words,
    import_checkpoint_atomic, parse_checkpoint_str, public_durable_word_indices,
    recover_interrupted_replacement, secret_handoff_path, swap_journal_path, swap_meta_path,
    trace_projection_digest, validate_unique_schema_field_names,
};

pub use outbox::{
    DispatchedEffect, DurableStateFile, ExclusiveFileLock, OutboxEntry, OutboxWal,
    advisory_lock_path, atomic_write_private, atomic_write_private_pair,
    atomic_write_private_unsynced, outbox_wal_path, reject_symlink_or_non_regular,
};
pub use parallel::{
    CancelToken, ChunkAssignment, ChunkRange, DEFAULT_PARALLEL_QUEUE_CAPACITY, EpochFence,
    IsolatedWorkerPool, MAX_AUTO_WORKERS, ParallelError, ParallelFaultSpec, ParallelPoolConfig,
    ParallelRunMetrics, PartitionedReply, PartitionedRequest, PartitionedServicePool,
    PureWorkerInput, PureWorkerOutput, WorkerCountPolicy, decode_feature_mask_wasm_output,
    default_parallel_budget_for_target, encode_dot_u16_wasm_frame, encode_feature_mask_wasm_frame,
    split_balanced_ranges, validate_chunk_coverage,
};
pub use secret::{
    OpaqueSecretBlob, PUBLIC_OUT_BASE, PublicOutSlice, REDACTED_SECRET_MARKER, SECRET_STATE_BASE,
    SecretMask, ServeRunRegions, parse_secret_fields_csv, secret_state_path,
};
pub use shared_regions::{
    CheckedByteRegion, CheckedMatrixSharedLayout, CheckedWorkerSlice,
    EXPECTED_NODE_VERSION_DEFAULT, ForcedCancelReport, MemoryModePolicy, PINNED_L3_DRIVER_JS,
    PINNED_L3_WORKER_JS, SHARED_REGIONS_DEFAULT_TIMEOUT, SHARED_REGIONS_PAGE_SIZE,
    SHARED_REGIONS_SANDBOX_POLICY_LABEL, SharedRegionsError, SharedRegionsLaunchConfig,
    SharedRegionsRunReport, SharedRegionsRunner, build_node_shared_regions_seccomp_bpf,
    compute_checked_matrix_layout, local_shared_regions_engine_available, pinned_driver_sha256,
    pinned_worker_sha256,
};
pub use sidecar::{
    ChannelSidecarSink, MAX_SIDECAR_FRAME_BYTES, NonBlockingStreamSink, NonBlockingTcpSink,
    SIDECAR_FRAME_SCHEMA_VERSION, SidecarEventFrame, SidecarFrame, SidecarRunMeta, SidecarSink,
    SidecarSinkHub,
};
#[cfg(unix)]
pub use sidecar::{NonBlockingPipeSink, NonBlockingUnixSink};
pub use wasm_runner::{
    DEFAULT_PINNED_ADAPTER_SHA256, DEFAULT_WASM_CALL_TIMEOUT, WASM_EFFECT_RECORD_BYTES,
    WASM_FRAME_MAGIC, WASM_MAX_EFFECT_BYTES, WASM_MAX_INPUT_BYTES, WASM_MAX_OUTPUT_BYTES,
    WASM_MAX_STATE_BYTES, WASM_MODE_MACHINE, WASM_MODE_PURE, WASM_SANDBOX_POLICY_LABEL,
    WASM_SIMD_SANDBOX_POLICY_LABEL, WasmFrameReply, WasmLaunchConfig, WasmMachineStepOutput,
    WasmRunner, WasmRunnerError, build_wasmtime_seccomp_bpf, default_pinned_adapter_digest,
    encode_request_frame, local_wasm_engine_available, probe_engine_version, probe_qemu_version,
    read_response_frame,
};

use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    CasStore, CostBound, CostVec, ExecutionPlanId, HostCapabilities, MemoryMode,
    SelectionConstraints, TargetId, VerifiedPayload, reject_path_overlapping_cas,
};
use wrela_admit::elf::{
    EffectRecord, ElfMode, Rv64ElfProfile, VerifiedRunOutput, run_ext_machine_qemu,
    run_verified_binary_for_profile,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, RuntimeId, runtime_identity_digest};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest};

pub const RV64_SANDBOX_POLICY_LABEL: &str = "bwrap+seccomp-bpf+prlimit+qemu-riscv64";

pub const MAX_TCP_LINE_BYTES: usize = 64 * 1024;
pub const MAX_EVENTS_LINE_BYTES: usize = 1024 * 1024;
pub const MAX_CONCURRENT_TCP_CONNECTIONS: usize = 16;
pub const TCP_LINE_READ_TIMEOUT: Duration = Duration::from_millis(500);
pub const MAX_CONSECUTIVE_BLANK_LINES: usize = 4;
pub const TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT: Duration = Duration::from_secs(2);
const TCP_POLL_SLICE: Duration = Duration::from_millis(100);
pub const UNKNOWN_HANDLER_NAME: &str = "__unknown__";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityManifest {
    pub allowed_effects: Vec<String>,
    pub allow_tcp_send: bool,
    pub max_timer_delay_ms: Option<u64>,
    pub tcp_bind: Option<String>,
}
impl CapabilityManifest {
    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        for (k, _) in val
            .as_object()
            .ok_or("capability manifest must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "allowed_effects" | "allow_tcp_send" | "max_timer_delay_ms" | "tcp_bind"
            ) {
                return Err(format!("unknown key '{k}' in capability manifest"));
            }
        }
        let (mut allowed_effects, mut seen) = (Vec::new(), BTreeSet::new());
        for item in val.req_array("allowed_effects")? {
            let p = item
                .as_str()
                .ok_or("allowed_effects entries must be strings")?;
            if p.is_empty() {
                return Err("allowed_effects entries must be non-empty".into());
            }
            if seen.insert(p.to_string()) {
                allowed_effects.push(p.to_string());
            }
        }
        let allow_tcp_send = match val.get("allow_tcp_send") {
            None => false,
            Some(v) => v
                .as_bool()
                .ok_or("field 'allow_tcp_send' must be a boolean")?,
        };
        let max_timer_delay_ms = match val.get("max_timer_delay_ms") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                v.as_u64()
                    .ok_or("field 'max_timer_delay_ms' must be a u64 or null")?,
            ),
        };
        let tcp_bind = match val.get("tcp_bind") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                parse_loopback_addr(
                    v.as_str()
                        .ok_or("field 'tcp_bind' must be a string or null")?,
                )?
                .to_string(),
            ),
        };
        Ok(Self {
            allowed_effects,
            allow_tcp_send,
            max_timer_delay_ms,
            tcp_bind,
        })
    }
    pub fn from_file(path: &Path) -> Result<Self, String> {
        Self::from_json(&outbox::load_json_verified(path, "capability manifest")?)
    }
    pub fn check_effect_port(&self, port: &str, rec: &EffectRecord) -> Result<(), String> {
        if !self.allowed_effects.iter().any(|p| p == port) {
            return Err(format!("effect port '{port}' is not in allowed_effects"));
        }
        if matches!(port, "tcp_send" | "http_post" | "http_get") && !self.allow_tcp_send {
            return Err(format!("effect port '{port}' requires allow_tcp_send=true"));
        }
        if port == "set_timer"
            && let Some(max_ms) = self.max_timer_delay_ms
            && rec.arg0 > max_ms
        {
            return Err(format!(
                "set_timer delay {} ms exceeds max_timer_delay_ms ({max_ms} ms)",
                rec.arg0
            ));
        }
        Ok(())
    }
    pub fn validate_tcp_bind(&self, raw_addr: &str) -> Result<SocketAddr, String> {
        let req = parse_loopback_addr(raw_addr)?;
        if let Some(ref a) = self.tcp_bind {
            let allow = parse_loopback_addr(a)?;
            if req.ip() != allow.ip() || (allow.port() != 0 && req.port() != allow.port()) {
                return Err(format!(
                    "requested --tcp address '{req}' violates capability tcp_bind allowlist '{allow}'"
                ));
            }
        }
        Ok(req)
    }
    pub fn validate_collector_addr(&self, addr: SocketAddr) -> Result<(), String> {
        if !self.allow_tcp_send {
            return Err(format!(
                "wrela_collector sink '{addr}' requires capability allow_tcp_send=true"
            ));
        }
        if !addr.ip().is_loopback() {
            return Err(format!(
                "refusing non-loopback wrela_collector address '{addr}'"
            ));
        }
        Ok(())
    }
}

pub fn parse_loopback_addr(raw: &str) -> Result<SocketAddr, String> {
    let addr: SocketAddr = raw
        .trim()
        .parse()
        .map_err(|e| format!("invalid socket address '{raw}' (expected loopback IP:port): {e}"))?;
    if !addr.ip().is_loopback() {
        return Err(format!(
            "refusing non-loopback --tcp bind address '{addr}'; only 127.0.0.1:* or [::1]:* is permitted"
        ));
    }
    Ok(addr)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandlerDesc {
    pub cmd_id: u64,
    pub name: String,
    pub arg_count: usize,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectDesc {
    pub tag: u64,
    pub name: String,
    pub arity: usize,
}

/// Plain-data machine runtime metadata (zero `wrela-spec` dependency in Tier 1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineRuntimeMeta {
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub state_word_count: usize,
    pub durable_word_indices: Vec<usize>,
    pub default_init_words: Vec<u64>,
    pub abi_secret_indices: Vec<usize>,
    pub secret_mask: SecretMask,
    pub handlers: Vec<HandlerDesc>,
    pub effects: Vec<EffectDesc>,
    pub max_effects: usize,
    pub allow_zkr: bool,
    pub canonical_handler_abi: bool,
    pub schema_fields: Option<Vec<CheckpointFieldSchema>>,
}
impl MachineRuntimeMeta {
    pub fn checkpoint_schema_fields(&self) -> Vec<CheckpointFieldSchema> {
        match &self.schema_fields {
            Some(fields) => {
                let mut out = fields.clone();
                let mut offset = 0usize;
                for f in &mut out {
                    if (offset..offset + f.word_count)
                        .any(|idx| self.secret_mask.is_secret_word(idx))
                    {
                        f.durability = CheckpointFieldDurability::Secret;
                    }
                    offset = offset.saturating_add(f.word_count);
                }
                out
            }
            None => CheckpointFieldSchema::default_from_meta(self),
        }
    }
    pub fn extract_durable_words(&self, state: &[u64]) -> Vec<u64> {
        self.durable_word_indices
            .iter()
            .filter_map(|&i| state.get(i).copied())
            .collect()
    }
    pub fn default_init_state(&self) -> Vec<u64> {
        if self.default_init_words.len() == self.state_word_count {
            self.default_init_words.clone()
        } else {
            vec![0u64; self.state_word_count]
        }
    }
    pub fn reconstruct_state_from_durable(&self, durable: &[u64]) -> Result<Vec<u64>, String> {
        if durable.len() != self.durable_word_indices.len() {
            return Err(format!(
                "state file durable_words length ({}) does not match spec durable word count ({})",
                durable.len(),
                self.durable_word_indices.len()
            ));
        }
        let mut st = self.default_init_state();
        for (&idx, &val) in self.durable_word_indices.iter().zip(durable.iter()) {
            if let Some(s) = st.get_mut(idx) {
                *s = val;
            }
        }
        Ok(st)
    }
    pub fn reset_ephemeral_words(&self, state: &mut [u64]) {
        let defs = self.default_init_state();
        for (i, s) in state.iter_mut().enumerate() {
            if !self.durable_word_indices.contains(&i) {
                *s = defs.get(i).copied().unwrap_or(0);
            }
        }
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_u64("schema_version")? != 1 {
            return Err("unsupported MachineRuntimeMeta schema_version".into());
        }
        let usizes = |k: &str| {
            v.req_array(k)?
                .iter()
                .map(|x| {
                    usize::try_from(x.as_u64().ok_or("expected u64")?)
                        .map_err(|_| "overflow".to_string())
                })
                .collect::<Result<Vec<_>, _>>()
        };
        let default_init_words = v
            .req_array("default_init_words")?
            .iter()
            .map(|x| {
                x.as_u64()
                    .ok_or_else(|| "default_init_words must be u64".to_string())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let handlers = v
            .req_array("handlers")?
            .iter()
            .map(|h| {
                Ok(HandlerDesc {
                    cmd_id: h.req_u64("cmd_id")?,
                    name: h.req_str("name")?.into(),
                    arg_count: usize::try_from(h.req_u64("arg_count")?).map_err(|_| "overflow")?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let effects = v
            .req_array("effects")?
            .iter()
            .map(|e| {
                Ok(EffectDesc {
                    tag: e.req_u64("tag")?,
                    name: e.req_str("name")?.into(),
                    arity: usize::try_from(e.req_u64("arity")?).map_err(|_| "overflow")?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let schema_fields = match v.get("schema_fields") {
            None | Some(JsonValue::Null) => None,
            Some(arr) => {
                let parsed = arr
                    .as_array()
                    .ok_or("MachineRuntimeMeta 'schema_fields' must be an array or null")?
                    .iter()
                    .map(CheckpointFieldSchema::from_json)
                    .collect::<Result<Vec<_>, _>>()?;
                validate_unique_schema_field_names(&parsed)?;
                Some(parsed)
            }
        };
        Ok(Self {
            spec_name: v.req_str("spec_name")?.into(),
            behavior_id: BehaviorId::from_hex(v.req_str("behavior_id")?)
                .map_err(|e| e.to_string())?,
            deploy_id: DeployId::from_hex(v.req_str("deploy_id")?).map_err(|e| e.to_string())?,
            state_word_count: usize::try_from(v.req_u64("state_word_count")?)
                .map_err(|_| "overflow")?,
            durable_word_indices: usizes("durable_word_indices")?,
            default_init_words,
            abi_secret_indices: usizes("abi_secret_indices")?,
            secret_mask: v
                .get("secret_mask")
                .map(SecretMask::from_json)
                .transpose()?
                .unwrap_or_default(),
            handlers,
            effects,
            max_effects: usize::try_from(v.req_u64("max_effects")?).map_err(|_| "overflow")?,
            allow_zkr: v
                .get("allow_zkr")
                .and_then(JsonValue::as_bool)
                .unwrap_or(false),
            canonical_handler_abi: v
                .get("canonical_handler_abi")
                .and_then(JsonValue::as_bool)
                .unwrap_or(false),
            schema_fields,
        })
    }
    pub fn from_file(path: &Path) -> Result<Self, String> {
        Self::from_json(&outbox::load_json_verified(path, "runtime meta")?)
    }
}

pub trait EffectDispatcher: Send {
    fn is_empty(&self) -> bool;
    fn has_adapter_for_port(&self, port: &str) -> bool;
    fn preflight_all(
        &self,
        effects: &[DispatchedEffect],
        manifest: &CapabilityManifest,
    ) -> Result<(), (String, String)>;
    fn dispatch_single(&mut self, effect: &DispatchedEffect) -> Result<(), String>;
}

#[derive(Debug, Clone, Default)]
pub struct ServeCoreConfig {
    pub state_file: Option<PathBuf>,
    pub init_state: Option<Vec<u64>>,
    pub out_log: Option<PathBuf>,
    pub secret_base_fallback: Option<PathBuf>,
    pub allow_budget_mismatch: bool,
    pub receipt_id: Option<Digest>,
    pub target_name: Option<String>,
    pub target_id: Option<TargetId>,
    pub memory_mode: Option<String>,
    pub execution_plan_id: Option<ExecutionPlanId>,
    pub repo_root: Option<PathBuf>,
    pub host_capabilities: Option<HostCapabilities>,
    pub wasm_policy: WasmLaunchConfig,
    pub workers: WorkerCountPolicy,
}

/// Verified runtime startup and target-dispatch evidence emitted in JSON status metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeEvidence {
    pub receipt_id: Digest,
    pub target_id: TargetId,
    pub target_arch: String,
    pub isa_profile: String,
    pub mem_profile: String,
    pub adapter_receipt_id: Option<Digest>,
    pub adapter_sha256: Option<Digest>,
    pub execution_plan_id: ExecutionPlanId,
    pub execution_plan_kind: String,
    pub requested_workers: u32,
    pub effective_workers: u32,
    pub memory_mode: MemoryMode,
    pub engine_name: String,
    pub engine_version: String,
    pub sandbox_policy: String,
    pub runtime_id: Option<RuntimeId>,
}

impl RuntimeEvidence {
    pub fn to_json(&self) -> JsonValue {
        let mut fields = vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("target_arch", JsonValue::from(self.target_arch.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("mem_profile", JsonValue::from(self.mem_profile.as_str())),
            (
                "execution_plan_id",
                JsonValue::Str(self.execution_plan_id.to_hex()),
            ),
            (
                "execution_plan_kind",
                JsonValue::from(self.execution_plan_kind.as_str()),
            ),
            (
                "requested_workers",
                JsonValue::Uint(self.requested_workers as u64),
            ),
            (
                "effective_workers",
                JsonValue::Uint(self.effective_workers as u64),
            ),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("engine_name", JsonValue::from(self.engine_name.as_str())),
            (
                "engine_version",
                JsonValue::from(self.engine_version.as_str()),
            ),
            (
                "sandbox_policy",
                JsonValue::from(self.sandbox_policy.as_str()),
            ),
            (
                "runtime_id",
                self.runtime_id
                    .map_or(JsonValue::Null, |rid| JsonValue::Str(rid.to_hex())),
            ),
        ];
        if let Some(adp_rid) = self.adapter_receipt_id {
            fields.push(("adapter_receipt_id", JsonValue::Str(adp_rid.to_hex())));
        }
        if let Some(adp_sha) = self.adapter_sha256 {
            fields.push(("adapter_sha256", JsonValue::Str(adp_sha.to_hex())));
        }
        JsonValue::object(fields)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EventOutcome {
    Accepted {
        reply: u64,
        reply_redacted: bool,
        durable_seq: u64,
        effects: Vec<DispatchedEffect>,
    },
    CommittedOutboxPending {
        reply: u64,
        reply_redacted: bool,
        durable_seq: u64,
        effects: Vec<DispatchedEffect>,
        dispatched_effects: Vec<DispatchedEffect>,
        pending_outbox_entries: usize,
        warning: String,
    },
    Rejected {
        durable_seq: u64,
    },
    CapabilityDenied {
        denied_effect: String,
        reason: String,
        durable_seq: u64,
    },
}
impl EventOutcome {
    pub fn to_json(&self) -> JsonValue {
        let rv = |r: u64, red: bool| {
            if red {
                JsonValue::from(REDACTED_SECRET_MARKER)
            } else {
                JsonValue::Uint(r)
            }
        };
        match self {
            Self::Accepted {
                reply,
                reply_redacted,
                durable_seq,
                effects,
            } => {
                let effs: Vec<JsonValue> = effects.iter().map(DispatchedEffect::to_json).collect();
                JsonValue::object(vec![
                    ("status", JsonValue::from("ok")),
                    ("reply", rv(*reply, *reply_redacted)),
                    ("durable_seq", JsonValue::Uint(*durable_seq)),
                    ("effects", JsonValue::Array(effs.clone())),
                    ("dispatched_effects", JsonValue::Array(effs)),
                ])
            }
            Self::CommittedOutboxPending {
                reply,
                reply_redacted,
                durable_seq,
                effects,
                dispatched_effects,
                pending_outbox_entries,
                warning,
            } => JsonValue::object(vec![
                ("status", JsonValue::from("committed_outbox_pending")),
                ("committed", JsonValue::Bool(true)),
                ("outbox_pending", JsonValue::Bool(true)),
                ("warning", JsonValue::from(warning.as_str())),
                (
                    "pending_outbox_entries",
                    JsonValue::from(*pending_outbox_entries),
                ),
                ("reply", rv(*reply, *reply_redacted)),
                ("durable_seq", JsonValue::Uint(*durable_seq)),
                (
                    "effects",
                    JsonValue::Array(effects.iter().map(DispatchedEffect::to_json).collect()),
                ),
                (
                    "dispatched_effects",
                    JsonValue::Array(
                        dispatched_effects
                            .iter()
                            .map(DispatchedEffect::to_json)
                            .collect(),
                    ),
                ),
            ]),
            Self::Rejected { durable_seq } => JsonValue::object(vec![
                ("status", JsonValue::from("reject")),
                ("reply", JsonValue::Uint(0)),
                ("durable_seq", JsonValue::Uint(*durable_seq)),
                ("effects", JsonValue::Array(Vec::new())),
                ("dispatched_effects", JsonValue::Array(Vec::new())),
            ]),
            Self::CapabilityDenied {
                denied_effect,
                reason,
                durable_seq,
            } => JsonValue::object(vec![
                ("status", JsonValue::from("capability_denied")),
                ("denied_effect", JsonValue::from(denied_effect.as_str())),
                ("reason", JsonValue::from(reason.as_str())),
                ("durable_seq", JsonValue::Uint(*durable_seq)),
                ("effects_dispatched", JsonValue::Uint(0)),
                ("effects", JsonValue::Array(Vec::new())),
                ("dispatched_effects", JsonValue::Array(Vec::new())),
            ]),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServeCoreSummary {
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub receipt_id: Digest,
    pub kernel_id: CoreKernelId,
    pub evidence: RuntimeEvidence,
    pub total_events: u64,
    pub accepted_events: u64,
    pub rejected_events: u64,
    pub capability_denials: u64,
    pub effects_dispatched: u64,
    pub durable_seq: u64,
    pub final_state: Vec<u64>,
    pub sidecar_emitted_frames: u64,
    pub sidecar_dropped_frames: u64,
    pub temporal_diagnostics: Option<TemporalMonitorDiagnostics>,
    secret_mask: SecretMask,
}
impl ServeCoreSummary {
    pub fn to_json(&self, responses: Option<&[JsonValue]>) -> JsonValue {
        let mut f = vec![
            ("spec", JsonValue::from(self.spec_name.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("kernel_id", JsonValue::Str(self.kernel_id.to_hex())),
            (
                "target_id",
                JsonValue::Str(self.evidence.target_id.to_hex()),
            ),
            (
                "target_arch",
                JsonValue::from(self.evidence.target_arch.as_str()),
            ),
            (
                "isa_profile",
                JsonValue::from(self.evidence.isa_profile.as_str()),
            ),
            (
                "mem_profile",
                JsonValue::from(self.evidence.mem_profile.as_str()),
            ),
            (
                "execution_plan_id",
                JsonValue::Str(self.evidence.execution_plan_id.to_hex()),
            ),
            (
                "memory_mode",
                JsonValue::from(self.evidence.memory_mode.as_str()),
            ),
            (
                "engine_name",
                JsonValue::from(self.evidence.engine_name.as_str()),
            ),
            (
                "engine_version",
                JsonValue::from(self.evidence.engine_version.as_str()),
            ),
            (
                "runtime_id",
                self.evidence
                    .runtime_id
                    .map_or(JsonValue::Null, |rid| JsonValue::Str(rid.to_hex())),
            ),
            ("runtime_evidence", self.evidence.to_json()),
            ("verified", JsonValue::Bool(true)),
            ("total_events", JsonValue::Uint(self.total_events)),
            ("accepted_events", JsonValue::Uint(self.accepted_events)),
            ("rejected_events", JsonValue::Uint(self.rejected_events)),
            (
                "capability_denials",
                JsonValue::Uint(self.capability_denials),
            ),
            (
                "effects_dispatched",
                JsonValue::Uint(self.effects_dispatched),
            ),
            ("durable_seq", JsonValue::Uint(self.durable_seq)),
            (
                "final_state",
                if self.secret_mask.is_empty() {
                    JsonValue::Array(
                        self.final_state
                            .iter()
                            .copied()
                            .map(JsonValue::Uint)
                            .collect(),
                    )
                } else {
                    self.secret_mask.scrub_state_slice(&self.final_state)
                },
            ),
            (
                "sidecar_emitted_frames",
                JsonValue::Uint(self.sidecar_emitted_frames),
            ),
            (
                "sidecar_dropped_frames",
                JsonValue::Uint(self.sidecar_dropped_frames),
            ),
        ];
        if let Some(adp_rid) = self.evidence.adapter_receipt_id {
            f.push(("adapter_receipt_id", JsonValue::Str(adp_rid.to_hex())));
        }
        if let Some(ref td) = self.temporal_diagnostics {
            f.push(("temporal_monitor", td.to_json()));
        }
        if let Some(r) = responses {
            f.push(("responses", JsonValue::Array(r.to_vec())));
        }
        JsonValue::object(f)
    }
}

struct EventFrameMeta {
    event_seq: u64,
    cmd: u64,
    hname: String,
    lookup_name: Option<String>,
    harity: usize,
    public_args: [u64; 3],
    red_args: Vec<usize>,
    explicit_seed: Option<u64>,
    out_status: u64,
    pre_state: Vec<u64>,
    all_sec: Vec<usize>,
    primary_exec_us: u64,
    event_start: Instant,
}

enum VerifiedRunner {
    Rv64 {
        profile: Rv64ElfProfile,
        words: Vec<u32>,
        target_allows_zkr: bool,
    },
    Wasm(Box<WasmRunner>),
}

pub struct ServeCoreRuntime {
    meta: MachineRuntimeMeta,
    manifest: CapabilityManifest,
    runner: VerifiedRunner,
    evidence: RuntimeEvidence,
    target_id: TargetId,
    execution_plan_id: ExecutionPlanId,
    memory_mode: MemoryMode,
    receipt_id: Digest,
    bin_digest: Digest,
    representative_cost: CostVec,
    cost_bound: CostBound,
    kernel_id: CoreKernelId,
    cas_root: PathBuf,
    state_file: Option<PathBuf>,
    out_log: Option<PathBuf>,
    _state_lock: Option<ExclusiveFileLock>,
    _out_log_lock: Option<ExclusiveFileLock>,
    outbox_path: Option<PathBuf>,
    outbox_wal: Option<OutboxWal>,
    clock_monitor_path: Option<PathBuf>,
    clock_monitor: Option<TemporalMonitor>,
    recovered_pending_outbox_seqs: BTreeSet<u64>,
    regions: ServeRunRegions,
    secret_state_file: Option<PathBuf>,
    restarted_from_state_file: bool,
    sidecars: SidecarSinkHub,
    dispatcher: Option<Box<dyn EffectDispatcher>>,
    state: Vec<u64>,
    seq: u64,
    total_events: u64,
    accepted_events: u64,
    rejected_events: u64,
    capability_denials: u64,
    effects_dispatched: u64,
}

impl ServeCoreRuntime {
    pub fn load(
        meta: MachineRuntimeMeta,
        manifest: CapabilityManifest,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        config: ServeCoreConfig,
    ) -> Result<Self, String> {
        Self::load_with_validator(meta, manifest, cas, kernel_id, config, |_| Ok(()))
    }

    pub fn load_with_validator<V: FnOnce(&[u64]) -> Result<(), String>>(
        meta: MachineRuntimeMeta,
        manifest: CapabilityManifest,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        config: ServeCoreConfig,
        validate_state: V,
    ) -> Result<Self, String> {
        let cas_root = cas.root();
        let requested_workers_constraint = match config.workers {
            WorkerCountPolicy::One | WorkerCountPolicy::Auto => None,
            WorkerCountPolicy::Fixed(n) if n > 1 => Some(n),
            WorkerCountPolicy::Fixed(_) => None,
        };
        let constraints = SelectionConstraints {
            target_id: config.target_id,
            target_name: config.target_name.clone(),
            memory_mode: config.memory_mode.clone(),
            execution_plan_id: config.execution_plan_id,
            pinned_receipt_id: config.receipt_id,
            requested_workers: requested_workers_constraint,
            ..SelectionConstraints::default()
        };
        let mut host_caps = config
            .host_capabilities
            .clone()
            .unwrap_or_else(HostCapabilities::rv64_and_wasm_default);
        if !config.wasm_policy.host_supports_simd128 {
            host_caps.supported_features.remove("simd128");
        }
        let verified = cas
            .select_and_load_verified_executable(
                meta.behavior_id,
                &constraints,
                Some(&host_caps),
                kernel_id,
                config.repo_root.as_deref(),
            )
            .map_err(|e| {
                format!(
                    "failed to load verified binary for '{}': {e}",
                    meta.spec_name
                )
            })?;
        if verified.receipt.body.memory_mode != MemoryMode::Private
            || !verified.execution_plan.is_supported_kind()
        {
            return Err(format!(
                "verified receipt {} uses unsupported runtime contract (memory_mode='{}', plan_kind='{}')",
                verified.receipt.receipt_id,
                verified.receipt.body.memory_mode,
                verified.execution_plan.kind
            ));
        }
        let effective_workers = config
            .workers
            .resolve_for_plan(&verified.execution_plan, host_caps.max_workers)
            .map_err(|e| format!("worker policy rejected for '{}': {e}", meta.spec_name))?;
        if effective_workers > 1 {
            return Err(format!(
                "ServeCoreRuntime serial loop does not support multi-worker dispatch (resolved effective_workers={effective_workers} for '{}' plan '{}'); use IsolatedWorkerPool or PartitionedServicePool for parallel execution or pass --workers 1",
                meta.spec_name, verified.execution_plan.kind
            ));
        }
        let requested_workers = match config.workers {
            WorkerCountPolicy::One => 1,
            WorkerCountPolicy::Fixed(n) => n,
            WorkerCountPolicy::Auto => effective_workers,
        };
        let execution_plan_kind = verified.execution_plan.kind.clone();
        if !config.allow_budget_mismatch && verified.receipt.body.deploy_id != Some(meta.deploy_id)
        {
            return Err(format!(
                "verified receipt {} deploy_id ({:?}) does not match spec deploy_id ({}); re-admit or pass --allow-budget-mismatch",
                verified.receipt.receipt_id,
                verified.receipt.body.deploy_id.map(|d| d.to_hex()),
                meta.deploy_id
            ));
        }
        let val_sf = config
            .state_file
            .as_ref()
            .map(|p| validate_serve_file_path(p, "--state-file", cas_root))
            .transpose()?;
        let val_ol = config
            .out_log
            .as_ref()
            .map(|p| validate_serve_file_path(p, "--out-log", cas_root))
            .transpose()?;
        if let (Some((csf, _)), Some((col, _))) = (&val_sf, &val_ol)
            && csf == col
        {
            return Err(format!(
                "refusing overlapping --state-file and --out-log paths (both resolve to {})",
                csf.display()
            ));
        }
        let outbox_path = config
            .state_file
            .as_ref()
            .map(|sf| {
                let p = outbox_wal_path(sf);
                validate_serve_file_path(&p, "outbox WAL", cas_root)?;
                Ok::<_, String>(p)
            })
            .transpose()?;
        let clock_monitor_path = config
            .state_file
            .as_ref()
            .map(|sf| {
                let p = clock_monitor_path(sf);
                validate_serve_file_path(&p, "clock monitor snapshot", cas_root)?;
                Ok::<_, String>(p)
            })
            .transpose()?;
        let state_lock = config
            .state_file
            .as_ref()
            .map(|sf| ExclusiveFileLock::acquire(sf, "--state-file"))
            .transpose()?;
        if let Some(ref sf) = config.state_file {
            let _ = checkpoint::recover_interrupted_replacement_locked(sf, cas_root)?;
        }
        let state_file_exists_post_recovery = match config.state_file.as_ref() {
            Some(sf) => reject_symlink_or_non_regular(sf, "--state-file")?,
            None => false,
        };
        let out_log_lock = config
            .out_log
            .as_ref()
            .map(|lp| ExclusiveFileLock::acquire(lp, "--out-log"))
            .transpose()?;
        let all_sec = meta.secret_mask.secret_word_indices();
        let (secret_state_file, secret_persistent) = if !all_sec.is_empty() {
            if let Some(ref sf) = config.state_file {
                let sp = secret_state_path(sf);
                validate_serve_file_path(&sp, "SECRET_STATE_BASE file", cas_root)?;
                (Some(sp), true)
            } else if let Some(b) = config
                .out_log
                .as_deref()
                .or(config.secret_base_fallback.as_deref())
            {
                let sp = secret_state_path(b);
                validate_serve_file_path(&sp, "SECRET_STATE_BASE file", cas_root)?;
                (Some(sp), false)
            } else {
                (None, false)
            }
        } else {
            (None, false)
        };

        let (regions, state, seq, need_persist, restarted) = match (
            config.state_file.as_ref(),
            state_file_exists_post_recovery,
        ) {
            (Some(sf), true) => {
                if config.init_state.is_some() {
                    return Err(format!(
                        "cannot pass --init-state when --state-file {} already exists on disk",
                        sf.display()
                    ));
                }
                let loaded = DurableStateFile::load_and_verify(sf, meta.behavior_id)?;
                let mut restored = meta.reconstruct_state_from_durable(&loaded.durable_words)?;
                if !all_sec.is_empty()
                    && let Some(ref sp) = secret_state_file
                    && sp.exists()
                {
                    OpaqueSecretBlob::load_private_0600(sp, all_sec.len())?
                        .copy_into_in_base(&mut restored, &all_sec)?;
                    meta.reset_ephemeral_words(&mut restored);
                }
                if let Err(e) = validate_state(&restored) {
                    restored.fill(0);
                    return Err(e);
                }
                let regs = ServeRunRegions::split_state(&restored, &all_sec);
                restored.fill(0);
                (
                    regs.clone(),
                    regs.public_state_masked(meta.state_word_count, &all_sec),
                    loaded.seq,
                    false,
                    true,
                )
            }
            (sf_opt, _) => {
                let mut init = match config.init_state {
                    Some(v) => {
                        if v.len() != meta.state_word_count {
                            return Err(format!(
                                "--init-state length ({}) does not match spec state_word_count ({})",
                                v.len(),
                                meta.state_word_count
                            ));
                        }
                        v
                    }
                    None => meta.default_init_state(),
                };
                if let Err(e) = validate_state(&init) {
                    init.fill(0);
                    return Err(e);
                }
                let regs = ServeRunRegions::split_state(&init, &all_sec);
                init.fill(0);
                (
                    regs.clone(),
                    regs.public_state_masked(meta.state_word_count, &all_sec),
                    0,
                    sf_opt.is_some(),
                    false,
                )
            }
        };

        let target_allows_zkr = verified.target.allows_zkr();
        let target_id = verified.target.target_id();
        let target_arch = verified.target.target_arch.clone();
        let isa_profile = verified.target.isa_profile.clone();
        let mem_profile = verified.target.mem_profile.clone();
        let execution_plan_id = verified.execution_plan.execution_plan_id();
        let memory_mode = verified.receipt.body.memory_mode;
        let receipt_id = verified.receipt.receipt_id;
        let bin_digest = verified.receipt.body.artifact_sha256;
        let representative_cost = verified.receipt.body.representative_cost;
        let cost_bound = verified.receipt.body.cost_bound;
        let runtime_id = config
            .repo_root
            .as_deref()
            .and_then(|root| runtime_identity_digest(root).ok());

        // Validate and initialize the target runner BEFORE writing initial state,
        // secret state, outbox WAL, or out_log files so fail-closed startup leaves
        // no newly created files behind.
        let (runner, evidence) = match verified.payload {
            VerifiedPayload::Rv64 { profile, words } => {
                let engine_version = probe_qemu_version().map_err(|e| {
                    format!("RV64 engine unavailable for '{}': {e}", meta.spec_name)
                })?;
                let ev = RuntimeEvidence {
                    receipt_id,
                    target_id,
                    target_arch,
                    isa_profile,
                    mem_profile,
                    adapter_receipt_id: None,
                    adapter_sha256: None,
                    execution_plan_id,
                    execution_plan_kind,
                    requested_workers,
                    effective_workers,
                    memory_mode,
                    engine_name: "qemu-riscv64".into(),
                    engine_version,
                    sandbox_policy: RV64_SANDBOX_POLICY_LABEL.into(),
                    runtime_id,
                };
                (
                    VerifiedRunner::Rv64 {
                        profile,
                        words,
                        target_allows_zkr,
                    },
                    ev,
                )
            }
            VerifiedPayload::Wasm { raw_bytes } => {
                let wasm_runner = WasmRunner::load_verified_for_target(
                    &raw_bytes,
                    &verified.target,
                    cas,
                    kernel_id,
                    config.repo_root.as_deref(),
                    config.wasm_policy,
                )
                .map_err(|e| {
                    format!(
                        "failed to initialize isolated Wasm runner for '{}': {e}",
                        meta.spec_name
                    )
                })?;
                let sandbox_policy = wasm_runner.sandbox_policy_label().into();
                let ev = RuntimeEvidence {
                    receipt_id,
                    target_id,
                    target_arch,
                    isa_profile,
                    mem_profile,
                    adapter_receipt_id: Some(wasm_runner.adapter_receipt_id()),
                    adapter_sha256: Some(wasm_runner.adapter_sha256()),
                    execution_plan_id,
                    execution_plan_kind,
                    requested_workers,
                    effective_workers,
                    memory_mode,
                    engine_name: "wasmtime".into(),
                    engine_version: wasm_runner.engine_version().to_string(),
                    sandbox_policy,
                    runtime_id,
                };
                (VerifiedRunner::Wasm(Box::new(wasm_runner)), ev)
            }
        };

        if let Some(ref lp) = config.out_log {
            let _ = open_effect_log_for_append(lp)?;
            let (col_post, _) = validate_serve_file_path(lp, "--out-log", cas_root)?;
            if let Some((ref csf, _)) = val_sf
                && &col_post == csf
            {
                return Err(format!(
                    "refusing overlapping --state-file and --out-log paths (both resolve to {})",
                    csf.display()
                ));
            }
        }

        let mut outbox_wal = match outbox_path.as_ref() {
            Some(wp) => {
                let mut w = OutboxWal::load_or_empty(wp, meta.behavior_id)?;
                if w.discard_uncommitted(seq) > 0 {
                    w.save_atomic(wp)?;
                }
                Some(w)
            }
            None => Some(OutboxWal::empty(meta.behavior_id)),
        };
        if let Some(ref sp) = secret_state_file
            && (need_persist || !secret_persistent || !sp.exists())
        {
            regions.secret_state.save_private_0600(sp)?;
        }
        if need_persist && let Some(ref sf) = config.state_file {
            DurableStateFile {
                schema_version: 1,
                behavior_id: meta.behavior_id,
                seq: 0,
                durable_words: meta.extract_durable_words(&state),
            }
            .save_atomic(sf)?;
        }

        let mut recovered = 0u64;
        if let (Some(wal), Some(wp)) = (outbox_wal.as_mut(), outbox_path.as_ref()) {
            let mut changed = false;
            if let Some(ref lp) = config.out_log {
                let existing = read_existing_out_log_keys(lp)?;
                for entry in &mut wal.entries {
                    if !entry.out_log_acked {
                        let missing: Vec<DispatchedEffect> = entry
                            .effects
                            .iter()
                            .filter(|e| !existing.contains(&(e.seq, e.index)))
                            .cloned()
                            .collect();
                        if !missing.is_empty() {
                            append_effect_log_scrubbed(lp, &missing, &meta.secret_mask)?;
                            recovered = recovered.saturating_add(missing.len() as u64);
                        }
                        entry.out_log_acked = true;
                        changed = true;
                    }
                }
            }
            let before = wal.entries.len();
            wal.entries.retain(|e| {
                (config.out_log.is_some() && !e.out_log_acked)
                    || (e.adapters_required && e.adapter_acked_count < e.effects.len())
            });
            if changed || wal.entries.len() != before {
                wal.save_atomic(wp)?;
            }
        }
        let rec_seqs = outbox_wal
            .as_ref()
            .map(|w| {
                w.entries
                    .iter()
                    .filter(|e| e.adapters_required)
                    .map(|e| e.seq)
                    .collect()
            })
            .unwrap_or_default();

        let clock_monitor = if let Some(ref cmp) = clock_monitor_path
            && reject_symlink_or_non_regular(cmp, "clock monitor snapshot")?
        {
            Some(TemporalMonitor::load_and_verify(cmp, meta.behavior_id)?)
        } else {
            None
        };

        Ok(Self {
            meta,
            manifest,
            runner,
            evidence,
            target_id,
            execution_plan_id,
            memory_mode,
            receipt_id,
            bin_digest,
            representative_cost,
            cost_bound,
            kernel_id,
            cas_root: cas_root.to_path_buf(),
            state_file: config.state_file,
            out_log: config.out_log,
            _state_lock: state_lock,
            _out_log_lock: out_log_lock,
            outbox_path,
            outbox_wal,
            clock_monitor_path,
            clock_monitor,
            recovered_pending_outbox_seqs: rec_seqs,
            regions,
            secret_state_file,
            restarted_from_state_file: restarted,
            sidecars: SidecarSinkHub::new(),
            dispatcher: None,
            state,
            seq,
            total_events: 0,
            accepted_events: 0,
            rejected_events: 0,
            capability_denials: 0,
            effects_dispatched: recovered,
        })
    }

    pub fn add_sidecar_sink(&mut self, sink: Box<dyn SidecarSink>) {
        self.sidecars.add(sink);
    }
    pub fn set_effect_dispatcher(&mut self, d: Box<dyn EffectDispatcher>) {
        self.dispatcher = Some(d);
    }
    pub fn sidecars(&self) -> &SidecarSinkHub {
        &self.sidecars
    }
    pub fn meta(&self) -> &MachineRuntimeMeta {
        &self.meta
    }
    pub fn manifest(&self) -> &CapabilityManifest {
        &self.manifest
    }
    pub fn receipt_id(&self) -> Digest {
        self.receipt_id
    }
    pub fn target_id(&self) -> TargetId {
        self.target_id
    }
    pub fn execution_plan_id(&self) -> ExecutionPlanId {
        self.execution_plan_id
    }
    pub fn memory_mode(&self) -> MemoryMode {
        self.memory_mode
    }
    pub fn elf_profile(&self) -> Option<Rv64ElfProfile> {
        match self.runner {
            VerifiedRunner::Rv64 { profile, .. } => Some(profile),
            VerifiedRunner::Wasm(_) => None,
        }
    }
    pub fn is_wasm(&self) -> bool {
        matches!(self.runner, VerifiedRunner::Wasm(_))
    }
    pub fn runtime_evidence(&self) -> &RuntimeEvidence {
        &self.evidence
    }
    pub fn target_allows_zkr(&self) -> bool {
        match self.runner {
            VerifiedRunner::Rv64 {
                target_allows_zkr, ..
            } => target_allows_zkr,
            VerifiedRunner::Wasm(_) => false,
        }
    }
    pub fn bin_digest(&self) -> Digest {
        self.bin_digest
    }
    pub fn representative_cost(&self) -> CostVec {
        self.representative_cost
    }
    pub fn cost_bound(&self) -> CostBound {
        self.cost_bound
    }
    pub fn kernel_id(&self) -> CoreKernelId {
        self.kernel_id
    }
    pub fn cas_root(&self) -> &Path {
        &self.cas_root
    }
    pub fn state(&self) -> &[u64] {
        &self.state
    }
    pub fn durable_seq(&self) -> u64 {
        self.seq
    }
    pub fn regions(&self) -> &ServeRunRegions {
        &self.regions
    }
    pub fn secret_state_file(&self) -> Option<&Path> {
        self.secret_state_file.as_deref()
    }
    pub fn restarted_from_state_file(&self) -> bool {
        self.restarted_from_state_file
    }
    pub fn outbox_wal_path(&self) -> Option<&Path> {
        self.outbox_path.as_deref()
    }
    pub fn pending_outbox_entries(&self) -> &[OutboxEntry] {
        self.outbox_wal
            .as_ref()
            .map_or(&[], |w| w.entries.as_slice())
    }

    pub fn set_secret_mask(
        &mut self,
        mask: SecretMask,
        fallback_base: Option<&Path>,
    ) -> Result<(), String> {
        let mut full = self.regions.assemble_in_base(
            self.meta.state_word_count,
            &self.meta.secret_mask.secret_word_indices(),
        )?;
        let new_idx = mask.secret_word_indices();
        self.regions = ServeRunRegions::split_state(&full, &new_idx);
        full.fill(0);
        self.state = self
            .regions
            .public_state_masked(self.meta.state_word_count, &new_idx);
        if self.secret_state_file.is_none()
            && !new_idx.is_empty()
            && let Some(b) = self
                .state_file
                .as_deref()
                .or(self.out_log.as_deref())
                .or(fallback_base)
        {
            let sp = secret_state_path(b);
            validate_serve_file_path(&sp, "SECRET_STATE_BASE file", &self.cas_root)?;
            self.regions.secret_state.save_private_0600(&sp)?;
            self.secret_state_file = Some(sp);
        }
        self.meta.secret_mask = mask;
        Ok(())
    }

    pub fn emit_run_start(&mut self) {
        self.sidecars
            .try_emit_all(&SidecarFrame::RunStart(Box::new(SidecarRunMeta {
                spec_name: self.meta.spec_name.clone(),
                behavior_id: self.meta.behavior_id,
                deploy_id: self.meta.deploy_id,
                receipt_id: self.receipt_id,
                bin_digest: self.bin_digest,
                kernel_id: self.kernel_id,
                state_word_count: self.meta.state_word_count,
                representative_cost: self.representative_cost,
                cost_bound: self.cost_bound,
            })));
    }
    pub fn emit_run_end(&mut self) {
        self.sidecars.try_emit_all(&SidecarFrame::RunEnd {
            spec_name: self.meta.spec_name.clone(),
            total_events: self.total_events,
            accepted_events: self.accepted_events,
            rejected_events: self.rejected_events,
            capability_denials: self.capability_denials,
            effects_dispatched: self.effects_dispatched,
            durable_seq: self.seq,
        });
    }
    pub fn summary(&self) -> ServeCoreSummary {
        ServeCoreSummary {
            spec_name: self.meta.spec_name.clone(),
            behavior_id: self.meta.behavior_id,
            receipt_id: self.receipt_id,
            kernel_id: self.kernel_id,
            evidence: self.evidence.clone(),
            total_events: self.total_events,
            accepted_events: self.accepted_events,
            rejected_events: self.rejected_events,
            capability_denials: self.capability_denials,
            effects_dispatched: self.effects_dispatched,
            durable_seq: self.seq,
            final_state: self.state.clone(),
            sidecar_emitted_frames: self.sidecars.emitted_total(),
            sidecar_dropped_frames: self.sidecars.dropped_total(),
            temporal_diagnostics: self
                .clock_monitor
                .as_ref()
                .map(TemporalMonitor::diagnostics),
            secret_mask: self.meta.secret_mask.clone(),
        }
    }

    pub fn clock_monitor(&self) -> Option<&TemporalMonitor> {
        self.clock_monitor.as_ref()
    }

    /// Attaches an explicit `ClockPolicy` and initial `DurableClockState` to this runtime.
    /// If a persisted `<state_file>.clock_monitor.json` was already recovered during `load`,
    /// the recovered persisted monitor is preserved intact (never clobbered by initial defaults).
    pub fn attach_clock_monitor(
        &mut self,
        policy: ClockPolicy,
        initial_clock: DurableClockState,
    ) -> Result<(), String> {
        if self.clock_monitor.is_some() {
            return Ok(());
        }
        let mon = TemporalMonitor::new(self.meta.behavior_id, policy, initial_clock)?;
        if let Some(ref cmp) = self.clock_monitor_path {
            let _ = mon.save_atomic(cmp, &self.cas_root)?;
        }
        self.clock_monitor = Some(mon);
        Ok(())
    }

    pub fn temporal_outcome(&self) -> Option<TemporalOutcome> {
        self.clock_monitor.as_ref().map(TemporalMonitor::outcome)
    }

    pub fn temporal_diagnostics(&self) -> Option<TemporalMonitorDiagnostics> {
        self.clock_monitor
            .as_ref()
            .map(TemporalMonitor::diagnostics)
    }

    pub fn persist_clock_monitor(&self) -> Result<usize, String> {
        match (
            self.clock_monitor.as_ref(),
            self.clock_monitor_path.as_ref(),
        ) {
            (Some(mon), Some(path)) => mon.save_atomic(path, &self.cas_root),
            _ => Ok(0),
        }
    }

    pub fn step_clock_monitor(
        &mut self,
        event: ClockMonitorEvent,
    ) -> Result<TemporalOutcome, String> {
        let (outcome, _) = self.step_clock_monitor_with_bytes(event)?;
        Ok(outcome)
    }

    /// Steps the attached `TemporalMonitor`, persists atomically if a durable state file is
    /// configured, and returns `(TemporalOutcome, persisted_bytes)`.
    pub fn step_clock_monitor_with_bytes(
        &mut self,
        event: ClockMonitorEvent,
    ) -> Result<(TemporalOutcome, usize), String> {
        let mon = self
            .clock_monitor
            .as_mut()
            .ok_or_else(|| "clock monitor is not configured on ServeCoreRuntime".to_string())?;
        mon.step(event);
        let outcome = mon.outcome();
        let written = self.persist_clock_monitor()?;
        Ok((outcome, written))
    }

    fn save_outbox_wal(&self) -> Result<(), String> {
        if let (Some(w), Some(p)) = (self.outbox_wal.as_ref(), self.outbox_path.as_ref()) {
            w.save_atomic(p)?;
        }
        Ok(())
    }
    fn rollback_staged_wal(&mut self, staged: bool, seq: u64) {
        if staged && let Some(w) = self.outbox_wal.as_mut() {
            w.remove_seq(seq);
        }
    }

    fn emit_event_frame(
        &mut self,
        m: EventFrameMeta,
        dec: &str,
        rep: u64,
        rep_red: bool,
        effs: Vec<DispatchedEffect>,
        fsync_us: u64,
    ) {
        if self.sidecars.is_empty() {
            return;
        }
        self.sidecars
            .try_emit_all(&SidecarFrame::Event(Box::new(SidecarEventFrame {
                spec_name: self.meta.spec_name.clone(),
                behavior_id: self.meta.behavior_id,
                deploy_id: self.meta.deploy_id,
                receipt_id: self.receipt_id,
                kernel_id: self.kernel_id,
                event_seq: m.event_seq,
                cmd: m.cmd,
                handler_name: m.hname,
                handler_by_name: m.lookup_name,
                handler_arity: m.harity,
                public_args: m.public_args,
                redacted_arg_indices: m.red_args,
                explicit_entropy_seed: m.explicit_seed,
                decision: dec.into(),
                status: m.out_status,
                reply: rep,
                reply_redacted: rep_red,
                durable_seq: self.seq,
                public_pre_state: m.pre_state,
                public_post_state: self.state.clone(),
                redacted_word_indices: m.all_sec,
                effects: effs,
                primary_exec_us: m.primary_exec_us,
                total_latency_us: m.event_start.elapsed().as_micros() as u64,
                fsync_us,
            })));
    }

    /// Strict FIFO idempotent drain of pending committed OutboxWal entries.
    pub fn drain_outbox(&mut self) -> Result<usize, String> {
        let mut entries = match self.outbox_wal.as_ref() {
            Some(w) if !w.entries.is_empty() => w.entries.clone(),
            _ => return Ok(0),
        };
        entries.sort_by_key(|e| e.seq);
        let (mut drained, mut first_err) = (0usize, None);
        while !entries.is_empty() {
            if entries[0].seq > self.seq {
                let r = entries.remove(0);
                self.recovered_pending_outbox_seqs.remove(&r.seq);
                continue;
            }
            let (eseq, mut prog) = (entries[0].seq, false);
            if !entries[0].out_log_acked
                && let Some(ref lp) = self.out_log
            {
                let existing = match read_existing_out_log_keys(lp) {
                    Ok(k) => k,
                    Err(e) => {
                        first_err = Some(e);
                        break;
                    }
                };
                let missing: Vec<DispatchedEffect> = entries[0]
                    .effects
                    .iter()
                    .filter(|e| !existing.contains(&(e.seq, e.index)))
                    .cloned()
                    .collect();
                if !missing.is_empty() {
                    if let Err(e) = append_effect_log_scrubbed(lp, &missing, &self.meta.secret_mask)
                    {
                        first_err = Some(e);
                        break;
                    }
                    self.effects_dispatched =
                        self.effects_dispatched.saturating_add(missing.len() as u64);
                }
                entries[0].out_log_acked = true;
                prog = true;
            }
            if entries[0].adapters_required {
                let rec = self.recovered_pending_outbox_seqs.contains(&eseq);
                let ready = self.dispatcher.as_ref().is_some_and(|d| {
                    !d.is_empty()
                        && (!rec
                            || entries[0].effects[entries[0].adapter_acked_count..]
                                .iter()
                                .all(|e| d.has_adapter_for_port(&e.port)))
                });
                if !ready {
                    if prog {
                        if let Some(ref mut w) = self.outbox_wal {
                            w.entries = entries;
                        }
                        self.save_outbox_wal()?;
                    }
                    return Ok(drained);
                }
                while entries[0].adapter_acked_count < entries[0].effects.len() {
                    let eff = entries[0].effects[entries[0].adapter_acked_count].clone();
                    match self.dispatcher.as_mut().unwrap().dispatch_single(&eff) {
                        Ok(()) => {
                            if self.out_log.is_none() {
                                self.effects_dispatched = self.effects_dispatched.saturating_add(1);
                            }
                            entries[0].adapter_acked_count += 1;
                            prog = true;
                            if let Some(ref mut w) = self.outbox_wal {
                                w.entries = entries.clone();
                            }
                            if let Err(e) = self.save_outbox_wal() {
                                first_err = Some(e);
                                break;
                            }
                        }
                        Err(e) => {
                            first_err = Some(e);
                            break;
                        }
                    }
                }
                if first_err.is_some() {
                    break;
                }
            }
            if (self.out_log.is_some() && !entries[0].out_log_acked)
                || (entries[0].adapters_required
                    && entries[0].adapter_acked_count < entries[0].effects.len())
            {
                if prog {
                    if let Some(ref mut w) = self.outbox_wal {
                        w.entries = entries;
                    }
                    self.save_outbox_wal()?;
                }
                return Ok(drained);
            }
            entries.remove(0);
            self.recovered_pending_outbox_seqs.remove(&eseq);
            drained += 1;
            if let Some(ref mut w) = self.outbox_wal {
                w.entries = entries.clone();
            }
            if let Err(e) = self.save_outbox_wal() {
                first_err = Some(e);
                break;
            }
        }
        if let Some(ref mut w) = self.outbox_wal {
            w.entries = entries;
        }
        let save_res = self.save_outbox_wal();
        if let Some(err) = first_err {
            return Err(err);
        }
        save_res?;
        Ok(drained)
    }

    pub fn process_event(&mut self, ev: &JsonValue) -> Result<EventOutcome, String> {
        let _ = ev.as_object().ok_or("event must be a JSON object")?;
        let c_num = match ev.get("cmd") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(v.as_u64().ok_or("event field 'cmd' must be a u64")?),
        };
        let mut h_by_name = None;
        let c_name = match ev.get("handler") {
            None | Some(JsonValue::Null) => None,
            Some(v) => {
                let n = v.as_str().ok_or("event field 'handler' must be a string")?;
                let h = self
                    .meta
                    .handlers
                    .iter()
                    .find(|h| h.name == n)
                    .ok_or_else(|| {
                        format!("unknown handler '{n}' for spec '{}'", self.meta.spec_name)
                    })?;
                h_by_name = Some(n.to_string());
                Some(h.cmd_id)
            }
        };
        let cmd = match (c_num, c_name) {
            (Some(a), Some(b)) if a != b => {
                return Err(format!(
                    "event specifies conflicting 'cmd' ({a}) and 'handler' ({b})"
                ));
            }
            (Some(c), _) | (_, Some(c)) => c,
            (None, None) => {
                return Err("event must specify either 'cmd' (u64) or 'handler' (string)".into());
            }
        };
        let (args, seed) = parse_args_and_seed(ev)?;
        if self.clock_monitor.is_some() {
            let sample = match ev.get("clock") {
                None | Some(JsonValue::Null) => None,
                Some(v) => Some(ClockSample::from_json(v)?),
            };
            let corr_id = match ev.get("correlation_id") {
                None | Some(JsonValue::Null) => None,
                Some(v) => Some(
                    v.as_u64()
                        .ok_or("event field 'correlation_id' must be a u64")?,
                ),
            };
            let deadline_ticks = match ev.get("deadline_ticks") {
                None | Some(JsonValue::Null) => None,
                Some(v) => Some(
                    v.as_u64()
                        .ok_or("event field 'deadline_ticks' must be a u64")?,
                ),
            };
            let action = match ev.get("clock_action") {
                None | Some(JsonValue::Null) => None,
                Some(v) => Some(
                    v.as_str()
                        .ok_or("event field 'clock_action' must be a string")?,
                ),
            };
            match action {
                Some("trigger") => {
                    let cid = corr_id
                        .ok_or("clock_action='trigger' requires numeric 'correlation_id'")?;
                    let _ = self.step_clock_monitor(ClockMonitorEvent::Trigger {
                        correlation_id: cid,
                        deadline_ticks,
                        obligation_tag: h_by_name.clone().unwrap_or_else(|| format!("cmd_{cmd}")),
                        sample,
                    })?;
                }
                Some("response") => {
                    let cid = corr_id
                        .ok_or("clock_action='response' requires numeric 'correlation_id'")?;
                    let _ = self.step_clock_monitor(ClockMonitorEvent::Response {
                        correlation_id: cid,
                        sample,
                    })?;
                }
                Some("tick") | None => {
                    if let Some(s) = sample {
                        let _ = self.step_clock_monitor(ClockMonitorEvent::ClockTick {
                            sample: s,
                            env_ok: true,
                        })?;
                    }
                }
                Some(other) => {
                    return Err(format!(
                        "unknown event clock_action '{other}' (expected tick|trigger|response)"
                    ));
                }
            }
        }
        self.process_command_inner(cmd, args, h_by_name.as_deref(), seed)
    }
    pub fn process_command(&mut self, cmd: u64, args: [u64; 3]) -> Result<EventOutcome, String> {
        self.process_command_inner(cmd, args, None, None)
    }

    fn exec_verified_step(
        &mut self,
        cmd: u64,
        args: [u64; 3],
        all_sec: &[usize],
    ) -> Result<(u64, u64, ServeRunRegions, Vec<EffectRecord>), String> {
        let (out_w, max_e) = (self.meta.state_word_count, self.meta.max_effects);
        let mut in_w = self.regions.assemble_in_base(out_w, all_sec)?;
        match &mut self.runner {
            VerifiedRunner::Rv64 {
                profile,
                words,
                target_allows_zkr,
            } => {
                if !self.meta.abi_secret_indices.is_empty() {
                    if *profile != Rv64ElfProfile::Standard64k {
                        wasm_runner::zeroize_u64s(&mut in_w);
                        return Err(format!(
                            "extended secret-state ABI is only supported for Standard64k profile (got {:?})",
                            profile
                        ));
                    }
                    let res = run_ext_machine_qemu(
                        words,
                        &in_w,
                        cmd,
                        args,
                        out_w.saturating_sub(self.meta.abi_secret_indices.len()),
                        self.meta.abi_secret_indices.len(),
                        max_e,
                        None,
                        *target_allows_zkr,
                    );
                    wasm_runner::zeroize_u64s(&mut in_w);
                    let ext = res.map_err(|e| format!("verified binary execution failed: {e}"))?;
                    let regs = ServeRunRegions::from_abi_split(
                        PublicOutSlice::new(ext.public_out),
                        OpaqueSecretBlob::from_raw_bytes(ext.secret_state_bytes),
                        out_w,
                        &self.meta.abi_secret_indices,
                        all_sec,
                    )?;
                    return Ok((ext.status, ext.reply, regs, ext.effects));
                }
                let r = run_verified_binary_for_profile(
                    *profile,
                    words,
                    &in_w,
                    ElfMode::Machine {
                        cmd,
                        args,
                        out_words: out_w,
                        max_effects: max_e,
                    },
                    *target_allows_zkr,
                );
                wasm_runner::zeroize_u64s(&mut in_w);
                let VerifiedRunOutput::Machine(mut out) =
                    r.map_err(|e| format!("verified binary execution failed: {e}"))?
                else {
                    unreachable!()
                };
                let regs = ServeRunRegions::split_state(&out.post_state, all_sec);
                if !all_sec.is_empty() {
                    wasm_runner::zeroize_u64s(&mut out.post_state);
                }
                Ok((out.status, out.reply, regs, out.effects))
            }
            VerifiedRunner::Wasm(wasm_runner) => {
                let res = if self.meta.canonical_handler_abi {
                    let arg_count = self
                        .meta
                        .handlers
                        .iter()
                        .find(|h| h.cmd_id == cmd)
                        .map_or(0, |h| h.arg_count.min(3));
                    wasm_runner.call_canonical_machine_step(&in_w, cmd, &args[..arg_count], max_e)
                } else {
                    wasm_runner.call_machine_step(&in_w, cmd, args, max_e)
                };
                wasm_runner::zeroize_u64s(&mut in_w);
                let step = res.map_err(|e| format!("isolated Wasm execution failed: {e}"))?;
                if step.status != 0 {
                    return Ok((step.status, 0, self.regions.clone(), step.effects.clone()));
                }
                let regs = ServeRunRegions::split_state(&step.post_state_words, all_sec);
                Ok((0, step.reply, regs, step.effects.clone()))
            }
        }
    }

    fn process_command_inner(
        &mut self,
        cmd: u64,
        args: [u64; 3],
        h_by_name: Option<&str>,
        explicit_seed: Option<u64>,
    ) -> Result<EventOutcome, String> {
        let (event_start, pre_state, all_sec) = (
            Instant::now(),
            self.state.clone(),
            self.meta.secret_mask.secret_word_indices(),
        );
        let exec_start = Instant::now();
        let (out_status, out_reply, next_regions, out_effects) =
            self.exec_verified_step(cmd, args, &all_sec)?;
        let primary_exec_us = exec_start.elapsed().as_micros() as u64;
        self.total_events += 1;
        let (hname, harity, matched) = self
            .meta
            .handlers
            .iter()
            .find(|h| h.cmd_id == cmd)
            .map_or_else(
                || (UNKNOWN_HANDLER_NAME.into(), 3usize, false),
                |h| (h.name.clone(), h.arg_count.min(3), true),
            );
        let lookup_name = h_by_name
            .map(ToOwned::to_owned)
            .or_else(|| matched.then(|| hname.clone()));
        let (public_args, red_args) = self.meta.secret_mask.redact_args_array(cmd, &hname, args);
        let fmeta = EventFrameMeta {
            event_seq: self.total_events,
            cmd,
            hname: hname.clone(),
            lookup_name,
            harity,
            public_args,
            red_args,
            explicit_seed,
            out_status,
            pre_state,
            all_sec: all_sec.clone(),
            primary_exec_us,
            event_start,
        };

        if out_status != 0 {
            if !out_effects.is_empty() {
                return Err(format!(
                    "CONSTITUTIONAL VIOLATION: rejected command (status={out_status}) emitted {} effect(s)",
                    out_effects.len()
                ));
            }
            if next_regions.public_out != self.regions.public_out
                || !next_regions.secret_state.ct_eq(&self.regions.secret_state)
            {
                return Err(format!(
                    "CONSTITUTIONAL VIOLATION: rejected command (status={out_status}) mutated state"
                ));
            }
            self.rejected_events += 1;
            self.emit_event_frame(fmeta, "reject", 0, false, Vec::new(), 0);
            return Ok(EventOutcome::Rejected {
                durable_seq: self.seq,
            });
        }

        let mut ports = Vec::with_capacity(out_effects.len());
        for rec in &out_effects {
            ports.push(self.meta.effects.iter().find(|d| d.tag == rec.tag).ok_or_else(|| format!("CONSTITUTIONAL VIOLATION: binary emitted unknown effect tag {} (not declared in '{}')", rec.tag, self.meta.spec_name))?);
        }
        for (rec, port) in out_effects.iter().zip(ports.iter()) {
            if let Err(reason) = self.manifest.check_effect_port(&port.name, rec) {
                self.capability_denials += 1;
                let denied_effect = port.name.clone();
                self.emit_event_frame(fmeta, "capability_denied", 0, false, Vec::new(), 0);
                return Ok(EventOutcome::CapabilityDenied {
                    denied_effect,
                    reason,
                    durable_seq: self.seq,
                });
            }
        }
        let pre_seq = self.seq.saturating_add(1);
        let pre_effs: Vec<DispatchedEffect> = out_effects
            .iter()
            .zip(ports.iter())
            .enumerate()
            .map(|(i, (r, p))| {
                let (raw, arity) = ([r.arg0, r.arg1, r.arg2], p.arity.min(3));
                DispatchedEffect {
                    seq: pre_seq,
                    index: i,
                    tag: r.tag,
                    port: p.name.clone(),
                    args: raw[..arity].to_vec(),
                    secret_arg_mask: self.meta.secret_mask.effect_secret_arg_mask(&p.name, arity),
                }
            })
            .collect();
        if let Some(ref disp) = self.dispatcher
            && let Err((denied_effect, reason)) = disp.preflight_all(&pre_effs, &self.manifest)
        {
            self.capability_denials += 1;
            self.emit_event_frame(fmeta, "capability_denied", 0, false, Vec::new(), 0);
            return Ok(EventOutcome::CapabilityDenied {
                denied_effect,
                reason,
                durable_seq: self.seq,
            });
        }

        let next_seq = self
            .seq
            .checked_add(1)
            .ok_or("durable state sequence overflow")?;
        let pending_effs: Vec<DispatchedEffect> = pre_effs
            .into_iter()
            .map(|mut e| {
                e.seq = next_seq;
                e
            })
            .collect();
        let has_adp = self
            .dispatcher
            .as_ref()
            .is_some_and(|d| pending_effs.iter().any(|e| d.has_adapter_for_port(&e.port)));
        let has_prior = !self.pending_outbox_entries().is_empty();
        let needs_outbox =
            !pending_effs.is_empty() && (self.out_log.is_some() || has_adp || has_prior);
        if needs_outbox {
            if let Some(w) = self.outbox_wal.as_mut() {
                w.upsert_entry(OutboxEntry {
                    seq: next_seq,
                    effects: pending_effs.clone(),
                    out_log_acked: self.out_log.is_none(),
                    adapter_acked_count: 0,
                    adapters_required: has_adp,
                });
            }
            if let Err(err) = self.save_outbox_wal() {
                self.rollback_staged_wal(true, next_seq);
                return Err(err);
            }
        }

        let next_masked = next_regions.public_state_masked(self.meta.state_word_count, &all_sec);
        let (fsync_start, mut did_fsync, sec_same) = (
            Instant::now(),
            false,
            next_regions.secret_state.ct_eq(&self.regions.secret_state),
        );
        let persist_res: Result<(), String> =
            match (self.state_file.as_ref(), self.secret_state_file.as_ref()) {
                (Some(sf), Some(sp)) if !next_regions.secret_state.is_empty() => {
                    did_fsync = true;
                    let snap = DurableStateFile {
                        schema_version: 1,
                        behavior_id: self.meta.behavior_id,
                        seq: next_seq,
                        durable_words: self.meta.extract_durable_words(&next_masked),
                    };
                    let r = if sec_same && sp.exists() {
                        snap.save_atomic(sf)
                    } else {
                        atomic_write_private_pair(
                            sp,
                            next_regions.secret_state.raw_bytes(),
                            sf,
                            snap.to_json().to_pretty_string().as_bytes(),
                        )
                        .map_err(|e| format!("atomic state/secret persistence failed: {e}"))
                    };
                    if r.is_err() && !self.regions.secret_state.is_empty() {
                        let _ = self.regions.secret_state.save_private_0600(sp);
                    }
                    r
                }
                (Some(sf), _) => {
                    did_fsync = true;
                    DurableStateFile {
                        schema_version: 1,
                        behavior_id: self.meta.behavior_id,
                        seq: next_seq,
                        durable_words: self.meta.extract_durable_words(&next_masked),
                    }
                    .save_atomic(sf)
                }
                (None, Some(sp))
                    if !next_regions.secret_state.is_empty() && (!sec_same || !sp.exists()) =>
                {
                    if needs_outbox {
                        did_fsync = true;
                        next_regions.secret_state.save_private_0600(sp)
                    } else {
                        atomic_write_private_unsynced(sp, next_regions.secret_state.raw_bytes())
                            .map_err(|e| format!("SECRET_STATE_BASE persist failed: {e}"))
                    }
                }
                _ => Ok(()),
            };
        if let Err(err) = persist_res {
            self.rollback_staged_wal(needs_outbox, next_seq);
            return Err(err);
        }
        let fsync_us = if did_fsync {
            fsync_start.elapsed().as_micros() as u64
        } else {
            0
        };

        // COMMIT POINT: post-commit dispatch failures NEVER return Err.
        self.regions = next_regions;
        self.state = next_masked;
        self.seq = next_seq;
        self.accepted_events += 1;

        let (mut pending_warn, mut dispatched_tx) = (None, pending_effs.clone());
        if needs_outbox {
            let drain_res = self.drain_outbox();
            if let Some(entry) = self
                .outbox_wal
                .as_ref()
                .and_then(|w| w.entries.iter().find(|e| e.seq == next_seq))
                .cloned()
            {
                dispatched_tx = if entry.adapters_required {
                    entry.effects[..entry.adapter_acked_count.min(entry.effects.len())].to_vec()
                } else if entry.out_log_acked {
                    entry.effects.clone()
                } else {
                    Vec::new()
                };
                let reason = drain_res.err().unwrap_or_else(|| "prior outbox WAL entry is still pending; effects queued in strict FIFO order".into());
                pending_warn = Some(format!(
                    "transaction committed at durable_seq={}, but outbound effect delivery is pending in OutboxWal: {reason}",
                    self.seq
                ));
            }
        } else {
            if has_prior {
                let _ = self.drain_outbox();
            }
            if !pending_effs.is_empty() {
                self.effects_dispatched += pending_effs.len() as u64;
            }
        }

        let rep_red = self.meta.secret_mask.is_secret_reply(cmd, &hname);
        let pub_rep = if rep_red { 0 } else { out_reply };
        let pub_effs: Vec<DispatchedEffect> = pending_effs
            .iter()
            .map(|e| e.redacted_public_copy(e.secret_arg_mask))
            .collect();
        let pub_disp: Vec<DispatchedEffect> = dispatched_tx
            .iter()
            .map(|e| e.redacted_public_copy(e.secret_arg_mask))
            .collect();
        let (dec, outcome) = match pending_warn {
            Some(warning) => (
                "committed_outbox_pending",
                EventOutcome::CommittedOutboxPending {
                    reply: pub_rep,
                    reply_redacted: rep_red,
                    durable_seq: self.seq,
                    effects: pub_effs.clone(),
                    dispatched_effects: pub_disp,
                    pending_outbox_entries: self.pending_outbox_entries().len(),
                    warning,
                },
            ),
            None => (
                "ok",
                EventOutcome::Accepted {
                    reply: pub_rep,
                    reply_redacted: rep_red,
                    durable_seq: self.seq,
                    effects: pub_effs.clone(),
                },
            ),
        };
        self.emit_event_frame(fmeta, dec, pub_rep, rep_red, pub_effs, fsync_us);
        Ok(outcome)
    }

    pub fn run_events_file(
        &mut self,
        events_path: &Path,
        max_events: Option<u64>,
    ) -> Result<Vec<JsonValue>, String> {
        let _ = reject_symlink_or_non_regular(events_path, "--events")?;
        let mut reader = BufReader::new(
            File::open(events_path)
                .map_err(|e| format!("failed to open --events {}: {e}", events_path.display()))?,
        );
        let (mut resps, mut buf, mut line_no) = (Vec::new(), Vec::new(), 0usize);
        loop {
            if max_events.is_some_and(|l| self.total_events >= l) {
                break;
            }
            buf.clear();
            let n = reader
                .by_ref()
                .take((MAX_EVENTS_LINE_BYTES as u64) + 1)
                .read_until(b'\n', &mut buf)
                .map_err(|e| {
                    format!(
                        "failed to read --events {} line {}: {e}",
                        events_path.display(),
                        line_no + 1
                    )
                })?;
            if n == 0 {
                break;
            }
            line_no += 1;
            if buf.len() > MAX_EVENTS_LINE_BYTES {
                return Err(format!(
                    "--events {} line {line_no} exceeds maximum line length ({MAX_EVENTS_LINE_BYTES} bytes)",
                    events_path.display()
                ));
            }
            let line = std::str::from_utf8(&buf)
                .map_err(|e| {
                    format!(
                        "invalid UTF-8 at --events {} line {line_no}: {e}",
                        events_path.display()
                    )
                })?
                .trim();
            if line.is_empty() {
                continue;
            }
            resps.push(
                self.process_event(&parse_json(line).map_err(|e| {
                    format!(
                        "malformed JSON event at {} line {line_no}: {e}",
                        events_path.display()
                    )
                })?)?
                .to_json(),
            );
        }
        Ok(resps)
    }

    pub fn run_tcp_server<F: FnOnce(SocketAddr) -> Result<(), String>>(
        &mut self,
        bind_addr: SocketAddr,
        max_events: Option<u64>,
        on_listening: F,
    ) -> Result<(), String> {
        let validated = self.manifest.validate_tcp_bind(&bind_addr.to_string())?;
        let listener = TcpListener::bind(validated)
            .map_err(|e| format!("failed to bind loopback TCP listener on {validated}: {e}"))?;
        let local_addr = listener
            .local_addr()
            .map_err(|e| format!("failed to read bound TCP local_addr: {e}"))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("failed to set TCP listener nonblocking: {e}"))?;
        on_listening(local_addr)?;
        let (stop, active, rt_mutex) = (
            Arc::new(AtomicBool::new(false)),
            Arc::new(AtomicUsize::new(0)),
            Mutex::new(self),
        );
        thread::scope(|scope| {
            while !stop.load(Ordering::Acquire) {
                if let Ok(rt) = rt_mutex.lock()
                    && max_events.is_some_and(|l| rt.total_events >= l)
                {
                    stop.store(true, Ordering::Release);
                    break;
                }
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        if active
                            .try_update(Ordering::AcqRel, Ordering::Acquire, |c| {
                                (c < MAX_CONCURRENT_TCP_CONNECTIONS).then_some(c + 1)
                            })
                            .is_err()
                        {
                            let _ = stream.set_write_timeout(Some(TCP_LINE_READ_TIMEOUT));
                            let _ = write_tcp_json_line(
                                &mut stream,
                                &JsonValue::object(vec![
                                    ("status", JsonValue::from("error")),
                                    (
                                        "error",
                                        JsonValue::Str(format!(
                                            "too many concurrent TCP connections (max {MAX_CONCURRENT_TCP_CONNECTIONS})"
                                        )),
                                    ),
                                ]),
                            );
                            continue;
                        }
                        let (stop_c, active_c, rt_ref) =
                            (Arc::clone(&stop), Arc::clone(&active), &rt_mutex);
                        scope.spawn(move || {
                            struct Guard(Arc<AtomicUsize>);
                            impl Drop for Guard {
                                fn drop(&mut self) {
                                    self.0.fetch_sub(1, Ordering::AcqRel);
                                }
                            }
                            let _g = Guard(active_c);
                            if let Err(e) = handle_tcp_conn(stream, rt_ref, max_events, &stop_c) {
                                eprintln!(
                                    "wrela-serve-core TCP client dropped on {local_addr}: {e}"
                                );
                            }
                        });
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5))
                    }
                    Err(e) => {
                        eprintln!("wrela-serve-core TCP accept error on {local_addr}: {e}");
                        thread::sleep(Duration::from_millis(10));
                    }
                }
            }
        });
        Ok(())
    }
}

fn parse_args_and_seed(ev: &JsonValue) -> Result<([u64; 3], Option<u64>), String> {
    let mut args = [0u64; 3];
    if let Some(av) = ev.get("args")
        && !matches!(av, JsonValue::Null)
    {
        let arr = av
            .as_array()
            .ok_or("event field 'args' must be an array of u64")?;
        if arr.len() > 3 {
            return Err(format!(
                "event 'args' accepts at most 3 u64 values, got {}",
                arr.len()
            ));
        }
        for (i, it) in arr.iter().enumerate() {
            args[i] = it
                .as_u64()
                .ok_or_else(|| format!("event args[{i}] must be a u64"))?;
        }
    } else {
        for (i, k) in ["a0", "a1", "a2"].iter().enumerate() {
            if let Some(v) = ev.get(k)
                && !matches!(v, JsonValue::Null)
            {
                args[i] = v
                    .as_u64()
                    .ok_or_else(|| format!("event field '{k}' must be a u64"))?;
            }
        }
    }
    let seed = match ev.get("entropy_seed").or_else(|| ev.get("seed")) {
        None | Some(JsonValue::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or("event field 'entropy_seed' must be a u64")?,
        ),
    };
    Ok((args, seed))
}

fn read_tcp_line_with_deadline(
    reader: &mut BufReader<TcpStream>,
    buf: &mut Vec<u8>,
    max: usize,
    deadline: Duration,
    stop: &AtomicBool,
) -> Result<usize, String> {
    buf.clear();
    let started = Instant::now();
    loop {
        if stop.load(Ordering::Acquire) {
            return Ok(0);
        }
        let rem = (max + 1).saturating_sub(buf.len());
        if rem == 0 {
            return Ok(buf.len());
        }
        match reader.by_ref().take(rem as u64).read_until(b'\n', buf) {
            Ok(0) => return Ok(buf.len()),
            Ok(_) if buf.ends_with(b"\n") || buf.len() > max => return Ok(buf.len()),
            Ok(_) => {
                if started.elapsed() >= deadline {
                    return Err(format!(
                        "TCP line read timed out after {}ms",
                        deadline.as_millis()
                    ));
                }
            }
            Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {
                if stop.load(Ordering::Acquire) {
                    return Ok(0);
                }
                if started.elapsed() >= deadline {
                    return Err(format!(
                        "TCP line read timed out after {}ms",
                        deadline.as_millis()
                    ));
                }
            }
            Err(e) => return Err(format!("TCP read error: {e}")),
        }
    }
}

fn handle_tcp_conn(
    stream: TcpStream,
    rt_mutex: &Mutex<&mut ServeCoreRuntime>,
    max_events: Option<u64>,
    stop: &AtomicBool,
) -> Result<(), String> {
    stream
        .set_nonblocking(false)
        .map_err(|e| format!("TCP blocking mode: {e}"))?;
    let _ = stream.set_nodelay(true);
    stream
        .set_read_timeout(Some(TCP_POLL_SLICE))
        .map_err(|e| format!("TCP read timeout: {e}"))?;
    stream
        .set_write_timeout(Some(TCP_LINE_READ_TIMEOUT))
        .map_err(|e| format!("TCP write timeout: {e}"))?;
    let mut writer = stream.try_clone().map_err(|e| format!("TCP clone: {e}"))?;
    let (mut reader, mut buf, mut blanks, mut last_valid) =
        (BufReader::new(stream), Vec::new(), 0usize, Instant::now());
    let err_obj = |msg: String, seq: u64| {
        JsonValue::object(vec![
            ("status", JsonValue::from("error")),
            ("error", JsonValue::Str(msg)),
            ("durable_seq", JsonValue::Uint(seq)),
        ])
    };
    let cur_seq = || rt_mutex.lock().map(|rt| rt.seq).unwrap_or(0);
    loop {
        if stop.load(Ordering::Acquire) {
            break;
        }
        let idle = last_valid.elapsed();
        if idle >= TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT {
            let _ = write_tcp_json_line(
                &mut writer,
                &err_obj(
                    format!(
                        "TCP connection closed: idle without valid event for {}ms",
                        TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT.as_millis()
                    ),
                    cur_seq(),
                ),
            );
            break;
        }
        let n = read_tcp_line_with_deadline(
            &mut reader,
            &mut buf,
            MAX_TCP_LINE_BYTES,
            TCP_LINE_READ_TIMEOUT.min(TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT.saturating_sub(idle)),
            stop,
        )?;
        if n == 0 {
            break;
        }
        if buf.len() > MAX_TCP_LINE_BYTES {
            let _ = write_tcp_json_line(
                &mut writer,
                &err_obj(
                    format!(
                        "TCP event line exceeds maximum allowed size ({MAX_TCP_LINE_BYTES} bytes)"
                    ),
                    cur_seq(),
                ),
            );
            break;
        }
        let line_str = match std::str::from_utf8(&buf) {
            Ok(s) => s,
            Err(e) => {
                write_tcp_json_line(
                    &mut writer,
                    &err_obj(format!("invalid UTF-8 in TCP event line: {e}"), cur_seq()),
                )?;
                if !buf.ends_with(b"\n") {
                    break;
                }
                continue;
            }
        };
        let trimmed = line_str.trim();
        if trimmed.is_empty() {
            blanks += 1;
            if blanks > MAX_CONSECUTIVE_BLANK_LINES
                || last_valid.elapsed() >= TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT
            {
                let _ = write_tcp_json_line(
                    &mut writer,
                    &err_obj(
                        format!(
                            "TCP connection closed: exceeded maximum consecutive blank lines ({MAX_CONSECUTIVE_BLANK_LINES})"
                        ),
                        cur_seq(),
                    ),
                );
                break;
            }
            continue;
        }
        let (reply_json, valid, hit_limit) = {
            let mut rt = rt_mutex.lock().map_err(|_| "runtime mutex poisoned")?;
            if max_events.is_some_and(|l| rt.total_events >= l) {
                stop.store(true, Ordering::Release);
                break;
            }
            let (reply, ok) = match parse_json(trimmed) {
                Ok(val) => match rt.process_event(&val) {
                    Ok(out) => (out.to_json(), true),
                    Err(e) => (err_obj(e, rt.seq), false),
                },
                Err(e) => (err_obj(format!("malformed JSON event: {e}"), rt.seq), false),
            };
            let hit = max_events.is_some_and(|l| rt.total_events >= l);
            if hit {
                stop.store(true, Ordering::Release);
            }
            (reply, ok, hit)
        };
        if valid {
            blanks = 0;
            last_valid = Instant::now();
        }
        write_tcp_json_line(&mut writer, &reply_json)?;
        if hit_limit {
            break;
        }
    }
    Ok(())
}

fn write_tcp_json_line(w: &mut TcpStream, val: &JsonValue) -> Result<(), String> {
    w.write_all(format!("{}\n", val.to_canonical_string()).as_bytes())
        .map_err(|e| format!("TCP write error: {e}"))?;
    w.flush().map_err(|e| format!("TCP flush error: {e}"))
}

fn validate_serve_file_path(
    path: &Path,
    label: &str,
    cas_root: &Path,
) -> Result<(PathBuf, bool), String> {
    if path.as_os_str().is_empty() || path.file_name().is_none() {
        return Err(format!(
            "invalid {label} path '{}' (must be a regular file path)",
            path.display()
        ));
    }
    let exists = reject_symlink_or_non_regular(path, label)?;
    Ok((
        reject_path_overlapping_cas(path, label, cas_root, false)?,
        exists,
    ))
}

fn open_effect_log_for_append(path: &Path) -> Result<File, String> {
    let _ = reject_symlink_or_non_regular(path, "--out-log")?;
    if let Some(p) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(p).map_err(|e| {
            format!(
                "failed to create parent dir for --out-log {}: {e}",
                path.display()
            )
        })?;
    }
    let mut opts = OpenOptions::new();
    opts.create(true).append(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let file = opts
        .open(path)
        .map_err(|e| format!("failed to open --out-log {}: {e}", path.display()))?;
    #[cfg(unix)]
    let _ = file.set_permissions(fs::Permissions::from_mode(0o600));
    if !file
        .metadata()
        .map_err(|e| format!("failed to stat --out-log {}: {e}", path.display()))?
        .file_type()
        .is_file()
    {
        return Err(format!(
            "refusing non-regular file for --out-log {}",
            path.display()
        ));
    }
    Ok(file)
}

fn read_existing_out_log_keys(path: &Path) -> Result<BTreeSet<(u64, usize)>, String> {
    if !reject_symlink_or_non_regular(path, "--out-log")? {
        return Ok(BTreeSet::new());
    }
    let mut keys = BTreeSet::new();
    for line in BufReader::new(
        File::open(path)
            .map_err(|e| format!("failed to read --out-log {}: {e}", path.display()))?,
    )
    .lines()
    .map_while(Result::ok)
    {
        let t = line.trim();
        if !t.is_empty()
            && let Ok(v) = parse_json(t)
            && let (Some(s), Some(i)) = (
                v.get("seq").and_then(JsonValue::as_u64),
                v.get("index").and_then(JsonValue::as_u64),
            )
            && let Ok(iu) = usize::try_from(i)
        {
            keys.insert((s, iu));
        }
    }
    Ok(keys)
}

fn append_effect_log_scrubbed(
    path: &Path,
    effects: &[DispatchedEffect],
    mask: &SecretMask,
) -> Result<(), String> {
    let mut file = open_effect_log_for_append(path)?;
    for eff in effects {
        file.write_all(
            format!("{}\n", eff.to_json_with_mask(mask).to_canonical_string()).as_bytes(),
        )
        .map_err(|e| format!("failed to write --out-log {}: {e}", path.display()))?;
    }
    file.sync_all()
        .map_err(|e| format!("failed to fsync --out-log {}: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_admit::cas::{
        AdmissionReceipt, CandidateIndex, ChecksummedHead, CompositionStyle, CostBound, HeadSlot,
        InstallRecord, MapElitesArchive, ReceiptBody, ReceiptKind, ReceiptTelemetry,
        TargetDescriptor, atomic_write, classify_rv64_niche,
    };
    use wrela_admit::elf::encode_program_bytes;
    use wrela_admit::kernel_id::TargetConeId;
    use wrela_admit::sha256::sha256;

    #[test]
    fn exec_verified_rv64_never_widens_zkr_from_untrusted_meta() {
        let dir =
            std::env::temp_dir().join(format!("wrela_serve_core_zkr_unit_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cas = CasStore::new(dir.join(".cas"));
        let bid = BehaviorId::new(sha256(b"zkr_unit_bid"));
        let did = DeployId::new(sha256(b"zkr_unit_did"));
        let kid = CoreKernelId::new(sha256(b"zkr_unit_kid"));

        // Valid minimal RV64IM machine program (status=0, reply=0, effects=0, ret).
        let words = vec![0x0000_0513u32, 0x0000_0593, 0x0000_0613, 0x0000_8067];
        let bin = encode_program_bytes(&words);
        let target = TargetDescriptor::for_registered_target("rv64im").unwrap();
        assert!(!target.allows_zkr());
        let rcpt = AdmissionReceipt::new(
            ReceiptBody::executable_rv64(
                ReceiptKind::AppAdmission,
                Some(bid),
                Some(did),
                target,
                sha256(&bin),
                bin.len() as u64,
                0,
                kid,
                TargetConeId::empty(),
                Vec::new(),
                "root".into(),
                true,
                Some(sha256(b"zkr_unit_spec")),
                None,
                None,
                None,
                Vec::new(),
                CostBound::from_linear(0, 10, 0, 0, 0, 1, 0, 0),
                1,
                1,
                CompositionStyle::Standalone,
                classify_rv64_niche(&words, false, CompositionStyle::Standalone),
                6,
                6,
                vec![
                    "Lean default".into(),
                    "Lean paranoid".into(),
                    "lean4lean".into(),
                    "nanoda".into(),
                    "con-leche".into(),
                    "con-ron".into(),
                ],
                None,
                None,
                None,
            ),
            ReceiptTelemetry::now(1),
        );
        let put = |b: &[u8]| {
            let d = sha256(b);
            atomic_write(&cas.object_path(d), b).unwrap();
            d
        };
        put(&bin);
        put(b"zkr_unit_spec");
        put(&rcpt.body.canonical_json_bytes());
        atomic_write(
            &cas.receipt_path(rcpt.receipt_id),
            rcpt.to_json().to_pretty_string().as_bytes(),
        )
        .unwrap();

        let mut arch = MapElitesArchive::new();
        arch.record(
            rcpt.body.niche,
            rcpt.body.to_candidate_metrics(rcpt.receipt_id),
        );
        let ab = put(&arch.to_json().to_canonical_string().into_bytes());
        let arch_slot = HeadSlot::Archive(bid);
        let ard = put(&InstallRecord {
            schema_version: 1,
            kind: arch_slot.kind(),
            slot: arch_slot.canonical_slot_key(),
            target_digest: ab,
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "install archive".into(),
        }
        .to_json()
        .to_canonical_string()
        .into_bytes());
        atomic_write(
            &cas.head_path(&arch_slot),
            ChecksummedHead::new(&arch_slot.canonical_slot_key(), ard)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();

        let mut idx = CandidateIndex::new(bid);
        let entry = rcpt.body.to_candidate_index_entry(rcpt.receipt_id).unwrap();
        idx.insert_candidate(entry.clone());
        idx.set_active(&entry);
        let ib = put(&idx.to_json().to_canonical_string().into_bytes());
        let cand_slot = HeadSlot::Candidates(bid);
        let crd = put(&InstallRecord {
            schema_version: 1,
            kind: cand_slot.kind(),
            slot: cand_slot.canonical_slot_key(),
            target_digest: ib,
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "install candidates".into(),
        }
        .to_json()
        .to_canonical_string()
        .into_bytes());
        atomic_write(
            &cas.head_path(&cand_slot),
            ChecksummedHead::new(&cand_slot.canonical_slot_key(), crd)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();

        let manifest =
            CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":[]}"#).unwrap())
                .unwrap();
        let seed_word = 0x0150_1573u32; // csrrw a0, seed, x0 (Zkr)

        // Test BOTH standard execution path and extended secret-state ABI path!
        for abi_secret_indices in [Vec::new(), vec![0usize]] {
            let meta = MachineRuntimeMeta {
                spec_name: "zkr_unit".into(),
                behavior_id: bid,
                deploy_id: did,
                state_word_count: 1,
                durable_word_indices: vec![0],
                default_init_words: vec![0],
                abi_secret_indices,
                secret_mask: SecretMask::new(),
                handlers: vec![HandlerDesc {
                    cmd_id: 0,
                    name: "noop".into(),
                    arg_count: 0,
                }],
                effects: Vec::new(),
                max_effects: 0,
                allow_zkr: true, // Untrusted meta attempts to widen Zkr!
                canonical_handler_abi: false,
                schema_fields: None,
            };
            let mut rt = ServeCoreRuntime::load(
                meta,
                manifest.clone(),
                &cas,
                kid,
                ServeCoreConfig::default(),
            )
            .unwrap();
            assert!(
                !rt.target_allows_zkr(),
                "rv64im verified receipt must keep target_allows_zkr == false even when meta.allow_zkr == true"
            );
            // Inject Zkr seed word to verify exec_verified_step passes allow_zkr == false to the runner!
            if let VerifiedRunner::Rv64 { ref mut words, .. } = rt.runner {
                *words = vec![seed_word, 0x0000_8067];
            } else {
                panic!("expected RV64 runner");
            }
            let err = rt.process_command(0, [0, 0, 0]).unwrap_err();
            assert!(
                err.contains("seed") || err.contains("Zkr") || err.contains("zkr"),
                "expected Zkr rejection when meta.allow_zkr=true on rv64im target, got: {err}"
            );
        }

        let _ = fs::remove_dir_all(&dir);
    }
}
