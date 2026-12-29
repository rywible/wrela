//! Tier 1 Isolated CPU Worker Pool & Verified Parallel Execution Engine.
//!
//! Strictly `#![forbid(unsafe_code)]`, zero third-party crates, zero shared mutable guest
//! memory. Supports all three verified multicore modes bound by `ExecutionPlanId`:
//! - `independent`: concurrent dispatch of independent pure requests across `W` isolated
//!   OS worker processes (`rv64im`, scalar `wasm_int`, or SIMD `wasm_simd128`), with bounded
//!   queue backpressure, epoch fencing, cancellation, and ordered reply gather.
//! - `partitioned`: deterministic key-owner routing where disjoint keys execute concurrently
//!   across isolated owner processes, contended updates to the same key remain strictly
//!   serialized per owner, and cross-partition effects are rejected fail-closed before commit.
//! - `split_join`: deterministic balanced partitioning of one bounded request across `1..=W`
//!   isolated workers (handling uneven splits and `W > items` without coverage gaps), strict
//!   missing/duplicate/reordered/stale-epoch validation, and deterministic ordered gather in
//!   exact chunk-index order `0..num_chunks` (never completion order).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering, compiler_fence};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    CasStore, ComponentRole, ExecutionPlanDescriptor, ExecutionPlanId, ExecutionPlanMode,
    HostCapabilities, HostCapabilityProbe, MIN_PARANOID_KERNELS, MemoryMode, ParallelBudgetBounds,
    ReceiptKind, RegisteredTargetKind, RejectionReason, TargetDescriptor, TargetId,
    VerifiedComponentReceipt, VerifiedPayload, has_required_wasm_simd_target_modules,
    has_required_wasm_target_modules,
};
use wrela_admit::elf::{
    EffectRecord, ElfMode, Rv64ElfProfile, VerifiedRunOutput, run_verified_binary_for_profile,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{Digest, Hasher};

use crate::wasm_runner::{
    WasmLaunchConfig, WasmMachineStepOutput, WasmRunner, WasmRunnerError, zeroize_bytes,
    zeroize_u64s,
};

/// Default bounded work queue capacity for parallel dispatch.
pub const DEFAULT_PARALLEL_QUEUE_CAPACITY: usize = 64;
/// Hard ceiling for `--workers auto` resolution unless overridden by a plan cap.
pub const MAX_AUTO_WORKERS: u32 = 64;

/// Deployment worker-count policy (`--workers 1|N|auto`, strictly defaulting to `1`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum WorkerCountPolicy {
    #[default]
    One,
    Fixed(u32),
    Auto,
}

impl WorkerCountPolicy {
    pub fn parse(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        if trimmed.eq_ignore_ascii_case("auto") {
            return Ok(Self::Auto);
        }
        let n = trimmed.parse::<u32>().map_err(|e| {
            format!("invalid --workers value '{raw}' (expected 1, N>=1, or auto): {e}")
        })?;
        if n == 0 {
            return Err("--workers must be >= 1 or 'auto'".into());
        }
        if n == 1 {
            Ok(Self::One)
        } else {
            Ok(Self::Fixed(n))
        }
    }

    pub fn as_label(self) -> String {
        match self {
            Self::One => "1".into(),
            Self::Fixed(n) => n.to_string(),
            Self::Auto => "auto".into(),
        }
    }

    /// Resolves the effective worker count against host CPU count and an execution plan.
    /// Fails closed if `host_worker_cap == Some(0)`, if `--workers > 1` is requested for a
    /// `Serial` plan (or exceeds `plan.worker_max`), or if the host cannot satisfy `plan.worker_min`.
    pub fn resolve_for_plan(
        self,
        plan: &ExecutionPlanDescriptor,
        host_worker_cap: Option<u32>,
    ) -> Result<u32, ParallelError> {
        let mode = plan.mode().map_err(ParallelError::PlanVerificationFailed)?;
        if plan.worker_min < 1 || plan.worker_min > plan.worker_max {
            return Err(ParallelError::PlanVerificationFailed(format!(
                "invalid execution plan worker_range ({}, {})",
                plan.worker_min, plan.worker_max
            )));
        }
        if !mode.is_parallel() && (plan.worker_min != 1 || plan.worker_max != 1) {
            return Err(ParallelError::PlanVerificationFailed(format!(
                "serial execution plan must have worker_range (1, 1), found ({}, {})",
                plan.worker_min, plan.worker_max
            )));
        }
        if host_worker_cap == Some(0) {
            return Err(ParallelError::InsufficientWorkers {
                required: plan.worker_min.max(1),
                available: 0,
            });
        }
        let detected_cpus = thread::available_parallelism()
            .map(|n| n.get() as u32)
            .unwrap_or(1)
            .clamp(1, MAX_AUTO_WORKERS);
        let available = host_worker_cap.unwrap_or(detected_cpus);

        let requested = match self {
            Self::One => 1,
            Self::Fixed(n) => {
                if n > 1 && !mode.is_parallel() {
                    return Err(ParallelError::PlanVerificationFailed(format!(
                        "explicit --workers {n} is incompatible with serial execution plan '{}'",
                        plan.kind
                    )));
                }
                if n > plan.worker_max {
                    return Err(ParallelError::PlanVerificationFailed(format!(
                        "explicit --workers {n} exceeds execution plan worker_max ({})",
                        plan.worker_max
                    )));
                }
                n
            }
            Self::Auto => available.min(plan.worker_max),
        };

        if requested > available {
            return Err(ParallelError::InsufficientWorkers {
                required: requested,
                available,
            });
        }
        if requested < plan.worker_min {
            return Err(ParallelError::InsufficientWorkers {
                required: plan.worker_min,
                available: requested,
            });
        }
        Ok(requested)
    }
}

/// Cooperative cancellation token shared across an in-flight parallel batch or split-join call.
#[derive(Debug, Clone, Default)]
pub struct CancelToken {
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Release);
    }

    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }

    pub fn reset(&self) {
        self.cancelled.store(false, Ordering::Release);
    }
}

/// Monotonic generation/epoch fence rejecting stale completions after cancellation or migration.
#[derive(Debug, Clone)]
pub struct EpochFence {
    epoch: Arc<AtomicU64>,
}

impl Default for EpochFence {
    fn default() -> Self {
        Self::new(1)
    }
}

impl EpochFence {
    pub fn new(initial: u64) -> Self {
        Self {
            epoch: Arc::new(AtomicU64::new(initial.max(1))),
        }
    }

    pub fn current(&self) -> u64 {
        self.epoch.load(Ordering::Acquire)
    }

    pub fn advance(&self) -> u64 {
        self.epoch.fetch_add(1, Ordering::AcqRel) + 1
    }

    pub fn check(&self, observed: u64) -> Result<(), ParallelError> {
        let cur = self.current();
        if observed != cur {
            return Err(ParallelError::StaleEpoch {
                expected: cur,
                observed,
            });
        }
        Ok(())
    }
}

/// Secret-free error surface for Tier 1 parallel execution (never embeds raw secret payloads).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParallelError {
    PlanVerificationFailed(String),
    IncompatibleWorker(String),
    InsufficientWorkers {
        required: u32,
        available: u32,
    },
    BudgetExceeded(String),
    QueueSaturated {
        queued: usize,
        capacity: usize,
    },
    Cancelled,
    StaleEpoch {
        expected: u64,
        observed: u64,
    },
    CoverageGap(String),
    MissingChunk {
        chunk_index: usize,
        expected_chunks: usize,
    },
    DuplicateChunk {
        chunk_index: usize,
    },
    ReorderedChunkContractViolation(String),
    CrossPartitionEffectForbidden {
        key: u64,
        owner_partition: usize,
        target_partition: usize,
    },
    WorkerCrashed {
        worker_slot: usize,
        reason: String,
    },
    ExecutionFailed(String),
}

impl fmt::Display for ParallelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PlanVerificationFailed(m) => write!(f, "parallel execution plan rejected: {m}"),
            Self::IncompatibleWorker(m) => write!(f, "incompatible parallel worker: {m}"),
            Self::InsufficientWorkers {
                required,
                available,
            } => write!(
                f,
                "insufficient workers: required {required}, available {available}"
            ),
            Self::BudgetExceeded(m) => write!(f, "aggregate parallel budget exceeded: {m}"),
            Self::QueueSaturated { queued, capacity } => write!(
                f,
                "bounded parallel queue saturated ({queued} requests exceeds capacity {capacity})"
            ),
            Self::Cancelled => f.write_str("parallel execution cancelled before commit"),
            Self::StaleEpoch { expected, observed } => write!(
                f,
                "stale epoch completion rejected (expected epoch {expected}, observed {observed})"
            ),
            Self::CoverageGap(m) => write!(f, "split-join coverage gap rejected: {m}"),
            Self::MissingChunk {
                chunk_index,
                expected_chunks,
            } => write!(
                f,
                "missing chunk {chunk_index} of {expected_chunks}; aborting without partial commit"
            ),
            Self::DuplicateChunk { chunk_index } => write!(
                f,
                "duplicate chunk {chunk_index} detected; aborting without partial commit"
            ),
            Self::ReorderedChunkContractViolation(m) => {
                write!(f, "chunk ordering contract violation: {m}")
            }
            Self::CrossPartitionEffectForbidden {
                key,
                owner_partition,
                target_partition,
            } => write!(
                f,
                "unauthorized cross-partition effect for key {key} (owner partition {owner_partition} attempted effect on partition {target_partition})"
            ),
            Self::WorkerCrashed {
                worker_slot,
                reason,
            } => write!(f, "isolated worker slot {worker_slot} crashed: {reason}"),
            Self::ExecutionFailed(m) => write!(f, "parallel worker execution failed: {m}"),
        }
    }
}

impl std::error::Error for ParallelError {}

/// Half-open index range `[start, end)` assigned to one split-join chunk.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChunkRange {
    pub chunk_index: usize,
    pub start: usize,
    pub end: usize,
}

impl ChunkRange {
    pub const fn len(self) -> usize {
        self.end.saturating_sub(self.start)
    }

    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }
}

/// Deterministic balanced range splitter mirroring `WrelaTargets.Domains.ParallelPlan.splitBalanced`.
///
/// Handles:
/// - `total_items == 0` -> empty vector (zero work, exact empty coverage)
/// - `num_slots > total_items` -> `total_items` singleton chunks (never emits empty duplicate ranges)
/// - uneven splits (e.g. `total_items = 7, num_slots = 4` -> `[0..2, 2..4, 4..6, 6..7]`)
pub fn split_balanced_ranges(total_items: usize, num_slots: usize) -> Vec<ChunkRange> {
    if total_items == 0 || num_slots == 0 {
        return Vec::new();
    }
    let active_chunks = total_items.min(num_slots);
    let base = total_items / active_chunks;
    let rem = total_items % active_chunks;
    let mut out = Vec::with_capacity(active_chunks);
    let mut cursor = 0usize;
    for chunk_index in 0..active_chunks {
        let len = base + usize::from(chunk_index < rem);
        let end = cursor + len;
        out.push(ChunkRange {
            chunk_index,
            start: cursor,
            end,
        });
        cursor = end;
    }
    out
}

/// Strictly validates that `chunks` form a complete, disjoint, gap-free partition of `0..total_items`.
pub fn validate_chunk_coverage(
    total_items: usize,
    chunks: &[ChunkRange],
) -> Result<(), ParallelError> {
    if total_items == 0 {
        if chunks.is_empty() {
            return Ok(());
        }
        return Err(ParallelError::CoverageGap(format!(
            "non-empty chunk list ({}) for empty 0-item input",
            chunks.len()
        )));
    }
    if chunks.is_empty() {
        return Err(ParallelError::CoverageGap(format!(
            "empty chunk partition for non-empty input ({total_items} items)"
        )));
    }
    let mut expected_cursor = 0usize;
    for (idx, chunk) in chunks.iter().enumerate() {
        if chunk.chunk_index != idx {
            return Err(ParallelError::CoverageGap(format!(
                "non-contiguous chunk index {} at position {idx}",
                chunk.chunk_index
            )));
        }
        if chunk.start != expected_cursor {
            return Err(ParallelError::CoverageGap(format!(
                "coverage gap/overlap before chunk {idx}: expected start {expected_cursor}, got {}",
                chunk.start
            )));
        }
        if chunk.end <= chunk.start || chunk.end > total_items {
            return Err(ParallelError::CoverageGap(format!(
                "invalid chunk {idx} range [{}..{}) for total_items={total_items}",
                chunk.start, chunk.end
            )));
        }
        expected_cursor = chunk.end;
    }
    if expected_cursor != total_items {
        return Err(ParallelError::CoverageGap(format!(
            "incomplete partition coverage: covered 0..{expected_cursor}, expected 0..{total_items}"
        )));
    }
    Ok(())
}

/// Per-chunk execution audit record captured inside `ParallelRunMetrics`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChunkAssignment {
    pub chunk_index: usize,
    pub range_start: usize,
    pub range_end: usize,
    pub worker_slot: usize,
    pub worker_pid: u32,
    pub completion_order: usize,
}

impl ChunkAssignment {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("chunk_index", JsonValue::from(self.chunk_index)),
            ("range_start", JsonValue::from(self.range_start)),
            ("range_end", JsonValue::from(self.range_end)),
            ("worker_slot", JsonValue::from(self.worker_slot)),
            ("worker_pid", JsonValue::Uint(self.worker_pid as u64)),
            ("completion_order", JsonValue::from(self.completion_order)),
        ])
    }
}

/// Complete secret-free runtime instrumentation for one parallel execution batch or split-join call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParallelRunMetrics {
    pub mode: ExecutionPlanMode,
    pub execution_plan_id: ExecutionPlanId,
    pub target_id: TargetId,
    pub isa_profile: String,
    pub requested_workers: u32,
    pub effective_workers: u32,
    pub active_workers: u32,
    pub worker_pids: Vec<u32>,
    pub per_worker_guest_cpu_us: Vec<u64>,
    pub per_worker_wall_us: Vec<u64>,
    pub per_worker_tasks: Vec<u64>,
    pub wall_time_us: u64,
    pub aggregate_work_units: u64,
    pub span_work_units: u64,
    pub aggregate_memory_bytes: u64,
    pub total_messages: u64,
    pub cross_partition_effects: u64,
    pub chunk_assignments: Vec<ChunkAssignment>,
    pub ordered_gather_digest: Digest,
    pub max_queue_depth: usize,
    pub backpressure_rejections: u64,
    pub cancellations: u64,
    pub worker_crashes: u64,
    pub worker_replacements: u64,
    pub stale_epoch_rejections: u64,
}

impl ParallelRunMetrics {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("mode", JsonValue::from(self.mode.as_str())),
            (
                "execution_plan_id",
                JsonValue::Str(self.execution_plan_id.to_hex()),
            ),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            (
                "requested_workers",
                JsonValue::Uint(self.requested_workers as u64),
            ),
            (
                "effective_workers",
                JsonValue::Uint(self.effective_workers as u64),
            ),
            (
                "active_workers",
                JsonValue::Uint(self.active_workers as u64),
            ),
            (
                "worker_pids",
                JsonValue::Array(
                    self.worker_pids
                        .iter()
                        .map(|&p| JsonValue::Uint(p as u64))
                        .collect(),
                ),
            ),
            (
                "per_worker_guest_cpu_us",
                JsonValue::Array(
                    self.per_worker_guest_cpu_us
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "per_worker_wall_us",
                JsonValue::Array(
                    self.per_worker_wall_us
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "per_worker_tasks",
                JsonValue::Array(
                    self.per_worker_tasks
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            ("wall_time_us", JsonValue::Uint(self.wall_time_us)),
            (
                "aggregate_work_units",
                JsonValue::Uint(self.aggregate_work_units),
            ),
            ("span_work_units", JsonValue::Uint(self.span_work_units)),
            (
                "aggregate_memory_bytes",
                JsonValue::Uint(self.aggregate_memory_bytes),
            ),
            ("total_messages", JsonValue::Uint(self.total_messages)),
            (
                "cross_partition_effects",
                JsonValue::Uint(self.cross_partition_effects),
            ),
            (
                "chunk_assignments",
                JsonValue::Array(
                    self.chunk_assignments
                        .iter()
                        .map(ChunkAssignment::to_json)
                        .collect(),
                ),
            ),
            (
                "ordered_gather_digest",
                JsonValue::Str(self.ordered_gather_digest.to_hex()),
            ),
            ("max_queue_depth", JsonValue::from(self.max_queue_depth)),
            (
                "backpressure_rejections",
                JsonValue::Uint(self.backpressure_rejections),
            ),
            ("cancellations", JsonValue::Uint(self.cancellations)),
            ("worker_crashes", JsonValue::Uint(self.worker_crashes)),
            (
                "worker_replacements",
                JsonValue::Uint(self.worker_replacements),
            ),
            (
                "stale_epoch_rejections",
                JsonValue::Uint(self.stale_epoch_rejections),
            ),
        ])
    }
}

/// Optional deterministic fault-injection configuration for adversarial testing of the
/// isolated CPU worker pool (always `Default` / disabled in normal production calls).
#[derive(Debug, Clone, Default)]
pub struct ParallelFaultSpec {
    pub crash_task_index: Option<usize>,
    pub stale_epoch_task_index: Option<usize>,
    pub drop_chunk_index: Option<usize>,
    pub duplicate_chunk_index: Option<usize>,
    pub corrupt_chunk_index: Option<usize>,
    pub reverse_completion_delay_ms: u64,
    pub per_task_delay_ms: BTreeMap<usize, u64>,
    pub cancel_after_task_index: Option<usize>,
}

/// Pool construction configuration for `IsolatedWorkerPool`.
#[derive(Debug, Clone)]
pub struct ParallelPoolConfig {
    pub workers: WorkerCountPolicy,
    pub host_worker_cap: Option<u32>,
    pub max_queue_depth: usize,
    pub wasm_policy: WasmLaunchConfig,
    pub repo_root: Option<PathBuf>,
    pub host_capabilities: Option<HostCapabilities>,
}

impl Default for ParallelPoolConfig {
    fn default() -> Self {
        Self {
            workers: WorkerCountPolicy::One,
            host_worker_cap: None,
            max_queue_depth: DEFAULT_PARALLEL_QUEUE_CAPACITY,
            wasm_policy: WasmLaunchConfig::default(),
            repo_root: None,
            host_capabilities: None,
        }
    }
}

/// One pure request dispatched to an isolated worker process.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PureWorkerInput {
    /// Raw variable-length binary frame for Wasm (`wasm_int` / `wasm_simd128`) pure workers.
    WasmFrame(Vec<u8>),
    /// Verified RV64 pure invocation (`input_words`, `meta_args`, `out_words`, `out_is_array`).
    Rv64Pure {
        input_words: Vec<u64>,
        meta_args: [u64; 5],
        out_words: usize,
        out_is_array: bool,
    },
}

/// Result produced by one isolated worker invocation.
#[derive(Clone, PartialEq, Eq)]
pub struct PureWorkerOutput {
    pub status: i32,
    pub bytes: Vec<u8>,
    pub scalar: u64,
    pub words: Vec<u64>,
    pub work_units: u64,
}

impl fmt::Debug for PureWorkerOutput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PureWorkerOutput")
            .field("status", &self.status)
            .field("bytes_len", &self.bytes.len())
            .field("words_len", &self.words.len())
            .field("work_units", &self.work_units)
            .finish()
    }
}

impl Drop for PureWorkerOutput {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
        zeroize_u64s(&mut self.words);
    }
}

/// Reads process CPU time (utime + stime) in microseconds from `/proc/<pid>/stat` (pure safe Rust).
fn read_pid_cpu_us(pid: u32) -> u64 {
    let Ok(raw) = fs::read_to_string(format!("/proc/{pid}/stat")) else {
        return 0;
    };
    let Some(rparen) = raw.rfind(')') else {
        return 0;
    };
    let fields: Vec<&str> = raw[rparen + 1..].split_whitespace().collect();
    // Fields after `)`: state(0) ppid(1) pgrp(2) session(3) tty(4) tpgid(5) flags(6)
    // minflt(7) cminflt(8) majflt(9) cmajflt(10) utime(11) stime(12) cutime(13) cstime(14)
    if fields.len() < 15 {
        return 0;
    }
    let utime = fields[11].parse::<u64>().unwrap_or(0);
    let stime = fields[12].parse::<u64>().unwrap_or(0);
    let cutime = fields[13].parse::<u64>().unwrap_or(0);
    let cstime = fields[14].parse::<u64>().unwrap_or(0);
    // Standard Linux USER_HZ = 100 ticks/sec -> 10_000 us per tick.
    utime
        .saturating_add(stime)
        .saturating_add(cutime)
        .saturating_add(cstime)
        .saturating_mul(10_000)
}

struct WasmWorkerSlot {
    runner: WasmRunner,
    app_bytes: Vec<u8>,
    target: TargetDescriptor,
    cas_root: PathBuf,
    kernel_id: CoreKernelId,
    repo_root: Option<PathBuf>,
    wasm_policy: WasmLaunchConfig,
}

/// One isolated OS worker slot (dedicated sandboxed `WasmRunner` or isolated `qemu-riscv64` RV64 runner).
enum WorkerSlotBackend {
    Rv64 {
        profile: Rv64ElfProfile,
        words: Vec<u32>,
        allow_zkr: bool,
        slot_id: usize,
    },
    Wasm(Box<WasmWorkerSlot>),
}

struct IndependentCompletion {
    task_index: usize,
    worker_slot: usize,
    worker_pid: u32,
    completion_order: usize,
    cpu_us: u64,
    wall_us: u64,
    output: PureWorkerOutput,
}

struct SplitJoinCompletion {
    reported_idx: usize,
    range: ChunkRange,
    worker_slot: usize,
    worker_pid: u32,
    completion_order: usize,
    cpu_us: u64,
    wall_us: u64,
    output: PureWorkerOutput,
}

struct PartitionedCompletion {
    idx: usize,
    comp_ord: usize,
    cpu_us: u64,
    wall_us: u64,
    reply: PartitionedReply,
}

impl WorkerSlotBackend {
    fn pid(&self) -> u32 {
        match self {
            Self::Rv64 { slot_id, .. } => std::process::id().wrapping_add((*slot_id as u32) + 1000),
            Self::Wasm(slot) => slot.runner.child_pid().unwrap_or(0),
        }
    }

    fn execute_pure(
        &mut self,
        input: &PureWorkerInput,
    ) -> Result<(PureWorkerOutput, u64), ParallelError> {
        let t0 = Instant::now();
        match (self, input) {
            (
                Self::Rv64 {
                    profile,
                    words,
                    allow_zkr,
                    ..
                },
                PureWorkerInput::Rv64Pure {
                    input_words,
                    meta_args,
                    out_words,
                    out_is_array,
                },
            ) => {
                let res = run_verified_binary_for_profile(
                    *profile,
                    words,
                    input_words,
                    ElfMode::Pure {
                        meta_args: *meta_args,
                        out_words: *out_words,
                        out_is_array: *out_is_array,
                    },
                    *allow_zkr,
                )
                .map_err(|e| ParallelError::ExecutionFailed(e.to_string()))?;
                let cpu_us = t0.elapsed().as_micros().max(1) as u64;
                match res {
                    VerifiedRunOutput::Pure(p) => {
                        let mut bytes = Vec::with_capacity(8 + p.out_words.len() * 8);
                        bytes.extend_from_slice(&p.scalar.to_le_bytes());
                        for &w in &p.out_words {
                            bytes.extend_from_slice(&w.to_le_bytes());
                        }
                        let work_units = (input_words.len() as u64).max(1);
                        Ok((
                            PureWorkerOutput {
                                status: 0,
                                bytes,
                                scalar: p.scalar,
                                words: p.out_words,
                                work_units,
                            },
                            cpu_us,
                        ))
                    }
                    VerifiedRunOutput::Machine(_) => Err(ParallelError::ExecutionFailed(
                        "unexpected machine output for pure RV64 worker".into(),
                    )),
                }
            }
            (Self::Wasm(slot), PureWorkerInput::WasmFrame(frame_bytes)) => {
                let runner = &mut slot.runner;
                let before_cpu = runner.child_pid().map(read_pid_cpu_us).unwrap_or(0);
                let reply = runner
                    .call_pure_frame(frame_bytes)
                    .map_err(|e| ParallelError::ExecutionFailed(e.to_string()))?;
                let after_cpu = runner.child_pid().map(read_pid_cpu_us).unwrap_or(0);
                let wall_us = t0.elapsed().as_micros().max(1) as u64;
                let cpu_us = after_cpu.saturating_sub(before_cpu).max(wall_us);
                let scalar = if reply.output_bytes.len() == 8 {
                    u64::from_le_bytes(reply.output_bytes[0..8].try_into().unwrap())
                } else {
                    0
                };
                let work_units = (frame_bytes.len() as u64).max(1);
                Ok((
                    PureWorkerOutput {
                        status: reply.status,
                        bytes: reply.output_bytes.clone(),
                        scalar,
                        words: Vec::new(),
                        work_units,
                    },
                    cpu_us,
                ))
            }
            _ => Err(ParallelError::IncompatibleWorker(
                "worker target architecture does not match input frame kind".into(),
            )),
        }
    }

    fn execute_machine_step(
        &mut self,
        state_words: &[u64],
        cmd: u64,
        args: [u64; 3],
        max_effects: usize,
    ) -> Result<(WasmMachineStepOutput, u64), ParallelError> {
        let t0 = Instant::now();
        match self {
            Self::Rv64 {
                profile,
                words,
                allow_zkr,
                ..
            } => {
                let res = run_verified_binary_for_profile(
                    *profile,
                    words,
                    state_words,
                    ElfMode::Machine {
                        cmd,
                        args,
                        out_words: state_words.len(),
                        max_effects,
                    },
                    *allow_zkr,
                )
                .map_err(|e| ParallelError::ExecutionFailed(e.to_string()))?;
                let cpu_us = t0.elapsed().as_micros().max(1) as u64;
                match res {
                    VerifiedRunOutput::Machine(m) => Ok((
                        WasmMachineStepOutput {
                            status: m.status,
                            reply: m.reply,
                            post_state_words: m.post_state,
                            effects: m.effects,
                        },
                        cpu_us,
                    )),
                    VerifiedRunOutput::Pure(_) => Err(ParallelError::ExecutionFailed(
                        "unexpected pure output for machine RV64 worker".into(),
                    )),
                }
            }
            Self::Wasm(slot) => {
                let runner = &mut slot.runner;
                let before_cpu = runner.child_pid().map(read_pid_cpu_us).unwrap_or(0);
                let out = runner
                    .call_machine_step(state_words, cmd, args, max_effects)
                    .map_err(|e| ParallelError::ExecutionFailed(e.to_string()))?;
                let after_cpu = runner.child_pid().map(read_pid_cpu_us).unwrap_or(0);
                let wall_us = t0.elapsed().as_micros().max(1) as u64;
                let cpu_us = after_cpu.saturating_sub(before_cpu).max(wall_us);
                Ok((out, cpu_us))
            }
        }
    }

    /// Simulates or recovers from a worker crash by terminating the live sandboxed child
    /// and spawning a fresh isolated replacement process with zero retained guest state.
    fn crash_and_replace(&mut self) -> Result<(), ParallelError> {
        match self {
            Self::Rv64 { .. } => Ok(()),
            Self::Wasm(slot) => {
                slot.runner.terminate_resident();
                let cas = CasStore::new(slot.cas_root.clone());
                let fresh = WasmRunner::load_verified_for_target(
                    &slot.app_bytes,
                    &slot.target,
                    &cas,
                    slot.kernel_id,
                    slot.repo_root.as_deref(),
                    slot.wasm_policy.clone(),
                )
                .map_err(|e| {
                    ParallelError::ExecutionFailed(format!(
                        "failed to respawn isolated Wasm worker after crash: {e}"
                    ))
                })?;
                slot.runner = fresh;
                Ok(())
            }
        }
    }
}

fn spawn_worker_slot(
    slot_id: usize,
    comp: &VerifiedComponentReceipt,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    repo_root: Option<&Path>,
    wasm_policy: &WasmLaunchConfig,
) -> Result<WorkerSlotBackend, ParallelError> {
    match &comp.payload {
        VerifiedPayload::Rv64 { profile, words } => Ok(WorkerSlotBackend::Rv64 {
            profile: *profile,
            words: words.clone(),
            allow_zkr: comp.target.allows_zkr(),
            slot_id,
        }),
        VerifiedPayload::Wasm { raw_bytes } => {
            let runner = WasmRunner::load_verified_for_target(
                raw_bytes,
                &comp.target,
                cas,
                kernel_id,
                repo_root,
                wasm_policy.clone(),
            )
            .map_err(|e| match e {
                WasmRunnerError::UnsupportedFeature(m) => ParallelError::IncompatibleWorker(m),
                other => ParallelError::ExecutionFailed(other.to_string()),
            })?;
            Ok(WorkerSlotBackend::Wasm(Box::new(WasmWorkerSlot {
                runner,
                app_bytes: raw_bytes.clone(),
                target: comp.target.clone(),
                cas_root: cas.root().to_path_buf(),
                kernel_id,
                repo_root: repo_root.map(Path::to_path_buf),
                wasm_policy: wasm_policy.clone(),
            })))
        }
    }
}

/// RAII wrapper for secret-bearing `u64` word buffers that unconditionally wipes every word
/// on drop across all normal, error, and panic unwinding paths, and redacts `Debug` output.
#[derive(Clone, Default, PartialEq, Eq)]
struct ZeroizingWords(Vec<u64>);

impl ZeroizingWords {
    fn from_vec(v: Vec<u64>) -> Self {
        Self(v)
    }

    fn as_slice(&self) -> &[u64] {
        &self.0
    }
}

impl fmt::Debug for ZeroizingWords {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ZeroizingWords(<{} words redacted>)", self.0.len())
    }
}

impl Drop for ZeroizingWords {
    fn drop(&mut self) {
        zeroize_u64s(&mut self.0);
        self.0.clear();
        compiler_fence(Ordering::SeqCst);
    }
}

struct QueueSlotGuard<'a> {
    counter: &'a AtomicUsize,
    count: usize,
}

impl Drop for QueueSlotGuard<'_> {
    fn drop(&mut self) {
        if self.count > 0 {
            self.counter.fetch_sub(self.count, Ordering::AcqRel);
        }
    }
}

/// Verified pool of `W` isolated OS worker processes bound to a checked `ExecutionPlanDescriptor`.
pub struct IsolatedWorkerPool {
    plan: ExecutionPlanDescriptor,
    mode: ExecutionPlanMode,
    target: TargetDescriptor,
    worker_mem_bytes: u64,
    requested_workers: u32,
    effective_workers: u32,
    max_queue_depth: usize,
    inflight_tasks: AtomicUsize,
    epoch_fence: EpochFence,
    slots: Vec<Arc<Mutex<WorkerSlotBackend>>>,
    crashes: AtomicU64,
    replacements: AtomicU64,
    backpressure_rejections: AtomicU64,
    cancellations: AtomicU64,
    stale_epoch_rejections: AtomicU64,
}

impl IsolatedWorkerPool {
    /// Verifies `plan` and every component receipt in its DAG against `.cas/`, validates
    /// host capabilities and aggregate memory/worker bounds, and spawns `effective_workers`
    /// isolated OS worker sandboxes.
    pub fn load_verified(
        plan: ExecutionPlanDescriptor,
        root_receipt_id: Option<Digest>,
        target: TargetDescriptor,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        config: ParallelPoolConfig,
    ) -> Result<Self, ParallelError> {
        let mode = plan
            .validate_checked(target.target_id(), plan.artifact_digest, &target)
            .map_err(ParallelError::PlanVerificationFailed)?;

        if target.memory_mode != MemoryMode::Private {
            return Err(ParallelError::PlanVerificationFailed(format!(
                "unsupported memory_mode '{}' (only 'private' is permitted)",
                target.memory_mode
            )));
        }
        if config.max_queue_depth == 0 {
            return Err(ParallelError::PlanVerificationFailed(
                "max_queue_depth must be >= 1".into(),
            ));
        }

        let effective_workers = config
            .workers
            .resolve_for_plan(&plan, config.host_worker_cap)?;

        let mut host_caps = config
            .host_capabilities
            .clone()
            .unwrap_or_else(HostCapabilities::rv64_and_wasm_default);
        if !config.wasm_policy.host_supports_simd128 {
            host_caps.supported_features.remove("simd128");
        }
        if let Some(cap) = config.host_worker_cap {
            host_caps.max_workers = Some(cap);
        }

        let worker_comp = if mode.is_parallel() {
            let comps = cas
                .verify_execution_plan_dag(
                    &plan,
                    root_receipt_id,
                    kernel_id,
                    Some(&host_caps as &dyn HostCapabilityProbe),
                    Some(effective_workers),
                    config.repo_root.as_deref(),
                )
                .map_err(|e| ParallelError::PlanVerificationFailed(e.to_string()))?
                .map_err(|reason| match reason {
                    RejectionReason::InsufficientWorkers {
                        required,
                        available,
                    } => ParallelError::InsufficientWorkers {
                        required,
                        available,
                    },
                    RejectionReason::ParallelBudgetExceeded(m) => ParallelError::BudgetExceeded(m),
                    RejectionReason::HostCapabilityRejected(m)
                    | RejectionReason::IncompatibleComponentReceipt { reason: m, .. } => {
                        ParallelError::IncompatibleWorker(m)
                    }
                    other => ParallelError::PlanVerificationFailed(other.to_string()),
                })?;

            comps
                .into_iter()
                .find(|c| {
                    matches!(
                        c.role,
                        ComponentRole::Worker | ComponentRole::Mapper | ComponentRole::Owner
                    )
                })
                .ok_or_else(|| {
                    ParallelError::PlanVerificationFailed(
                        "composite parallel plan contains no executable worker/mapper/owner component"
                            .into(),
                    )
                })?
        } else {
            // Serial base plan: enforce full cryptographic verification matching
            // `verify_candidate_for_selection` and `verify_component_receipt_recursive`.
            let rid = root_receipt_id.ok_or_else(|| {
                ParallelError::PlanVerificationFailed(
                    "serial execution plan requires root_receipt_id".into(),
                )
            })?;
            let receipt = cas
                .get_verified_receipt(rid)
                .map_err(|e| ParallelError::PlanVerificationFailed(e.to_string()))?;
            cas.verify_receipt_canonical_copy(&receipt)
                .map_err(|e| ParallelError::PlanVerificationFailed(e.to_string()))?;
            if receipt.body.kind != ReceiptKind::AppAdmission {
                return Err(ParallelError::PlanVerificationFailed(format!(
                    "serial receipt kind '{}' is not 'app_admission'",
                    receipt.body.kind.as_str()
                )));
            }
            if !receipt.body.sandboxed
                || receipt.body.kernels_ok < MIN_PARANOID_KERNELS as u64
                || receipt.body.kernels_ok != receipt.body.kernels_total
            {
                return Err(ParallelError::PlanVerificationFailed(format!(
                    "serial receipt failed 6-kernel sandboxed quorum ({}/{}, sandboxed={})",
                    receipt.body.kernels_ok, receipt.body.kernels_total, receipt.body.sandboxed
                )));
            }
            if receipt.body.core_kernel_id != kernel_id {
                return Err(ParallelError::PlanVerificationFailed(
                    "serial receipt core_kernel_id mismatch".into(),
                ));
            }
            if receipt.body.memory_mode != MemoryMode::Private {
                return Err(ParallelError::PlanVerificationFailed(format!(
                    "serial receipt uses unsupported memory_mode '{}'",
                    receipt.body.memory_mode
                )));
            }
            let expected_tid = target.target_id();
            if receipt.body.target_id != Some(expected_tid)
                || receipt.body.target_descriptor.as_ref() != Some(&target)
            {
                return Err(ParallelError::PlanVerificationFailed(
                    "serial receipt target_id/target_descriptor mismatch".into(),
                ));
            }
            let expected_epid = plan.execution_plan_id();
            if receipt.body.execution_plan_id != Some(expected_epid)
                || receipt.body.execution_plan.as_ref() != Some(&plan)
                || plan.artifact_digest != receipt.body.artifact_sha256
            {
                return Err(ParallelError::PlanVerificationFailed(
                    "serial receipt execution_plan_id/execution_plan/artifact_sha256 mismatch"
                        .into(),
                ));
            }
            plan.validate_serial(expected_tid, receipt.body.artifact_sha256, &target)
                .map_err(ParallelError::PlanVerificationFailed)?;

            cas.verify_receipt_objects(&receipt.body)
                .map_err(|e| ParallelError::PlanVerificationFailed(e.to_string()))?;
            cas.verify_receipt_target_cone(
                &receipt,
                config.repo_root.as_deref(),
                "parallel_serial_worker",
            )
            .map_err(|e| ParallelError::PlanVerificationFailed(e.to_string()))?;
            cas.verify_receipt_checker_trust(&receipt, Some(kernel_id))
                .map_err(|e| ParallelError::PlanVerificationFailed(e.to_string()))?;

            let target_kind = target
                .validate_registered_target()
                .map_err(ParallelError::IncompatibleWorker)?;
            if matches!(target_kind, RegisteredTargetKind::WasmPrivate)
                && (receipt.body.target_cone_id.is_empty()
                    || !has_required_wasm_target_modules(&receipt.body.target_modules))
            {
                return Err(ParallelError::PlanVerificationFailed(
                    "Wasm serial receipt missing required WrelaTargets.Isa.Wasm / WasmTarget target_cone_id"
                        .into(),
                ));
            }
            if matches!(target_kind, RegisteredTargetKind::WasmSimdPrivate)
                && (receipt.body.target_cone_id.is_empty()
                    || !has_required_wasm_simd_target_modules(&receipt.body.target_modules))
            {
                return Err(ParallelError::PlanVerificationFailed(
                    "wasm_simd128 serial receipt missing required WasmSimdTarget target_cone_id"
                        .into(),
                ));
            }

            if let Err(msg) = host_caps.check_candidate(&target, &plan, &receipt.body) {
                return Err(ParallelError::IncompatibleWorker(msg));
            }
            let artifact_bytes = cas
                .get_verified_object(receipt.body.artifact_sha256)
                .map_err(|e| ParallelError::PlanVerificationFailed(e.to_string()))?;
            if artifact_bytes.len() as u64 != receipt.body.artifact_len {
                return Err(ParallelError::PlanVerificationFailed(format!(
                    "serial artifact byte length ({}) != receipt artifact_len ({})",
                    artifact_bytes.len(),
                    receipt.body.artifact_len
                )));
            }
            let payload = match target_kind {
                RegisteredTargetKind::Rv64(_) => {
                    let (profile, words) = target
                        .decode_rv64_artifact(&artifact_bytes)
                        .map_err(ParallelError::PlanVerificationFailed)?;
                    VerifiedPayload::Rv64 { profile, words }
                }
                RegisteredTargetKind::WasmPrivate | RegisteredTargetKind::WasmSimdPrivate => {
                    target
                        .validate_raw_artifact(&artifact_bytes)
                        .map_err(ParallelError::PlanVerificationFailed)?;
                    VerifiedPayload::Wasm {
                        raw_bytes: artifact_bytes.clone(),
                    }
                }
                RegisteredTargetKind::WasmSharedRegionsScalar
                | RegisteredTargetKind::WasmSharedRegionsSimd => {
                    return Err(ParallelError::PlanVerificationFailed(format!(
                        "private parallel pool cannot execute shared_regions target '{}'; use SharedRegionsRunner",
                        target.isa_profile
                    )));
                }
            };
            VerifiedComponentReceipt {
                role: ComponentRole::Worker,
                receipt,
                target: target.clone(),
                execution_plan: plan.clone(),
                artifact_bytes,
                payload,
            }
        };

        let worker_mem_bytes = worker_comp.target.max_mem_bytes;
        let mut slots = Vec::with_capacity(effective_workers as usize);
        for slot_id in 0..effective_workers as usize {
            let backend = spawn_worker_slot(
                slot_id,
                &worker_comp,
                cas,
                kernel_id,
                config.repo_root.as_deref(),
                &config.wasm_policy,
            )?;
            slots.push(Arc::new(Mutex::new(backend)));
        }

        let requested_workers = match config.workers {
            WorkerCountPolicy::One => 1,
            WorkerCountPolicy::Fixed(n) => n,
            WorkerCountPolicy::Auto => effective_workers,
        };

        Ok(Self {
            plan,
            mode,
            target,
            worker_mem_bytes,
            requested_workers,
            effective_workers,
            max_queue_depth: config.max_queue_depth,
            inflight_tasks: AtomicUsize::new(0),
            epoch_fence: EpochFence::new(1),
            slots,
            crashes: AtomicU64::new(0),
            replacements: AtomicU64::new(0),
            backpressure_rejections: AtomicU64::new(0),
            cancellations: AtomicU64::new(0),
            stale_epoch_rejections: AtomicU64::new(0),
        })
    }

    pub fn plan(&self) -> &ExecutionPlanDescriptor {
        &self.plan
    }

    pub fn mode(&self) -> ExecutionPlanMode {
        self.mode
    }

    pub fn target(&self) -> &TargetDescriptor {
        &self.target
    }

    pub fn effective_workers(&self) -> u32 {
        self.effective_workers
    }

    pub fn epoch_fence(&self) -> &EpochFence {
        &self.epoch_fence
    }

    pub fn worker_pids(&self) -> Vec<u32> {
        self.slots.iter().map(|s| s.lock().unwrap().pid()).collect()
    }

    pub fn worker_crashes(&self) -> u64 {
        self.crashes.load(Ordering::Acquire)
    }

    pub fn worker_replacements(&self) -> u64 {
        self.replacements.load(Ordering::Acquire)
    }

    fn acquire_queue_slots(&self, count: usize) -> Result<QueueSlotGuard<'_>, ParallelError> {
        if count == 0 {
            return Ok(QueueSlotGuard {
                counter: &self.inflight_tasks,
                count: 0,
            });
        }
        let mut current = self.inflight_tasks.load(Ordering::Acquire);
        loop {
            let Some(next) = current.checked_add(count) else {
                self.backpressure_rejections.fetch_add(1, Ordering::AcqRel);
                return Err(ParallelError::QueueSaturated {
                    queued: usize::MAX,
                    capacity: self.max_queue_depth,
                });
            };
            if next > self.max_queue_depth {
                self.backpressure_rejections.fetch_add(1, Ordering::AcqRel);
                return Err(ParallelError::QueueSaturated {
                    queued: next,
                    capacity: self.max_queue_depth,
                });
            }
            match self.inflight_tasks.compare_exchange_weak(
                current,
                next,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    return Ok(QueueSlotGuard {
                        counter: &self.inflight_tasks,
                        count,
                    });
                }
                Err(observed) => current = observed,
            }
        }
    }

    fn enforce_aggregate_budget(
        &self,
        total_work: u64,
        span_work: u64,
        total_messages: u64,
        cross_partition_effects: u64,
    ) -> Result<(), ParallelError> {
        if cross_partition_effects != 0 {
            return Err(ParallelError::BudgetExceeded(format!(
                "cross_partition_effects ({cross_partition_effects}) must be 0"
            )));
        }
        if let Some(budget) = self.plan.parallel_budget {
            let agg_mem = self
                .worker_mem_bytes
                .saturating_mul(self.effective_workers as u64);
            if agg_mem > budget.max_aggregate_memory_bytes {
                return Err(ParallelError::BudgetExceeded(format!(
                    "aggregate memory ({agg_mem}) exceeds max_aggregate_memory_bytes ({})",
                    budget.max_aggregate_memory_bytes
                )));
            }
            if total_work > budget.max_total_work {
                return Err(ParallelError::BudgetExceeded(format!(
                    "aggregate work ({total_work}) exceeds max_total_work ({})",
                    budget.max_total_work
                )));
            }
            if span_work > budget.max_span {
                return Err(ParallelError::BudgetExceeded(format!(
                    "execution span ({span_work}) exceeds max_span ({})",
                    budget.max_span
                )));
            }
            if total_messages > budget.max_total_messages {
                return Err(ParallelError::BudgetExceeded(format!(
                    "total messages ({total_messages}) exceeds max_total_messages ({})",
                    budget.max_total_messages
                )));
            }
        }
        Ok(())
    }

    /// Mode 1 (`independent`, or `serial` with 1 worker): executes a bounded batch of
    /// independent pure requests concurrently across isolated worker processes, restoring
    /// exact input index order `0..requests.len()` and aborting with zero partial outputs
    /// on any crash, cancellation, saturation, stale epoch, or aggregate budget violation.
    pub fn execute_independent_batch(
        &self,
        requests: &[PureWorkerInput],
        cancel: Option<&CancelToken>,
        faults: Option<&ParallelFaultSpec>,
    ) -> Result<(Vec<PureWorkerOutput>, ParallelRunMetrics), ParallelError> {
        if !matches!(
            self.mode,
            ExecutionPlanMode::Independent | ExecutionPlanMode::Serial
        ) {
            return Err(ParallelError::PlanVerificationFailed(format!(
                "execute_independent_batch requires 'independent' or 'serial' plan, found '{}'",
                self.mode
            )));
        }
        let _queue_guard = self.acquire_queue_slots(requests.len())?;
        if let Some(tok) = cancel
            && tok.is_cancelled()
        {
            self.cancellations.fetch_add(1, Ordering::AcqRel);
            return Err(ParallelError::Cancelled);
        }

        let t0 = Instant::now();
        let active_epoch = self.epoch_fence.current();
        let num_tasks = requests.len();
        let num_workers = self.slots.len();

        let mut outputs: Vec<Option<PureWorkerOutput>> = vec![None; num_tasks];
        let mut assignments: Vec<ChunkAssignment> = Vec::with_capacity(num_tasks);
        let mut per_worker_cpu = vec![0u64; num_workers];
        let mut per_worker_wall = vec![0u64; num_workers];
        let mut per_worker_tasks = vec![0u64; num_workers];
        let mut per_worker_work = vec![0u64; num_workers];

        if num_tasks > 0 {
            let shared_idx = AtomicU64::new(0);
            let completion_seq = AtomicU64::new(0);
            let first_err: Mutex<Option<ParallelError>> = Mutex::new(None);
            let collected: Mutex<Vec<IndependentCompletion>> =
                Mutex::new(Vec::with_capacity(num_tasks));

            thread::scope(|s| {
                for worker_slot in 0..num_workers {
                    let slot_mtx = Arc::clone(&self.slots[worker_slot]);
                    let shared_idx_ref = &shared_idx;
                    let completion_seq_ref = &completion_seq;
                    let first_err_ref = &first_err;
                    let collected_ref = &collected;
                    let cancel_ref = cancel;
                    let faults_ref = faults;
                    let fence_ref = &self.epoch_fence;
                    let crashes_ref = &self.crashes;
                    let replacements_ref = &self.replacements;
                    let cancellations_ref = &self.cancellations;
                    let stale_ref = &self.stale_epoch_rejections;

                    s.spawn(move || {
                        let mut guard = slot_mtx.lock().unwrap();
                        loop {
                            if first_err_ref.lock().unwrap().is_some() {
                                break;
                            }
                            if let Some(tok) = cancel_ref
                                && tok.is_cancelled()
                            {
                                cancellations_ref.fetch_add(1, Ordering::AcqRel);
                                let mut e = first_err_ref.lock().unwrap();
                                if e.is_none() {
                                    *e = Some(ParallelError::Cancelled);
                                }
                                break;
                            }
                            let idx = shared_idx_ref.fetch_add(1, Ordering::AcqRel) as usize;
                            if idx >= num_tasks {
                                break;
                            }

                            if let Some(f) = faults_ref {
                                if f.reverse_completion_delay_ms > 0 {
                                    let delay = (num_tasks.saturating_sub(1).saturating_sub(idx)
                                        as u64)
                                        .saturating_mul(f.reverse_completion_delay_ms);
                                    if delay > 0 {
                                        thread::sleep(Duration::from_millis(delay));
                                    }
                                }
                                if let Some(&ms) = f.per_task_delay_ms.get(&idx)
                                    && ms > 0
                                {
                                    thread::sleep(Duration::from_millis(ms));
                                }
                                if f.crash_task_index == Some(idx) {
                                    crashes_ref.fetch_add(1, Ordering::AcqRel);
                                    let replace_err = guard.crash_and_replace().err();
                                    if replace_err.is_none() {
                                        replacements_ref.fetch_add(1, Ordering::AcqRel);
                                    }
                                    let mut e = first_err_ref.lock().unwrap();
                                    if e.is_none() {
                                        let mut reason =
                                            format!("abrupt worker crash injected on task {idx}");
                                        if let Some(re) = replace_err {
                                            reason.push_str(&format!("; replacement failed: {re}"));
                                        }
                                        *e = Some(ParallelError::WorkerCrashed {
                                            worker_slot,
                                            reason,
                                        });
                                    }
                                    break;
                                }
                            }

                            let task_start = Instant::now();
                            let exec_res = guard.execute_pure(&requests[idx]);
                            let task_wall_us = task_start.elapsed().as_micros().max(1) as u64;
                            let pid = guard.pid();

                            let (out, cpu_us) = match exec_res {
                                Ok(v) => v,
                                Err(err) => {
                                    crashes_ref.fetch_add(1, Ordering::AcqRel);
                                    let replace_err = guard.crash_and_replace().err();
                                    if replace_err.is_none() {
                                        replacements_ref.fetch_add(1, Ordering::AcqRel);
                                    }
                                    let mut e = first_err_ref.lock().unwrap();
                                    if e.is_none() {
                                        let mut reason = err.to_string();
                                        if let Some(re) = replace_err {
                                            reason.push_str(&format!("; replacement failed: {re}"));
                                        }
                                        *e = Some(ParallelError::WorkerCrashed {
                                            worker_slot,
                                            reason,
                                        });
                                    }
                                    break;
                                }
                            };

                            if let Some(f) = faults_ref
                                && f.cancel_after_task_index == Some(idx)
                                && let Some(tok) = cancel_ref
                            {
                                tok.cancel();
                            }

                            let observed_epoch = if faults_ref
                                .is_some_and(|f| f.stale_epoch_task_index == Some(idx))
                            {
                                active_epoch.saturating_sub(1)
                            } else {
                                active_epoch
                            };
                            if let Err(err) = fence_ref.check(observed_epoch) {
                                stale_ref.fetch_add(1, Ordering::AcqRel);
                                let mut e = first_err_ref.lock().unwrap();
                                if e.is_none() {
                                    *e = Some(err);
                                }
                                break;
                            }

                            let comp_ord =
                                completion_seq_ref.fetch_add(1, Ordering::AcqRel) as usize;
                            collected_ref.lock().unwrap().push(IndependentCompletion {
                                task_index: idx,
                                worker_slot,
                                worker_pid: pid,
                                completion_order: comp_ord,
                                cpu_us,
                                wall_us: task_wall_us,
                                output: out,
                            });
                        }
                    });
                }
            });

            if let Some(err) = first_err.into_inner().unwrap() {
                return Err(err);
            }
            if let Some(tok) = cancel
                && tok.is_cancelled()
            {
                self.cancellations.fetch_add(1, Ordering::AcqRel);
                return Err(ParallelError::Cancelled);
            }
            if let Err(err) = self.epoch_fence.check(active_epoch) {
                self.stale_epoch_rejections.fetch_add(1, Ordering::AcqRel);
                return Err(err);
            }

            for item in collected.into_inner().unwrap() {
                let idx = item.task_index;
                let worker_slot = item.worker_slot;
                if outputs[idx].is_some() {
                    return Err(ParallelError::DuplicateChunk { chunk_index: idx });
                }
                per_worker_cpu[worker_slot] =
                    per_worker_cpu[worker_slot].saturating_add(item.cpu_us);
                per_worker_wall[worker_slot] =
                    per_worker_wall[worker_slot].saturating_add(item.wall_us);
                per_worker_tasks[worker_slot] = per_worker_tasks[worker_slot].saturating_add(1);
                per_worker_work[worker_slot] =
                    per_worker_work[worker_slot].saturating_add(item.output.work_units);
                assignments.push(ChunkAssignment {
                    chunk_index: idx,
                    range_start: idx,
                    range_end: idx + 1,
                    worker_slot,
                    worker_pid: item.worker_pid,
                    completion_order: item.completion_order,
                });
                outputs[idx] = Some(item.output);
            }
        }

        let mut ordered_outputs = Vec::with_capacity(num_tasks);
        for (idx, slot) in outputs.into_iter().enumerate() {
            let Some(out) = slot else {
                return Err(ParallelError::MissingChunk {
                    chunk_index: idx,
                    expected_chunks: num_tasks,
                });
            };
            ordered_outputs.push(out);
        }
        assignments.sort_by_key(|a| a.chunk_index);

        let total_work: u64 = per_worker_work.iter().copied().sum();
        let span_work: u64 = per_worker_work.iter().copied().max().unwrap_or(0);
        let total_messages = (num_tasks as u64).saturating_mul(2);
        self.enforce_aggregate_budget(total_work, span_work, total_messages, 0)?;

        if let Err(err) = self.epoch_fence.check(active_epoch) {
            self.stale_epoch_rejections.fetch_add(1, Ordering::AcqRel);
            return Err(err);
        }

        let mut dig = Hasher::new();
        dig.update_domain("wrela.parallel.ordered_gather");
        for out in &ordered_outputs {
            dig.update(&(out.status as i64).to_le_bytes());
            dig.update_len_prefixed(&out.bytes);
        }
        let metrics = ParallelRunMetrics {
            mode: self.mode,
            execution_plan_id: self.plan.execution_plan_id(),
            target_id: self.target.target_id(),
            isa_profile: self.target.isa_profile.clone(),
            requested_workers: self.requested_workers,
            effective_workers: self.effective_workers,
            active_workers: per_worker_tasks.iter().filter(|&&c| c > 0).count() as u32,
            worker_pids: self.worker_pids(),
            per_worker_guest_cpu_us: per_worker_cpu,
            per_worker_wall_us: per_worker_wall,
            per_worker_tasks,
            wall_time_us: t0.elapsed().as_micros().max(1) as u64,
            aggregate_work_units: total_work,
            span_work_units: span_work,
            aggregate_memory_bytes: self
                .worker_mem_bytes
                .saturating_mul(self.effective_workers as u64),
            total_messages,
            cross_partition_effects: 0,
            chunk_assignments: assignments,
            ordered_gather_digest: dig.finalize(),
            max_queue_depth: num_tasks,
            backpressure_rejections: self.backpressure_rejections.load(Ordering::Acquire),
            cancellations: self.cancellations.load(Ordering::Acquire),
            worker_crashes: self.crashes.load(Ordering::Acquire),
            worker_replacements: self.replacements.load(Ordering::Acquire),
            stale_epoch_rejections: self.stale_epoch_rejections.load(Ordering::Acquire),
        };
        Ok((ordered_outputs, metrics))
    }

    /// Mode 3 (`split_join`, or `serial` with 1 worker): deterministically splits one
    /// logical request of `total_items` into balanced disjoint ranges across `1..=W`
    /// isolated workers, checks exact coverage + epoch + missing/duplicate/corrupt chunk
    /// invariants, enforces aggregate work/span/memory/message ceilings, and performs
    /// deterministic ordered gather in exact chunk-index order `0..num_chunks` BEFORE
    /// invoking `join_ordered`.
    pub fn execute_split_join<BuildChunk, JoinFn, R>(
        &self,
        total_items: usize,
        custom_ranges: Option<&[ChunkRange]>,
        build_chunk_input: BuildChunk,
        join_ordered: JoinFn,
        cancel: Option<&CancelToken>,
        faults: Option<&ParallelFaultSpec>,
    ) -> Result<(R, ParallelRunMetrics), ParallelError>
    where
        BuildChunk: Fn(ChunkRange) -> PureWorkerInput + Sync,
        JoinFn: FnOnce(&[ChunkRange], &[PureWorkerOutput]) -> Result<R, ParallelError>,
    {
        if !matches!(
            self.mode,
            ExecutionPlanMode::SplitJoin | ExecutionPlanMode::Serial
        ) {
            return Err(ParallelError::PlanVerificationFailed(format!(
                "execute_split_join requires 'split_join' or 'serial' plan, found '{}'",
                self.mode
            )));
        }
        if let Some(tok) = cancel
            && tok.is_cancelled()
        {
            self.cancellations.fetch_add(1, Ordering::AcqRel);
            return Err(ParallelError::Cancelled);
        }

        let ranges = match custom_ranges {
            Some(r) => r.to_vec(),
            None => split_balanced_ranges(total_items, self.slots.len()),
        };
        validate_chunk_coverage(total_items, &ranges)?;

        let _queue_guard = self.acquire_queue_slots(ranges.len())?;

        let t0 = Instant::now();
        let active_epoch = self.epoch_fence.current();
        let num_chunks = ranges.len();
        let num_workers = self.slots.len();

        let mut per_worker_cpu = vec![0u64; num_workers];
        let mut per_worker_wall = vec![0u64; num_workers];
        let mut per_worker_tasks = vec![0u64; num_workers];
        let mut per_worker_work = vec![0u64; num_workers];
        let mut assignments = Vec::with_capacity(num_chunks);

        let chunk_inputs: Vec<PureWorkerInput> =
            ranges.iter().copied().map(&build_chunk_input).collect();

        let mut raw_completions: Vec<SplitJoinCompletion> = Vec::with_capacity(num_chunks);

        if num_chunks > 0 {
            let next_chunk = AtomicU64::new(0);
            let completion_seq = AtomicU64::new(0);
            let first_err: Mutex<Option<ParallelError>> = Mutex::new(None);
            let collected: Mutex<Vec<SplitJoinCompletion>> =
                Mutex::new(Vec::with_capacity(num_chunks));

            thread::scope(|s| {
                for worker_slot in 0..num_workers {
                    let slot_mtx = Arc::clone(&self.slots[worker_slot]);
                    let next_chunk_ref = &next_chunk;
                    let completion_seq_ref = &completion_seq;
                    let first_err_ref = &first_err;
                    let collected_ref = &collected;
                    let ranges_ref = &ranges;
                    let inputs_ref = &chunk_inputs;
                    let cancel_ref = cancel;
                    let faults_ref = faults;
                    let fence_ref = &self.epoch_fence;
                    let crashes_ref = &self.crashes;
                    let replacements_ref = &self.replacements;
                    let cancellations_ref = &self.cancellations;
                    let stale_ref = &self.stale_epoch_rejections;

                    s.spawn(move || {
                        let mut guard = slot_mtx.lock().unwrap();
                        loop {
                            if first_err_ref.lock().unwrap().is_some() {
                                break;
                            }
                            if let Some(tok) = cancel_ref
                                && tok.is_cancelled()
                            {
                                cancellations_ref.fetch_add(1, Ordering::AcqRel);
                                let mut e = first_err_ref.lock().unwrap();
                                if e.is_none() {
                                    *e = Some(ParallelError::Cancelled);
                                }
                                break;
                            }
                            let cidx = next_chunk_ref.fetch_add(1, Ordering::AcqRel) as usize;
                            if cidx >= num_chunks {
                                break;
                            }
                            let range = ranges_ref[cidx];

                            if let Some(f) = faults_ref {
                                if f.reverse_completion_delay_ms > 0 {
                                    // Deliberately delay lower-index chunks so higher-index chunks
                                    // finish FIRST, proving ordered gather never depends on
                                    // completion order!
                                    let delay = (num_chunks.saturating_sub(1).saturating_sub(cidx)
                                        as u64)
                                        .saturating_mul(f.reverse_completion_delay_ms);
                                    if delay > 0 {
                                        thread::sleep(Duration::from_millis(delay));
                                    }
                                }
                                if let Some(&ms) = f.per_task_delay_ms.get(&cidx)
                                    && ms > 0
                                {
                                    thread::sleep(Duration::from_millis(ms));
                                }
                                if f.crash_task_index == Some(cidx) {
                                    crashes_ref.fetch_add(1, Ordering::AcqRel);
                                    let replace_err = guard.crash_and_replace().err();
                                    if replace_err.is_none() {
                                        replacements_ref.fetch_add(1, Ordering::AcqRel);
                                    }
                                    let mut e = first_err_ref.lock().unwrap();
                                    if e.is_none() {
                                        let mut reason =
                                            format!("abrupt worker crash injected on chunk {cidx}");
                                        if let Some(re) = replace_err {
                                            reason.push_str(&format!("; replacement failed: {re}"));
                                        }
                                        *e = Some(ParallelError::WorkerCrashed {
                                            worker_slot,
                                            reason,
                                        });
                                    }
                                    break;
                                }
                            }

                            let chunk_start = Instant::now();
                            let exec_res = guard.execute_pure(&inputs_ref[cidx]);
                            let chunk_wall_us = chunk_start.elapsed().as_micros().max(1) as u64;
                            let pid = guard.pid();

                            let (out, cpu_us) = match exec_res {
                                Ok(v) => v,
                                Err(err) => {
                                    crashes_ref.fetch_add(1, Ordering::AcqRel);
                                    let replace_err = guard.crash_and_replace().err();
                                    if replace_err.is_none() {
                                        replacements_ref.fetch_add(1, Ordering::AcqRel);
                                    }
                                    let mut e = first_err_ref.lock().unwrap();
                                    if e.is_none() {
                                        let mut reason = err.to_string();
                                        if let Some(re) = replace_err {
                                            reason.push_str(&format!("; replacement failed: {re}"));
                                        }
                                        *e = Some(ParallelError::WorkerCrashed {
                                            worker_slot,
                                            reason,
                                        });
                                    }
                                    break;
                                }
                            };

                            if let Some(f) = faults_ref
                                && f.cancel_after_task_index == Some(cidx)
                                && let Some(tok) = cancel_ref
                            {
                                tok.cancel();
                            }

                            let observed_epoch = if faults_ref
                                .is_some_and(|f| f.stale_epoch_task_index == Some(cidx))
                            {
                                active_epoch.saturating_sub(1)
                            } else {
                                active_epoch
                            };
                            if let Err(err) = fence_ref.check(observed_epoch) {
                                stale_ref.fetch_add(1, Ordering::AcqRel);
                                let mut e = first_err_ref.lock().unwrap();
                                if e.is_none() {
                                    *e = Some(err);
                                }
                                break;
                            }

                            let comp_ord =
                                completion_seq_ref.fetch_add(1, Ordering::AcqRel) as usize;
                            let mut guard_col = collected_ref.lock().unwrap();
                            if faults_ref.is_some_and(|f| f.drop_chunk_index == Some(cidx)) {
                                // Simulate dropped chunk completion -> MUST be rejected before gather!
                                continue;
                            }
                            let reported_idx = if faults_ref
                                .is_some_and(|f| f.corrupt_chunk_index == Some(cidx))
                            {
                                num_chunks + 7
                            } else {
                                cidx
                            };
                            guard_col.push(SplitJoinCompletion {
                                reported_idx,
                                range,
                                worker_slot,
                                worker_pid: pid,
                                completion_order: comp_ord,
                                cpu_us,
                                wall_us: chunk_wall_us,
                                output: out.clone(),
                            });
                            if faults_ref.is_some_and(|f| f.duplicate_chunk_index == Some(cidx)) {
                                guard_col.push(SplitJoinCompletion {
                                    reported_idx,
                                    range,
                                    worker_slot,
                                    worker_pid: pid,
                                    completion_order: comp_ord + 1,
                                    cpu_us,
                                    wall_us: chunk_wall_us,
                                    output: out,
                                });
                            }
                        }
                    });
                }
            });

            if let Some(err) = first_err.into_inner().unwrap() {
                return Err(err);
            }
            if let Some(tok) = cancel
                && tok.is_cancelled()
            {
                self.cancellations.fetch_add(1, Ordering::AcqRel);
                return Err(ParallelError::Cancelled);
            }
            if let Err(err) = self.epoch_fence.check(active_epoch) {
                self.stale_epoch_rejections.fetch_add(1, Ordering::AcqRel);
                return Err(err);
            }
            raw_completions = collected.into_inner().unwrap();
        }

        // Ordered gather validation: reject out-of-range, duplicate, or missing chunks BEFORE join!
        let mut by_index: Vec<Option<PureWorkerOutput>> = vec![None; num_chunks];
        for item in raw_completions {
            let reported_idx = item.reported_idx;
            let worker_slot = item.worker_slot;
            if reported_idx >= num_chunks {
                return Err(ParallelError::ReorderedChunkContractViolation(format!(
                    "chunk completion reported invalid index {reported_idx} (expected 0..{num_chunks})"
                )));
            }
            if by_index[reported_idx].is_some() {
                return Err(ParallelError::DuplicateChunk {
                    chunk_index: reported_idx,
                });
            }
            if item.output.status != 0 {
                return Err(ParallelError::ExecutionFailed(format!(
                    "chunk {reported_idx} returned non-zero status {}",
                    item.output.status
                )));
            }
            per_worker_cpu[worker_slot] = per_worker_cpu[worker_slot].saturating_add(item.cpu_us);
            per_worker_wall[worker_slot] =
                per_worker_wall[worker_slot].saturating_add(item.wall_us);
            per_worker_tasks[worker_slot] = per_worker_tasks[worker_slot].saturating_add(1);
            per_worker_work[worker_slot] =
                per_worker_work[worker_slot].saturating_add(item.output.work_units);
            assignments.push(ChunkAssignment {
                chunk_index: reported_idx,
                range_start: item.range.start,
                range_end: item.range.end,
                worker_slot,
                worker_pid: item.worker_pid,
                completion_order: item.completion_order,
            });
            by_index[reported_idx] = Some(item.output);
        }

        let mut ordered_chunks = Vec::with_capacity(num_chunks);
        for (idx, item) in by_index.into_iter().enumerate() {
            let Some(out) = item else {
                return Err(ParallelError::MissingChunk {
                    chunk_index: idx,
                    expected_chunks: num_chunks,
                });
            };
            ordered_chunks.push(out);
        }
        assignments.sort_by_key(|a| a.chunk_index);

        let total_work: u64 = per_worker_work.iter().copied().sum();
        let span_work: u64 = per_worker_work.iter().copied().max().unwrap_or(0);
        // 2 messages per chunk (dispatch + reply) plus 1 join commit message if non-empty.
        let total_messages = (num_chunks as u64).saturating_mul(2);
        self.enforce_aggregate_budget(total_work, span_work, total_messages, 0)?;

        let mut dig = Hasher::new();
        dig.update_domain("wrela.parallel.split_join_gather");
        dig.update(&(total_items as u64).to_le_bytes());
        for (range, out) in ranges.iter().zip(ordered_chunks.iter()) {
            dig.update(&(range.chunk_index as u64).to_le_bytes());
            dig.update(&(range.start as u64).to_le_bytes());
            dig.update(&(range.end as u64).to_le_bytes());
            dig.update_len_prefixed(&out.bytes);
        }

        if let Err(err) = self.epoch_fence.check(active_epoch) {
            self.stale_epoch_rejections.fetch_add(1, Ordering::AcqRel);
            return Err(err);
        }

        let joined = join_ordered(&ranges, &ordered_chunks)?;
        let metrics = ParallelRunMetrics {
            mode: self.mode,
            execution_plan_id: self.plan.execution_plan_id(),
            target_id: self.target.target_id(),
            isa_profile: self.target.isa_profile.clone(),
            requested_workers: self.requested_workers,
            effective_workers: self.effective_workers,
            active_workers: per_worker_tasks.iter().filter(|&&c| c > 0).count() as u32,
            worker_pids: self.worker_pids(),
            per_worker_guest_cpu_us: per_worker_cpu,
            per_worker_wall_us: per_worker_wall,
            per_worker_tasks,
            wall_time_us: t0.elapsed().as_micros().max(1) as u64,
            aggregate_work_units: total_work,
            span_work_units: span_work,
            aggregate_memory_bytes: self
                .worker_mem_bytes
                .saturating_mul(self.effective_workers as u64),
            total_messages,
            cross_partition_effects: 0,
            chunk_assignments: assignments,
            ordered_gather_digest: dig.finalize(),
            max_queue_depth: num_chunks,
            backpressure_rejections: self.backpressure_rejections.load(Ordering::Acquire),
            cancellations: self.cancellations.load(Ordering::Acquire),
            worker_crashes: self.crashes.load(Ordering::Acquire),
            worker_replacements: self.replacements.load(Ordering::Acquire),
            stale_epoch_rejections: self.stale_epoch_rejections.load(Ordering::Acquire),
        };
        Ok((joined, metrics))
    }
}

/// Request routed to one authoritative partition owner in Mode 2 (`partitioned`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartitionedRequest {
    pub request_id: u64,
    pub partition_key: u64,
    pub cmd: u64,
    pub args: [u64; 3],
    /// Expected epoch fence (must match the owner's active epoch).
    pub expected_epoch: u64,
    /// Optional target partition asserted for effect isolation; if `Some(p)` where
    /// `p != owner_partition(partition_key)`, rejected fail-closed as cross-partition effect!
    pub effect_target_partition: Option<usize>,
}

/// Committed reply from one authoritative partition owner in Mode 2 (`partitioned`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartitionedReply {
    pub request_id: u64,
    pub partition_key: u64,
    pub owner_slot: usize,
    pub owner_pid: u32,
    pub key_seq: u64,
    pub status: u64,
    pub reply: u64,
    pub post_public_state: Vec<u64>,
    pub effects: Vec<EffectRecord>,
}

struct OwnerPartitionState {
    backend: WorkerSlotBackend,
    key_states: BTreeMap<u64, ZeroizingWords>,
    key_seqs: BTreeMap<u64, u64>,
    committed_effects: Vec<(u64, u64, EffectRecord)>,
    cpu_us: u64,
    wall_us: u64,
    tasks: u64,
    work_units: u64,
}

/// Mode 2 (`partitioned`): Authoritative keyed-owner pool where disjoint partition keys
/// execute concurrently on isolated OS workers, while contended updates to the SAME key
/// remain strictly serialized on their authoritative owner with epoch fencing, secret
/// masking, and fail-closed cross-partition effect rejection.
pub struct PartitionedServicePool {
    plan: ExecutionPlanDescriptor,
    mode: ExecutionPlanMode,
    target: TargetDescriptor,
    worker_mem_bytes: u64,
    requested_workers: u32,
    effective_workers: u32,
    max_queue_depth: usize,
    default_init_state: ZeroizingWords,
    secret_word_indices: BTreeSet<usize>,
    max_effects: usize,
    epoch_fence: EpochFence,
    owners: Vec<Arc<Mutex<OwnerPartitionState>>>,
    active_inflight: Arc<(Mutex<usize>, Condvar)>,
    crashes: AtomicU64,
    replacements: AtomicU64,
    backpressure_rejections: AtomicU64,
    cancellations: AtomicU64,
    stale_epoch_rejections: AtomicU64,
    cross_partition_rejections: AtomicU64,
}

impl PartitionedServicePool {
    #[allow(clippy::too_many_arguments)]
    pub fn load_verified(
        plan: ExecutionPlanDescriptor,
        root_receipt_id: Option<Digest>,
        target: TargetDescriptor,
        default_init_state: Vec<u64>,
        secret_word_indices: BTreeSet<usize>,
        max_effects: usize,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        config: ParallelPoolConfig,
    ) -> Result<Self, ParallelError> {
        let mode = plan
            .validate_checked(target.target_id(), plan.artifact_digest, &target)
            .map_err(ParallelError::PlanVerificationFailed)?;
        if !matches!(
            mode,
            ExecutionPlanMode::Partitioned | ExecutionPlanMode::Serial
        ) {
            return Err(ParallelError::PlanVerificationFailed(format!(
                "PartitionedServicePool requires 'partitioned' or 'serial' plan, found '{mode}'"
            )));
        }

        // Reuse IsolatedWorkerPool's full DAG + capability verification and isolated slot spawning.
        let base_pool = IsolatedWorkerPool::load_verified(
            plan.clone(),
            root_receipt_id,
            target.clone(),
            cas,
            kernel_id,
            config,
        )?;
        let worker_mem_bytes = base_pool.worker_mem_bytes;
        let requested_workers = base_pool.requested_workers;
        let effective_workers = base_pool.effective_workers;
        let max_queue_depth = base_pool.max_queue_depth;
        let mut owners = Vec::with_capacity(base_pool.slots.len());
        for slot_arc in base_pool.slots {
            let backend = Arc::try_unwrap(slot_arc)
                .map_err(|_| ParallelError::ExecutionFailed("worker slot still borrowed".into()))?
                .into_inner()
                .unwrap();
            owners.push(Arc::new(Mutex::new(OwnerPartitionState {
                backend,
                key_states: BTreeMap::new(),
                key_seqs: BTreeMap::new(),
                committed_effects: Vec::new(),
                cpu_us: 0,
                wall_us: 0,
                tasks: 0,
                work_units: 0,
            })));
        }

        Ok(Self {
            plan,
            mode,
            target,
            worker_mem_bytes,
            requested_workers,
            effective_workers,
            max_queue_depth,
            default_init_state: ZeroizingWords::from_vec(default_init_state),
            secret_word_indices,
            max_effects,
            epoch_fence: EpochFence::new(1),
            owners,
            active_inflight: Arc::new((Mutex::new(0), Condvar::new())),
            crashes: AtomicU64::new(0),
            replacements: AtomicU64::new(0),
            backpressure_rejections: AtomicU64::new(0),
            cancellations: AtomicU64::new(0),
            stale_epoch_rejections: AtomicU64::new(0),
            cross_partition_rejections: AtomicU64::new(0),
        })
    }

    pub fn effective_workers(&self) -> u32 {
        self.effective_workers
    }

    pub fn epoch_fence(&self) -> &EpochFence {
        &self.epoch_fence
    }

    pub fn owner_for_key(&self, partition_key: u64) -> usize {
        (partition_key as usize) % self.owners.len()
    }

    pub fn cross_partition_rejections(&self) -> u64 {
        self.cross_partition_rejections.load(Ordering::Acquire)
    }

    fn enforce_aggregate_budget(
        &self,
        total_work: u64,
        span_work: u64,
        total_messages: u64,
    ) -> Result<(), ParallelError> {
        if let Some(budget) = self.plan.parallel_budget {
            let agg_mem = self
                .worker_mem_bytes
                .saturating_mul(self.effective_workers as u64);
            if agg_mem > budget.max_aggregate_memory_bytes
                || total_work > budget.max_total_work
                || span_work > budget.max_span
                || total_messages > budget.max_total_messages
            {
                return Err(ParallelError::BudgetExceeded(format!(
                    "partitioned aggregate usage (work={total_work}, span={span_work}, mem={agg_mem}, msgs={total_messages}) exceeded plan budget"
                )));
            }
        }
        Ok(())
    }

    fn scrub_public_state(&self, full_state: &[u64]) -> Vec<u64> {
        full_state
            .iter()
            .enumerate()
            .map(|(i, &w)| {
                if self.secret_word_indices.contains(&i) {
                    0
                } else {
                    w
                }
            })
            .collect()
    }

    /// Executes a single partitioned service request on its authoritative owner.
    /// Contended requests for the same key acquire the same owner mutex (strictly serialized);
    /// requests for keys owned by distinct slots run concurrently on distinct isolated workers.
    pub fn process_request(
        &self,
        req: &PartitionedRequest,
        cancel: Option<&CancelToken>,
        inject_crash: bool,
    ) -> Result<PartitionedReply, ParallelError> {
        self.enforce_aggregate_budget(1, 1, 2)?;
        self.process_request_inner(req, cancel, inject_crash)
            .map(|(reply, _, _)| reply)
    }

    fn process_request_inner(
        &self,
        req: &PartitionedRequest,
        cancel: Option<&CancelToken>,
        inject_crash: bool,
    ) -> Result<(PartitionedReply, u64, u64), ParallelError> {
        if let Some(tok) = cancel
            && tok.is_cancelled()
        {
            self.cancellations.fetch_add(1, Ordering::AcqRel);
            return Err(ParallelError::Cancelled);
        }
        if let Err(err) = self.epoch_fence.check(req.expected_epoch) {
            self.stale_epoch_rejections.fetch_add(1, Ordering::AcqRel);
            return Err(err);
        }

        // Bounded queue admission check.
        {
            let (lock, _) = &*self.active_inflight;
            let mut n = lock.lock().unwrap();
            if *n >= self.max_queue_depth {
                self.backpressure_rejections.fetch_add(1, Ordering::AcqRel);
                return Err(ParallelError::QueueSaturated {
                    queued: *n + 1,
                    capacity: self.max_queue_depth,
                });
            }
            *n += 1;
        }
        struct InflightGuard(Arc<(Mutex<usize>, Condvar)>);
        impl Drop for InflightGuard {
            fn drop(&mut self) {
                let (lock, cv) = &*self.0;
                let mut n = lock.lock().unwrap();
                *n = n.saturating_sub(1);
                cv.notify_all();
            }
        }
        let _inflight = InflightGuard(Arc::clone(&self.active_inflight));

        let owner_slot = self.owner_for_key(req.partition_key);
        if let Some(target_part) = req.effect_target_partition
            && target_part != owner_slot
        {
            self.cross_partition_rejections
                .fetch_add(1, Ordering::AcqRel);
            return Err(ParallelError::CrossPartitionEffectForbidden {
                key: req.partition_key,
                owner_partition: owner_slot,
                target_partition: target_part,
            });
        }

        let mut owner = self.owners[owner_slot].lock().unwrap();
        // Re-check epoch and cancellation AFTER acquiring the owner lock.
        if let Some(tok) = cancel
            && tok.is_cancelled()
        {
            self.cancellations.fetch_add(1, Ordering::AcqRel);
            return Err(ParallelError::Cancelled);
        }
        if let Err(err) = self.epoch_fence.check(req.expected_epoch) {
            self.stale_epoch_rejections.fetch_add(1, Ordering::AcqRel);
            return Err(err);
        }

        if inject_crash {
            self.crashes.fetch_add(1, Ordering::AcqRel);
            let replace_err = owner.backend.crash_and_replace().err();
            if replace_err.is_none() {
                self.replacements.fetch_add(1, Ordering::AcqRel);
            }
            let mut reason = format!(
                "abrupt owner crash injected on partitioned request {}",
                req.request_id
            );
            if let Some(re) = replace_err {
                reason.push_str(&format!("; replacement failed: {re}"));
            }
            return Err(ParallelError::WorkerCrashed {
                worker_slot: owner_slot,
                reason,
            });
        }

        let pre_state: ZeroizingWords = owner
            .key_states
            .get(&req.partition_key)
            .cloned()
            .unwrap_or_else(|| self.default_init_state.clone());

        let t0 = Instant::now();
        let step_res = owner.backend.execute_machine_step(
            pre_state.as_slice(),
            req.cmd,
            req.args,
            self.max_effects,
        );
        let wall_us = t0.elapsed().as_micros().max(1) as u64;
        let pid = owner.backend.pid();

        let (step, cpu_us) = match step_res {
            Ok(v) => v,
            Err(err) => {
                self.crashes.fetch_add(1, Ordering::AcqRel);
                let replace_err = owner.backend.crash_and_replace().err();
                if replace_err.is_none() {
                    self.replacements.fetch_add(1, Ordering::AcqRel);
                }
                let mut reason = err.to_string();
                if let Some(re) = replace_err {
                    reason.push_str(&format!("; replacement failed: {re}"));
                }
                return Err(ParallelError::WorkerCrashed {
                    worker_slot: owner_slot,
                    reason,
                });
            }
        };

        // Re-check epoch right before durable commit!
        if let Err(err) = self.epoch_fence.check(req.expected_epoch) {
            self.stale_epoch_rejections.fetch_add(1, Ordering::AcqRel);
            return Err(err);
        }

        owner.cpu_us = owner.cpu_us.saturating_add(cpu_us);
        owner.wall_us = owner.wall_us.saturating_add(wall_us);
        owner.tasks = owner.tasks.saturating_add(1);
        owner.work_units = owner.work_units.saturating_add(1);

        if step.status != 0 {
            let cur_seq = *owner.key_seqs.get(&req.partition_key).unwrap_or(&0);
            return Ok((
                PartitionedReply {
                    request_id: req.request_id,
                    partition_key: req.partition_key,
                    owner_slot,
                    owner_pid: pid,
                    key_seq: cur_seq,
                    status: step.status,
                    reply: 0,
                    post_public_state: self.scrub_public_state(pre_state.as_slice()),
                    effects: Vec::new(),
                },
                cpu_us,
                wall_us,
            ));
        }

        let next_seq = owner.key_seqs.get(&req.partition_key).copied().unwrap_or(0) + 1;
        let public_post = self.scrub_public_state(&step.post_state_words);
        if let Some(mut old_state) = owner.key_states.insert(
            req.partition_key,
            ZeroizingWords::from_vec(step.post_state_words.clone()),
        ) {
            zeroize_u64s(&mut old_state.0);
            drop(old_state);
        }
        owner.key_seqs.insert(req.partition_key, next_seq);
        for eff in &step.effects {
            owner
                .committed_effects
                .push((req.partition_key, next_seq, *eff));
        }

        Ok((
            PartitionedReply {
                request_id: req.request_id,
                partition_key: req.partition_key,
                owner_slot,
                owner_pid: pid,
                key_seq: next_seq,
                status: 0,
                reply: step.reply,
                post_public_state: public_post,
                effects: step.effects.clone(),
            },
            cpu_us,
            wall_us,
        ))
    }

    /// Executes a batch of partitioned requests concurrently across owner threads,
    /// preserving per-key order for all requests sharing a key while executing disjoint
    /// keys in parallel across isolated owner processes!
    ///
    /// Atomically pre-validates cancellation, epochs, cross-partition isolation, and
    /// per-batch aggregate work/span/memory/message budgets BEFORE spawning any owner
    /// thread or mutating any owner state.
    pub fn execute_partitioned_batch(
        &self,
        requests: &[PartitionedRequest],
        cancel: Option<&CancelToken>,
        faults: Option<&ParallelFaultSpec>,
    ) -> Result<(Vec<PartitionedReply>, ParallelRunMetrics), ParallelError> {
        if requests.len() > self.max_queue_depth {
            self.backpressure_rejections.fetch_add(1, Ordering::AcqRel);
            return Err(ParallelError::QueueSaturated {
                queued: requests.len(),
                capacity: self.max_queue_depth,
            });
        }
        if let Some(tok) = cancel
            && tok.is_cancelled()
        {
            self.cancellations.fetch_add(1, Ordering::AcqRel);
            return Err(ParallelError::Cancelled);
        }

        let t0 = Instant::now();
        let num_owners = self.owners.len();

        // Pre-validate EVERY request (epoch, cross-partition isolation) and group by owner slot
        // BEFORE spawning any thread or mutating any owner state!
        let mut by_owner: Vec<Vec<(usize, &PartitionedRequest)>> = vec![Vec::new(); num_owners];
        for (idx, req) in requests.iter().enumerate() {
            if let Err(err) = self.epoch_fence.check(req.expected_epoch) {
                self.stale_epoch_rejections.fetch_add(1, Ordering::AcqRel);
                return Err(err);
            }
            let slot = self.owner_for_key(req.partition_key);
            if let Some(target_part) = req.effect_target_partition
                && target_part != slot
            {
                self.cross_partition_rejections
                    .fetch_add(1, Ordering::AcqRel);
                return Err(ParallelError::CrossPartitionEffectForbidden {
                    key: req.partition_key,
                    owner_partition: slot,
                    target_partition: target_part,
                });
            }
            by_owner[slot].push((idx, req));
        }

        // Pre-validate per-batch aggregate budget BEFORE executing or mutating any owner state!
        let expected_batch_work = requests.len() as u64;
        let expected_batch_span = by_owner.iter().map(|q| q.len() as u64).max().unwrap_or(0);
        let expected_batch_messages = (requests.len() as u64).saturating_mul(2);
        self.enforce_aggregate_budget(
            expected_batch_work,
            expected_batch_span,
            expected_batch_messages,
        )?;

        let completion_seq = AtomicU64::new(0);
        let first_err: Mutex<Option<ParallelError>> = Mutex::new(None);
        let collected: Mutex<Vec<PartitionedCompletion>> =
            Mutex::new(Vec::with_capacity(requests.len()));

        thread::scope(|s| {
            for owner_queue in by_owner {
                if owner_queue.is_empty() {
                    continue;
                }
                let completion_seq_ref = &completion_seq;
                let first_err_ref = &first_err;
                let collected_ref = &collected;
                s.spawn(move || {
                    for (idx, req) in owner_queue {
                        if first_err_ref.lock().unwrap().is_some() {
                            break;
                        }
                        if let Some(f) = faults
                            && let Some(&ms) = f.per_task_delay_ms.get(&idx)
                            && ms > 0
                        {
                            thread::sleep(Duration::from_millis(ms));
                        }
                        let inject_crash = faults.is_some_and(|f| f.crash_task_index == Some(idx));
                        match self.process_request_inner(req, cancel, inject_crash) {
                            Ok((reply, cpu_us, wall_us)) => {
                                let ord =
                                    completion_seq_ref.fetch_add(1, Ordering::AcqRel) as usize;
                                collected_ref.lock().unwrap().push(PartitionedCompletion {
                                    idx,
                                    comp_ord: ord,
                                    cpu_us,
                                    wall_us,
                                    reply,
                                });
                            }
                            Err(err) => {
                                let mut e = first_err_ref.lock().unwrap();
                                if e.is_none() {
                                    *e = Some(err);
                                }
                                break;
                            }
                        }
                    }
                });
            }
        });

        if let Some(err) = first_err.into_inner().unwrap() {
            return Err(err);
        }

        let mut ordered: Vec<Option<PartitionedReply>> = vec![None; requests.len()];
        let mut assignments = Vec::with_capacity(requests.len());
        let mut per_worker_cpu = vec![0u64; num_owners];
        let mut per_worker_wall = vec![0u64; num_owners];
        let mut per_worker_tasks = vec![0u64; num_owners];
        let mut per_worker_work = vec![0u64; num_owners];

        for item in collected.into_inner().unwrap() {
            let slot = item.reply.owner_slot;
            per_worker_cpu[slot] = per_worker_cpu[slot].saturating_add(item.cpu_us);
            per_worker_wall[slot] = per_worker_wall[slot].saturating_add(item.wall_us);
            per_worker_tasks[slot] = per_worker_tasks[slot].saturating_add(1);
            per_worker_work[slot] = per_worker_work[slot].saturating_add(1);
            assignments.push(ChunkAssignment {
                chunk_index: item.idx,
                range_start: item.idx,
                range_end: item.idx + 1,
                worker_slot: slot,
                worker_pid: item.reply.owner_pid,
                completion_order: item.comp_ord,
            });
            ordered[item.idx] = Some(item.reply);
        }
        assignments.sort_by_key(|a| a.chunk_index);

        let mut replies = Vec::with_capacity(requests.len());
        for (idx, slot) in ordered.into_iter().enumerate() {
            replies.push(slot.ok_or(ParallelError::MissingChunk {
                chunk_index: idx,
                expected_chunks: requests.len(),
            })?);
        }

        let worker_pids: Vec<u32> = self
            .owners
            .iter()
            .map(|owner_mtx| owner_mtx.lock().unwrap().backend.pid())
            .collect();

        let total_work: u64 = per_worker_work.iter().copied().sum();
        let span_work: u64 = per_worker_work.iter().copied().max().unwrap_or(0);
        let total_messages = (requests.len() as u64).saturating_mul(2);
        self.enforce_aggregate_budget(total_work, span_work, total_messages)?;

        let mut dig = Hasher::new();
        dig.update_domain("wrela.parallel.partitioned_projection");
        for r in &replies {
            dig.update(&r.request_id.to_le_bytes());
            dig.update(&r.partition_key.to_le_bytes());
            dig.update(&r.key_seq.to_le_bytes());
            dig.update(&r.status.to_le_bytes());
            dig.update(&r.reply.to_le_bytes());
            for &w in &r.post_public_state {
                dig.update(&w.to_le_bytes());
            }
        }

        let metrics = ParallelRunMetrics {
            mode: self.mode,
            execution_plan_id: self.plan.execution_plan_id(),
            target_id: self.target.target_id(),
            isa_profile: self.target.isa_profile.clone(),
            requested_workers: self.requested_workers,
            effective_workers: self.effective_workers,
            active_workers: per_worker_tasks.iter().filter(|&&c| c > 0).count() as u32,
            worker_pids,
            per_worker_guest_cpu_us: per_worker_cpu,
            per_worker_wall_us: per_worker_wall,
            per_worker_tasks,
            wall_time_us: t0.elapsed().as_micros().max(1) as u64,
            aggregate_work_units: total_work,
            span_work_units: span_work,
            aggregate_memory_bytes: self
                .worker_mem_bytes
                .saturating_mul(self.effective_workers as u64),
            total_messages,
            cross_partition_effects: 0,
            chunk_assignments: assignments,
            ordered_gather_digest: dig.finalize(),
            max_queue_depth: requests.len(),
            backpressure_rejections: self.backpressure_rejections.load(Ordering::Acquire),
            cancellations: self.cancellations.load(Ordering::Acquire),
            worker_crashes: self.crashes.load(Ordering::Acquire),
            worker_replacements: self.replacements.load(Ordering::Acquire),
            stale_epoch_rejections: self.stale_epoch_rejections.load(Ordering::Acquire),
        };
        Ok((replies, metrics))
    }

    /// Returns the public (secret-scrubbed) durable state map across ALL partition keys.
    pub fn snapshot_public_key_states(&self) -> BTreeMap<u64, (u64, Vec<u64>)> {
        let mut out = BTreeMap::new();
        for owner_mtx in &self.owners {
            let g = owner_mtx.lock().unwrap();
            for (&k, st) in &g.key_states {
                let seq = g.key_seqs.get(&k).copied().unwrap_or(0);
                out.insert(k, (seq, self.scrub_public_state(st.as_slice())));
            }
        }
        out
    }

    /// Returns all committed effects indexed by `(partition_key, key_seq)`.
    pub fn snapshot_committed_effects(&self) -> BTreeMap<(u64, u64), Vec<EffectRecord>> {
        let mut out: BTreeMap<(u64, u64), Vec<EffectRecord>> = BTreeMap::new();
        for owner_mtx in &self.owners {
            let g = owner_mtx.lock().unwrap();
            for &(k, seq, eff) in &g.committed_effects {
                out.entry((k, seq)).or_default().push(eff);
            }
        }
        out
    }
}

/// Canonical pure-frame encoder for `dot_product_u16_{scalar,simd}.wasm`.
pub fn encode_dot_u16_wasm_frame(a: &[u16], b: &[u16]) -> Result<Vec<u8>, ParallelError> {
    if a.len() != b.len() {
        return Err(ParallelError::ExecutionFailed(format!(
            "dot_product_u16 length mismatch: {} != {}",
            a.len(),
            b.len()
        )));
    }
    let n = u32::try_from(a.len())
        .map_err(|_| ParallelError::ExecutionFailed("dot_product_u16 length overflow".into()))?;
    let mut out = Vec::with_capacity(8 + a.len() * 4);
    out.extend_from_slice(&n.to_le_bytes());
    for &x in a {
        out.extend_from_slice(&x.to_le_bytes());
    }
    out.extend_from_slice(&n.to_le_bytes());
    for &y in b {
        out.extend_from_slice(&y.to_le_bytes());
    }
    Ok(out)
}

/// Canonical pure-frame encoder for `feature_mask_batch_u32_{scalar,simd}.wasm`.
pub fn encode_feature_mask_wasm_frame(req: &[u32], avail: u32) -> Result<Vec<u8>, ParallelError> {
    let n = u32::try_from(req.len()).map_err(|_| {
        ParallelError::ExecutionFailed("feature_mask_batch_u32 length overflow".into())
    })?;
    let mut out = Vec::with_capacity(8 + req.len() * 4);
    out.extend_from_slice(&n.to_le_bytes());
    for &r in req {
        out.extend_from_slice(&r.to_le_bytes());
    }
    out.extend_from_slice(&avail.to_le_bytes());
    Ok(out)
}

/// Decodes the canonical ordered output `[n: u32 LE] [bits: u8 * n]` from
/// `feature_mask_batch_u32_{scalar,simd}.wasm`.
pub fn decode_feature_mask_wasm_output(
    bytes: &[u8],
    expected_len: usize,
) -> Result<Vec<u8>, ParallelError> {
    if bytes.len() != 4 + expected_len {
        return Err(ParallelError::ExecutionFailed(format!(
            "feature_mask_batch_u32 output length mismatch: expected {}, got {}",
            4 + expected_len,
            bytes.len()
        )));
    }
    let n = u32::from_le_bytes(bytes[0..4].try_into().unwrap()) as usize;
    if n != expected_len {
        return Err(ParallelError::ExecutionFailed(format!(
            "feature_mask_batch_u32 header length {n} != expected {expected_len}"
        )));
    }
    Ok(bytes[4..].to_vec())
}

/// Helper: exact non-overflowing `ParallelBudgetBounds` for `num_workers` isolated instances.
pub fn default_parallel_budget_for_target(
    target: &TargetDescriptor,
    max_workers: u32,
    max_total_work: u64,
    max_span: u64,
    max_total_messages: u64,
) -> ParallelBudgetBounds {
    ParallelBudgetBounds {
        max_total_work,
        max_span,
        max_aggregate_memory_bytes: target
            .max_mem_bytes
            .saturating_mul(max_workers.max(1) as u64),
        max_total_messages,
        max_cross_partition_effects: 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_count_policy_parses_and_rejects_invalid() {
        assert_eq!(
            WorkerCountPolicy::parse("1").unwrap(),
            WorkerCountPolicy::One
        );
        assert_eq!(
            WorkerCountPolicy::parse("4").unwrap(),
            WorkerCountPolicy::Fixed(4)
        );
        assert_eq!(
            WorkerCountPolicy::parse("auto").unwrap(),
            WorkerCountPolicy::Auto
        );
        assert!(WorkerCountPolicy::parse("0").is_err());
        assert!(WorkerCountPolicy::parse("-2").is_err());
        assert!(WorkerCountPolicy::parse("many").is_err());
    }

    #[test]
    fn split_balanced_ranges_covers_even_uneven_empty_and_more_slots_than_items() {
        // Empty input -> 0 chunks, valid coverage
        let r0 = split_balanced_ranges(0, 4);
        assert!(r0.is_empty());
        validate_chunk_coverage(0, &r0).unwrap();

        // More slots than items (items=2, W=4 -> 2 chunks [0..1, 1..2])
        let r2 = split_balanced_ranges(2, 4);
        assert_eq!(
            r2,
            vec![
                ChunkRange {
                    chunk_index: 0,
                    start: 0,
                    end: 1
                },
                ChunkRange {
                    chunk_index: 1,
                    start: 1,
                    end: 2
                },
            ]
        );
        validate_chunk_coverage(2, &r2).unwrap();

        // Uneven split (items=7, W=4 -> [0..2, 2..4, 4..6, 6..7])
        let r7 = split_balanced_ranges(7, 4);
        assert_eq!(
            r7,
            vec![
                ChunkRange {
                    chunk_index: 0,
                    start: 0,
                    end: 2
                },
                ChunkRange {
                    chunk_index: 1,
                    start: 2,
                    end: 4
                },
                ChunkRange {
                    chunk_index: 2,
                    start: 4,
                    end: 6
                },
                ChunkRange {
                    chunk_index: 3,
                    start: 6,
                    end: 7
                },
            ]
        );
        validate_chunk_coverage(7, &r7).unwrap();

        // Coverage gap MUST be rejected!
        let gapped = vec![
            ChunkRange {
                chunk_index: 0,
                start: 0,
                end: 2,
            },
            ChunkRange {
                chunk_index: 1,
                start: 3,
                end: 7,
            },
        ];
        assert!(matches!(
            validate_chunk_coverage(7, &gapped),
            Err(ParallelError::CoverageGap(_))
        ));

        // Truncated coverage MUST be rejected!
        let trunc = vec![ChunkRange {
            chunk_index: 0,
            start: 0,
            end: 6,
        }];
        assert!(matches!(
            validate_chunk_coverage(7, &trunc),
            Err(ParallelError::CoverageGap(_))
        ));
    }

    #[test]
    fn zeroizing_words_redacts_debug_and_zeroes_contents() {
        let mut w = ZeroizingWords::from_vec(vec![0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0]);
        let dbg = format!("{w:?}");
        assert!(dbg.contains("redacted"));
        assert!(!dbg.contains("dead") && !dbg.contains("beef") && !dbg.contains("1234"));
        zeroize_u64s(&mut w.0);
        assert!(w.as_slice().iter().all(|&x| x == 0));
    }
}
