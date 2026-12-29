#![forbid(unsafe_code)]

//! Deterministic clock-port tick injection, clock-fault simulation, and paired
//! dual-target (`rv64im` + `wasm_int`) temporal monitor replay for `wrela dst`.
//!
//! Executes REAL `.cas/`-verified `rv64im` and `wasm_int` binaries through Tier 1
//! `ServeCoreRuntime` + `TemporalMonitor` (zero mocks!), capturing:
//! - Structured 5-axis temporal verdicts (`missing_clock`, `failed_environment_assumption`,
//!   `pending_response`, `violated_guarantee`, `operational_fault`, or `satisfied`)
//! - ISA-independent projected trace digest across `rv64im` and `wasm_int`
//! - Monitor memory usage vs trace length (e.g. ticks 100 / 500 / 1,000)
//! - Clock persistence overhead (baseline in-memory vs atomic `fsync` + `sync_parent_dir`)

use std::collections::VecDeque;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use wrela_admit::cas::CasStore;
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_serve_core::{
    BuiltinReprCodec, CapabilityManifest, CheckpointImportRequest, ClockMonitorEvent,
    ClockMonitorSnapshot, ClockPolicy, ClockPolicyMode, ClockSample, DurableClockState,
    EpochRevalidationEvidence, EventOutcome, HandlerDesc, MachineRuntimeMeta, SecretMask,
    ServeCoreConfig, ServeCoreRuntime, SwapCrashPoint, TemporalMonitorDiagnostics, TemporalOutcome,
    WasmLaunchConfig, clock_monitor_path, import_checkpoint_atomic,
};

use crate::SplitMix64;
use crate::cli;

pub const CLOCK_REPLAY_PROJECTION_DOMAIN: &str = "wrela.dst.clock.replay.projection";

/// Deterministic clock-fault and temporal-monitor scenario profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClockFaultProfile {
    /// Clean admissible ticks with normal deadline triggers and in-time responses.
    Clean,
    /// Repeated identical clock samples strictly within `max_stall_ticks`.
    IdenticalSamples,
    /// Consecutive identical clock samples exceeding `max_stall_ticks` -> `FailedEnvironmentAssumption`.
    StalledTime,
    /// Same-epoch backward tick sample -> `FailedEnvironmentAssumption`.
    ClockRegression,
    /// Single-step jump exceeding `max_step_delta` and peer skew -> `FailedEnvironmentAssumption`.
    ClockSkew,
    /// Out-of-order replies, duplicated replies, and unrelated correlation IDs -> `Satisfied`.
    OutOfOrderAndDuplicate,
    /// Reply arriving at exact inclusive deadline `tick == deadline_tick` -> `Satisfied`.
    ExactDeadlineHit,
    /// Reply arriving one tick late `tick == deadline_tick + 1` -> `ViolatedGuarantee` with witness.
    ExactDeadlineMiss,
    /// Obligation armed and still within deadline at trace end -> `PendingResponse` (never satisfied!).
    PendingEventuality,
    /// Clock port absent/unconfigured with `require_clock = true` -> `MissingClock`.
    MissingClock,
    /// Corrupted clock monitor persistence file -> `OperationalFault`.
    OperationalCorruption,
    /// Network partition advancing ticks across an open deadline window.
    NetworkPartition,
    /// Process kill/restart preserving outstanding deadlines & correlation keys intact.
    KillRestart,
    /// Host reboot incrementing monotonic epoch, suspending authority, requiring revalidation.
    HostReboot,
    /// Comprehensive 1,000-tick deterministic replay exercising identical samples, out-of-order
    /// replies, duplicated replies, unrelated IDs, exact deadline hits, partition pause, and
    /// kill/restart recovery under an admissible environment.
    FullReplay,
}

impl ClockFaultProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Clean => "clean",
            Self::IdenticalSamples => "identical_samples",
            Self::StalledTime => "stalled_time",
            Self::ClockRegression => "clock_regression",
            Self::ClockSkew => "clock_skew",
            Self::OutOfOrderAndDuplicate => "out_of_order_and_duplicate",
            Self::ExactDeadlineHit => "exact_deadline_hit",
            Self::ExactDeadlineMiss => "exact_deadline_miss",
            Self::PendingEventuality => "pending_eventuality",
            Self::MissingClock => "missing_clock",
            Self::OperationalCorruption => "operational_corruption",
            Self::NetworkPartition => "network_partition",
            Self::KillRestart => "kill_restart",
            Self::HostReboot => "host_reboot",
            Self::FullReplay => "full_replay",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "clean" => Ok(Self::Clean),
            "identical" | "identical_samples" | "identical-samples" => Ok(Self::IdenticalSamples),
            "stalled" | "stalled_time" | "stalled-time" => Ok(Self::StalledTime),
            "regression" | "clock_regression" | "clock-regression" => Ok(Self::ClockRegression),
            "skew" | "clock_skew" | "clock-skew" => Ok(Self::ClockSkew),
            "out_of_order" | "out_of_order_and_duplicate" | "out-of-order" => {
                Ok(Self::OutOfOrderAndDuplicate)
            }
            "exact_deadline_hit" | "exact-deadline-hit" => Ok(Self::ExactDeadlineHit),
            "exact_deadline_miss" | "exact-deadline-miss" | "violation" => {
                Ok(Self::ExactDeadlineMiss)
            }
            "pending" | "pending_eventuality" | "pending-eventuality" => {
                Ok(Self::PendingEventuality)
            }
            "missing_clock" | "missing-clock" => Ok(Self::MissingClock),
            "operational_corruption" | "operational-corruption" | "operational_fault" => {
                Ok(Self::OperationalCorruption)
            }
            "partition" | "network_partition" | "network-partition" => Ok(Self::NetworkPartition),
            "kill_restart" | "kill-restart" | "restart" => Ok(Self::KillRestart),
            "reboot" | "host_reboot" | "host-reboot" => Ok(Self::HostReboot),
            "full" | "full_replay" | "full-replay" => Ok(Self::FullReplay),
            other => Err(format!("unknown clock fault profile '{other}'")),
        }
    }
}

/// Target selection for clock replay runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClockReplayTarget {
    Rv64Im,
    WasmInt,
    Dual,
}

impl ClockReplayTarget {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rv64Im => "rv64im",
            Self::WasmInt => "wasm_int",
            Self::Dual => "dual",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "rv64" | "rv64im" => Ok(Self::Rv64Im),
            "wasm" | "wasm_int" | "wasm-int" => Ok(Self::WasmInt),
            "dual" | "both" => Ok(Self::Dual),
            other => Err(format!(
                "unknown --target '{other}' for clock replay (expected rv64im|wasm_int|dual)"
            )),
        }
    }
}

/// Configuration for deterministic clock/temporal-monitor replays.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClockReplayConfig {
    pub seed: u64,
    pub ticks: u64,
    pub target: ClockReplayTarget,
    pub profile: ClockFaultProfile,
    pub policy: ClockPolicy,
    pub persist_clock: bool,
    pub guest_step_stride: u64,
    pub measure_persistence_overhead: bool,
    pub init_state: Option<Vec<u64>>,
    pub allow_budget_mismatch: bool,
}

impl Default for ClockReplayConfig {
    fn default() -> Self {
        Self {
            seed: 2026,
            ticks: 1_000,
            target: ClockReplayTarget::Dual,
            profile: ClockFaultProfile::FullReplay,
            policy: ClockPolicy {
                mode: ClockPolicyMode::AuthoritativeEpochClock,
                max_step_delta: 64,
                max_stall_ticks: 4,
                max_skew_ticks: 8,
                max_pending_deadlines: 64,
                default_deadline_ticks: 12,
                reject_active_reuse: true,
                require_clock: true,
            },
            persist_clock: true,
            guest_step_stride: 4,
            measure_persistence_overhead: false,
            init_state: None,
            allow_budget_mismatch: true,
        }
    }
}

/// Point-in-time monitor memory measurement along a replay trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemorySamplePoint {
    pub tick: u64,
    pub active_obligations: usize,
    pub max_active_obligations_seen: usize,
    pub estimated_memory_bytes: usize,
}

impl MemorySamplePoint {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("tick", JsonValue::Uint(self.tick)),
            (
                "active_obligations",
                JsonValue::from(self.active_obligations),
            ),
            (
                "max_active_obligations_seen",
                JsonValue::from(self.max_active_obligations_seen),
            ),
            (
                "estimated_memory_bytes",
                JsonValue::from(self.estimated_memory_bytes),
            ),
        ])
    }
}

/// Measured overhead of atomic `fsync` + `sync_parent_dir` clock persistence vs baseline in-memory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClockPersistenceOverhead {
    pub baseline_elapsed_us: u64,
    pub persisted_elapsed_us: u64,
    pub persist_writes: u64,
    pub total_persisted_bytes: u64,
    pub avg_bytes_per_write: u64,
    pub overhead_us_total: i64,
    pub overhead_us_per_write: i64,
}

impl ClockPersistenceOverhead {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "baseline_elapsed_us",
                JsonValue::Uint(self.baseline_elapsed_us),
            ),
            (
                "persisted_elapsed_us",
                JsonValue::Uint(self.persisted_elapsed_us),
            ),
            ("persist_writes", JsonValue::Uint(self.persist_writes)),
            (
                "total_persisted_bytes",
                JsonValue::Uint(self.total_persisted_bytes),
            ),
            (
                "avg_bytes_per_write",
                JsonValue::Uint(self.avg_bytes_per_write),
            ),
            ("overhead_us_total", JsonValue::Int(self.overhead_us_total)),
            (
                "overhead_us_per_write",
                JsonValue::Int(self.overhead_us_per_write),
            ),
        ])
    }
}

/// Complete report for a single-target verified clock replay.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SingleTargetClockReplayReport {
    pub target_name: String,
    pub receipt_id: Digest,
    pub behavior_id: BehaviorId,
    pub seed: u64,
    pub ticks_executed: u64,
    pub guest_steps_executed: u64,
    pub profile: String,
    pub diagnostics: TemporalMonitorDiagnostics,
    pub projection_digest: Digest,
    pub final_state: Vec<u64>,
    pub memory_samples: Vec<MemorySamplePoint>,
    pub restarts_performed: u64,
    pub reboots_performed: u64,
    pub elapsed_us: u64,
    pub persist_writes: u64,
    pub total_persisted_bytes: u64,
}

impl SingleTargetClockReplayReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("target", JsonValue::from(self.target_name.as_str())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("seed", JsonValue::Uint(self.seed)),
            ("ticks_executed", JsonValue::Uint(self.ticks_executed)),
            (
                "guest_steps_executed",
                JsonValue::Uint(self.guest_steps_executed),
            ),
            ("profile", JsonValue::from(self.profile.as_str())),
            (
                "verdict",
                JsonValue::from(self.diagnostics.outcome.kind_str()),
            ),
            ("temporal_monitor", self.diagnostics.to_json()),
            (
                "projection_digest",
                JsonValue::Str(self.projection_digest.to_hex()),
            ),
            (
                "final_state",
                JsonValue::Array(
                    self.final_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            (
                "memory_samples",
                JsonValue::Array(
                    self.memory_samples
                        .iter()
                        .map(MemorySamplePoint::to_json)
                        .collect(),
                ),
            ),
            (
                "restarts_performed",
                JsonValue::Uint(self.restarts_performed),
            ),
            ("reboots_performed", JsonValue::Uint(self.reboots_performed)),
            ("elapsed_us", JsonValue::Uint(self.elapsed_us)),
            ("persist_writes", JsonValue::Uint(self.persist_writes)),
            (
                "total_persisted_bytes",
                JsonValue::Uint(self.total_persisted_bytes),
            ),
        ])
    }

    pub fn format_summary(&self) -> String {
        format!(
            "CLOCK-REPLAY target={} profile={} verdict={} ticks={} guest_steps={} resolved={} active={} max_active={} dups_ignored={} unrelated_ignored={} ooo={} restarts={} reboots={} mem_bytes={} projection={} elapsed_us={}\n",
            self.target_name,
            self.profile,
            self.diagnostics.outcome.kind_str(),
            self.ticks_executed,
            self.guest_steps_executed,
            self.diagnostics.resolved_count,
            self.diagnostics.active_obligations,
            self.diagnostics.max_active_obligations_seen,
            self.diagnostics.duplicate_replies_ignored,
            self.diagnostics.unrelated_replies_ignored,
            self.diagnostics.out_of_order_replies,
            self.restarts_performed,
            self.reboots_performed,
            self.diagnostics.estimated_memory_bytes,
            self.projection_digest,
            self.elapsed_us,
        )
    }
}

/// Paired dual-target (`rv64im` vs `wasm_int`) replay report with parity & memory-bound checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DualTargetClockReplayReport {
    pub rv64: SingleTargetClockReplayReport,
    pub wasm: SingleTargetClockReplayReport,
    pub projections_match: bool,
    pub verdicts_match: bool,
    pub final_states_match: bool,
    pub memory_bounded: bool,
    pub persistence_overhead: Option<ClockPersistenceOverhead>,
}

impl DualTargetClockReplayReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("rv64", self.rv64.to_json()),
            ("wasm", self.wasm.to_json()),
            ("projections_match", JsonValue::Bool(self.projections_match)),
            ("verdicts_match", JsonValue::Bool(self.verdicts_match)),
            (
                "final_states_match",
                JsonValue::Bool(self.final_states_match),
            ),
            ("memory_bounded", JsonValue::Bool(self.memory_bounded)),
            (
                "persistence_overhead",
                self.persistence_overhead
                    .as_ref()
                    .map_or(JsonValue::Null, ClockPersistenceOverhead::to_json),
            ),
        ])
    }

    pub fn format_summary(&self) -> String {
        let mut s = String::new();
        s.push_str(&self.rv64.format_summary());
        s.push_str(&self.wasm.format_summary());
        s.push_str(&format!(
            "DUAL-TARGET-PARITY projections_match={} verdicts_match={} final_states_match={} memory_bounded={}\n",
            self.projections_match,
            self.verdicts_match,
            self.final_states_match,
            self.memory_bounded,
        ));
        if let Some(ref ov) = self.persistence_overhead {
            s.push_str(&format!(
                "CLOCK-PERSISTENCE-OVERHEAD baseline_us={} persisted_us={} writes={} avg_bytes={} overhead_us_per_write={}\n",
                ov.baseline_elapsed_us,
                ov.persisted_elapsed_us,
                ov.persist_writes,
                ov.avg_bytes_per_write,
                ov.overhead_us_per_write,
            ));
        }
        s
    }
}

/// Report for live `rv64im <-> wasm_int` host migration preserving outstanding deadlines & correlation keys.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostMigrationClockReport {
    pub behavior_id: BehaviorId,
    pub rv64_receipt_id: Digest,
    pub wasm_receipt_id: Digest,
    pub checkpoint_sha256: Digest,
    pub pending_before_migration: usize,
    pub pending_after_migration: usize,
    pub preserved_correlation_ids: Vec<u64>,
    pub final_diagnostics: TemporalMonitorDiagnostics,
    pub final_state: Vec<u64>,
}

impl HostMigrationClockReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "rv64_receipt_id",
                JsonValue::Str(self.rv64_receipt_id.to_hex()),
            ),
            (
                "wasm_receipt_id",
                JsonValue::Str(self.wasm_receipt_id.to_hex()),
            ),
            (
                "checkpoint_sha256",
                JsonValue::Str(self.checkpoint_sha256.to_hex()),
            ),
            (
                "pending_before_migration",
                JsonValue::from(self.pending_before_migration),
            ),
            (
                "pending_after_migration",
                JsonValue::from(self.pending_after_migration),
            ),
            (
                "preserved_correlation_ids",
                JsonValue::Array(
                    self.preserved_correlation_ids
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            ("temporal_monitor", self.final_diagnostics.to_json()),
            (
                "final_state",
                JsonValue::Array(
                    self.final_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
        ])
    }
}

fn hash_u64(h: &mut Hasher, v: u64) {
    h.update(&v.to_le_bytes());
}

fn hash_outcome_step(h: &mut Hasher, tick: u64, cmd: u64, args: [u64; 3], outcome: &EventOutcome) {
    hash_u64(h, tick);
    hash_u64(h, cmd);
    for a in args {
        hash_u64(h, a);
    }
    match outcome {
        EventOutcome::Accepted {
            reply,
            durable_seq,
            effects,
            ..
        } => {
            h.update(&[1]);
            hash_u64(h, *reply);
            hash_u64(h, *durable_seq);
            hash_u64(h, effects.len() as u64);
            for eff in effects {
                hash_u64(h, eff.tag);
                for &ea in &eff.args {
                    hash_u64(h, ea);
                }
            }
        }
        EventOutcome::CommittedOutboxPending {
            reply,
            durable_seq,
            effects,
            ..
        } => {
            h.update(&[2]);
            hash_u64(h, *reply);
            hash_u64(h, *durable_seq);
            hash_u64(h, effects.len() as u64);
        }
        EventOutcome::Rejected { durable_seq } => {
            h.update(&[3]);
            hash_u64(h, *durable_seq);
        }
        EventOutcome::CapabilityDenied { durable_seq, .. } => {
            h.update(&[4]);
            hash_u64(h, *durable_seq);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn load_runtime_for_target(
    meta: &MachineRuntimeMeta,
    manifest: &CapabilityManifest,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    target_name: &str,
    receipt_id: Option<Digest>,
    state_file: Option<PathBuf>,
    init_state: Option<Vec<u64>>,
    allow_budget_mismatch: bool,
    repo_root: &Path,
    wasm_policy: WasmLaunchConfig,
) -> Result<ServeCoreRuntime, String> {
    ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        cas,
        kernel_id,
        ServeCoreConfig {
            state_file,
            init_state,
            out_log: None,
            secret_base_fallback: None,
            allow_budget_mismatch,
            receipt_id,
            target_name: Some(target_name.to_string()),
            target_id: None,
            memory_mode: None,
            execution_plan_id: None,
            repo_root: Some(repo_root.to_path_buf()),
            host_capabilities: None,
            wasm_policy,
            workers: wrela_serve_core::WorkerCountPolicy::One,
        },
    )
}

fn maybe_capture_memory_sample(
    rt: &ServeCoreRuntime,
    tick: u64,
    total_ticks: u64,
    samples: &mut Vec<MemorySamplePoint>,
) {
    let should_sample = tick == 100
        || tick == 500
        || tick == total_ticks
        || (total_ticks < 100 && (tick == total_ticks / 2 || tick == total_ticks));
    if should_sample && let Some(mon) = rt.clock_monitor() {
        let d = mon.diagnostics();
        if samples.last().is_none_or(|p| p.tick != tick) {
            samples.push(MemorySamplePoint {
                tick,
                active_obligations: d.active_obligations,
                max_active_obligations_seen: d.max_active_obligations_seen,
                estimated_memory_bytes: d.estimated_memory_bytes,
            });
        }
    }
}

/// Runs a deterministic clock-port + temporal-monitor replay on a single verified target
/// (`rv64im` or `wasm_int`) from `.cas/`.
#[allow(clippy::too_many_arguments)]
pub fn run_single_target_clock_replay(
    meta: &MachineRuntimeMeta,
    manifest: &CapabilityManifest,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    target_name: &str,
    receipt_id: Option<Digest>,
    cfg: &ClockReplayConfig,
    work_dir: &Path,
    repo_root: &Path,
    wasm_policy: WasmLaunchConfig,
) -> Result<SingleTargetClockReplayReport, String> {
    fs::create_dir_all(work_dir).map_err(|e| {
        format!(
            "failed to create replay work_dir {}: {e}",
            work_dir.display()
        )
    })?;
    let state_file = if cfg.persist_clock
        || matches!(
            cfg.profile,
            ClockFaultProfile::KillRestart
                | ClockFaultProfile::FullReplay
                | ClockFaultProfile::OperationalCorruption
        ) {
        Some(work_dir.join(format!("{target_name}_state.json")))
    } else {
        None
    };
    if let Some(ref sf) = state_file {
        let _ = fs::remove_file(sf);
        let _ = fs::remove_file(clock_monitor_path(sf));
    }

    let t0 = Instant::now();
    let mut rt = load_runtime_for_target(
        meta,
        manifest,
        cas,
        kernel_id,
        target_name,
        receipt_id,
        state_file.clone(),
        cfg.init_state.clone(),
        cfg.allow_budget_mismatch,
        repo_root,
        wasm_policy.clone(),
    )?;
    let resolved_receipt = rt.receipt_id();

    let init_clock = if cfg.profile == ClockFaultProfile::MissingClock {
        DurableClockState::missing(format!("host-{target_name}"))
    } else {
        DurableClockState::init(1, 0, format!("host-{target_name}"))
    };
    rt.attach_clock_monitor(cfg.policy.clone(), init_clock)?;

    let mut prng = SplitMix64::new(cfg.seed);
    let mut proj_hasher = Hasher::new();
    proj_hasher.update_domain(CLOCK_REPLAY_PROJECTION_DOMAIN);
    proj_hasher.update(meta.behavior_id.as_bytes());
    proj_hasher.update(cfg.profile.as_str().as_bytes());

    let mut guest_steps: u64 = 0;
    let mut restarts: u64 = 0;
    let mut reboots: u64 = 0;
    let mut persist_writes: u64 = 0;
    let mut total_persisted_bytes: u64 = 0;
    let mut memory_samples: Vec<MemorySamplePoint> = Vec::new();

    let mut step_and_track = |rt_ref: &mut ServeCoreRuntime,
                              ev: ClockMonitorEvent,
                              _do_persist: bool|
     -> Result<TemporalOutcome, String> {
        let (outcome, written) = rt_ref.step_clock_monitor_with_bytes(ev)?;
        if written > 0 {
            persist_writes = persist_writes.saturating_add(1);
            total_persisted_bytes = total_persisted_bytes.saturating_add(written as u64);
        }
        Ok(outcome)
    };

    let run_guest_transfer = |rt_ref: &mut ServeCoreRuntime,
                              prng_ref: &mut SplitMix64,
                              tick: u64,
                              hasher: &mut Hasher,
                              steps_ctr: &mut u64|
     -> Result<(), String> {
        let src = prng_ref.gen_range(0, 3);
        let dst = (src + 1 + prng_ref.gen_range(0, 2)) % 4;
        let amt = prng_ref.gen_range(1, 5);
        let args = [src, dst, amt];
        let outcome = rt_ref.process_command(0, args)?;
        *steps_ctr = steps_ctr.saturating_add(1);
        hash_outcome_step(hasher, tick, 0, args, &outcome);
        Ok(())
    };

    let total_ticks = cfg.ticks.max(1);
    let stride = cfg.guest_step_stride.max(1);

    match cfg.profile {
        ClockFaultProfile::MissingClock => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 1,
                    deadline_ticks: Some(5),
                    obligation_tag: "transfer_ack".into(),
                    sample: None,
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 0, &mut proj_hasher, &mut guest_steps)?;
        }
        ClockFaultProfile::IdenticalSamples => {
            let allowed_stalls = cfg.policy.max_stall_ticks.max(1);
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 10,
                    deadline_ticks: Some(4),
                    obligation_tag: "transfer_ack".into(),
                    sample: Some(ClockSample::new(1, 1)),
                },
                cfg.persist_clock,
            )?;
            for _ in 0..allowed_stalls {
                let _ = step_and_track(
                    &mut rt,
                    ClockMonitorEvent::ClockTick {
                        sample: ClockSample::new(1, 1),
                        env_ok: true,
                    },
                    cfg.persist_clock,
                )?;
            }
            run_guest_transfer(&mut rt, &mut prng, 2, &mut proj_hasher, &mut guest_steps)?;
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 10,
                    sample: Some(ClockSample::new(1, 2)),
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::StalledTime => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 20,
                    deadline_ticks: Some(10),
                    obligation_tag: "transfer_ack".into(),
                    sample: Some(ClockSample::new(1, 5)),
                },
                cfg.persist_clock,
            )?;
            for _ in 0..=cfg.policy.max_stall_ticks {
                let _ = step_and_track(
                    &mut rt,
                    ClockMonitorEvent::ClockTick {
                        sample: ClockSample::new(1, 5),
                        env_ok: true,
                    },
                    cfg.persist_clock,
                )?;
            }
            run_guest_transfer(&mut rt, &mut prng, 5, &mut proj_hasher, &mut guest_steps)?;
        }
        ClockFaultProfile::ClockRegression => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::ClockTick {
                    sample: ClockSample::new(1, 10),
                    env_ok: true,
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 10, &mut proj_hasher, &mut guest_steps)?;
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::ClockTick {
                    sample: ClockSample::new(1, 7),
                    env_ok: true,
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::ClockSkew => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::ClockTick {
                    sample: ClockSample::new(1, 10),
                    env_ok: true,
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 10, &mut proj_hasher, &mut guest_steps)?;
            let huge_jump = 10u64.saturating_add(cfg.policy.max_step_delta.saturating_add(25));
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::ClockTick {
                    sample: ClockSample::new(1, huge_jump),
                    env_ok: true,
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::OutOfOrderAndDuplicate => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 101,
                    deadline_ticks: Some(10),
                    obligation_tag: "tx_101".into(),
                    sample: Some(ClockSample::new(1, 1)),
                },
                cfg.persist_clock,
            )?;
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 102,
                    deadline_ticks: Some(10),
                    obligation_tag: "tx_102".into(),
                    sample: Some(ClockSample::new(1, 2)),
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 2, &mut proj_hasher, &mut guest_steps)?;
            // Unrelated ID ignored without corrupting tracked obligations.
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 999_999,
                    sample: Some(ClockSample::new(1, 3)),
                },
                cfg.persist_clock,
            )?;
            // Out-of-order reply: resolve 102 before 101!
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 102,
                    sample: Some(ClockSample::new(1, 4)),
                },
                cfg.persist_clock,
            )?;
            // Duplicate reply for 102 ignored idempotently!
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 102,
                    sample: Some(ClockSample::new(1, 5)),
                },
                cfg.persist_clock,
            )?;
            // Resolve 101 within deadline.
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 101,
                    sample: Some(ClockSample::new(1, 6)),
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::ExactDeadlineHit => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 301,
                    deadline_ticks: Some(5),
                    obligation_tag: "exact_boundary".into(),
                    sample: Some(ClockSample::new(1, 10)),
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 15, &mut proj_hasher, &mut guest_steps)?;
            // Exact inclusive deadline boundary: trigger=10, K=5, deadline=15, observed=15 -> Satisfied!
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 301,
                    sample: Some(ClockSample::new(1, 15)),
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::ExactDeadlineMiss => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 302,
                    deadline_ticks: Some(5),
                    obligation_tag: "missed_deadline".into(),
                    sample: Some(ClockSample::new(1, 10)),
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 16, &mut proj_hasher, &mut guest_steps)?;
            // One tick past deadline: trigger=10, K=5, deadline=15, observed=16 -> ViolatedGuarantee!
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 302,
                    sample: Some(ClockSample::new(1, 16)),
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::PendingEventuality => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 401,
                    deadline_ticks: Some(20),
                    obligation_tag: "pending_liveness".into(),
                    sample: Some(ClockSample::new(1, 10)),
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 15, &mut proj_hasher, &mut guest_steps)?;
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::ClockTick {
                    sample: ClockSample::new(1, 15),
                    env_ok: true,
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::OperationalCorruption => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 501,
                    deadline_ticks: Some(10),
                    obligation_tag: "corrupt_wal_check".into(),
                    sample: Some(ClockSample::new(1, 1)),
                },
                true,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 1, &mut proj_hasher, &mut guest_steps)?;
            if let Some(ref sf) = state_file {
                let cmp = clock_monitor_path(sf);
                let mut raw = fs::read_to_string(&cmp).map_err(|e| {
                    format!("failed to read clock snapshot for corruption test: {e}")
                })?;
                raw = raw.replacen("\"step_count\": 1", "\"step_count\": 999", 1);
                fs::write(&cmp, raw.as_bytes())
                    .map_err(|e| format!("failed to corrupt clock snapshot: {e}"))?;
                if let Err(err) = ClockMonitorSnapshot::load_and_verify(&cmp) {
                    let _ = step_and_track(
                        &mut rt,
                        ClockMonitorEvent::OperationalError {
                            reason: format!("tampered persisted clock monitor rejected: {err}"),
                        },
                        false,
                    )?;
                }
            }
        }
        ClockFaultProfile::NetworkPartition => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 601,
                    deadline_ticks: Some(10),
                    obligation_tag: "partition_safe".into(),
                    sample: Some(ClockSample::new(1, 1)),
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 5, &mut proj_hasher, &mut guest_steps)?;
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::NetworkPartition {
                    duration_ticks: 6,
                    sample: None,
                },
                cfg.persist_clock,
            )?;
            // Partition healed at tick 7 (<= deadline 11) -> response resolves cleanly.
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 601,
                    sample: Some(ClockSample::new(1, 8)),
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::KillRestart => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 701,
                    deadline_ticks: Some(10),
                    obligation_tag: "survives_kill".into(),
                    sample: Some(ClockSample::new(1, 3)),
                },
                true,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 3, &mut proj_hasher, &mut guest_steps)?;
            // Simulate hard process kill (drop runtime) and reload from disk!
            drop(rt);
            rt = load_runtime_for_target(
                meta,
                manifest,
                cas,
                kernel_id,
                target_name,
                receipt_id,
                state_file.clone(),
                None,
                cfg.allow_budget_mismatch,
                repo_root,
                wasm_policy.clone(),
            )?;
            restarts = restarts.saturating_add(1);
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::ProcessRestart {
                    resume_sample: ClockSample::new(1, 5),
                },
                true,
            )?;
            // Obligation 701 MUST still be active after restart, then resolve cleanly at tick 8!
            let active_before = rt
                .clock_monitor()
                .map_or(0, |m| m.active_obligations().len());
            if active_before != 1 {
                return Err(format!(
                    "expected 1 preserved active obligation after kill/restart, found {active_before}"
                ));
            }
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 701,
                    sample: Some(ClockSample::new(1, 8)),
                },
                true,
            )?;
        }
        ClockFaultProfile::HostReboot => {
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 801,
                    deadline_ticks: Some(10),
                    obligation_tag: "pre_reboot".into(),
                    sample: Some(ClockSample::new(1, 4)),
                },
                cfg.persist_clock,
            )?;
            run_guest_transfer(&mut rt, &mut prng, 4, &mut proj_hasher, &mut guest_steps)?;
            // Reboot onto strictly higher epoch 2 -> authority suspended until explicit revalidation.
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::HostReboot {
                    new_epoch: 2,
                    new_tick: 0,
                    new_host_id: Some(format!("host-{target_name}-rebooted")),
                },
                cfg.persist_clock,
            )?;
            reboots = reboots.saturating_add(1);
            if rt
                .clock_monitor()
                .is_some_and(|m| m.clock().authority_valid)
            {
                return Err(
                    "authority_valid must be suspended immediately after HostReboot".into(),
                );
            }
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::RevalidateEpoch {
                    evidence: EpochRevalidationEvidence {
                        expected_epoch: 2,
                        quorum_attested: true,
                        epoch_monotone_proof: true,
                        drain_completed: true,
                    },
                },
                cfg.persist_clock,
            )?;
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Trigger {
                    correlation_id: 802,
                    deadline_ticks: Some(6),
                    obligation_tag: "post_reboot".into(),
                    sample: Some(ClockSample::new(2, 1)),
                },
                cfg.persist_clock,
            )?;
            let _ = step_and_track(
                &mut rt,
                ClockMonitorEvent::Response {
                    correlation_id: 802,
                    sample: Some(ClockSample::new(2, 4)),
                },
                cfg.persist_clock,
            )?;
        }
        ClockFaultProfile::Clean | ClockFaultProfile::FullReplay => {
            // Scheduled in-flight responses `(resolve_at_tick, corr_id, deadline_tick)`
            let mut scheduled: VecDeque<(u64, u64, u64)> = VecDeque::new();
            let mut next_corr_id: u64 = 1;
            let mut last_resolved_id: Option<u64> = None;
            let full_mode = cfg.profile == ClockFaultProfile::FullReplay;

            for tick in 1..=total_ticks {
                // Inject bounded identical sample pause every 125 ticks in FullReplay mode.
                if full_mode && tick > 1 && tick % 125 == 0 {
                    let prev_tick = tick - 1;
                    let _ = step_and_track(
                        &mut rt,
                        ClockMonitorEvent::ClockTick {
                            sample: ClockSample::new(1, prev_tick),
                            env_ok: true,
                        },
                        cfg.persist_clock,
                    )?;
                }

                // Advance authoritative clock tick.
                let _ = step_and_track(
                    &mut rt,
                    ClockMonitorEvent::ClockTick {
                        sample: ClockSample::new(1, tick),
                        env_ok: true,
                    },
                    cfg.persist_clock,
                )?;

                // Execute real verified guest command every `stride` ticks and arm a bounded obligation.
                if tick % stride == 0 {
                    run_guest_transfer(
                        &mut rt,
                        &mut prng,
                        tick,
                        &mut proj_hasher,
                        &mut guest_steps,
                    )?;
                    let cid = next_corr_id;
                    next_corr_id = next_corr_id.saturating_add(1);
                    let deadline_k = if full_mode && cid % 7 == 0 {
                        4 // exact deadline hit candidate
                    } else {
                        8
                    };
                    let _ = step_and_track(
                        &mut rt,
                        ClockMonitorEvent::Trigger {
                            correlation_id: cid,
                            deadline_ticks: Some(deadline_k),
                            obligation_tag: "transfer_commit".into(),
                            sample: None,
                        },
                        cfg.persist_clock,
                    )?;
                    let resolve_at = if full_mode && cid % 7 == 0 {
                        // Exact inclusive deadline boundary hit!
                        tick.saturating_add(deadline_k).min(total_ticks)
                    } else if full_mode && cid % 5 == 0 {
                        // Shorter latency so it resolves out-of-order ahead of older open obligations!
                        tick.saturating_add(1).min(total_ticks)
                    } else {
                        tick.saturating_add(6).min(total_ticks)
                    };
                    scheduled.push_back((resolve_at, cid, tick.saturating_add(deadline_k)));
                }

                // Drain all scheduled responses due at this tick.
                let mut remaining = VecDeque::with_capacity(scheduled.len());
                while let Some((due_tick, cid, dl_tick)) = scheduled.pop_front() {
                    if due_tick <= tick || tick == total_ticks {
                        let _ = step_and_track(
                            &mut rt,
                            ClockMonitorEvent::Response {
                                correlation_id: cid,
                                sample: None,
                            },
                            cfg.persist_clock,
                        )?;
                        last_resolved_id = Some(cid);
                    } else {
                        remaining.push_back((due_tick, cid, dl_tick));
                    }
                }
                scheduled = remaining;

                // Inject duplicate replies & unrelated correlation IDs periodically in FullReplay.
                if full_mode
                    && tick % 37 == 0
                    && let Some(prev_cid) = last_resolved_id
                {
                    let _ = step_and_track(
                        &mut rt,
                        ClockMonitorEvent::Response {
                            correlation_id: prev_cid,
                            sample: None,
                        },
                        cfg.persist_clock,
                    )?;
                }
                if full_mode && tick % 53 == 0 {
                    let _ = step_and_track(
                        &mut rt,
                        ClockMonitorEvent::Response {
                            correlation_id: 900_000_000u64.saturating_add(tick),
                            sample: None,
                        },
                        cfg.persist_clock,
                    )?;
                }

                // Perform live kill/restart at midpoint preserving any in-flight deadlines!
                if full_mode && tick == total_ticks / 2 && state_file.is_some() {
                    let _ = rt.persist_clock_monitor()?;
                    drop(rt);
                    rt = load_runtime_for_target(
                        meta,
                        manifest,
                        cas,
                        kernel_id,
                        target_name,
                        receipt_id,
                        state_file.clone(),
                        None,
                        cfg.allow_budget_mismatch,
                        repo_root,
                        wasm_policy.clone(),
                    )?;
                    restarts = restarts.saturating_add(1);
                    let _ = step_and_track(
                        &mut rt,
                        ClockMonitorEvent::ProcessRestart {
                            resume_sample: ClockSample::new(1, tick),
                        },
                        cfg.persist_clock,
                    )?;
                }

                maybe_capture_memory_sample(&rt, tick, total_ticks, &mut memory_samples);
            }
        }
    }

    let diagnostics = rt
        .temporal_diagnostics()
        .ok_or("clock monitor unexpectedly absent at end of replay")?;
    let final_state = rt.state().to_vec();

    // Finalize projection digest with final canonical public state and temporal verdict.
    for &w in &final_state {
        hash_u64(&mut proj_hasher, w);
    }
    proj_hasher.update(diagnostics.outcome.kind_str().as_bytes());
    hash_u64(&mut proj_hasher, diagnostics.resolved_count);
    hash_u64(&mut proj_hasher, diagnostics.duplicate_replies_ignored);
    hash_u64(&mut proj_hasher, diagnostics.unrelated_replies_ignored);
    hash_u64(&mut proj_hasher, diagnostics.out_of_order_replies);
    let projection_digest = proj_hasher.finalize();

    if memory_samples.is_empty() {
        memory_samples.push(MemorySamplePoint {
            tick: diagnostics.last_tick,
            active_obligations: diagnostics.active_obligations,
            max_active_obligations_seen: diagnostics.max_active_obligations_seen,
            estimated_memory_bytes: diagnostics.estimated_memory_bytes,
        });
    }

    Ok(SingleTargetClockReplayReport {
        target_name: target_name.to_string(),
        receipt_id: resolved_receipt,
        behavior_id: meta.behavior_id,
        seed: cfg.seed,
        ticks_executed: total_ticks,
        guest_steps_executed: guest_steps,
        profile: cfg.profile.as_str().to_string(),
        diagnostics,
        projection_digest,
        final_state,
        memory_samples,
        restarts_performed: restarts,
        reboots_performed: reboots,
        elapsed_us: t0.elapsed().as_micros() as u64,
        persist_writes,
        total_persisted_bytes,
    })
}

/// Runs paired deterministic replays on BOTH `rv64im` AND `wasm_int` using the exact same
/// seed, ticks, policy, and fault schedule, verifying identical projected behavior & verdicts,
/// bounded O(active) monitor memory, and optional clock persistence overhead.
#[allow(clippy::too_many_arguments)]
pub fn run_paired_dual_target_clock_replay(
    meta: &MachineRuntimeMeta,
    manifest: &CapabilityManifest,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    rv64_receipt_id: Option<Digest>,
    wasm_receipt_id: Option<Digest>,
    cfg: &ClockReplayConfig,
    work_dir: &Path,
    repo_root: &Path,
    wasm_policy: WasmLaunchConfig,
) -> Result<DualTargetClockReplayReport, String> {
    let rv64 = run_single_target_clock_replay(
        meta,
        manifest,
        cas,
        kernel_id,
        "rv64im",
        rv64_receipt_id,
        cfg,
        &work_dir.join("rv64"),
        repo_root,
        wasm_policy.clone(),
    )?;
    let wasm = run_single_target_clock_replay(
        meta,
        manifest,
        cas,
        kernel_id,
        "wasm_int",
        wasm_receipt_id,
        cfg,
        &work_dir.join("wasm"),
        repo_root,
        wasm_policy.clone(),
    )?;

    let projections_match = rv64.projection_digest == wasm.projection_digest;
    let verdicts_match = match (&rv64.diagnostics.outcome, &wasm.diagnostics.outcome) {
        (TemporalOutcome::OperationalFault { .. }, TemporalOutcome::OperationalFault { .. }) => {
            true
        }
        (a, b) => a == b,
    };
    let final_states_match = rv64.final_state == wasm.final_state;

    // Memory is strictly O(active_obligations + max_pending_deadlines), independent of trace length.
    let max_allowed_bytes = 64 * 1024;
    let memory_bounded = rv64.diagnostics.max_active_obligations_seen
        <= cfg.policy.max_pending_deadlines
        && wasm.diagnostics.max_active_obligations_seen <= cfg.policy.max_pending_deadlines
        && rv64.diagnostics.estimated_memory_bytes <= max_allowed_bytes
        && wasm.diagnostics.estimated_memory_bytes <= max_allowed_bytes;

    let persistence_overhead = if cfg.measure_persistence_overhead {
        let mut base_cfg = cfg.clone();
        base_cfg.ticks = cfg.ticks.min(200);
        base_cfg.persist_clock = false;
        base_cfg.profile = ClockFaultProfile::Clean;
        let base_rep = run_single_target_clock_replay(
            meta,
            manifest,
            cas,
            kernel_id,
            "wasm_int",
            wasm_receipt_id,
            &base_cfg,
            &work_dir.join("overhead_baseline"),
            repo_root,
            wasm_policy.clone(),
        )?;
        let mut pers_cfg = base_cfg.clone();
        pers_cfg.persist_clock = true;
        let pers_rep = run_single_target_clock_replay(
            meta,
            manifest,
            cas,
            kernel_id,
            "wasm_int",
            wasm_receipt_id,
            &pers_cfg,
            &work_dir.join("overhead_persisted"),
            repo_root,
            wasm_policy,
        )?;
        let writes = pers_rep.persist_writes.max(1);
        let overhead_total = (pers_rep.elapsed_us as i64) - (base_rep.elapsed_us as i64);
        Some(ClockPersistenceOverhead {
            baseline_elapsed_us: base_rep.elapsed_us,
            persisted_elapsed_us: pers_rep.elapsed_us,
            persist_writes: pers_rep.persist_writes,
            total_persisted_bytes: pers_rep.total_persisted_bytes,
            avg_bytes_per_write: pers_rep.total_persisted_bytes / writes,
            overhead_us_total: overhead_total,
            overhead_us_per_write: overhead_total / (writes as i64),
        })
    } else {
        None
    };

    Ok(DualTargetClockReplayReport {
        rv64,
        wasm,
        projections_match,
        verdicts_match,
        final_states_match,
        memory_bounded,
        persistence_overhead,
    })
}

/// Live cross-target host migration (`rv64im -> wasm_int`) via `CanonicalCheckpoint`, proving
/// that armed deadlines and correlation keys survive migration intact and resolve on the new host.
#[allow(clippy::too_many_arguments)]
pub fn run_host_migration_clock_replay(
    meta: &MachineRuntimeMeta,
    manifest: &CapabilityManifest,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    rv64_receipt_id: Option<Digest>,
    wasm_receipt_id: Option<Digest>,
    policy: ClockPolicy,
    init_state: Option<Vec<u64>>,
    work_dir: &Path,
    repo_root: &Path,
    wasm_policy: WasmLaunchConfig,
) -> Result<HostMigrationClockReport, String> {
    fs::create_dir_all(work_dir).map_err(|e| {
        format!(
            "failed to create migration work_dir {}: {e}",
            work_dir.display()
        )
    })?;
    let state_file = work_dir.join("migrating_service.json");
    let cp_file = work_dir.join("migration_checkpoint.json");
    let _ = fs::remove_file(&state_file);
    let _ = fs::remove_file(clock_monitor_path(&state_file));
    let _ = fs::remove_file(&cp_file);

    // 1. Run on verified rv64im host, execute a verified transfer, and arm two open deadlines.
    let mut rv64_rt = load_runtime_for_target(
        meta,
        manifest,
        cas,
        kernel_id,
        "rv64im",
        rv64_receipt_id,
        Some(state_file.clone()),
        init_state,
        true,
        repo_root,
        wasm_policy.clone(),
    )?;
    let rv64_rid = rv64_rt.receipt_id();
    rv64_rt.attach_clock_monitor(policy, DurableClockState::init(1, 10, "host-rv64-a"))?;
    let _ = rv64_rt.process_command(0, [0, 1, 7])?;
    let _ = rv64_rt.step_clock_monitor(ClockMonitorEvent::Trigger {
        correlation_id: 9001,
        deadline_ticks: Some(15),
        obligation_tag: "cross_host_tx_1".into(),
        sample: Some(ClockSample::new(1, 11)),
    })?;
    let _ = rv64_rt.step_clock_monitor(ClockMonitorEvent::Trigger {
        correlation_id: 9002,
        deadline_ticks: Some(20),
        obligation_tag: "cross_host_tx_2".into(),
        sample: Some(ClockSample::new(1, 12)),
    })?;
    let pending_before = rv64_rt
        .clock_monitor()
        .map_or(0, |m| m.active_obligations().len());

    // 2. Export CanonicalCheckpoint (carries authenticated ClockMonitorSnapshot!).
    let schema = meta.checkpoint_schema_fields();
    let codec = BuiltinReprCodec::Direct;
    let cp = rv64_rt.export_checkpoint(&codec, schema.clone(), 1, None)?;
    cp.save_atomic(&cp_file, cas.root())?;
    let cp_sha = cp.checkpoint_sha256;
    drop(rv64_rt);

    // 3. Import atomically onto verified wasm_int host via CanonicalCheckpoint.
    let loaded_cp = wrela_serve_core::CanonicalCheckpoint::load_and_verify(&cp_file)?;
    let import_req = CheckpointImportRequest {
        state_file: &state_file,
        target_meta: meta,
        expected_schema: &schema,
        target_codec: &codec,
        cas,
        kernel_id,
        repo_root: Some(repo_root),
        target_name: Some("wasm_int"),
        target_id: None,
        pinned_receipt_id: wasm_receipt_id,
        memory_mode: None,
        execution_plan_id: None,
        host_capabilities: None,
        allow_budget_mismatch: true,
        secret_handoff_file: None,
        crash_point: SwapCrashPoint::None,
    };
    let import_rep = import_checkpoint_atomic(&loaded_cp, &import_req, |_| Ok(()))?;

    // 4. Boot verified wasm_int host, verify deadlines & correlation keys survived migration!
    let mut wasm_rt = load_runtime_for_target(
        meta,
        manifest,
        cas,
        kernel_id,
        "wasm_int",
        Some(import_rep.target_receipt_id),
        Some(state_file),
        None,
        true,
        repo_root,
        wasm_policy,
    )?;
    let _ = wasm_rt.step_clock_monitor(ClockMonitorEvent::HostMigrate {
        new_epoch: None,
        new_tick: Some(14),
        new_host_id: "host-wasm-b".into(),
        preserve_deadlines: true,
    })?;
    let preserved_ids: Vec<u64> = wasm_rt
        .clock_monitor()
        .map(|m| {
            m.active_obligations()
                .iter()
                .map(|o| o.correlation_id)
                .collect()
        })
        .unwrap_or_default();
    let pending_after = preserved_ids.len();

    // 5. Execute a verified transfer on wasm_int and resolve both migrated obligations cleanly!
    let _ = wasm_rt.process_command(0, [1, 2, 3])?;
    let _ = wasm_rt.step_clock_monitor(ClockMonitorEvent::Response {
        correlation_id: 9001,
        sample: Some(ClockSample::new(1, 16)),
    })?;
    let _ = wasm_rt.step_clock_monitor(ClockMonitorEvent::Response {
        correlation_id: 9002,
        sample: Some(ClockSample::new(1, 18)),
    })?;

    let final_diagnostics = wasm_rt
        .temporal_diagnostics()
        .ok_or("clock monitor missing after host migration")?;
    Ok(HostMigrationClockReport {
        behavior_id: meta.behavior_id,
        rv64_receipt_id: rv64_rid,
        wasm_receipt_id: import_rep.target_receipt_id,
        checkpoint_sha256: cp_sha,
        pending_before_migration: pending_before,
        pending_after_migration: pending_after,
        preserved_correlation_ids: preserved_ids,
        final_diagnostics,
        final_state: wasm_rt.state().to_vec(),
    })
}

/// Helper building `MachineRuntimeMeta` + permissive `CapabilityManifest` from a checked spec.
pub fn runtime_meta_from_checked_spec(
    checked: &wrela_spec::CheckedSpec,
) -> Result<(MachineRuntimeMeta, CapabilityManifest), String> {
    let wrela_spec::LoweredSpec::Machine(ref m) = checked.lowered else {
        return Err(format!(
            "spec '{}' is not a machine spec (clock replay requires a machine spec)",
            checked.name()
        ));
    };
    let durable_word_indices: Vec<usize> = m
        .fields
        .iter()
        .filter(|f| matches!(f.durability, wrela_spec::Durability::Durable))
        .flat_map(|f| f.offset..(f.offset + f.word_count))
        .collect();
    let handlers: Vec<HandlerDesc> = m
        .handler_metas
        .iter()
        .map(|h| HandlerDesc {
            cmd_id: h.cmd_id,
            name: h.name.clone(),
            arg_count: h.arg_count,
        })
        .collect();
    let effects: Vec<wrela_serve_core::EffectDesc> = m
        .effects
        .iter()
        .map(|e| wrela_serve_core::EffectDesc {
            tag: e.tag,
            name: e.name.clone(),
            arity: e.arity,
        })
        .collect();
    let allowed_effects: Vec<String> = effects.iter().map(|e| e.name.clone()).collect();
    let meta = MachineRuntimeMeta {
        spec_name: checked.name().to_string(),
        behavior_id: to_admit_behavior_id(checked.behavior_id),
        deploy_id: to_admit_deploy_id(checked.deploy_id),
        state_word_count: m.state_word_count,
        durable_word_indices,
        default_init_words: vec![0u64; m.state_word_count],
        abi_secret_indices: Vec::new(),
        secret_mask: SecretMask::default(),
        handlers,
        effects,
        max_effects: checked.max_effects() as usize,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: None,
    };
    let manifest = CapabilityManifest {
        allowed_effects,
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };
    Ok((meta, manifest))
}

/// Public CLI handler for `wrela dst --clock-replay ...`.
pub fn cmd_dst_clock_replay(args: &[String]) -> Result<(), String> {
    let f = cli::DstFlags::parse(
        args,
        &[
            "--spec",
            "--target",
            "--clock-faults",
            "--clock-policy",
            "--ticks",
            "--seed",
            "--guest-stride",
            "--max-step-delta",
            "--max-stall-ticks",
            "--max-skew-ticks",
            "--max-pending-deadlines",
            "--default-deadline-ticks",
            "--init-state",
            "--rv64-receipt",
            "--wasm-receipt",
            "--work-dir",
            "--cas",
            "--root",
        ],
        &[
            "--clock-replay",
            "--no-persist-clock",
            "--measure-overhead",
            "--allow-budget-mismatch",
            "--json",
        ],
    )?;

    let spec_path = Path::new(f.req_str("--spec")?);
    let root = cli::resolve_repo_root(f.flag_str("--root"));
    let cas = cli::resolve_cas_store(f.flag_str("--cas"), &root);
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = cli::load_and_check_spec(spec_path, &root)?;
    let (meta, manifest) = runtime_meta_from_checked_spec(&checked)?;

    let mut cfg = ClockReplayConfig::default();
    cfg.seed = f.parse_u64_opt("--seed", cfg.seed)?;
    cfg.ticks = f.parse_u64_opt("--ticks", cfg.ticks)?;
    cfg.guest_step_stride = f.parse_u64_opt("--guest-stride", cfg.guest_step_stride)?;
    cfg.persist_clock = !f.flag_bool("--no-persist-clock");
    cfg.measure_persistence_overhead = f.flag_bool("--measure-overhead");
    cfg.allow_budget_mismatch = true;
    if let Some(raw) = f.flag_str("--target") {
        cfg.target = ClockReplayTarget::parse(raw)?;
    }
    if let Some(raw) = f.flag_str("--clock-faults") {
        cfg.profile = ClockFaultProfile::parse(raw)?;
    }
    if let Some(raw) = f.flag_str("--clock-policy") {
        cfg.policy.mode = ClockPolicyMode::parse(raw)?;
    }
    cfg.policy.max_step_delta = f.parse_u64_opt("--max-step-delta", cfg.policy.max_step_delta)?;
    cfg.policy.max_stall_ticks =
        f.parse_u64_opt("--max-stall-ticks", cfg.policy.max_stall_ticks)?;
    cfg.policy.max_skew_ticks = f.parse_u64_opt("--max-skew-ticks", cfg.policy.max_skew_ticks)?;
    cfg.policy.max_pending_deadlines =
        f.parse_usize_opt("--max-pending-deadlines", cfg.policy.max_pending_deadlines)?;
    cfg.policy.default_deadline_ticks = f.parse_u64_opt(
        "--default-deadline-ticks",
        cfg.policy.default_deadline_ticks,
    )?;
    if let Some(raw) = f.flag_str("--init-state") {
        cfg.init_state = Some(cli::parse_u64_csv(raw)?);
    }

    let rv64_receipt = f
        .flag_str("--rv64-receipt")
        .map(|h| Digest::from_hex(h).map_err(|e| format!("invalid --rv64-receipt: {e}")))
        .transpose()?;
    let wasm_receipt = f
        .flag_str("--wasm-receipt")
        .map(|h| Digest::from_hex(h).map_err(|e| format!("invalid --wasm-receipt: {e}")))
        .transpose()?;

    let work_dir = match f.flag_str("--work-dir") {
        Some(p) => PathBuf::from(p),
        None => std::env::temp_dir().join(format!(
            "wrela_clock_replay_{}_{}",
            std::process::id(),
            cfg.seed
        )),
    };
    let json_out = f.flag_bool("--json");

    match cfg.target {
        ClockReplayTarget::Dual => {
            let rep = run_paired_dual_target_clock_replay(
                &meta,
                &manifest,
                &cas,
                kernel_id,
                rv64_receipt,
                wasm_receipt,
                &cfg,
                &work_dir,
                &root,
                WasmLaunchConfig::default(),
            )?;
            if json_out {
                println!("{}", rep.to_json().to_pretty_string());
            } else {
                print!("{}", rep.format_summary());
            }
        }
        ClockReplayTarget::Rv64Im => {
            let rep = run_single_target_clock_replay(
                &meta,
                &manifest,
                &cas,
                kernel_id,
                "rv64im",
                rv64_receipt,
                &cfg,
                &work_dir,
                &root,
                WasmLaunchConfig::default(),
            )?;
            if json_out {
                println!("{}", rep.to_json().to_pretty_string());
            } else {
                print!("{}", rep.format_summary());
            }
        }
        ClockReplayTarget::WasmInt => {
            let rep = run_single_target_clock_replay(
                &meta,
                &manifest,
                &cas,
                kernel_id,
                "wasm_int",
                wasm_receipt,
                &cfg,
                &work_dir,
                &root,
                WasmLaunchConfig::default(),
            )?;
            if json_out {
                println!("{}", rep.to_json().to_pretty_string());
            } else {
                print!("{}", rep.format_summary());
            }
        }
    }
    Ok(())
}
