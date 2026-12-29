#![forbid(unsafe_code)]

//! Seeded 1,000-tick Multicore Deterministic Simulation Tester (`wrela dst --multicore`).
//!
//! Executes REAL `.cas/`-verified `rv64im`, `wasm_int`, and `wasm_simd128` binaries
//! through Tier 1 `IsolatedWorkerPool`, `PartitionedServicePool`, `ResidentDeltaStore`,
//! `CanonicalCheckpoint`, and `TemporalMonitor` under deterministic seeded:
//! - Worker turnover (periodic crash/replacement, epoch fence advancement, active worker
//!   count transitions `W = 1 -> 2 -> 4 -> 2`),
//! - Storage faults (pre-fsync discard, post-fsync persistence, WAL tail truncation,
//!   and interrupted compaction recovery via `recover_resident_store`),
//! - Live target/profile swaps (`rv64im <-> wasm_int <-> wasm_simd128`) through verified
//!   `CanonicalCheckpoint` serialization and integrity checks,
//! - Bounded-queue saturation & explicit backpressure rejection (`QueueSaturated`, zero
//!   partial commits),
//! - Clock & temporal-monitor checks (bounded deadlines, identical ticks within stall
//!   bound, out-of-order/duplicate replies, periodic epoch reboot + revalidation),
//! - Hard-minimum worker rejection (`InsufficientWorkers`) and unsupported-host scalar
//!   selection vs mandatory SIMD refusal.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, ComponentBinding, ComponentRole,
    CompositionStyle, CostBound, ExecutionPlanDescriptor, HeadSlot, HostCapabilities,
    HostCapabilityProbe, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    SelectionConstraints, TargetDescriptor, TargetId, atomic_write, classify_rv64_niche,
    classify_wasm_adapter_niche, classify_wasm_niche, classify_wasm_simd_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};
use wrela_serve_core::{
    CanonicalCheckpoint, CanonicalStateField, CanonicalValue, CheckpointFieldDurability,
    CheckpointFieldSchema, ClockMonitorEvent, ClockPolicy, ClockPolicyMode, ClockSample,
    CompactionCrashPoint, DEFAULT_PINNED_ADAPTER_SHA256, DispatchedEffect, DurableClockState,
    EpochRevalidationEvidence, IsolatedWorkerPool, MAX_RESIDENT_KV_KEYS, ParallelError,
    ParallelFaultSpec, ParallelPoolConfig, PartitionedRequest, PartitionedServicePool,
    PureWorkerInput, RESIDENT_DEFAULT_SCHEMA_VERSION, RESIDENT_DELTA_WAL_MAGIC, ResidentDeltaStore,
    ResidentSnapshot, ResumeBinding, SecretHandoffMeta, TemporalMonitor, TemporalOutcome,
    WorkerCountPolicy, atomic_write_private, default_parallel_budget_for_target, delta_wal_path,
    encode_canonical_map_delta, encode_dot_u16_wasm_frame, recover_resident_store,
};

use crate::{SplitMix64, cli};

pub const MULTICORE_DST_TRACE_DOMAIN: &str = "wrela.dst.multicore.trace";
pub const MULTICORE_DST_PROJECTION_DOMAIN: &str = "wrela.dst.multicore.projection";

static MC_DST_SEQ: AtomicU64 = AtomicU64::new(0);

/// Configuration for `wrela dst --multicore`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MulticoreDstConfig {
    pub seed: u64,
    pub ticks: u64,
    pub worker_schedule: Vec<u32>,
    pub max_queue_depth: usize,
    pub turnover_rate: u8,
    pub storage_fault_rate: u8,
    pub backpressure_rate: u8,
    pub swap_interval: u64,
    pub reboot_interval: u64,
}

impl Default for MulticoreDstConfig {
    fn default() -> Self {
        Self {
            seed: 3601,
            ticks: 1_000,
            worker_schedule: vec![1, 2, 4, 2],
            max_queue_depth: 16,
            turnover_rate: 8,
            storage_fault_rate: 6,
            backpressure_rate: 5,
            swap_interval: 40,
            reboot_interval: 250,
        }
    }
}

/// Complete deterministic report from a seeded multicore DST run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MulticoreDstReport {
    pub seed: u64,
    pub ticks_executed: u64,
    pub worker_schedule: Vec<u32>,
    pub max_queue_depth: usize,
    pub requests_processed: u64,
    pub requests_accepted: u64,
    pub requests_rejected_business: u64,
    pub concurrent_partitioned_batches: u64,
    pub concurrent_pure_batches: u64,
    pub rv64_steps: u64,
    pub wasm_int_steps: u64,
    pub wasm_simd_steps: u64,
    pub worker_turnovers: u64,
    pub worker_crashes_injected: u64,
    pub worker_replacements: u64,
    pub stale_epoch_rejections: u64,
    pub storage_pre_fsync_faults: u64,
    pub storage_post_fsync_faults: u64,
    pub storage_wal_truncations: u64,
    pub storage_compaction_faults: u64,
    pub lost_deltas: u64,
    pub target_profile_swaps: u64,
    pub canonical_checkpoints_verified: u64,
    pub backpressure_bursts_injected: u64,
    pub backpressure_rejections: u64,
    pub clock_ticks_observed: u64,
    pub clock_obligations_resolved: u64,
    pub clock_reboots_revalidated: u64,
    pub clock_verdict: String,
    pub clock_max_active_obligations: usize,
    pub clock_safety_violations: u64,
    pub hard_min_worker_rejection_verified: bool,
    pub unsupported_host_scalar_selection_verified: bool,
    pub safety_violations: u64,
    pub total_committed_effects: u64,
    pub final_key_states: BTreeMap<u64, (u64, Vec<u64>)>,
    pub trace_digest: Digest,
    pub projection_digest: Digest,
    pub elapsed_us: u64,
}

impl MulticoreDstReport {
    pub fn to_json(&self) -> JsonValue {
        let state_entries: Vec<JsonValue> = self
            .final_key_states
            .iter()
            .map(|(&k, (seq, words))| {
                JsonValue::object(vec![
                    ("key", JsonValue::Uint(k)),
                    ("seq", JsonValue::Uint(*seq)),
                    (
                        "public_state",
                        JsonValue::Array(words.iter().copied().map(JsonValue::Uint).collect()),
                    ),
                ])
            })
            .collect();

        JsonValue::object(vec![
            ("seed", JsonValue::Uint(self.seed)),
            ("ticks_executed", JsonValue::Uint(self.ticks_executed)),
            (
                "worker_schedule",
                JsonValue::Array(
                    self.worker_schedule
                        .iter()
                        .map(|&w| JsonValue::Uint(w as u64))
                        .collect(),
                ),
            ),
            ("max_queue_depth", JsonValue::from(self.max_queue_depth)),
            (
                "requests_processed",
                JsonValue::Uint(self.requests_processed),
            ),
            ("requests_accepted", JsonValue::Uint(self.requests_accepted)),
            (
                "requests_rejected_business",
                JsonValue::Uint(self.requests_rejected_business),
            ),
            (
                "concurrent_partitioned_batches",
                JsonValue::Uint(self.concurrent_partitioned_batches),
            ),
            (
                "concurrent_pure_batches",
                JsonValue::Uint(self.concurrent_pure_batches),
            ),
            ("rv64_steps", JsonValue::Uint(self.rv64_steps)),
            ("wasm_int_steps", JsonValue::Uint(self.wasm_int_steps)),
            ("wasm_simd_steps", JsonValue::Uint(self.wasm_simd_steps)),
            ("worker_turnovers", JsonValue::Uint(self.worker_turnovers)),
            (
                "worker_crashes_injected",
                JsonValue::Uint(self.worker_crashes_injected),
            ),
            (
                "worker_replacements",
                JsonValue::Uint(self.worker_replacements),
            ),
            (
                "stale_epoch_rejections",
                JsonValue::Uint(self.stale_epoch_rejections),
            ),
            (
                "storage_pre_fsync_faults",
                JsonValue::Uint(self.storage_pre_fsync_faults),
            ),
            (
                "storage_post_fsync_faults",
                JsonValue::Uint(self.storage_post_fsync_faults),
            ),
            (
                "storage_wal_truncations",
                JsonValue::Uint(self.storage_wal_truncations),
            ),
            (
                "storage_compaction_faults",
                JsonValue::Uint(self.storage_compaction_faults),
            ),
            ("lost_deltas", JsonValue::Uint(self.lost_deltas)),
            (
                "target_profile_swaps",
                JsonValue::Uint(self.target_profile_swaps),
            ),
            (
                "canonical_checkpoints_verified",
                JsonValue::Uint(self.canonical_checkpoints_verified),
            ),
            (
                "backpressure_bursts_injected",
                JsonValue::Uint(self.backpressure_bursts_injected),
            ),
            (
                "backpressure_rejections",
                JsonValue::Uint(self.backpressure_rejections),
            ),
            (
                "clock_ticks_observed",
                JsonValue::Uint(self.clock_ticks_observed),
            ),
            (
                "clock_obligations_resolved",
                JsonValue::Uint(self.clock_obligations_resolved),
            ),
            (
                "clock_reboots_revalidated",
                JsonValue::Uint(self.clock_reboots_revalidated),
            ),
            (
                "clock_verdict",
                JsonValue::from(self.clock_verdict.as_str()),
            ),
            (
                "clock_max_active_obligations",
                JsonValue::from(self.clock_max_active_obligations),
            ),
            (
                "clock_safety_violations",
                JsonValue::Uint(self.clock_safety_violations),
            ),
            (
                "hard_min_worker_rejection_verified",
                JsonValue::Bool(self.hard_min_worker_rejection_verified),
            ),
            (
                "unsupported_host_scalar_selection_verified",
                JsonValue::Bool(self.unsupported_host_scalar_selection_verified),
            ),
            ("safety_violations", JsonValue::Uint(self.safety_violations)),
            (
                "total_committed_effects",
                JsonValue::Uint(self.total_committed_effects),
            ),
            ("final_key_states", JsonValue::Array(state_entries)),
            ("trace_digest", JsonValue::Str(self.trace_digest.to_hex())),
            (
                "projection_digest",
                JsonValue::Str(self.projection_digest.to_hex()),
            ),
            ("elapsed_us", JsonValue::Uint(self.elapsed_us)),
        ])
    }

    pub fn format_summary(&self) -> String {
        format!(
            "MULTICORE-DST PASSED (seed={}, ticks={}, schedule={:?}, reqs={}, conc_part={}, conc_pure={}, rv64={}, wasm_int={}, wasm_simd={}, turnovers={}, crashes={}, storage_faults={}, swaps={}, backpressure={}, clock={}, lost_deltas={}, safety_violations={}, projection={}, trace={}, elapsed_us={})\n",
            self.seed,
            self.ticks_executed,
            self.worker_schedule,
            self.requests_processed,
            self.concurrent_partitioned_batches,
            self.concurrent_pure_batches,
            self.rv64_steps,
            self.wasm_int_steps,
            self.wasm_simd_steps,
            self.worker_turnovers,
            self.worker_crashes_injected,
            self.storage_pre_fsync_faults
                + self.storage_post_fsync_faults
                + self.storage_wal_truncations
                + self.storage_compaction_faults,
            self.target_profile_swaps,
            self.backpressure_rejections,
            self.clock_verdict,
            self.lost_deltas,
            self.safety_violations,
            self.projection_digest,
            self.trace_digest,
            self.elapsed_us
        )
    }
}

// ===========================================================================
// Verified Fixture Installation Helpers (Real `.cas/` Objects & Receipts)
// ===========================================================================

fn kernel_names_6() -> Vec<String> {
    vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ]
}

fn wasm_scalar_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
    ]
}

fn wasm_simd_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
        "WrelaTargets.Isa.WasmSeqTarget".into(),
        "WrelaTargets.Isa.WasmSimd".into(),
        "WrelaTargets.Isa.WasmSimdTarget".into(),
    ]
}

fn write_cas_obj(cas: &CasStore, bytes: &[u8]) -> Result<Digest, String> {
    let d = sha256(bytes);
    atomic_write(&cas.object_path(d), bytes).map_err(|e| format!("write cas obj: {e}"))?;
    Ok(d)
}

fn write_cas_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target_digest: Digest,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) -> Result<(), String> {
    let prev = cas
        .read_head(slot)
        .map_err(|e| e.to_string())?
        .map(|h| h.record_digest);
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: reason.into(),
    };
    let rd = write_cas_obj(cas, &rec.to_json().to_canonical_string().into_bytes())?;
    atomic_write(
        &cas.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .map_err(|e| format!("write cas head: {e}"))
}

/// Import-free 36-page Wasm keyed vault machine (`state = [secret_blob: u64, pub_count: u64]`):
/// - `cmd == 0`: `pub_count += a0`, `secret_blob = a1`, emits `audit(a1, pub_count)`, reply = `pub_count`
/// - `cmd == 1`: clean business reject (`status = -3`)
fn build_wasm_keyed_counter_bytes() -> Vec<u8> {
    fn push_leb_u32(out: &mut Vec<u8>, mut v: u32) {
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            out.push(b);
            if v == 0 {
                break;
            }
        }
    }
    fn push_leb_i32(out: &mut Vec<u8>, mut v: i32) {
        loop {
            let byte = (v & 0x7f) as u8;
            v >>= 7;
            let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
            out.push(if done { byte } else { byte | 0x80 });
            if done {
                break;
            }
        }
    }
    fn push_sec(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
        out.push(id);
        push_leb_u32(out, payload.len() as u32);
        out.extend_from_slice(payload);
    }

    let mut m = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    push_sec(&mut m, 1, &[1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]);
    push_sec(&mut m, 3, &[1, 0]);
    push_sec(&mut m, 5, &[1, 1, 36, 36]);
    let mut exp = vec![2, 6];
    exp.extend_from_slice(b"memory");
    exp.extend_from_slice(&[0x02, 0x00, 12]);
    exp.extend_from_slice(b"handle_frame");
    exp.extend_from_slice(&[0x00, 0x00]);
    push_sec(&mut m, 7, &exp);

    // Locals: 2=cmd, 3=a0, 4=a1, 5=next_pub
    let mut body = vec![1, 4, 0x7e];
    // if mode != 1 -> return -1
    body.extend_from_slice(&[0x20, 0, 0x41, 1, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b]);
    // if in_len != 32 -> return -2
    body.extend_from_slice(&[0x20, 1, 0x41, 32, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b]);
    for (addr, local) in [(0x002000i32, 2u8), (0x002008, 3), (0x002010, 4)] {
        body.push(0x41);
        push_leb_i32(&mut body, addr);
        body.extend_from_slice(&[0x29, 3, 0, 0x21, local]);
    }
    // if cmd == 1 -> return -3
    body.extend_from_slice(&[0x20, 2, 0x42, 1, 0x51, 0x04, 0x40, 0x41, 0x7d, 0x0f, 0x0b]);
    // if cmd != 0 -> return -4
    body.extend_from_slice(&[0x20, 2, 0x42, 0, 0x52, 0x04, 0x40, 0x41, 0x7c, 0x0f, 0x0b]);
    // next_pub = load64(0x1008) + a0
    body.push(0x41);
    push_leb_i32(&mut body, 0x001008);
    body.extend_from_slice(&[0x29, 3, 0, 0x20, 3, 0x7c, 0x21, 5]);
    // store secret = a1 @ 0x1000, pub = next_pub @ 0x1008, reply = next_pub @ 0x104000
    for (addr, local) in [(0x001000i32, 4u8), (0x001008, 5), (0x104000, 5)] {
        body.push(0x41);
        push_leb_i32(&mut body, addr);
        body.extend_from_slice(&[0x20, local, 0x37, 3, 0]);
    }
    // effect [0, a1, next_pub, 0] @ 0x208000..0x208018
    body.push(0x41);
    push_leb_i32(&mut body, 0x208000);
    body.extend_from_slice(&[0x42, 0, 0x37, 3, 0]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x208008);
    body.extend_from_slice(&[0x20, 4, 0x37, 3, 0]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x208010);
    body.extend_from_slice(&[0x20, 5, 0x37, 3, 0]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x208018);
    body.extend_from_slice(&[0x42, 0, 0x37, 3, 0]);
    body.push(0x41);
    push_leb_i32(&mut body, 0x2000_0008i32);
    body.push(0x0b);

    let mut code = vec![1];
    push_leb_u32(&mut code, body.len() as u32);
    code.extend_from_slice(&body);
    push_sec(&mut m, 10, &code);
    m
}

const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((rd & 0x1f) << 7)
        | 0x03
}
const fn enc_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
    let u = (imm12 as u32) & 0x0fff;
    ((u >> 5) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((u & 0x1f) << 7)
        | 0x23
}
const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_mul(rd: u32, rs1: u32, rs2: u32) -> u32 {
    (0x01 << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
const fn enc_bgeu(rs1: u32, rs2: u32, imm_bytes: i32) -> u32 {
    let u = imm_bytes as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x7 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}
const fn enc_bne(rs1: u32, rs2: u32, imm_bytes: i32) -> u32 {
    let u = imm_bytes as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x1 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}
const fn enc_jal(rd: u32, imm_bytes: i32) -> u32 {
    let u = imm_bytes as u32;
    let b20 = (u >> 20) & 1;
    let b10_1 = (u >> 1) & 0x3ff;
    let b11 = (u >> 11) & 1;
    let b19_12 = (u >> 12) & 0xff;
    (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 0x1f) << 7) | 0x6f
}
const RET: u32 = 0x0000_8067;

fn rv64_keyed_counter_words() -> Vec<u32> {
    vec![
        enc_ld(5, 10, 0),
        enc_ld(6, 10, 8),
        enc_bne(12, 0, 48),
        enc_add(6, 6, 13),
        enc_sd(16, 14, 0),
        enc_sd(16, 6, 8),
        enc_sd(17, 0, 0),
        enc_sd(17, 14, 8),
        enc_sd(17, 6, 16),
        enc_sd(17, 0, 24),
        enc_addi(10, 0, 0),
        enc_addi(11, 6, 0),
        enc_addi(12, 0, 1),
        RET,
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_addi(10, 0, 1),
        enc_addi(11, 0, 0),
        enc_addi(12, 0, 0),
        RET,
    ]
}

fn rv64_dot_u16_words() -> Vec<u32> {
    vec![
        enc_addi(5, 0, 0),
        enc_addi(6, 0, 0),
        enc_bgeu(6, 11, 32),
        enc_ld(7, 10, 0),
        enc_ld(28, 10, 8),
        enc_mul(29, 7, 28),
        enc_add(5, 5, 29),
        enc_addi(10, 10, 16),
        enc_addi(6, 6, 2),
        enc_jal(0, -28),
        enc_addi(10, 5, 0),
        RET,
    ]
}

fn install_verified_adapter(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
) -> Result<Digest, String> {
    let adapter_path = root.join("cas_seed/targets/wasm/adapter/frame_adapter.wasm");
    let adapter_bytes = fs::read(&adapter_path).map_err(|e| {
        format!(
            "failed reading frame_adapter.wasm at {}: {e}",
            adapter_path.display()
        )
    })?;
    if sha256(&adapter_bytes).to_hex() != DEFAULT_PINNED_ADAPTER_SHA256 {
        return Err("frame_adapter.wasm digest does not match pinned adapter sha256".into());
    }
    let mods = wasm_scalar_modules();
    let cone = target_cone_identity_digest(root, &mods).map_err(|e| e.to_string())?;
    let ch_d = write_cas_obj(cas, b"dst_adapter_challenge")?;
    let pr_d = write_cas_obj(cas, b"dst_adapter_proof")?;
    let bin_d = write_cas_obj(cas, &adapter_bytes)?;
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AdapterAdmission,
            None,
            None,
            TargetDescriptor::wasm_frame_adapter(),
            bin_d,
            adapter_bytes.len() as u64,
            0,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            None,
            Some(ch_d),
            Some(pr_d),
            None,
            Vec::new(),
            CostBound::from_linear(0, 1, 0, 0, 0, 0, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_adapter_niche(&adapter_bytes),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, &receipt.body.canonical_json_bytes())?;
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    write_cas_head(
        cas,
        &HeadSlot::Adapter(bin_d),
        receipt.receipt_id,
        kid,
        cone,
        "install verified adapter",
    )?;
    Ok(receipt.receipt_id)
}

#[allow(clippy::too_many_arguments)]
fn install_component_receipt(
    cas: &CasStore,
    root: &Path,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    target_name: &str,
    bin_bytes: &[u8],
    max_effects: u64,
) -> Result<(Digest, TargetDescriptor), String> {
    let td = TargetDescriptor::for_registered_target(target_name)?;
    let (mods, cone, niche) = match target_name {
        "wasm_int" => {
            let m = wasm_scalar_modules();
            let c = target_cone_identity_digest(root, &m).map_err(|e| e.to_string())?;
            (
                m,
                c,
                classify_wasm_niche(bin_bytes, false, CompositionStyle::Standalone),
            )
        }
        "wasm_simd128" => {
            let m = wasm_simd_modules();
            let c = target_cone_identity_digest(root, &m).map_err(|e| e.to_string())?;
            (
                m,
                c,
                classify_wasm_simd_niche(bin_bytes, false, CompositionStyle::Standalone),
            )
        }
        _ => {
            let words: Vec<u32> = bin_bytes
                .as_chunks::<4>()
                .0
                .iter()
                .map(|c| u32::from_le_bytes(*c))
                .collect();
            (
                Vec::new(),
                TargetConeId::empty(),
                classify_rv64_niche(&words, false, CompositionStyle::Standalone),
            )
        }
    };
    write_cas_obj(cas, bin_bytes)?;
    write_cas_obj(cas, b"multicore_dst_spec_fixture")?;
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            td.clone(),
            sha256(bin_bytes),
            bin_bytes.len() as u64,
            max_effects,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            Some(sha256(b"multicore_dst_spec_fixture")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
            1,
            64,
            CompositionStyle::Standalone,
            niche,
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, &receipt.body.canonical_json_bytes())?;
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .map_err(|e| e.to_string())?;

    let lock = cas.lock_exclusive().map_err(|e| e.to_string())?;
    let mut arch = cas
        .read_archive_with_lock(&lock, bid)
        .map_err(|e| e.to_string())?
        .map(|(_, a)| a)
        .unwrap_or_default();
    drop(lock);
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_cas_obj(cas, &arch.to_json().to_canonical_string().into_bytes())?;
    write_cas_head(
        cas,
        &HeadSlot::Archive(bid),
        ab,
        kid,
        cone,
        "update archive",
    )?;

    let mut idx = cas
        .read_candidate_index(bid)
        .map_err(|e| e.to_string())?
        .map(|(_, _, i)| i)
        .unwrap_or_else(|| CandidateIndex::new(bid));
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .map_err(|e| e.to_string())?;
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_cas_obj(cas, &idx.to_json().to_canonical_string().into_bytes())?;
    write_cas_head(
        cas,
        &HeadSlot::Candidates(bid),
        ib,
        kid,
        cone,
        "install verified candidate",
    )?;
    Ok((receipt.receipt_id, td))
}

fn ref_dot_u16(a: &[u16], b: &[u16]) -> u64 {
    a.iter()
        .zip(b.iter())
        .map(|(&x, &y)| (x as u64) * (y as u64))
        .sum()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ActiveComputeProfile {
    WasmInt,
    WasmSimd,
    Rv64Im,
}

impl ActiveComputeProfile {
    fn as_str(self) -> &'static str {
        match self {
            Self::WasmInt => "wasm_int",
            Self::WasmSimd => "wasm_simd128",
            Self::Rv64Im => "rv64im",
        }
    }

    fn next(self) -> Self {
        match self {
            Self::WasmInt => Self::WasmSimd,
            Self::WasmSimd => Self::Rv64Im,
            Self::Rv64Im => Self::WasmInt,
        }
    }
}

/// Runs a complete seeded `ticks`-tick (default 1,000-tick) multicore DST session using
/// REAL `.cas/`-verified `rv64im`, `wasm_int`, and `wasm_simd128` binaries.
pub fn run_multicore_dst(
    cfg: &MulticoreDstConfig,
    repo_root: &Path,
) -> Result<MulticoreDstReport, String> {
    if cfg.ticks == 0 {
        return Err("multicore DST requires ticks >= 1".into());
    }
    if cfg.worker_schedule.is_empty() || cfg.worker_schedule.contains(&0) {
        return Err("worker_schedule must be non-empty with all counts >= 1".into());
    }
    if cfg.max_queue_depth == 0 {
        return Err("max_queue_depth must be >= 1".into());
    }

    let t_start = Instant::now();
    let seq = MC_DST_SEQ.fetch_add(1, Ordering::Relaxed);
    let work_dir = std::env::temp_dir().join(format!(
        "wrela_multicore_dst_s{}_{}_{seq}",
        cfg.seed,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).map_err(|e| format!("create temp dir: {e}"))?;

    let result = run_multicore_dst_inner(cfg, repo_root, &work_dir, t_start);
    let _ = fs::remove_dir_all(&work_dir);
    result
}

fn run_multicore_dst_inner(
    cfg: &MulticoreDstConfig,
    repo_root: &Path,
    work_dir: &Path,
    t_start: Instant,
) -> Result<MulticoreDstReport, String> {
    let cas = CasStore::new(work_dir.join(".cas"));
    let kid = core_kernel_identity_digest(repo_root).map_err(|e| e.to_string())?;
    let did = DeployId::new(sha256(b"wrela_multicore_dst_did"));
    install_verified_adapter(&cas, repo_root, kid)?;

    let bid_stateful = BehaviorId::new(sha256(b"wrela_multicore_dst_keyed_vault"));
    let bid_pure = BehaviorId::new(sha256(b"wrela_multicore_dst_dot_u16"));

    let wasm_vault_bytes = build_wasm_keyed_counter_bytes();
    let rv64_vault_bytes = encode_program_bytes(&rv64_keyed_counter_words());
    let dot_sc_bytes = fs::read(
        repo_root.join("cas_seed/targets/wasm/simd_workloads/dot_product_u16_scalar.wasm"),
    )
    .map_err(|e| format!("read dot_product_u16_scalar.wasm: {e}"))?;
    let dot_si_bytes =
        fs::read(repo_root.join("cas_seed/targets/wasm/simd_workloads/dot_product_u16_simd.wasm"))
            .map_err(|e| format!("read dot_product_u16_simd.wasm: {e}"))?;
    let rv64_dot_bytes = encode_program_bytes(&rv64_dot_u16_words());

    let (wasm_vault_rid, td_wasm_int) = install_component_receipt(
        &cas,
        repo_root,
        bid_stateful,
        did,
        kid,
        "wasm_int",
        &wasm_vault_bytes,
        4,
    )?;
    let (rv64_vault_rid, td_rv64) = install_component_receipt(
        &cas,
        repo_root,
        bid_stateful,
        did,
        kid,
        "rv64im",
        &rv64_vault_bytes,
        4,
    )?;
    let (dot_sc_rid, _) = install_component_receipt(
        &cas,
        repo_root,
        bid_pure,
        did,
        kid,
        "wasm_int",
        &dot_sc_bytes,
        0,
    )?;
    let (dot_si_rid, td_wasm_simd) = install_component_receipt(
        &cas,
        repo_root,
        bid_pure,
        did,
        kid,
        "wasm_simd128",
        &dot_si_bytes,
        0,
    )?;
    let (dot_rv64_rid, _) = install_component_receipt(
        &cas,
        repo_root,
        bid_pure,
        did,
        kid,
        "rv64im",
        &rv64_dot_bytes,
        0,
    )?;

    // -----------------------------------------------------------------------
    // Policy Checks: Hard-minimum worker rejection & unsupported-host scalar selection
    // -----------------------------------------------------------------------
    let min4_plan = ExecutionPlanDescriptor::independent_for_target(
        &td_wasm_int,
        sha256(&dot_sc_bytes),
        vec![ComponentBinding {
            receipt_id: dot_sc_rid,
            role: ComponentRole::Worker,
        }],
        4,
        8,
        0,
        0,
        default_parallel_budget_for_target(&td_wasm_int, 8, 1_000_000, 1_000_000, 1024),
    );
    let min_err = IsolatedWorkerPool::load_verified(
        min4_plan,
        None,
        td_wasm_int.clone(),
        &cas,
        kid,
        ParallelPoolConfig {
            workers: WorkerCountPolicy::Auto,
            host_worker_cap: Some(2),
            repo_root: Some(repo_root.to_path_buf()),
            ..ParallelPoolConfig::default()
        },
    )
    .err()
    .ok_or_else(|| "hard-min worker plan unexpectedly succeeded with cap=2".to_string())?;
    let hard_min_worker_rejection_verified = matches!(
        min_err,
        ParallelError::InsufficientWorkers {
            required: 4,
            available: 2
        }
    );

    let mut no_simd_caps = HostCapabilities::rv64_and_wasm_default();
    no_simd_caps.supported_features.remove("simd128");
    let mandatory_simd_refused = cas
        .select_and_load_verified_executable(
            bid_pure,
            &SelectionConstraints {
                target_name: Some("wasm_simd128".into()),
                ..SelectionConstraints::default()
            },
            Some(&no_simd_caps as &dyn HostCapabilityProbe),
            kid,
            Some(repo_root),
        )
        .is_err();
    let permitted_scalar = cas
        .select_and_load_verified_executable(
            bid_pure,
            &SelectionConstraints {
                target_arch: Some("wasm32".into()),
                ..SelectionConstraints::default()
            },
            Some(&no_simd_caps as &dyn HostCapabilityProbe),
            kid,
            Some(repo_root),
        )
        .map_err(|e| format!("permitted scalar fallback failed: {e}"))?;
    let unsupported_host_scalar_selection_verified =
        mandatory_simd_refused && permitted_scalar.target.isa_profile == "wasm_int";

    // -----------------------------------------------------------------------
    // Helper closures to construct verified pools for any `(target, W)`
    // -----------------------------------------------------------------------
    let max_w = *cfg.worker_schedule.iter().max().unwrap_or(&4).max(&4);
    let secret_words: BTreeSet<usize> = [0usize].into_iter().collect();
    let secret_canary: u64 = 0xDEAD_BEEF_CAFE_BABE;

    let build_part_pool = |use_rv64: bool, w: u32| -> Result<PartitionedServicePool, String> {
        let (td, rid, bytes) = if use_rv64 {
            (&td_rv64, rv64_vault_rid, rv64_vault_bytes.as_slice())
        } else {
            (&td_wasm_int, wasm_vault_rid, wasm_vault_bytes.as_slice())
        };
        let budget = default_parallel_budget_for_target(td, max_w, 1_000_000, 1_000_000, 1024);
        let plan = ExecutionPlanDescriptor::partitioned_for_target(
            td,
            sha256(bytes),
            vec![ComponentBinding {
                receipt_id: rid,
                role: ComponentRole::Owner,
            }],
            1,
            max_w,
            0,
            0,
            budget,
        );
        PartitionedServicePool::load_verified(
            plan,
            None,
            td.clone(),
            vec![0u64, 0u64],
            secret_words.clone(),
            4,
            &cas,
            kid,
            ParallelPoolConfig {
                workers: if w == 1 {
                    WorkerCountPolicy::One
                } else {
                    WorkerCountPolicy::Fixed(w)
                },
                host_worker_cap: Some(max_w),
                max_queue_depth: cfg.max_queue_depth,
                repo_root: Some(repo_root.to_path_buf()),
                ..ParallelPoolConfig::default()
            },
        )
        .map_err(|e| format!("load partitioned pool (rv64={use_rv64}, w={w}): {e}"))
    };

    let build_pure_pool = |profile: ActiveComputeProfile,
                           w: u32|
     -> Result<IsolatedWorkerPool, String> {
        let (td, rid, bytes) = match profile {
            ActiveComputeProfile::WasmInt => (&td_wasm_int, dot_sc_rid, dot_sc_bytes.as_slice()),
            ActiveComputeProfile::WasmSimd => (&td_wasm_simd, dot_si_rid, dot_si_bytes.as_slice()),
            ActiveComputeProfile::Rv64Im => (&td_rv64, dot_rv64_rid, rv64_dot_bytes.as_slice()),
        };
        let budget = default_parallel_budget_for_target(td, max_w, 10_000_000, 10_000_000, 1024);
        let plan = ExecutionPlanDescriptor::independent_for_target(
            td,
            sha256(bytes),
            vec![ComponentBinding {
                receipt_id: rid,
                role: ComponentRole::Worker,
            }],
            1,
            max_w,
            0,
            0,
            budget,
        );
        IsolatedWorkerPool::load_verified(
            plan,
            None,
            td.clone(),
            &cas,
            kid,
            ParallelPoolConfig {
                workers: if w == 1 {
                    WorkerCountPolicy::One
                } else {
                    WorkerCountPolicy::Fixed(w)
                },
                host_worker_cap: Some(max_w),
                max_queue_depth: cfg.max_queue_depth,
                repo_root: Some(repo_root.to_path_buf()),
                ..ParallelPoolConfig::default()
            },
        )
        .map_err(|e| format!("load pure pool ({}, w={w}): {e}", profile.as_str()))
    };

    // -----------------------------------------------------------------------
    // Initialize Tier 1 ResidentDeltaStore + TemporalMonitor + Pools
    // -----------------------------------------------------------------------
    let store_dir = work_dir.join("resident_store");
    fs::create_dir_all(&store_dir).map_err(|e| e.to_string())?;
    let store_path = store_dir.join("multicore.snap");
    let store_binding = ResumeBinding {
        behavior_id: bid_stateful,
        target_id: TargetId(td_wasm_int.target_id().0),
        receipt_id: wasm_vault_rid,
        repr_id: "keyed_vault_direct".into(),
        core_kernel_id: kid,
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch: 1,
    };
    let init_snap = ResidentSnapshot::build(store_binding.clone(), 0, Vec::new(), BTreeMap::new())
        .map_err(|e| format!("build initial snapshot: {e}"))?;
    atomic_write_private(
        &store_path,
        &init_snap.encode_bytes().map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("write initial snapshot: {e}"))?;
    atomic_write_private(&delta_wal_path(&store_path), &[])
        .map_err(|e| format!("write initial empty wal: {e}"))?;
    let mut delta_store = ResidentDeltaStore::open_existing(
        &store_path,
        cas.root(),
        store_binding.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("open ResidentDeltaStore: {e}"))?;

    let clock_policy = ClockPolicy {
        mode: ClockPolicyMode::AuthoritativeEpochClock,
        max_step_delta: 64,
        max_stall_ticks: 4,
        max_skew_ticks: 8,
        max_pending_deadlines: 64,
        default_deadline_ticks: 12,
        reject_active_reuse: true,
        require_clock: true,
    };
    let mut monitor = TemporalMonitor::new(
        bid_stateful,
        clock_policy,
        DurableClockState::init(1, 0, "multicore-dst-host"),
    )?;

    let mut sched_idx = 0usize;
    let mut active_w = cfg.worker_schedule[sched_idx];
    let mut part_use_rv64 = false;
    let mut pure_profile = ActiveComputeProfile::WasmInt;

    let mut part_pool = build_part_pool(part_use_rv64, active_w)?;
    let mut pure_pool = build_pure_pool(pure_profile, active_w)?;

    // Authoritative shadow model for safety checking & seamless state migration across pool swaps.
    let mut logical_key_values: BTreeMap<u64, u64> = BTreeMap::new();
    let mut logical_key_seqs: BTreeMap<u64, u64> = BTreeMap::new();

    let mut rng = SplitMix64::new(cfg.seed);
    let mut proj_hasher = Hasher::new();
    proj_hasher.update_domain(MULTICORE_DST_PROJECTION_DOMAIN);
    let mut trace_hasher = Hasher::new();
    trace_hasher.update_domain(MULTICORE_DST_TRACE_DOMAIN);
    trace_hasher.update(&cfg.seed.to_le_bytes());

    let mut requests_processed = 0u64;
    let mut requests_accepted = 0u64;
    let mut requests_rejected_business = 0u64;
    let mut concurrent_partitioned_batches = 0u64;
    let mut concurrent_pure_batches = 0u64;
    let mut rv64_steps = 0u64;
    let mut wasm_int_steps = 0u64;
    let mut wasm_simd_steps = 0u64;
    let mut worker_turnovers = 0u64;
    let mut worker_crashes_injected = 0u64;
    let mut worker_replacements = 0u64;
    let mut stale_epoch_rejections = 0u64;
    let mut storage_pre_fsync_faults = 0u64;
    let mut storage_post_fsync_faults = 0u64;
    let mut storage_wal_truncations = 0u64;
    let mut storage_compaction_faults = 0u64;
    let mut lost_deltas = 0u64;
    let mut target_profile_swaps = 0u64;
    let mut canonical_checkpoints_verified = 0u64;
    let mut backpressure_bursts_injected = 0u64;
    let mut backpressure_rejections = 0u64;
    let mut clock_reboots_revalidated = 0u64;
    let mut safety_violations = 0u64;
    let mut total_committed_effects = 0u64;
    let mut clock_epoch = 1u64;
    let mut clock_tick = 0u64;

    // -----------------------------------------------------------------------
    // Main Seeded 1,000-Tick Simulation Loop
    // -----------------------------------------------------------------------
    for tick in 1..=cfg.ticks {
        // 1. Advance TemporalMonitor clock (with periodic identical ticks within max_stall_ticks
        //    and periodic HostReboot + EpochRevalidationEvidence).
        if cfg.reboot_interval > 0 && tick % cfg.reboot_interval == 0 {
            clock_epoch += 1;
            clock_tick = 1;
            monitor.step(ClockMonitorEvent::HostReboot {
                new_epoch: clock_epoch,
                new_tick: clock_tick,
                new_host_id: Some(format!("multicore-dst-host-e{clock_epoch}")),
            });
            // Authority must be suspended until revalidation!
            if monitor.clock().authority_valid {
                safety_violations += 1;
            }
            monitor.step(ClockMonitorEvent::RevalidateEpoch {
                evidence: EpochRevalidationEvidence {
                    expected_epoch: clock_epoch,
                    quorum_attested: true,
                    epoch_monotone_proof: true,
                    drain_completed: true,
                },
            });
            if !monitor.clock().authority_valid {
                safety_violations += 1;
            }
            clock_reboots_revalidated += 1;
        } else {
            // Every 19th tick emits an identical clock sample (within max_stall_ticks=4).
            if tick % 19 != 0 {
                clock_tick += 1;
            }
            monitor.step(ClockMonitorEvent::ClockTick {
                sample: ClockSample {
                    epoch: clock_epoch,
                    tick: clock_tick,
                },
                env_ok: true,
            });
        }

        // Arm bounded response deadline for this logical tick's request!
        let corr_id = tick;
        monitor.step(ClockMonitorEvent::Trigger {
            correlation_id: corr_id,
            deadline_ticks: Some(8),
            obligation_tag: "multicore_req".into(),
            sample: None,
        });

        // 2. Deterministic logical workload generation (IDENTICAL regardless of W or faults!)
        //    Generate multi-key partitioned batch (2-4 DISTINCT keys, coprime step so keys map
        //    to distinct owner slots for W=2 and W=4) AND multi-item pure batch (2-4 distinct
        //    dot-product inputs) so W=2 and W=4 genuinely run multiple workers concurrently!
        let part_batch_len = rng.gen_range(2, 4) as usize;
        let base_key = rng.gen_range(0, 7);
        let key_step = if rng.chance_percent(50) { 1u64 } else { 3u64 };
        let mut part_items: Vec<(u64, bool, u64)> = Vec::with_capacity(part_batch_len);
        for i in 0..part_batch_len {
            let k = (base_key + (i as u64) * key_step) % 8;
            let is_rej = rng.chance_percent(12);
            let d = rng.gen_range(1, 50);
            part_items.push((k, is_rej, d));
        }

        let pure_batch_len = rng.gen_range(2, 4) as usize;
        let mut pure_items: Vec<(Vec<u16>, Vec<u16>, u64)> = Vec::with_capacity(pure_batch_len);
        for _ in 0..pure_batch_len {
            let vec_len = rng.gen_range(4, 15) as usize;
            let vec_a: Vec<u16> = (0..vec_len)
                .map(|i| ((rng.next_u64() + i as u64) % 1024) as u16)
                .collect();
            let vec_b: Vec<u16> = (0..vec_len)
                .map(|i| ((rng.next_u64() + i as u64 * 3) % 1024) as u16)
                .collect();
            let exp = ref_dot_u16(&vec_a, &vec_b);
            pure_items.push((vec_a, vec_b, exp));
        }

        // Draw fault rolls upfront so PRNG progression stays 100% identical between W=1 and W=N!
        let roll_turnover = rng.chance_percent(cfg.turnover_rate);
        let roll_crash = rng.chance_percent(4);
        let roll_backpressure = rng.chance_percent(cfg.backpressure_rate);
        let roll_storage_fault = rng.chance_percent(cfg.storage_fault_rate);
        let storage_fault_kind = rng.next_u64() % 4;

        // 3. Periodic worker turnover (active worker count transition + pool rebuild with state
        //    replayed into fresh owners via verified CanonicalCheckpoint!).
        if roll_turnover && cfg.worker_schedule.len() > 1 {
            sched_idx = (sched_idx + 1) % cfg.worker_schedule.len();
            active_w = cfg.worker_schedule[sched_idx];
            // Advance epoch fence on outgoing pool and verify stale epoch rejection!
            let old_epoch = part_pool.epoch_fence().current();
            let _new_epoch = part_pool.epoch_fence().advance();
            let stale_probe = PartitionedRequest {
                request_id: 9_000_000 + tick,
                partition_key: part_items[0].0,
                cmd: 1,
                args: [0, 0, 0],
                expected_epoch: old_epoch,
                effect_target_partition: None,
            };
            if matches!(
                part_pool.process_request(&stale_probe, None, false),
                Err(ParallelError::StaleEpoch { .. })
            ) {
                stale_epoch_rejections += 1;
            } else {
                safety_violations += 1;
            }

            part_pool = build_part_pool(part_use_rv64, active_w)?;
            pure_pool = build_pure_pool(pure_profile, active_w)?;
            // Restore committed public key values into fresh owners by replaying exact deltas.
            for (&k, &val) in &logical_key_values {
                if val > 0 {
                    let restore_req = PartitionedRequest {
                        request_id: 8_000_000 + k,
                        partition_key: k,
                        cmd: 0,
                        args: [val, secret_canary, 0],
                        expected_epoch: part_pool.epoch_fence().current(),
                        effect_target_partition: None,
                    };
                    let _ = part_pool
                        .process_request(&restore_req, None, false)
                        .map_err(|e| format!("restore key {k} after turnover: {e}"))?;
                }
            }
            worker_turnovers += 1;
        }

        // 4. Periodic live target/profile swap (`rv64im <-> wasm_int <-> wasm_simd128`)
        //    through verified `CanonicalCheckpoint` + `ClockMonitorSnapshot`!
        if cfg.swap_interval > 0 && tick % cfg.swap_interval == 0 {
            let schema = vec![CheckpointFieldSchema {
                name: "kv_checksum".into(),
                ty: "u64".into(),
                durability: CheckpointFieldDurability::Durable,
                word_count: 1,
            }];
            let kv_sum: u64 = logical_key_values
                .values()
                .fold(0u64, |acc, &v| acc.wrapping_add(v));
            let state_fields = vec![CanonicalStateField {
                name: "kv_checksum".into(),
                value: CanonicalValue::Scalar(kv_sum),
            }];
            let src_target = if part_use_rv64 { "rv64im" } else { "wasm_int" };
            let src_rid = if part_use_rv64 {
                rv64_vault_rid
            } else {
                wasm_vault_rid
            };
            let cp = CanonicalCheckpoint::build(
                bid_stateful,
                src_rid,
                src_target.into(),
                "direct".into(),
                schema,
                state_fields,
                clock_epoch,
                tick,
                Vec::new(),
                SecretHandoffMeta {
                    has_secret_fields: false,
                    secret_word_count: 0,
                    secret_blob_sha256: None,
                },
            )?;
            let cp_with_clk = cp.with_clock_monitor(monitor.to_snapshot())?;
            cp_with_clk.verify_integrity()?;
            let cp_path = work_dir.join(format!("ckpt_tick_{tick}.json"));
            cp_with_clk.save_atomic(&cp_path, cas.root())?;
            let reloaded = CanonicalCheckpoint::load_and_verify(&cp_path)?;
            if reloaded.checkpoint_sha256 != cp_with_clk.checkpoint_sha256 {
                safety_violations += 1;
            }
            let _ = fs::remove_file(&cp_path);
            canonical_checkpoints_verified += 1;

            // Rotate pure compute profile across `wasm_int -> wasm_simd128 -> rv64im -> wasm_int`
            pure_profile = pure_profile.next();
            // Run RV64 stateful pool on every 3rd swap window (keeping 1,000-tick runs fast while
            // exercising real live RV64 stateful execution + swaps!).
            part_use_rv64 = pure_profile == ActiveComputeProfile::Rv64Im;

            part_pool = build_part_pool(part_use_rv64, active_w)?;
            pure_pool = build_pure_pool(pure_profile, active_w)?;
            for (&k, &val) in &logical_key_values {
                if val > 0 {
                    let restore_req = PartitionedRequest {
                        request_id: 7_000_000 + k,
                        partition_key: k,
                        cmd: 0,
                        args: [val, secret_canary, 0],
                        expected_epoch: part_pool.epoch_fence().current(),
                        effect_target_partition: None,
                    };
                    let _ = part_pool
                        .process_request(&restore_req, None, false)
                        .map_err(|e| format!("restore key {k} after target swap: {e}"))?;
                }
            }
            target_profile_swaps += 1;
        }

        // 5. Bounded queue backpressure burst injection (> max_queue_depth -> QueueSaturated,
        //    ZERO partial commits!).
        if roll_backpressure {
            backpressure_bursts_injected += 1;
            let burst_len = cfg.max_queue_depth + 3;
            let burst_reqs: Vec<PartitionedRequest> = (0..burst_len)
                .map(|i| PartitionedRequest {
                    request_id: 6_000_000 + tick * 100 + i as u64,
                    partition_key: (i as u64) % 4,
                    cmd: 0,
                    args: [999, secret_canary, 0],
                    expected_epoch: part_pool.epoch_fence().current(),
                    effect_target_partition: None,
                })
                .collect();
            match part_pool.execute_partitioned_batch(&burst_reqs, None, None) {
                Err(ParallelError::QueueSaturated { .. }) => {
                    backpressure_rejections += 1;
                }
                other => {
                    return Err(format!(
                        "backpressure burst of {burst_len} (cap={}) must fail with QueueSaturated, got {other:?}",
                        cfg.max_queue_depth
                    ));
                }
            }
        }

        // 6. Real verified stateful multi-key partitioned batch execution (2-4 distinct keys
        //    concurrently across isolated owners, with optional worker crash injection on the
        //    first item followed by clean replacement + full batch retry!).
        let cur_epoch = part_pool.epoch_fence().current();
        let part_reqs: Vec<PartitionedRequest> = part_items
            .iter()
            .enumerate()
            .map(|(idx, &(k, is_rej, d))| PartitionedRequest {
                request_id: tick * 10 + (idx as u64),
                partition_key: k,
                cmd: if is_rej { 1 } else { 0 },
                args: if is_rej {
                    [0, 0, 0]
                } else {
                    [d, secret_canary, 0]
                },
                expected_epoch: cur_epoch,
                effect_target_partition: None,
            })
            .collect();

        if roll_crash {
            worker_crashes_injected += 1;
            let crash_res = part_pool.process_request(&part_reqs[0], None, true);
            if matches!(crash_res, Err(ParallelError::WorkerCrashed { .. })) {
                worker_replacements += 1;
            } else {
                safety_violations += 1;
            }
        }

        let part_faults = if active_w > 1 && tick % 23 == 0 {
            let mut per_task_delay_ms = BTreeMap::new();
            for idx in 0..part_reqs.len() {
                let d = (part_reqs.len() - 1 - idx) as u64;
                if d > 0 {
                    per_task_delay_ms.insert(idx, d);
                }
            }
            Some(ParallelFaultSpec {
                reverse_completion_delay_ms: 1,
                per_task_delay_ms,
                ..ParallelFaultSpec::default()
            })
        } else {
            None
        };

        let (replies, part_metrics) = part_pool
            .execute_partitioned_batch(&part_reqs, None, part_faults.as_ref())
            .map_err(|e| format!("partitioned batch failed at tick {tick}: {e}"))?;
        if replies.len() != part_reqs.len() {
            safety_violations += 1;
        }
        if part_metrics
            .per_worker_tasks
            .iter()
            .filter(|&&t| t > 0)
            .count()
            >= 2
        {
            concurrent_partitioned_batches += 1;
        }
        if part_use_rv64 {
            rv64_steps += replies.len() as u64;
        } else {
            wasm_int_steps += replies.len() as u64;
        }

        let mut observed_part_records: Vec<(u64, u64, u64, u64, u64, u64)> =
            Vec::with_capacity(replies.len());
        for (reply, &(partition_key, is_business_reject, delta)) in
            replies.iter().zip(part_items.iter())
        {
            // Verify secret word 0 NEVER leaks into public reply!
            if reply.post_public_state.first().copied().unwrap_or(1) != 0 {
                safety_violations += 1;
            }

            let expected_old = logical_key_values.get(&partition_key).copied();
            let next_logical_seq = if !is_business_reject {
                let new_val = expected_old.unwrap_or(0).wrapping_add(delta);
                if reply.status != 0
                    || reply.reply != new_val
                    || reply.post_public_state.get(1).copied() != Some(new_val)
                    || reply.effects.len() != 1
                {
                    safety_violations += 1;
                }
                logical_key_values.insert(partition_key, new_val);
                let s = logical_key_seqs.get(&partition_key).copied().unwrap_or(0) + 1;
                logical_key_seqs.insert(partition_key, s);
                requests_accepted += 1;
                total_committed_effects += reply.effects.len() as u64;

                // Persist validated delta into real Tier 1 ResidentDeltaStore (`delta.wal`)!
                let next_wal_seq = delta_store.active_seq() + 1;
                let delta_bytes = encode_canonical_map_delta(
                    RESIDENT_DEFAULT_SCHEMA_VERSION,
                    store_binding.epoch as u32,
                    next_wal_seq as u32,
                    partition_key,
                    new_val,
                );
                let eff = DispatchedEffect {
                    seq: next_wal_seq,
                    index: 0,
                    tag: 0,
                    port: "vault_audit".into(),
                    args: vec![partition_key, new_val],
                    secret_arg_mask: 0,
                };
                delta_store
                    .append_delta(
                        partition_key,
                        Some(new_val),
                        expected_old,
                        delta_bytes.to_vec(),
                        vec![eff],
                    )
                    .map_err(|e| format!("append_delta at tick {tick}: {e}"))?;
                s
            } else {
                if reply.status == 0 || !reply.effects.is_empty() {
                    safety_violations += 1;
                }
                requests_rejected_business += 1;
                logical_key_seqs.get(&partition_key).copied().unwrap_or(0)
            };
            requests_processed += 1;

            // Capture ACTUAL observed guest reply fields (normalized across ISAs) for digesting.
            observed_part_records.push((
                reply.partition_key,
                next_logical_seq,
                u64::from(reply.status != 0),
                reply.reply,
                reply.post_public_state.get(1).copied().unwrap_or(0),
                reply.effects.len() as u64,
            ));
        }

        // 7. Real verified multi-item pure compute batch execution (`wasm_int` / `wasm_simd128` /
        //    `rv64im`) with non-zero out-of-order completion delay (`reverse_completion_delay_ms: 1`)
        //    on multi-worker ticks (`active_w > 1 && tick % 23 == 0`)!
        //    (Run every tick on Wasm/SIMD; on RV64 windows run every 4th tick so 1,000 ticks stay
        //     fast while exercising dozens of live concurrent RV64 pure batches too!)
        let mut observed_dots: Vec<u64> = Vec::new();
        let run_pure_now = pure_profile != ActiveComputeProfile::Rv64Im || tick % 4 == 0;
        if run_pure_now {
            let mut pure_batch: Vec<PureWorkerInput> = Vec::with_capacity(pure_items.len());
            for (vec_a, vec_b, _) in &pure_items {
                let pure_in = match pure_profile {
                    ActiveComputeProfile::Rv64Im => {
                        let mut interleaved = Vec::with_capacity(vec_a.len() * 2);
                        for (&x, &y) in vec_a.iter().zip(vec_b.iter()) {
                            interleaved.push(x as u64);
                            interleaved.push(y as u64);
                        }
                        PureWorkerInput::Rv64Pure {
                            meta_args: [interleaved.len() as u64, 0, 0, 0, 0],
                            input_words: interleaved,
                            out_words: 0,
                            out_is_array: false,
                        }
                    }
                    ActiveComputeProfile::WasmInt | ActiveComputeProfile::WasmSimd => {
                        PureWorkerInput::WasmFrame(
                            encode_dot_u16_wasm_frame(vec_a, vec_b).map_err(|e| e.to_string())?,
                        )
                    }
                };
                pure_batch.push(pure_in);
            }
            let faults = if active_w > 1 && tick % 23 == 0 {
                Some(ParallelFaultSpec {
                    reverse_completion_delay_ms: 1,
                    ..ParallelFaultSpec::default()
                })
            } else {
                None
            };
            let (outs, pure_metrics) = pure_pool
                .execute_independent_batch(&pure_batch, None, faults.as_ref())
                .map_err(|e| format!("pure compute batch failed at tick {tick}: {e}"))?;
            if outs.len() != pure_items.len() {
                safety_violations += 1;
            }
            if pure_metrics
                .per_worker_tasks
                .iter()
                .filter(|&&t| t > 0)
                .count()
                >= 2
            {
                concurrent_pure_batches += 1;
            }
            for (out, &(_, _, expected_dot)) in outs.iter().zip(pure_items.iter()) {
                observed_dots.push(out.scalar);
                if out.scalar != expected_dot {
                    safety_violations += 1;
                }
            }
            match pure_profile {
                ActiveComputeProfile::WasmInt => wasm_int_steps += outs.len() as u64,
                ActiveComputeProfile::WasmSimd => wasm_simd_steps += outs.len() as u64,
                ActiveComputeProfile::Rv64Im => rv64_steps += outs.len() as u64,
            }
        }

        // 8. Real Tier 1 Storage Fault Injection & Recovery (`ResidentDeltaStore` + WAL + Compaction)!
        if roll_storage_fault {
            match storage_fault_kind {
                0 => {
                    // Pre-fsync crash simulation: uncommitted transient tmp file left on disk;
                    // recover_resident_store must ignore it and preserve every committed delta!
                    storage_pre_fsync_faults += 1;
                    let stray_tmp = store_dir.join("multicore.snap.tmp");
                    let _ = fs::write(&stray_tmp, b"partial_unflushed_frame");
                    drop(delta_store);
                    let _rec =
                        recover_resident_store(&store_path, cas.root(), MAX_RESIDENT_KV_KEYS)
                            .map_err(|e| format!("recover pre-fsync at tick {tick}: {e}"))?;
                    let _ = fs::remove_file(&stray_tmp);
                    delta_store = ResidentDeltaStore::open_existing(
                        &store_path,
                        cas.root(),
                        store_binding.clone(),
                        MAX_RESIDENT_KV_KEYS,
                        BTreeSet::new(),
                    )
                    .map_err(|e| format!("reopen pre-fsync at tick {tick}: {e}"))?;
                }
                1 => {
                    // Post-fsync crash: abrupt drop + cold reopen from durable snapshot + WAL!
                    storage_post_fsync_faults += 1;
                    drop(delta_store);
                    delta_store = ResidentDeltaStore::open_existing(
                        &store_path,
                        cas.root(),
                        store_binding.clone(),
                        MAX_RESIDENT_KV_KEYS,
                        BTreeSet::new(),
                    )
                    .map_err(|e| format!("reopen post-fsync at tick {tick}: {e}"))?;
                }
                2 => {
                    // WAL tail truncation: append torn partial bytes to `delta.wal`, then recover!
                    storage_wal_truncations += 1;
                    let wal = delta_wal_path(&store_path);
                    let mut f = OpenOptions::new()
                        .append(true)
                        .open(&wal)
                        .map_err(|e| format!("open wal for torn tail: {e}"))?;
                    let mut torn_hdr = Vec::with_capacity(7);
                    torn_hdr.extend_from_slice(&RESIDENT_DELTA_WAL_MAGIC.to_le_bytes());
                    torn_hdr.extend_from_slice(&[0x40, 0x00, 0x00]);
                    f.write_all(&torn_hdr)
                        .map_err(|e| format!("write torn tail: {e}"))?;
                    drop(f);
                    drop(delta_store);
                    let _rec =
                        recover_resident_store(&store_path, cas.root(), MAX_RESIDENT_KV_KEYS)
                            .map_err(|e| format!("recover torn wal at tick {tick}: {e}"))?;
                    delta_store = ResidentDeltaStore::open_existing(
                        &store_path,
                        cas.root(),
                        store_binding.clone(),
                        MAX_RESIDENT_KV_KEYS,
                        BTreeSet::new(),
                    )
                    .map_err(|e| format!("reopen torn wal at tick {tick}: {e}"))?;
                }
                _ => {
                    // Interrupted compaction crash at rotating crash points, then recovery!
                    storage_compaction_faults += 1;
                    let cp = match (tick / 3) % 3 {
                        0 => CompactionCrashPoint::AfterTempSnapshot,
                        1 => CompactionCrashPoint::AfterJournalBeforeSwap,
                        _ => CompactionCrashPoint::AfterSnapshotSwapBeforeWalReset,
                    };
                    let _ = delta_store.compact_with_crash_point(cp);
                    drop(delta_store);
                    let _rec =
                        recover_resident_store(&store_path, cas.root(), MAX_RESIDENT_KV_KEYS)
                            .map_err(|e| {
                                format!("recover interrupted compaction at tick {tick}: {e}")
                            })?;
                    delta_store = ResidentDeltaStore::open_existing(
                        &store_path,
                        cas.root(),
                        store_binding.clone(),
                        MAX_RESIDENT_KV_KEYS,
                        BTreeSet::new(),
                    )
                    .map_err(|e| format!("reopen after compaction recovery at tick {tick}: {e}"))?;
                }
            }

            // Assert ZERO lost deltas after EVERY storage fault recovery!
            if delta_store.entries() != &logical_key_values {
                lost_deltas += 1;
                safety_violations += 1;
            }
        }

        // 9. Resolve temporal monitor obligation cleanly (plus periodic duplicate/unrelated reply
        //    idempotence checks).
        monitor.step(ClockMonitorEvent::Response {
            correlation_id: corr_id,
            sample: None,
        });
        if tick % 13 == 0 {
            // Duplicate reply must be ignored idempotently!
            monitor.step(ClockMonitorEvent::Response {
                correlation_id: corr_id,
                sample: None,
            });
        }
        if tick % 29 == 0 {
            // Unrelated correlation ID must be ignored cleanly!
            monitor.step(ClockMonitorEvent::Response {
                correlation_id: 99_000_000 + tick,
                sample: None,
            });
        }

        // 10. Hash ACTUAL observed guest outputs (normalized across ISAs; NEVER shadow-model
        //     variables!) into both G2 `projection_digest` and `trace_digest`!
        for h in [&mut proj_hasher, &mut trace_hasher] {
            h.update(&tick.to_le_bytes());
            h.update(&(observed_part_records.len() as u64).to_le_bytes());
            for &(obs_key, obs_seq, obs_status, obs_reply, obs_post_pub, obs_eff_cnt) in
                &observed_part_records
            {
                h.update(&obs_key.to_le_bytes());
                h.update(&obs_seq.to_le_bytes());
                h.update(&obs_status.to_le_bytes());
                h.update(&obs_reply.to_le_bytes());
                h.update(&obs_post_pub.to_le_bytes());
                h.update(&obs_eff_cnt.to_le_bytes());
            }
            h.update(&(observed_dots.len() as u64).to_le_bytes());
            for &obs_dot in &observed_dots {
                h.update(&obs_dot.to_le_bytes());
            }
        }
    }

    // Final full durability, pool-snapshot cross-check, and temporal-monitor checks!
    let _ = delta_store
        .compact()
        .map_err(|e| format!("final ResidentDeltaStore compaction failed: {e}"))?;
    if delta_store.entries() != &logical_key_values {
        lost_deltas += 1;
        safety_violations += 1;
    }

    let observed_pool_states = part_pool.snapshot_public_key_states();
    if observed_pool_states.len() != logical_key_values.len() {
        safety_violations += 1;
    }
    let mut final_key_states: BTreeMap<u64, (u64, Vec<u64>)> = BTreeMap::new();
    for (&k, &expected_val) in &logical_key_values {
        match observed_pool_states.get(&k) {
            Some((_pool_seq, obs_words)) => {
                if obs_words.first().copied() != Some(0)
                    || obs_words.get(1).copied() != Some(expected_val)
                {
                    safety_violations += 1;
                }
                let logical_seq = logical_key_seqs.get(&k).copied().unwrap_or(0);
                final_key_states.insert(k, (logical_seq, obs_words.clone()));
            }
            None => {
                safety_violations += 1;
            }
        }
    }
    for (&k, (pool_seq, obs_words)) in &observed_pool_states {
        if !logical_key_values.contains_key(&k) {
            safety_violations += 1;
            final_key_states.insert(k, (*pool_seq, obs_words.clone()));
        }
    }

    let diag = monitor.diagnostics();
    let (clock_ticks_observed, clock_safety_violations) = match &diag.outcome {
        TemporalOutcome::Satisfied { ticks_observed, .. } => (*ticks_observed, 0),
        _ => {
            safety_violations += 1;
            (diag.step_count, 1)
        }
    };

    if !hard_min_worker_rejection_verified || !unsupported_host_scalar_selection_verified {
        safety_violations += 1;
    }

    Ok(MulticoreDstReport {
        seed: cfg.seed,
        ticks_executed: cfg.ticks,
        worker_schedule: cfg.worker_schedule.clone(),
        max_queue_depth: cfg.max_queue_depth,
        requests_processed,
        requests_accepted,
        requests_rejected_business,
        concurrent_partitioned_batches,
        concurrent_pure_batches,
        rv64_steps,
        wasm_int_steps,
        wasm_simd_steps,
        worker_turnovers,
        worker_crashes_injected,
        worker_replacements,
        stale_epoch_rejections,
        storage_pre_fsync_faults,
        storage_post_fsync_faults,
        storage_wal_truncations,
        storage_compaction_faults,
        lost_deltas,
        target_profile_swaps,
        canonical_checkpoints_verified,
        backpressure_bursts_injected,
        backpressure_rejections,
        clock_ticks_observed,
        clock_obligations_resolved: diag.resolved_count,
        clock_reboots_revalidated,
        clock_verdict: diag.outcome.kind_str().into(),
        clock_max_active_obligations: diag.max_active_obligations_seen,
        clock_safety_violations,
        hard_min_worker_rejection_verified,
        unsupported_host_scalar_selection_verified,
        safety_violations,
        total_committed_effects,
        final_key_states,
        trace_digest: trace_hasher.finalize(),
        projection_digest: proj_hasher.finalize(),
        elapsed_us: t_start.elapsed().as_micros() as u64,
    })
}

/// Public CLI entrypoint for `wrela dst --multicore`.
pub fn cmd_dst_multicore(args: &[String]) -> Result<(), String> {
    let f = cli::DstFlags::parse(
        args,
        &[
            "--seed",
            "--ticks",
            "--workers",
            "--max-queue",
            "--turnover-rate",
            "--storage-fault-rate",
            "--backpressure-rate",
            "--swap-interval",
            "--reboot-interval",
            "--cas",
            "--root",
        ],
        &["--multicore", "--json"],
    )?;

    let root = cli::resolve_repo_root(f.flag_str("--root"));
    let mut cfg = MulticoreDstConfig::default();
    cfg.seed = f.parse_u64_opt("--seed", cfg.seed)?;
    cfg.ticks = f.parse_u64_opt("--ticks", cfg.ticks)?;
    cfg.max_queue_depth = f.parse_usize_opt("--max-queue", cfg.max_queue_depth)?;
    cfg.turnover_rate = f.parse_pct("--turnover-rate", cfg.turnover_rate)?;
    cfg.storage_fault_rate = f.parse_pct("--storage-fault-rate", cfg.storage_fault_rate)?;
    cfg.backpressure_rate = f.parse_pct("--backpressure-rate", cfg.backpressure_rate)?;
    cfg.swap_interval = f.parse_u64_opt("--swap-interval", cfg.swap_interval)?;
    cfg.reboot_interval = f.parse_u64_opt("--reboot-interval", cfg.reboot_interval)?;

    if let Some(raw_w) = f.flag_str("--workers") {
        let mut sched = Vec::new();
        for tok in raw_w.split(',') {
            let trimmed = tok.trim();
            if trimmed.eq_ignore_ascii_case("auto") {
                sched.extend([1, 2, 4, 2]);
            } else {
                let n = trimmed
                    .parse::<u32>()
                    .map_err(|e| format!("invalid --workers entry '{trimmed}': {e}"))?;
                if n == 0 {
                    return Err("--workers entries must be >= 1".into());
                }
                sched.push(n);
            }
        }
        if !sched.is_empty() {
            cfg.worker_schedule = sched;
        }
    }

    let report = run_multicore_dst(&cfg, &root)?;
    if report.safety_violations != 0 {
        return Err(format!(
            "multicore DST detected {} safety violation(s)",
            report.safety_violations
        ));
    }

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        print!("{}", report.format_summary());
    }
    Ok(())
}
