#![forbid(unsafe_code)]

//! Deterministic Simulation Tester (`wrela dst`).
//!
//! Executes the REAL cryptographically verified RV64IM binary from `.cas/heads/app/`
//! under seeded network drops, duplicates, reorderings, timer skew, and pre/post-`fsync`
//! crash recovery, asserting constitutional and domain safety invariants after every step
//! and every crash, and producing a bit-exact SHA-256 `trace_digest` for deterministic replay.
//!
//! Strictly excluded from `kernel_id` (`crates/wrela-dst/`).

use std::collections::VecDeque;
use std::path::Path;

use wrela_admit::cas::{CasStore, ExecutionPlanId, HostCapabilities, SelectionConstraints};
use wrela_admit::elf::{
    ElfMode, VerifiedRunOutput, read_program_file, run_verified_binary_for_profile,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id, to_spec_digest};
use wrela_sidecars::{
    default_init_state, extract_durable_words, reconstruct_state_from_durable,
    validate_state_domain,
};
use wrela_spec::{
    BehaviorId, CheckedSpec, Digest, HandlerMeta, Hasher, LoweredSpec, StateFieldMeta, Type, WExpr,
    WPred,
};

pub mod cli;
pub mod clock_dst;
pub mod cluster;
pub mod compare;
pub mod extern_sim;
pub mod multicore_dst;
pub mod rv64_cost;

pub use crate::clock_dst::{
    CLOCK_REPLAY_PROJECTION_DOMAIN, ClockFaultProfile, ClockPersistenceOverhead, ClockReplayConfig,
    ClockReplayTarget, DualTargetClockReplayReport, HostMigrationClockReport, MemorySamplePoint,
    SingleTargetClockReplayReport, cmd_dst_clock_replay, run_host_migration_clock_replay,
    run_paired_dual_target_clock_replay, run_single_target_clock_replay,
    runtime_meta_from_checked_spec,
};

pub use crate::cluster::{
    ActiveClusterTarget, ClusterDstConfig, ClusterDstReport, ClusterNodeBackend,
    ClusterNodeSummary, ClusterSafetyProbe, ClusterTargetMode, ClusterTxProfile, ConsistencyModel,
    EquivocationBlameProof, NegativeFixtureReport, Rv64TargetCandidate, SpecClusterTopology,
    VerifiedClusterBackendOptions, WasmTargetCandidate, build_verified_canonical_cluster_backend,
    build_verified_cluster_backend, build_verified_cluster_backend_with_options,
    extract_spec_cluster_topology, run_cluster_dst, run_cluster_dst_with_probe,
    verify_negative_candidate_fixture,
};
pub use crate::compare::{
    CompareBinaryMode, CompareInput, CompareSpecsConfig, CompareSpecsReport, CostComparison,
    SideStepOutcome, StepDivergence, cmd_compare_specs, run_compare_binaries, run_compare_specs,
};
pub use crate::extern_sim::{
    ExternFaultSim, ExternFaultSimConfig, ExternFaultSimReport, ExternViolation,
    ExternWorkerProtocol, MockPostgres, MockRabbitMq, PgCommitOutcome, PgRow,
    RMQ_PG_V3_DURABLE_WORDS, RMQ_PG_V3_IDX_HAS_INFLIGHT, RMQ_PG_V3_IDX_INFLIGHT_MSG,
    RMQ_PG_V3_IDX_INFLIGHT_PAYLOAD, RMQ_PG_V3_IDX_INFLIGHT_TAG, RMQ_PG_V3_STATE_WORDS,
    RmqAckRecord, RmqDelivery, TAG_PG_COMMIT, TAG_PG_ROLLBACK, TAG_RMQ_ACK, TAG_RMQ_NACK,
    TAG_V3_PG_BEGIN, TAG_V3_PG_COMMIT, TAG_V3_PG_ROLLBACK, TAG_V3_PG_UPSERT_IF_ABSENT,
    TAG_V3_RMQ_ACK, TAG_V3_RMQ_NACK_REQUEUE, ThreeHandlerEffectTags,
};
pub use crate::multicore_dst::{
    MULTICORE_DST_PROJECTION_DOMAIN, MULTICORE_DST_TRACE_DOMAIN, MulticoreDstConfig,
    MulticoreDstReport, cmd_dst_multicore, run_multicore_dst,
};
pub use crate::rv64_cost::{
    DEFAULT_ZKR_ENTROPY_SEED, classify_rv64_word_cost, format_zkr_seed_es16, is_valid_vtype_e64_m1,
    measure_rv64im_dynamic_cost, measure_rv64im_dynamic_cost_seeded, static_rv64_cost,
    try_static_rv64_cost,
};

const DST_TRACE_DOMAIN: &str = "wrela.dst.trace.v1";

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Debug, Clone)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn gen_range(&mut self, low: u64, high_inclusive: u64) -> u64 {
        if low >= high_inclusive {
            return low;
        }
        let diff = high_inclusive - low;
        if diff == u64::MAX {
            return self.next_u64();
        }
        low + (self.next_u64() % (diff + 1))
    }

    pub fn chance_percent(&mut self, pct: u8) -> bool {
        if pct == 0 {
            return false;
        }
        if pct >= 100 {
            return true;
        }
        (self.next_u64() % 100) < u64::from(pct)
    }
}

/// Fault-injection and simulation parameters for `wrela dst`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DstConfig {
    pub seed: u64,
    pub steps: usize,
    pub drop_rate: u8,
    pub dup_rate: u8,
    pub reorder_rate: u8,
    pub crash_rate: u8,
    pub init_state: Option<Vec<u64>>,
    pub allow_budget_mismatch: bool,
    pub workers: wrela_serve_core::WorkerCountPolicy,
    pub execution_plan_id: Option<ExecutionPlanId>,
}

impl Default for DstConfig {
    fn default() -> Self {
        Self {
            seed: 1,
            steps: 50,
            drop_rate: 10,
            dup_rate: 10,
            reorder_rate: 15,
            crash_rate: 15,
            init_state: None,
            allow_budget_mismatch: false,
            workers: wrela_serve_core::WorkerCountPolicy::One,
            execution_plan_id: None,
        }
    }
}

/// Deterministic report returned by `run_dst`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DstReport {
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub receipt_id: Digest,
    pub kernel_id: CoreKernelId,
    pub seed: u64,
    pub steps: usize,
    pub executed: u64,
    pub accepted: u64,
    pub rejected: u64,
    pub dropped: u64,
    pub duplicated: u64,
    pub reordered: u64,
    pub timer_skews: u64,
    pub pre_fsync_crashes: u64,
    pub post_fsync_crashes: u64,
    pub effects_dispatched: u64,
    pub invariants_checked: u64,
    pub trace_digest: Digest,
    pub final_state: Vec<u64>,
}

impl DstReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("spec", JsonValue::from(self.spec_name.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("kernel_id", JsonValue::Str(self.kernel_id.to_hex())),
            ("verified", JsonValue::Bool(true)),
            ("seed", JsonValue::Uint(self.seed)),
            ("steps", JsonValue::from(self.steps)),
            ("executed", JsonValue::Uint(self.executed)),
            ("accepted", JsonValue::Uint(self.accepted)),
            ("rejected", JsonValue::Uint(self.rejected)),
            ("dropped", JsonValue::Uint(self.dropped)),
            ("duplicated", JsonValue::Uint(self.duplicated)),
            ("reordered", JsonValue::Uint(self.reordered)),
            ("timer_skews", JsonValue::Uint(self.timer_skews)),
            ("pre_fsync_crashes", JsonValue::Uint(self.pre_fsync_crashes)),
            (
                "post_fsync_crashes",
                JsonValue::Uint(self.post_fsync_crashes),
            ),
            (
                "effects_dispatched",
                JsonValue::Uint(self.effects_dispatched),
            ),
            (
                "invariants_checked",
                JsonValue::Uint(self.invariants_checked),
            ),
            ("trace_digest", JsonValue::Str(self.trace_digest.to_hex())),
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

#[derive(Debug, Clone)]
struct SimMessage {
    cmd: u64,
    args: [u64; 3],
}

fn is_field_named(field: &StateFieldMeta, leaf: &str) -> bool {
    field.name == leaf || field.name.ends_with(&format!(".{leaf}"))
}

fn collect_wexpr_literal_hints(expr: &WExpr, out: &mut Vec<u64>) {
    if out.len() >= 16 {
        return;
    }
    match expr {
        WExpr::Lit(v) => {
            if *v > 0 && *v <= 10_000 && !out.contains(v) {
                out.push(*v);
            }
        }
        WExpr::ArrElem { idx, .. } | WExpr::State { idx, .. } | WExpr::OldState { idx, .. } => {
            collect_wexpr_literal_hints(idx, out)
        }
        WExpr::BinOp { lhs, rhs, .. } => {
            collect_wexpr_literal_hints(lhs, out);
            collect_wexpr_literal_hints(rhs, out);
        }
        WExpr::Bit { word, bit_idx }
        | WExpr::SetBit { word, bit_idx }
        | WExpr::ClearBit { word, bit_idx } => {
            collect_wexpr_literal_hints(word, out);
            collect_wexpr_literal_hints(bit_idx, out);
        }
        WExpr::Popcount(w) => collect_wexpr_literal_hints(w, out),
        WExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_wpred_literal_hints(cond, out);
            collect_wexpr_literal_hints(then_expr, out);
            collect_wexpr_literal_hints(else_expr, out);
        }
        WExpr::LetIn { val, body } => {
            collect_wexpr_literal_hints(val, out);
            collect_wexpr_literal_hints(body, out);
        }
        WExpr::SumRange { lo, hi, body } => {
            collect_wexpr_literal_hints(lo, out);
            collect_wexpr_literal_hints(hi, out);
            collect_wexpr_literal_hints(body, out);
        }
        WExpr::CountRange { lo, hi, body } => {
            collect_wexpr_literal_hints(lo, out);
            collect_wexpr_literal_hints(hi, out);
            collect_wpred_literal_hints(body, out);
        }
        WExpr::Scalar(_) | WExpr::ArrLen(_) | WExpr::OutWord(_) | WExpr::BVar(_) => {}
    }
}

fn collect_wpred_literal_hints(pred: &WPred, out: &mut Vec<u64>) {
    if out.len() >= 16 {
        return;
    }
    match pred {
        WPred::Tt | WPred::Ff => {}
        WPred::Cmp { lhs, rhs, .. } => {
            collect_wexpr_literal_hints(lhs, out);
            collect_wexpr_literal_hints(rhs, out);
        }
        WPred::Not(p) => collect_wpred_literal_hints(p, out),
        WPred::And(p, q) | WPred::Or(p, q) | WPred::Imp(p, q) | WPred::Iff(p, q) => {
            collect_wpred_literal_hints(p, out);
            collect_wpred_literal_hints(q, out);
        }
        WPred::ForallR { lo, hi, body } | WPred::ExistsR { lo, hi, body } => {
            collect_wexpr_literal_hints(lo, out);
            collect_wexpr_literal_hints(hi, out);
            collect_wpred_literal_hints(body, out);
        }
        WPred::LetIn { val, body } => {
            collect_wexpr_literal_hints(val, out);
            collect_wpred_literal_hints(body, out);
        }
    }
}

/// Extracts small positive numeric literals directly from a checked specification's lowered
/// invariants and handlers to guide DST argument sampling without any hardcoded spec constants.
pub(crate) fn extract_spec_literal_hints(lowered: &LoweredSpec) -> Vec<u64> {
    let mut hints = Vec::new();
    match lowered {
        LoweredSpec::Pure(p) => {
            for r in &p.requires {
                collect_wpred_literal_hints(r, &mut hints);
            }
            for e in &p.ensures {
                collect_wpred_literal_hints(e, &mut hints);
            }
        }
        LoweredSpec::Machine(m) => {
            for inv in &m.invariants {
                collect_wpred_literal_hints(inv, &mut hints);
            }
            for h in &m.handlers {
                for r in &h.requires {
                    collect_wpred_literal_hints(r, &mut hints);
                }
                for u in &h.updates {
                    collect_wexpr_literal_hints(&u.value, &mut hints);
                }
                for em in &h.emits {
                    for a in &em.args {
                        collect_wexpr_literal_hints(a, &mut hints);
                    }
                }
            }
        }
        LoweredSpec::Compose(c) => {
            for inv in &c.invariants {
                collect_wpred_literal_hints(inv, &mut hints);
            }
            for child in &c.children {
                for inv in &child.invariants {
                    collect_wpred_literal_hints(inv, &mut hints);
                }
                for h in &child.handlers {
                    for r in &h.requires {
                        collect_wpred_literal_hints(r, &mut hints);
                    }
                    for em in &h.emits {
                        for a in &em.args {
                            collect_wexpr_literal_hints(a, &mut hints);
                        }
                    }
                }
            }
        }
    }
    hints
}

/// Derives a valid in-domain starting state for DST simulation when `--init-state` is omitted.
pub fn derive_dst_init_state(lowered: &LoweredSpec, fields: &[StateFieldMeta]) -> Vec<u64> {
    let base = default_init_state(fields);
    let has_uninit_bal = fields.iter().any(|f| {
        !f.has_explicit_init && is_field_named(f, "bal") && matches!(f.ty, Type::ArrayU64 { .. })
    });
    if !has_uninit_bal {
        return base;
    }

    let has_taken_bitset = fields
        .iter()
        .any(|f| is_field_named(f, "taken") && matches!(f.ty, Type::Bitset { .. }));

    let mut candidates: Vec<Vec<u64>> = Vec::new();
    if has_taken_bitset {
        let mut c1 = base.clone();
        for f in fields {
            if !f.has_explicit_init
                && is_field_named(f, "bal")
                && matches!(f.ty, Type::ArrayU64 { .. })
                && f.word_count >= 2
            {
                c1[f.offset] = 1000;
                c1[f.offset + 1] = 0;
                for k in 2..f.word_count {
                    c1[f.offset + k] = 100;
                }
            }
        }
        candidates.push(c1);

        let mut c2 = base.clone();
        for f in fields {
            if !f.has_explicit_init
                && is_field_named(f, "bal")
                && matches!(f.ty, Type::ArrayU64 { .. })
                && f.word_count >= 2
            {
                c2[f.offset] = 0;
                for k in 1..f.word_count {
                    c2[f.offset + k] = 100;
                }
            }
        }
        candidates.push(c2);
    }

    for amount in [100u64, 10u64] {
        let mut c = base.clone();
        for f in fields {
            if !f.has_explicit_init
                && is_field_named(f, "bal")
                && matches!(f.ty, Type::ArrayU64 { .. })
            {
                for k in 0..f.word_count {
                    c[f.offset + k] = amount;
                }
            }
        }
        candidates.push(c);
    }

    candidates.push(base.clone());

    for cand in candidates {
        if validate_state_domain(lowered, &cand).is_ok() {
            return cand;
        }
    }
    base
}

fn check_state_invariants(
    lowered: &LoweredSpec,
    state: &[u64],
    context: &str,
) -> Result<(), String> {
    validate_state_domain(lowered, state)
        .map_err(|e| format!("DST invariant violation ({context}): {e}"))
}

fn generate_sim_message(
    rng: &mut SplitMix64,
    handlers: &[HandlerMeta],
    fields: &[StateFieldMeta],
    literal_hints: &[u64],
    sim_clock: &mut u64,
    timer_skews: &mut u64,
) -> SimMessage {
    if handlers.is_empty() || rng.chance_percent(10) {
        let bad_cmd = handlers
            .iter()
            .map(|h| h.cmd_id)
            .max()
            .unwrap_or(0)
            .saturating_add(1 + (rng.next_u64() % 4));
        return SimMessage {
            cmd: bad_cmd,
            args: [
                rng.next_u64() % 16,
                rng.next_u64() % 16,
                rng.next_u64() % 16,
            ],
        };
    }

    let h = &handlers[(rng.next_u64() as usize) % handlers.len()];
    let array_len = fields
        .iter()
        .find_map(|f| match f.ty {
            Type::ArrayU64 { .. } => Some(f.word_count as u64),
            _ => None,
        })
        .unwrap_or(4);
    let bitset_width = fields
        .iter()
        .find_map(|f| match f.ty {
            Type::Bitset { width } => Some(width),
            _ => None,
        })
        .unwrap_or(8);

    let mut args = [0u64; 3];
    for (idx, arg_name) in h.arg_names.iter().take(3).enumerate() {
        let lower = arg_name.to_ascii_lowercase();
        args[idx] = if matches!(lower.as_str(), "now" | "tick" | "ts" | "time" | "timestamp") {
            if *sim_clock > 0 && rng.chance_percent(25) {
                *timer_skews += 1;
                sim_clock.saturating_sub(rng.gen_range(1, 5))
            } else {
                *sim_clock = sim_clock.saturating_add(rng.gen_range(0, 6));
                *sim_clock
            }
        } else if matches!(
            lower.as_str(),
            "src" | "dst" | "from" | "to" | "acct" | "account" | "buyer"
        ) {
            if rng.chance_percent(15) {
                array_len + (rng.next_u64() % 2)
            } else {
                rng.next_u64() % array_len.max(1)
            }
        } else if matches!(lower.as_str(), "seat" | "s" | "slot" | "bit" | "idx") {
            if rng.chance_percent(15) {
                bitset_width + (rng.next_u64() % 2)
            } else {
                rng.next_u64() % bitset_width.max(1)
            }
        } else if matches!(
            lower.as_str(),
            "amt" | "amount" | "price" | "cost" | "delta" | "val"
        ) {
            match rng.next_u64() % 6 {
                0 => 0,
                1 => 1,
                2 if !literal_hints.is_empty() => {
                    literal_hints[(rng.next_u64() as usize) % literal_hints.len()]
                }
                2 => rng.gen_range(1, 20),
                3 => rng.gen_range(1, 40),
                4 => 500,
                _ => u64::MAX,
            }
        } else {
            match rng.next_u64() % 5 {
                0 => 0,
                1 => 1,
                2 if !literal_hints.is_empty() => {
                    literal_hints[(rng.next_u64() as usize) % literal_hints.len()]
                }
                2 => rng.gen_range(2, 16),
                3 => 64,
                _ => u64::MAX,
            }
        };
    }

    SimMessage {
        cmd: h.cmd_id,
        args,
    }
}

pub(crate) fn generate_sim_message_public(
    rng: &mut SplitMix64,
    handlers: &[HandlerMeta],
    fields: &[StateFieldMeta],
    literal_hints: &[u64],
    sim_clock: &mut u64,
    timer_skews: &mut u64,
) -> (u64, [u64; 3]) {
    let msg = generate_sim_message(rng, handlers, fields, literal_hints, sim_clock, timer_skews);
    (msg.cmd, msg.args)
}

/// Runs the deterministic simulation tester against the REAL verified RV64IM binary
/// stored in `.cas/heads/app/<behavior_id>`.
pub fn run_dst(
    checked: &CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    config: &DstConfig,
) -> Result<DstReport, String> {
    run_dst_with_repo_root(checked, cas, kernel_id, config, None)
}

fn run_dst_with_repo_root(
    checked: &CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    config: &DstConfig,
    repo_root: Option<&Path>,
) -> Result<DstReport, String> {
    if matches!(checked.lowered, LoweredSpec::Pure(_)) {
        return Err(format!(
            "`wrela dst` requires a stateful `machine` or `compose` specification; '{}' is a pure `spec`",
            checked.name()
        ));
    }
    if config.steps == 0 {
        return Err("--steps must be >= 1".to_string());
    }
    for (name, rate) in [
        ("--drop-rate", config.drop_rate),
        ("--dup-rate", config.dup_rate),
        ("--reorder-rate", config.reorder_rate),
        ("--crash-rate", config.crash_rate),
    ] {
        if rate > 100 {
            return Err(format!("{name} ({rate}) must be in 0..=100"));
        }
    }

    let verified = if config.execution_plan_id.is_some()
        || !matches!(config.workers, wrela_serve_core::WorkerCountPolicy::One)
    {
        let requested_workers = match config.workers {
            wrela_serve_core::WorkerCountPolicy::One
            | wrela_serve_core::WorkerCountPolicy::Auto => None,
            wrela_serve_core::WorkerCountPolicy::Fixed(n) if n > 1 => Some(n),
            wrela_serve_core::WorkerCountPolicy::Fixed(_) => None,
        };
        let constraints = SelectionConstraints {
            execution_plan_id: config.execution_plan_id,
            requested_workers,
            ..SelectionConstraints::default()
        };
        let rv64_caps = HostCapabilities::rv64_default();
        cas.select_and_load_verified_executable(
            to_admit_behavior_id(checked.behavior_id),
            &constraints,
            Some(&rv64_caps),
            kernel_id,
            repo_root,
        )
        .map_err(|e| {
            format!(
                "failed to load verified binary for '{}': {e}",
                checked.name()
            )
        })?
    } else {
        cas.resolve_verified_app_binary(
            to_admit_behavior_id(checked.behavior_id),
            None,
            kernel_id,
            repo_root,
        )
        .map_err(|e| {
            format!(
                "failed to load verified binary for '{}': {e}",
                checked.name()
            )
        })?
    };
    let _effective_workers = config
        .workers
        .resolve_for_plan(&verified.execution_plan, None)
        .map_err(|e| format!("worker policy rejected for '{}': {e}", checked.name()))?;

    if !config.allow_budget_mismatch
        && verified.receipt.body.deploy_id != Some(to_admit_deploy_id(checked.deploy_id))
    {
        return Err(format!(
            "verified receipt {} deploy_id ({:?}) does not match spec deploy_id ({}); re-admit or pass --allow-budget-mismatch",
            verified.receipt.receipt_id,
            verified.receipt.body.deploy_id.map(|d| d.to_hex()),
            checked.deploy_id
        ));
    }

    let fields = checked.state_fields();
    let state_word_count = checked.lowered.state_word_count();
    let max_effects = checked.max_effects() as usize;
    let effect_decls = checked.effect_decls();
    let handlers = checked.handlers();

    let mut state = match config.init_state.as_ref() {
        Some(v) => {
            if v.len() != state_word_count {
                return Err(format!(
                    "--init-state length ({}) does not match spec state_word_count ({state_word_count})",
                    v.len()
                ));
            }
            v.clone()
        }
        None => derive_dst_init_state(&checked.lowered, fields),
    };

    let literal_hints = extract_spec_literal_hints(&checked.lowered);

    let mut durable_disk = extract_durable_words(&state, fields);
    check_state_invariants(&checked.lowered, &state, "initial_state")?;

    let mut rng = SplitMix64::new(config.seed ^ 0xd570_cafe_babe_0001);
    let mut pending: VecDeque<SimMessage> = VecDeque::new();
    let mut sim_clock: u64 = 10;

    let mut executed = 0u64;
    let mut accepted = 0u64;
    let mut rejected = 0u64;
    let mut dropped = 0u64;
    let mut duplicated = 0u64;
    let mut reordered = 0u64;
    let mut timer_skews = 0u64;
    let mut pre_fsync_crashes = 0u64;
    let mut post_fsync_crashes = 0u64;
    let mut effects_dispatched = 0u64;
    let mut invariants_checked = 1u64;

    let mut trace = Hasher::new();
    trace.update_domain(DST_TRACE_DOMAIN);
    trace.update_len_prefixed(checked.behavior_id.as_bytes());
    trace.update(&config.seed.to_le_bytes());

    for tick in 0..config.steps {
        let msg = generate_sim_message(
            &mut rng,
            handlers,
            fields,
            &literal_hints,
            &mut sim_clock,
            &mut timer_skews,
        );

        if rng.chance_percent(config.drop_rate) {
            dropped += 1;
            trace.update(&[0u8]);
            trace.update(&(tick as u64).to_le_bytes());
        } else {
            pending.push_back(msg.clone());
            if rng.chance_percent(config.dup_rate) {
                pending.push_back(msg);
                duplicated += 1;
            }
        }

        if pending.len() >= 2 && rng.chance_percent(config.reorder_rate) {
            let idx = 1 + ((rng.next_u64() as usize) % (pending.len() - 1));
            pending.swap(0, idx);
            reordered += 1;
        }

        let Some(deliver) = pending.pop_front() else {
            trace.update(&[1u8]);
            trace.update(&(tick as u64).to_le_bytes());
            continue;
        };

        let pre_state = state.clone();
        let (rv64_profile, rv64_words) = verified
            .rv64_parts()
            .map_err(|e| format!("DST tick {tick} binary is not RV64: {e}"))?;
        let run_out = run_verified_binary_for_profile(
            rv64_profile,
            rv64_words,
            &pre_state,
            ElfMode::Machine {
                cmd: deliver.cmd,
                args: deliver.args,
                out_words: state_word_count,
                max_effects,
            },
            verified.target.allows_zkr(),
        )
        .map_err(|e| format!("DST tick {tick} QEMU/ABI failure: {e}"))?;

        let VerifiedRunOutput::Machine(out) = run_out else {
            unreachable!("Machine mode always yields Machine output");
        };
        executed += 1;

        if out.effects.len() > max_effects {
            return Err(format!(
                "DST tick {tick}: effect count {} > max_effects ({max_effects})",
                out.effects.len()
            ));
        }

        let mut crash_tag: u8 = 0;

        if out.status != 0 {
            if out.post_state != pre_state {
                return Err(format!(
                    "DST tick {tick}: rejected step (status={}) mutated state from {pre_state:?} to {:?}",
                    out.status, out.post_state
                ));
            }
            if !out.effects.is_empty() {
                return Err(format!(
                    "DST tick {tick}: rejected step (status={}) emitted {} effect(s)",
                    out.status,
                    out.effects.len()
                ));
            }
            rejected += 1;
            check_state_invariants(&checked.lowered, &state, &format!("tick {tick} reject"))?;
            invariants_checked += 1;
        } else {
            for eff in &out.effects {
                if !effect_decls.iter().any(|d| d.tag == eff.tag) {
                    return Err(format!(
                        "DST tick {tick}: emitted undeclared effect tag {}",
                        eff.tag
                    ));
                }
            }

            check_state_invariants(
                &checked.lowered,
                &out.post_state,
                &format!("tick {tick} accept"),
            )?;
            invariants_checked += 1;
            accepted += 1;

            if rng.chance_percent(config.crash_rate) {
                if rng.next_u64().is_multiple_of(2) {
                    crash_tag = 1;
                    pre_fsync_crashes += 1;
                    state = reconstruct_state_from_durable(&durable_disk, fields)?;
                    check_state_invariants(
                        &checked.lowered,
                        &state,
                        &format!("tick {tick} pre_fsync_crash_recovery"),
                    )?;
                    invariants_checked += 1;
                } else {
                    crash_tag = 2;
                    post_fsync_crashes += 1;
                    durable_disk = extract_durable_words(&out.post_state, fields);
                    effects_dispatched += out.effects.len() as u64;
                    state = reconstruct_state_from_durable(&durable_disk, fields)?;
                    check_state_invariants(
                        &checked.lowered,
                        &state,
                        &format!("tick {tick} post_fsync_crash_recovery"),
                    )?;
                    invariants_checked += 1;
                }
            } else {
                durable_disk = extract_durable_words(&out.post_state, fields);
                state = out.post_state;
                effects_dispatched += out.effects.len() as u64;
            }
        }

        trace.update(&[2u8, crash_tag]);
        trace.update(&(tick as u64).to_le_bytes());
        trace.update(&deliver.cmd.to_le_bytes());
        for a in deliver.args {
            trace.update(&a.to_le_bytes());
        }
        trace.update(&out.status.to_le_bytes());
        trace.update(&out.reply.to_le_bytes());
        trace.update(&(out.effects.len() as u64).to_le_bytes());
        for eff in &out.effects {
            trace.update(&eff.tag.to_le_bytes());
            trace.update(&eff.arg0.to_le_bytes());
            trace.update(&eff.arg1.to_le_bytes());
            trace.update(&eff.arg2.to_le_bytes());
        }
        for &w in &state {
            trace.update(&w.to_le_bytes());
        }
    }

    for &w in &state {
        trace.update(&w.to_le_bytes());
    }
    let trace_digest = trace.finalize();

    Ok(DstReport {
        spec_name: checked.name().to_string(),
        behavior_id: checked.behavior_id,
        receipt_id: to_spec_digest(verified.receipt.receipt_id),
        kernel_id,
        seed: config.seed,
        steps: config.steps,
        executed,
        accepted,
        rejected,
        dropped,
        duplicated,
        reordered,
        timer_skews,
        pre_fsync_crashes,
        post_fsync_crashes,
        effects_dispatched,
        invariants_checked,
        trace_digest,
        final_state: state,
    })
}

/// Unified CLI entrypoint for `wrela dst` supporting:
/// - Single-node DST (`--spec <spec.wrela> ...`)
/// - v4 Multi-node Cluster DST (`--cluster --nodes <N> --faulty <f> --ticks <T> ...`)
/// - v3 Fault-injecting external Postgres/RabbitMQ simulator (`--extern-sim --bin <worker.bin> ...`)
pub fn cmd_dst(args: &[String]) -> Result<(), String> {
    if args.iter().any(|a| a == "--multicore") {
        return cmd_dst_multicore(args);
    }
    if args.iter().any(|a| a == "--clock-replay") {
        return cmd_dst_clock_replay(args);
    }
    if args.iter().any(|a| a == "--cluster") {
        return cmd_dst_cluster(args);
    }
    if args.iter().any(|a| a == "--extern-sim") {
        return cmd_dst_extern_sim(args);
    }
    cmd_dst_single_node(args)
}

fn cmd_dst_single_node(args: &[String]) -> Result<(), String> {
    let f = cli::DstFlags::parse(
        args,
        &[
            "--spec",
            "--seed",
            "--steps",
            "--init-state",
            "--drop-rate",
            "--dup-rate",
            "--reorder-rate",
            "--crash-rate",
            "--workers",
            "--execution-plan-id",
            "--cas",
            "--root",
        ],
        &["--allow-budget-mismatch", "--json"],
    )?;

    let root = cli::resolve_repo_root(f.flag_str("--root"));
    let cas = cli::resolve_cas_store(f.flag_str("--cas"), &root);
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let (_, checked) = cli::load_and_check_spec(Path::new(f.req_str("--spec")?), &root)?;

    let mut cfg = DstConfig::default();
    cfg.seed = f.parse_u64_opt("--seed", cfg.seed)?;
    cfg.steps = f.parse_usize_opt("--steps", cfg.steps)?;
    cfg.drop_rate = f.parse_pct("--drop-rate", cfg.drop_rate)?;
    cfg.dup_rate = f.parse_pct("--dup-rate", cfg.dup_rate)?;
    cfg.reorder_rate = f.parse_pct("--reorder-rate", cfg.reorder_rate)?;
    cfg.crash_rate = f.parse_pct("--crash-rate", cfg.crash_rate)?;
    cfg.init_state = match f.flag_str("--init-state") {
        Some(raw) => Some(cli::parse_u64_csv(raw)?),
        None => None,
    };
    cfg.allow_budget_mismatch = f.flag_bool("--allow-budget-mismatch");
    if let Some(raw_w) = f.flag_str("--workers") {
        cfg.workers = wrela_serve_core::WorkerCountPolicy::parse(raw_w)?;
    }
    if let Some(raw_ep) = f.flag_str("--execution-plan-id") {
        cfg.execution_plan_id = Some(
            ExecutionPlanId::from_hex(raw_ep)
                .map_err(|e| format!("invalid --execution-plan-id '{raw_ep}': {e}"))?,
        );
    }

    let report = run_dst_with_repo_root(&checked, &cas, kernel_id, &cfg, Some(&root))?;

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        println!(
            "DST '{}' PASSED (seed={}, steps={}, executed={}, accepted={}, rejected={}, drops={}, dups={}, reorders={}, pre_crash={}, post_crash={}, effects={}, invariants={}, trace={})",
            report.spec_name,
            report.seed,
            report.steps,
            report.executed,
            report.accepted,
            report.rejected,
            report.dropped,
            report.duplicated,
            report.reordered,
            report.pre_fsync_crashes,
            report.post_fsync_crashes,
            report.effects_dispatched,
            report.invariants_checked,
            report.trace_digest
        );
    }
    Ok(())
}

fn cmd_dst_cluster(args: &[String]) -> Result<(), String> {
    let f = cli::DstFlags::parse(
        args,
        &[
            "--nodes",
            "--faulty",
            "--ticks",
            "--seed",
            "--partition-rate",
            "--drop-rate",
            "--dup-rate",
            "--reorder-rate",
            "--crash-rate",
            "--clock-skew-ms",
            "--byzantine-rate",
            "--consistency",
            "--spec",
            "--bin",
            "--target",
            "--receipt",
            "--swap-receipt",
            "--repr",
            "--swap-repr",
            "--swap-interval",
            "--adapter-sha256",
            "--wasmtime-bin",
            "--negative-fixture",
            "--init-state",
            "--max-effects",
            "--cas",
            "--root",
        ],
        &[
            "--cluster",
            "--allow-budget-mismatch",
            "--allow-unverified-bin",
            "--json",
        ],
    )?;

    let mut cfg = ClusterDstConfig::default();
    let explicit_nodes = f.flag_str("--nodes").is_some();
    let explicit_faulty = f.flag_str("--faulty").is_some();
    cfg.nodes = f.parse_usize_opt("--nodes", cfg.nodes)?;
    cfg.faulty = f.parse_usize_opt("--faulty", cfg.faulty)?;
    cfg.ticks = f.parse_u64_opt("--ticks", cfg.ticks)?;
    cfg.seed = f.parse_u64_opt("--seed", cfg.seed)?;
    cfg.partition_rate = f.parse_pct("--partition-rate", cfg.partition_rate)?;
    cfg.drop_rate = f.parse_pct("--drop-rate", cfg.drop_rate)?;
    cfg.dup_rate = f.parse_pct("--dup-rate", cfg.dup_rate)?;
    cfg.reorder_rate = f.parse_pct("--reorder-rate", cfg.reorder_rate)?;
    cfg.crash_rate = f.parse_pct("--crash-rate", cfg.crash_rate)?;
    cfg.clock_skew_ms = f.parse_u64_opt("--clock-skew-ms", cfg.clock_skew_ms)?;
    cfg.byzantine_rate = f.parse_pct("--byzantine-rate", cfg.byzantine_rate)?;
    if let Some(raw_c) = f.flag_str("--consistency") {
        cfg.consistency = ConsistencyModel::parse(raw_c)?;
    }

    let explicit_init = match f.flag_str("--init-state") {
        Some(raw) => Some(cli::parse_u64_csv(raw)?),
        None => None,
    };

    if f.flag_str("--bin").is_some() && f.flag_str("--spec").is_some() {
        return Err("cannot pass both --spec and --bin to `wrela dst --cluster`".to_string());
    }

    if let Some(neg_path) = f.flag_str("--negative-fixture") {
        let spec_path = f.req_str("--spec")?;
        let root = cli::resolve_repo_root(f.flag_str("--root"));
        let cas = cli::resolve_cas_store(f.flag_str("--cas"), &root);
        let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
        let defaults_bytes = std::fs::read(root.join("wrela").join("defaults.wrela"))
            .map_err(|e| format!("failed to read defaults.wrela: {e}"))?;
        let spec_bytes = std::fs::read(spec_path)
            .map_err(|e| format!("failed to read spec {spec_path}: {e}"))?;
        let bid = if wrela_spec::canonical::is_canonical_source(&spec_bytes) {
            let checked =
                wrela_spec::canonical::check_canonical_bytes(&spec_bytes, &defaults_bytes, &[])
                    .map_err(|e| format!("canonical spec check failed for {spec_path}: {e}"))?;
            to_admit_behavior_id(checked.behavior_id)
        } else {
            let checked = wrela_spec::check_bytes(&spec_bytes, &defaults_bytes)
                .map_err(|e| format!("spec check failed for {spec_path}: {e}"))?;
            to_admit_behavior_id(checked.behavior_id)
        };
        let neg_rep = verify_negative_candidate_fixture(
            Path::new(neg_path),
            bid,
            &cas,
            kernel_id,
            Some(&root),
        )?;
        if f.flag_bool("--json") {
            println!("{}", neg_rep.to_json().to_pretty_string());
        } else {
            println!(
                "NEGATIVE-FIXTURE REJECTED FAIL-CLOSED (fixture={}, sha256={}, cas_unmodified={}): {}",
                neg_rep.fixture_path,
                neg_rep.fixture_sha256,
                neg_rep.cas_unmodified,
                neg_rep.rejection_reason
            );
        }
        return Ok(());
    }

    if let Some(bin_path) = f.flag_str("--bin") {
        if !f.flag_bool("--allow-unverified-bin") {
            return Err(format!(
                "refusing raw unverified --bin '{bin_path}' in `wrela dst --cluster` (bypasses .cas/ cryptographic verification); pass --spec <file.wrela> to run a .cas/-verified binary, or pass --allow-unverified-bin explicitly"
            ));
        }
        let (_, words) = read_program_file(Path::new(bin_path))
            .map_err(|e| format!("failed to read --bin {bin_path}: {e}"))?;
        let init_state = explicit_init.unwrap_or_else(|| vec![100, 100, 100, 100]);
        let durable_mask = vec![true; init_state.len()];
        let conserved_slice = Some((0, init_state.len()));
        cfg.backend = ClusterNodeBackend::VerifiedRv64Binary {
            label: bin_path.to_string(),
            words,
            init_state,
            max_effects: f.parse_usize_opt("--max-effects", 4)?,
            durable_mask,
            checked: None,
            conserved_slice,
        };
    } else if let Some(spec_path) = f.flag_str("--spec") {
        let root = cli::resolve_repo_root(f.flag_str("--root"));
        let cas = cli::resolve_cas_store(f.flag_str("--cas"), &root);
        let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
        let target_mode = match f.flag_str("--target") {
            Some(raw) => ClusterTargetMode::parse(raw)?,
            None => ClusterTargetMode::Auto,
        };
        let pinned_receipt = f
            .flag_str("--receipt")
            .map(|h| {
                wrela_admit::sha256::Digest::from_hex(h)
                    .map_err(|e| format!("invalid --receipt digest '{h}': {e}"))
            })
            .transpose()?;
        let swap_receipt = f
            .flag_str("--swap-receipt")
            .map(|h| {
                wrela_admit::sha256::Digest::from_hex(h)
                    .map_err(|e| format!("invalid --swap-receipt digest '{h}': {e}"))
            })
            .transpose()?;
        let primary_repr = match f.flag_str("--repr") {
            Some(raw) => wrela_serve_core::checkpoint::BuiltinReprCodec::parse(raw)?,
            None => wrela_serve_core::checkpoint::BuiltinReprCodec::Direct,
        };
        let swap_repr = match f.flag_str("--swap-repr") {
            Some(raw) => wrela_serve_core::checkpoint::BuiltinReprCodec::parse(raw)?,
            None => primary_repr,
        };
        let swap_interval_commits = f.parse_u64_opt("--swap-interval", 3)?;
        let mut wasm_policy = wrela_serve_core::wasm_runner::WasmLaunchConfig::default();
        if let Some(hex) = f.flag_str("--adapter-sha256") {
            wasm_policy.expected_adapter_sha256 = wrela_admit::sha256::Digest::from_hex(hex)
                .map_err(|e| format!("invalid --adapter-sha256 '{hex}': {e}"))?;
        }
        if let Some(bin) = f.flag_str("--wasmtime-bin") {
            wasm_policy.wasmtime_bin = Some(std::path::PathBuf::from(bin));
        }

        let opts = VerifiedClusterBackendOptions {
            target_mode,
            pinned_receipt,
            swap_receipt,
            primary_repr,
            swap_repr,
            swap_interval_commits,
            inject_interrupted_swap_rate: 25,
            wasm_policy,
            repo_root: Some(root.clone()),
            allow_budget_mismatch: f.flag_bool("--allow-budget-mismatch"),
            explicit_init,
        };

        let spec_bytes = std::fs::read(spec_path)
            .map_err(|e| format!("failed to read spec {spec_path}: {e}"))?;
        let defaults_bytes = std::fs::read(root.join("wrela").join("defaults.wrela"))
            .map_err(|e| format!("failed to read defaults.wrela: {e}"))?;
        if wrela_spec::canonical::is_canonical_source(&spec_bytes) {
            cfg.backend = build_verified_canonical_cluster_backend(
                &spec_bytes,
                &defaults_bytes,
                &cas,
                kernel_id,
                &opts,
            )?;
        } else {
            let (_, checked) = cli::load_and_check_spec(Path::new(spec_path), &root)?;
            let spec_topo = extract_spec_cluster_topology(&checked);
            if !explicit_nodes && let Some(n) = spec_topo.topology_nodes.or(spec_topo.at_most_total)
            {
                cfg.nodes = n;
            }
            if !explicit_faulty && let Some(faulty) = spec_topo.at_most_faulty {
                cfg.faulty = faulty;
            }
            cfg.backend =
                build_verified_cluster_backend_with_options(checked, &cas, kernel_id, &opts)?;
        }
    }

    let report = run_cluster_dst(&cfg)?;
    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        print!("{}", report.format_summary());
    }
    Ok(())
}

fn cmd_dst_extern_sim(args: &[String]) -> Result<(), String> {
    let f = cli::DstFlags::parse(
        args,
        &[
            "--spec",
            "--bin",
            "--protocol",
            "--cas",
            "--root",
            "--seed",
            "--steps",
            "--max-msg-id",
            "--deadlock-rate",
            "--timeout-rate",
            "--dup-rate",
            "--reorder-rate",
            "--invalid-rate",
            "--crash-rate",
        ],
        &[
            "--extern-sim",
            "--allow-budget-mismatch",
            "--allow-unverified-bin",
            "--json",
        ],
    )?;

    let mut cfg = ExternFaultSimConfig::default();
    cfg.seed = f.parse_u64_opt("--seed", cfg.seed)?;
    cfg.steps = f.parse_usize_opt("--steps", cfg.steps)?;
    cfg.max_msg_id = f.parse_u64_opt("--max-msg-id", cfg.max_msg_id)?;
    cfg.deadlock_rate = f.parse_pct("--deadlock-rate", cfg.deadlock_rate)?;
    cfg.ambiguous_commit_timeout_rate =
        f.parse_pct("--timeout-rate", cfg.ambiguous_commit_timeout_rate)?;
    cfg.duplicate_delivery_rate = f.parse_pct("--dup-rate", cfg.duplicate_delivery_rate)?;
    cfg.reorder_rate = f.parse_pct("--reorder-rate", cfg.reorder_rate)?;
    cfg.invalid_call_rate = f.parse_pct("--invalid-rate", cfg.invalid_call_rate)?;
    cfg.pre_fsync_crash_rate = f.parse_pct("--crash-rate", cfg.pre_fsync_crash_rate)?;

    let (target_label, report) = match (f.flag_str("--spec"), f.flag_str("--bin")) {
        (Some(_), Some(_)) => {
            return Err(
                "cannot pass both --spec and --bin to `wrela dst --extern-sim`".to_string(),
            );
        }
        (Some(spec_path), None) => {
            let root = cli::resolve_repo_root(f.flag_str("--root"));
            let cas = cli::resolve_cas_store(f.flag_str("--cas"), &root);
            let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
            let (_, checked) = cli::load_and_check_spec(Path::new(spec_path), &root)?;
            let label = checked.name().to_string();
            let rep = ExternFaultSim::run_verified_spec(
                cfg,
                &checked,
                &cas,
                kernel_id,
                f.flag_bool("--allow-budget-mismatch"),
            )?;
            (label, rep)
        }
        (None, Some(bin_path)) => {
            if !f.flag_bool("--allow-unverified-bin") {
                eprintln!(
                    "warning: `wrela dst --extern-sim --bin` loads raw unverified binary '{bin_path}' bypassing .cas/; prefer `--spec <worker.wrela>` for .cas/-verified execution or pass `--allow-unverified-bin` to silence this deprecation warning"
                );
            }
            let protocol = match f.flag_str("--protocol") {
                Some(raw) => ExternWorkerProtocol::parse(raw)?,
                None => ExternWorkerProtocol::Auto,
            };
            let rep =
                ExternFaultSim::run_binary_file_with_protocol(cfg, Path::new(bin_path), protocol)?;
            (bin_path.to_string(), rep)
        }
        (None, None) => {
            return Err(
                "missing required worker target: pass --spec <rmq_pg_worker.wrela> (verified from .cas/) or --bin <worker.bin> --allow-unverified-bin".to_string(),
            );
        }
    };

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        println!(
            "EXTERN-SIM '{}' [{}] PASSED (seed={}, steps={}, deliveries={}, commits={}, unique_rows={}, dedups={}, rollbacks={}, deadlocks={}, timeouts={}, idempotent_upserts={}, rmq_dups={}, rmq_reorders={}, acked={}, double_writes={}, ack_before_commit={}, trace={})",
            target_label,
            report.protocol,
            report.seed,
            report.steps,
            report.deliveries_processed,
            report.fresh_commits,
            report.pg_unique_rows_committed,
            report.duplicate_dedups,
            report.worker_rollbacks,
            report.pg_deadlocks_injected,
            report.pg_ambiguous_timeouts_injected,
            report.pg_idempotent_upsert_dedups,
            report.rmq_duplicates_injected,
            report.rmq_reorders_injected,
            report.rmq_acked,
            report.double_write_violations,
            report.ack_before_commit_violations,
            report.trace_digest
        );
    }
    Ok(())
}
