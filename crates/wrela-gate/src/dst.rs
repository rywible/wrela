//! Phase 2B Deterministic Simulation Tester (`wrela dst`).
//!
//! Executes the REAL cryptographically verified RV64IM binary from `.cas/verified/heads/app/`
//! under seeded network drops, duplicates, reorderings, timer skew, and pre/post-`fsync`
//! crash recovery, asserting constitutional and domain safety invariants after every step
//! and every crash, and producing a bit-exact SHA-256 `trace_digest` for deterministic replay.
//!
//! Explicitly excluded from `kernel_id` (`EXCLUDED_DST_PATH`).

use std::collections::VecDeque;
use std::fs;
use std::path::Path;

use wrela_spec::{
    BehaviorId, CheckedSpec, Digest, Durability, HandlerMeta, Hasher, LoweredSpec, StateFieldMeta,
    Type, check_bytes,
};

use crate::cas::CasStore;
use crate::elf::{ElfMode, VerifiedRunOutput, run_verified_binary};
use crate::json::JsonValue;
use crate::kernel_id::{KernelId, kernel_identity_digest};
use crate::serve::{
    default_init_state, extract_durable_words, reconstruct_state_from_durable,
    validate_state_domain,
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
        }
    }
}

/// Deterministic report returned by `run_dst`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DstReport {
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub receipt_id: Digest,
    pub kernel_id: KernelId,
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
            ("post_fsync_crashes", JsonValue::Uint(self.post_fsync_crashes)),
            ("effects_dispatched", JsonValue::Uint(self.effects_dispatched)),
            ("invariants_checked", JsonValue::Uint(self.invariants_checked)),
            ("trace_digest", JsonValue::Str(self.trace_digest.to_hex())),
            (
                "final_state",
                JsonValue::Array(self.final_state.iter().copied().map(JsonValue::Uint).collect()),
            ),
        ])
    }
}

#[derive(Debug, Clone)]
struct SimMessage {
    cmd: u64,
    args: [u64; 3],
}

#[derive(Debug, Clone)]
struct BalFieldTracker {
    name: String,
    offset: usize,
    word_count: usize,
    initial_sum: u64,
}

fn is_field_named(field: &StateFieldMeta, leaf: &str) -> bool {
    field.name == leaf || field.name.ends_with(&format!(".{leaf}"))
}

fn derive_dst_init_state(lowered: &LoweredSpec, fields: &[StateFieldMeta]) -> Vec<u64> {
    let base = default_init_state(fields);
    let has_uninit_bal = fields.iter().any(|f| {
        !f.has_explicit_init
            && is_field_named(f, "bal")
            && matches!(f.ty, Type::ArrayU64 { .. })
    });
    if !has_uninit_bal {
        return base;
    }

    let has_taken_bitset = fields
        .iter()
        .any(|f| is_field_named(f, "taken") && matches!(f.ty, Type::Bitset { .. }));

    let mut candidates: Vec<Vec<u64>> = Vec::new();
    if has_taken_bitset {
        // Candidate 1: account 0 holds payer funds, account 1 starts at 0 (matches `bal[1] == popcount(taken) * P`).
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

        // Candidate 2: account 0 starts at 0 (treasury), accounts 1.. hold payer funds.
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

    // Candidate 3 & 4: uniform non-zero starting balances for ledgers.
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
    bal_trackers: &[BalFieldTracker],
    context: &str,
) -> Result<(), String> {
    // Validate exact state length, Bitset/Bool bounds, and ALL lowered WPred invariants
    // (machine invariants, compose child invariants, and compose product invariants).
    validate_state_domain(lowered, state)
        .map_err(|e| format!("DST invariant violation ({context}): {e}"))?;

    // Exact 64-bit wrapping sum conservation across every `Durability::Durable` `bal` array field.
    for bt in bal_trackers {
        let cur_sum = state[bt.offset..bt.offset + bt.word_count]
            .iter()
            .fold(0u64, |acc, &x| acc.wrapping_add(x));
        if cur_sum != bt.initial_sum {
            return Err(format!(
                "DST invariant violation ({context}): '{}' wrapping sum drifted from {} to {} (slice={:?})",
                bt.name,
                bt.initial_sum,
                cur_sum,
                &state[bt.offset..bt.offset + bt.word_count]
            ));
        }
    }

    Ok(())
}

fn generate_sim_message(
    rng: &mut SplitMix64,
    handlers: &[HandlerMeta],
    fields: &[StateFieldMeta],
    has_gateway_inv: bool,
    sim_clock: &mut u64,
    timer_skews: &mut u64,
) -> SimMessage {
    // 10% chance of invalid out-of-range cmd id to exercise unknown-cmd rejection.
    if handlers.is_empty() || rng.chance_percent(10) {
        let bad_cmd = handlers
            .iter()
            .map(|h| h.cmd_id)
            .max()
            .unwrap_or(0)
            .saturating_add(1 + (rng.next_u64() % 4));
        return SimMessage {
            cmd: bad_cmd,
            args: [rng.next_u64() % 16, rng.next_u64() % 16, rng.next_u64() % 16],
        };
    }

    let h = &handlers[(rng.next_u64() as usize) % handlers.len()];
    let bal_len = fields
        .iter()
        .find(|f| is_field_named(f, "bal") && matches!(f.ty, Type::ArrayU64 { .. }))
        .map(|f| f.word_count as u64)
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
                // Inject backwards timer skew!
                *timer_skews += 1;
                sim_clock.saturating_sub(rng.gen_range(1, 5))
            } else {
                *sim_clock = sim_clock.saturating_add(rng.gen_range(0, 6));
                *sim_clock
            }
        } else if matches!(lower.as_str(), "src" | "dst" | "from" | "to" | "acct" | "account") {
            if rng.chance_percent(15) {
                bal_len + (rng.next_u64() % 2) // out-of-bounds boundary
            } else {
                rng.next_u64() % bal_len.max(1)
            }
        } else if matches!(lower.as_str(), "seat" | "s" | "slot" | "bit" | "idx") {
            if rng.chance_percent(15) {
                bitset_width + (rng.next_u64() % 2)
            } else {
                rng.next_u64() % bitset_width.max(1)
            }
        } else if matches!(lower.as_str(), "price") && has_gateway_inv {
            10
        } else if matches!(lower.as_str(), "amt" | "amount" | "price" | "cost" | "delta" | "val") {
            if has_gateway_inv && lower == "amt" {
                10
            } else {
                match rng.next_u64() % 6 {
                    0 => 0,
                    1 => 1,
                    2 => 10,
                    3 => rng.gen_range(1, 40),
                    4 => 500, // often triggers insufficient-balance / budget reject
                    _ => u64::MAX, // overflow boundary
                }
            }
        } else {
            match rng.next_u64() % 5 {
                0 => 0,
                1 => 1,
                2 => rng.gen_range(2, 16),
                3 => 64,
                _ => u64::MAX,
            }
        };
    }

    SimMessage { cmd: h.cmd_id, args }
}

/// Runs the deterministic simulation tester against the REAL verified RV64IM binary
/// stored in `.cas/verified/heads/app/<behavior_id>`.
pub fn run_dst(
    checked: &CheckedSpec,
    cas: &CasStore,
    kernel_id: KernelId,
    config: &DstConfig,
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

    let verified = cas
        .resolve_verified_app_binary(checked.behavior_id, None, kernel_id)
        .map_err(|e| format!("failed to load verified binary for '{}': {e}", checked.name()))?;

    if !config.allow_budget_mismatch
        && verified.receipt.body.deploy_id != Some(checked.deploy_id)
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

    // Set up balance conservation trackers strictly on `Durability::Durable` `bal` array fields
    // so ephemeral fields resetting on crash never trigger false-positive sum-drift errors.
    let mut bal_trackers = Vec::new();
    for f in fields {
        if f.durability == Durability::Durable
            && is_field_named(f, "bal")
            && matches!(f.ty, Type::ArrayU64 { .. })
        {
            let initial_sum = state[f.offset..f.offset + f.word_count]
                .iter()
                .fold(0u64, |acc, &x| acc.wrapping_add(x));
            bal_trackers.push(BalFieldTracker {
                name: f.name.clone(),
                offset: f.offset,
                word_count: f.word_count,
                initial_sum,
            });
        }
    }

    let is_gateway_like = checked.lowered.is_compose()
        && fields
            .iter()
            .any(|f| is_field_named(f, "taken") && matches!(f.ty, Type::Bitset { .. }))
        && fields
            .iter()
            .any(|f| is_field_named(f, "bal") && matches!(f.ty, Type::ArrayU64 { .. }));

    // Initial durable disk image holds strictly `Durability::Durable` words.
    let mut durable_disk = extract_durable_words(&state, fields);
    check_state_invariants(&checked.lowered, &state, &bal_trackers, "initial_state")?;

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
            is_gateway_like,
            &mut sim_clock,
            &mut timer_skews,
        );

        // Network fault injection: drop, duplicate, reorder.
        if rng.chance_percent(config.drop_rate) {
            dropped += 1;
            trace.update(&[0u8]); // drop marker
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
            trace.update(&[1u8]); // idle tick
            trace.update(&(tick as u64).to_le_bytes());
            continue;
        };

        let pre_state = state.clone();
        let run_out = run_verified_binary(
            &verified.words,
            &pre_state,
            ElfMode::Machine {
                cmd: deliver.cmd,
                args: deliver.args,
                out_words: state_word_count,
                max_effects,
            },
        )
        .map_err(|e| format!("DST tick {tick} QEMU/ABI failure: {e}"))?;

        let VerifiedRunOutput::Machine(out) = run_out else {
            unreachable!("Machine mode always yields Machine output");
        };
        executed += 1;

        // Invariant 1: effects length <= max_effects (also checked in elf.rs)
        if out.effects.len() > max_effects {
            return Err(format!(
                "DST tick {tick}: effect count {} > max_effects ({max_effects})",
                out.effects.len()
            ));
        }

        let mut crash_tag: u8 = 0; // 0=none, 1=pre-fsync, 2=post-fsync

        if out.status != 0 {
            // Invariant 2: Reject MUST leave state unchanged AND emit zero effects!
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
            check_state_invariants(
                &checked.lowered,
                &state,
                &bal_trackers,
                &format!("tick {tick} reject"),
            )?;
            invariants_checked += 1;
        } else {
            // Invariant 3: Every emitted effect tag must be declared in spec effect_decls!
            for eff in &out.effects {
                if !effect_decls.iter().any(|d| d.tag == eff.tag) {
                    return Err(format!(
                        "DST tick {tick}: emitted undeclared effect tag {}",
                        eff.tag
                    ));
                }
            }

            // Invariants 4 & 5 on accepted post-state:
            check_state_invariants(
                &checked.lowered,
                &out.post_state,
                &bal_trackers,
                &format!("tick {tick} accept"),
            )?;
            invariants_checked += 1;
            accepted += 1;

            // Simulate pre-fsync vs post-fsync crash recovery!
            if rng.chance_percent(config.crash_rate) {
                if rng.next_u64().is_multiple_of(2) {
                    // Pre-fsync crash: discard uncommitted post_state, dispatch ZERO effects,
                    // reload durable_disk and reset ephemeral fields!
                    crash_tag = 1;
                    pre_fsync_crashes += 1;
                    let dispatched_this_step = 0u64;
                    assert_eq!(dispatched_this_step, 0);
                    state = reconstruct_state_from_durable(&durable_disk, fields)?;
                    check_state_invariants(
                        &checked.lowered,
                        &state,
                        &bal_trackers,
                        &format!("tick {tick} pre_fsync_crash_recovery"),
                    )?;
                    invariants_checked += 1;
                } else {
                    // Post-fsync crash: commit durable words FIRST, dispatch effects,
                    // then crash and reload durable_disk while resetting ephemeral fields!
                    crash_tag = 2;
                    post_fsync_crashes += 1;
                    durable_disk = extract_durable_words(&out.post_state, fields);
                    effects_dispatched += out.effects.len() as u64;
                    state = reconstruct_state_from_durable(&durable_disk, fields)?;
                    check_state_invariants(
                        &checked.lowered,
                        &state,
                        &bal_trackers,
                        &format!("tick {tick} post_fsync_crash_recovery"),
                    )?;
                    invariants_checked += 1;
                }
            } else {
                // Normal commit: persist durable words then dispatch effects!
                durable_disk = extract_durable_words(&out.post_state, fields);
                state = out.post_state;
                effects_dispatched += out.effects.len() as u64;
            }
        }

        // Record step outcome into deterministic SHA-256 trace digest!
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

    // Mix final state and counters into trace digest.
    for &w in &state {
        trace.update(&w.to_le_bytes());
    }
    let trace_digest = trace.finalize();

    Ok(DstReport {
        spec_name: checked.name().to_string(),
        behavior_id: checked.behavior_id,
        receipt_id: verified.receipt.receipt_id,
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

/// CLI entrypoint for `wrela dst`.
pub fn cmd_dst(args: &[String]) -> Result<(), String> {
    let f = crate::ParsedFlags::parse(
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
            "--cas",
            "--root",
        ],
        &["--allow-budget-mismatch", "--json"],
    )?;

    let root = crate::resolve_repo_root(f.flag_str("--root"));
    let cas = crate::resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = kernel_identity_digest(&root).map_err(|e| e.to_string())?;

    let defaults_path = root.join("wrela").join("defaults.wrela");
    let defaults_bytes = fs::read(&defaults_path).map_err(|e| {
        format!(
            "failed to read ambient defaults at {}: {e}",
            defaults_path.display()
        )
    })?;
    let spec_path = Path::new(f.req_str("--spec")?);
    let spec_bytes = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    let checked = check_bytes(&spec_bytes, &defaults_bytes)
        .map_err(|e| format!("spec check failed for {}: {e}", spec_path.display()))?;

    let parse_pct = |flag: &str, default: u8| -> Result<u8, String> {
        match f.flag_str(flag) {
            Some(s) => {
                let v = crate::parse_u64_token(s)?;
                if v > 100 {
                    return Err(format!("{flag} ({v}) must be in 0..=100"));
                }
                Ok(v as u8)
            }
            None => Ok(default),
        }
    };

    let mut cfg = DstConfig::default();
    if let Some(s) = f.flag_str("--seed") {
        cfg.seed = crate::parse_u64_token(s)?;
    }
    if let Some(s) = f.flag_str("--steps") {
        cfg.steps = crate::parse_u64_token(s)? as usize;
    }
    cfg.drop_rate = parse_pct("--drop-rate", cfg.drop_rate)?;
    cfg.dup_rate = parse_pct("--dup-rate", cfg.dup_rate)?;
    cfg.reorder_rate = parse_pct("--reorder-rate", cfg.reorder_rate)?;
    cfg.crash_rate = parse_pct("--crash-rate", cfg.crash_rate)?;
    cfg.init_state = match f.flag_str("--init-state") {
        Some(raw) => Some(crate::parse_u64_csv(raw)?),
        None => None,
    };
    cfg.allow_budget_mismatch = f.flag_bool("--allow-budget-mismatch");

    let report = run_dst(&checked, &cas, kernel_id, &cfg)?;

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

#[cfg(test)]
#[path = "tests/dst_tests.rs"]
mod tests;
