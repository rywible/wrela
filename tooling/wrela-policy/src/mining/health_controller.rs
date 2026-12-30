//! Independent foreground health & stop controller (`AU-M3`, Design Contract G).
//!
//! Structural authority isolation invariant:
//! - The [`HealthController`] is owned strictly **outside** the miner and self-replacement
//!   authority it constrains.
//! - The miner/allocator receives ONLY a read-only [`MinerHealthView`], which exposes
//!   the current decision (`Active`, `Shedding`, `Paused`, `EmergencyStopped`) and has
//!   zero API surface to weaken thresholds, disable checks, fabricate health samples, or
//!   clear an emergency stop latch.
//! - Policy updates and emergency-stop clearing require an authenticated
//!   [`OperatorAuthority`] bound via constant-time HMAC-SHA256 verification.
//! - Exact integer percentile calculation (nearest-rank in `u128` basis points, zero floats).
//! - Strict hysteresis (`resume < pause`) and mandatory cooldown window prevent flapping
//!   under noisy repeated threshold crossings.
//! - Auto-pauses fail-closed on insufficient samples, stale foreground health samples,
//!   stale accounting heartbeats, latency breach, or memory pressure breach.

use std::collections::VecDeque;
use std::sync::{Arc, RwLock};

use wrela_admit::json::JsonValue;
use wrela_admit::sha256::{Digest, ct_eq_digest, hmac_sha256};

use crate::mining::policy::{BPS_SCALE, HealthThresholdPolicy};
use crate::mining::{MiningError, validate_bounded_mining_id};

pub const OPERATOR_AUTHORITY_DOMAIN: &str = "wrela.mining.operator_authority.v1";

/// Maximum bounded sliding-window sample buffer retained in memory.
pub const MAX_HEALTH_WINDOW_SAMPLES: usize = 8_192;

/// Operator-held authority credential strictly outside the miner's trust boundary.
///
/// Only the deployment operator holds the signing secret used to construct this credential;
/// the miner receives only [`MinerHealthView`] and can never forge or invoke operator mutations.
#[derive(Clone)]
pub struct OperatorAuthority {
    operator_id: String,
    key_material: Vec<u8>,
}

impl std::fmt::Debug for OperatorAuthority {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OperatorAuthority")
            .field("operator_id", &self.operator_id)
            .field("key_material", &"<redacted>")
            .finish()
    }
}

impl OperatorAuthority {
    pub fn new(operator_id: impl Into<String>, key_material: impl Into<Vec<u8>>) -> Self {
        Self {
            operator_id: operator_id.into(),
            key_material: key_material.into(),
        }
    }

    pub fn operator_id(&self) -> &str {
        &self.operator_id
    }

    fn verify_against(&self, expected_mac: Digest, controller_id: &str) -> Result<(), MiningError> {
        if validate_bounded_mining_id(&self.operator_id, "operator_id").is_err()
            || validate_bounded_mining_id(controller_id, "controller_id").is_err()
        {
            return Err(MiningError::AuthorityViolation(format!(
                "invalid operator or controller identifier for health controller '{controller_id}'"
            )));
        }
        let computed = compute_authority_mac(&self.key_material, &self.operator_id, controller_id);
        if !ct_eq_digest(computed, expected_mac) {
            return Err(MiningError::AuthorityViolation(format!(
                "invalid operator authority for health controller '{controller_id}'"
            )));
        }
        Ok(())
    }
}

fn compute_authority_mac(key: &[u8], operator_id: &str, controller_id: &str) -> Digest {
    let mut msg = Vec::new();
    msg.extend_from_slice(OPERATOR_AUTHORITY_DOMAIN.as_bytes());
    msg.push(0);
    msg.extend_from_slice(operator_id.as_bytes());
    msg.push(0);
    msg.extend_from_slice(controller_id.as_bytes());
    hmac_sha256(key, &msg)
}

/// One foreground service health observation supplied by the independent foreground monitor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ForegroundHealthSample {
    pub timestamp_ms: u64,
    pub latency_us: u64,
    /// Foreground memory pressure in basis points (`0..=10_000`).
    pub memory_pressure_bps: u32,
    /// Foreground CPU utilization in basis points (`0..=10_000`).
    pub foreground_cpu_utilization_bps: u32,
}

/// Exact reason why the independent health controller paused or blocked mining.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PauseReason {
    InsufficientSamples {
        observed: usize,
        required: u32,
    },
    StaleHealthSamples {
        age_ms: u64,
        deadline_ms: u64,
    },
    StaleAccounting {
        age_ms: u64,
        deadline_ms: u64,
    },
    ForegroundLatencyExceeded {
        observed_percentile_us: u64,
        threshold_us: u64,
    },
    MemoryPressureExceeded {
        observed_pressure_bps: u32,
        threshold_bps: u32,
    },
    EmergencyStopLatched(String),
}

impl PauseReason {
    pub fn code(&self) -> &'static str {
        match self {
            Self::InsufficientSamples { .. } => "insufficient_samples",
            Self::StaleHealthSamples { .. } => "stale_health_samples",
            Self::StaleAccounting { .. } => "stale_accounting",
            Self::ForegroundLatencyExceeded { .. } => "foreground_latency_exceeded",
            Self::MemoryPressureExceeded { .. } => "memory_pressure_exceeded",
            Self::EmergencyStopLatched(_) => "emergency_stop_latched",
        }
    }

    pub fn detail(&self) -> String {
        match self {
            Self::InsufficientSamples { observed, required } => {
                format!("observed {observed} foreground samples < required {required}")
            }
            Self::StaleHealthSamples {
                age_ms,
                deadline_ms,
            } => {
                format!("foreground health sample age {age_ms}ms exceeds deadline {deadline_ms}ms")
            }
            Self::StaleAccounting {
                age_ms,
                deadline_ms,
            } => {
                format!("accounting heartbeat age {age_ms}ms exceeds deadline {deadline_ms}ms")
            }
            Self::ForegroundLatencyExceeded {
                observed_percentile_us,
                threshold_us,
            } => format!(
                "foreground tail latency {observed_percentile_us}us exceeds pause threshold {threshold_us}us"
            ),
            Self::MemoryPressureExceeded {
                observed_pressure_bps,
                threshold_bps,
            } => format!(
                "foreground memory pressure {observed_pressure_bps}bps exceeds pause threshold {threshold_bps}bps"
            ),
            Self::EmergencyStopLatched(reason) => format!("emergency stop latched: {reason}"),
        }
    }
}

/// Finite state machine of the independent foreground health controller.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ControllerState {
    Active,
    Shedding {
        /// Fraction of mining concurrency/jobs to shed in basis points (`1..=10_000`).
        shed_fraction_bps: u32,
        reason: String,
    },
    Paused {
        reason: PauseReason,
        paused_at_ms: u64,
        resume_eligible_at_ms: u64,
        max_drain_deadline_ms: u64,
    },
    EmergencyStopped {
        reason: String,
        latched_at_ms: u64,
        max_drain_deadline_ms: u64,
    },
}

impl ControllerState {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Active => "active",
            Self::Shedding { .. } => "shedding",
            Self::Paused { .. } => "paused",
            Self::EmergencyStopped { .. } => "emergency_stopped",
        }
    }
}

/// Actionable decision emitted by the health controller on every evaluation tick.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ControllerDecision {
    pub evaluated_at_ms: u64,
    pub state: ControllerState,
    pub mining_permitted: bool,
    pub shed_fraction_bps: u32,
    pub must_drain_inflight: bool,
    pub max_inflight_drain_ms: u64,
    pub observed_sample_count: usize,
    pub observed_percentile_latency_us: Option<u64>,
    pub observed_peak_memory_pressure_bps: u32,
    pub transition_count: u64,
}

impl ControllerDecision {
    pub fn to_json(&self) -> JsonValue {
        let reason = match &self.state {
            ControllerState::Active => JsonValue::Null,
            ControllerState::Shedding { reason, .. } => JsonValue::from(reason.as_str()),
            ControllerState::Paused { reason, .. } => JsonValue::from(reason.detail()),
            ControllerState::EmergencyStopped { reason, .. } => JsonValue::from(reason.as_str()),
        };
        JsonValue::object(vec![
            ("evaluated_at_ms", JsonValue::Uint(self.evaluated_at_ms)),
            ("state", JsonValue::from(self.state.as_str())),
            ("reason", reason),
            ("mining_permitted", JsonValue::Bool(self.mining_permitted)),
            (
                "shed_fraction_bps",
                JsonValue::Uint(u64::from(self.shed_fraction_bps)),
            ),
            (
                "must_drain_inflight",
                JsonValue::Bool(self.must_drain_inflight),
            ),
            (
                "max_inflight_drain_ms",
                JsonValue::Uint(self.max_inflight_drain_ms),
            ),
            (
                "observed_sample_count",
                JsonValue::from(self.observed_sample_count),
            ),
            (
                "observed_percentile_latency_us",
                match self.observed_percentile_latency_us {
                    Some(v) => JsonValue::Uint(v),
                    None => JsonValue::Null,
                },
            ),
            (
                "observed_peak_memory_pressure_bps",
                JsonValue::Uint(u64::from(self.observed_peak_memory_pressure_bps)),
            ),
            ("transition_count", JsonValue::Uint(self.transition_count)),
        ])
    }
}

/// Read-only snapshot exposed to miners, allocators, and observability.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HealthControllerSnapshot {
    pub controller_id: String,
    pub policy: HealthThresholdPolicy,
    pub decision: ControllerDecision,
    pub last_accounting_heartbeat_ms: Option<u64>,
    pub pause_events_total: u64,
    pub resume_events_total: u64,
    pub emergency_stop_events_total: u64,
}

#[derive(Debug, Clone)]
struct SharedHealthState {
    controller_id: String,
    policy: HealthThresholdPolicy,
    samples: VecDeque<ForegroundHealthSample>,
    last_accounting_heartbeat_ms: Option<u64>,
    state: ControllerState,
    last_decision: ControllerDecision,
    transition_count: u64,
    pause_events_total: u64,
    resume_events_total: u64,
    emergency_stop_events_total: u64,
}

/// Read-only handle handed to the miner and payback allocator.
///
/// Structurally enforces authority separation: a holder of [`MinerHealthView`] can inspect
/// whether mining is permitted, how much to shed, and current tail latency, but has ZERO
/// capability to alter thresholds, silence alarms, inject fake samples, or clear emergency stop.
#[derive(Debug, Clone)]
pub struct MinerHealthView {
    inner: Arc<RwLock<SharedHealthState>>,
}

impl MinerHealthView {
    pub fn current_decision(&self) -> ControllerDecision {
        self.inner
            .read()
            .expect("health controller lock poisoned")
            .last_decision
            .clone()
    }

    pub fn is_mining_permitted(&self) -> bool {
        self.current_decision().mining_permitted
    }

    pub fn recommended_shed_fraction_bps(&self) -> u32 {
        self.current_decision().shed_fraction_bps
    }

    pub fn snapshot(&self) -> HealthControllerSnapshot {
        let guard = self.inner.read().expect("health controller lock poisoned");
        HealthControllerSnapshot {
            controller_id: guard.controller_id.clone(),
            policy: guard.policy,
            decision: guard.last_decision.clone(),
            last_accounting_heartbeat_ms: guard.last_accounting_heartbeat_ms,
            pause_events_total: guard.pause_events_total,
            resume_events_total: guard.resume_events_total,
            emergency_stop_events_total: guard.emergency_stop_events_total,
        }
    }

    /// Fail-closed assertion that mining is currently permitted, returning a structured
    /// [`MiningError::HealthControllerBlocked`] otherwise.
    pub fn require_mining_permitted(&self) -> Result<(), MiningError> {
        let dec = self.current_decision();
        if dec.mining_permitted {
            Ok(())
        } else {
            let reason = match &dec.state {
                ControllerState::Paused { reason, .. } => reason.detail(),
                ControllerState::EmergencyStopped { reason, .. } => reason.clone(),
                ControllerState::Shedding { reason, .. } => reason.clone(),
                ControllerState::Active => "blocked".into(),
            };
            Err(MiningError::HealthControllerBlocked {
                state: dec.state.as_str().to_string(),
                reason,
            })
        }
    }
}

/// Independent foreground health & stop controller owned outside the miner.
#[derive(Debug)]
pub struct HealthController {
    authority_mac: Digest,
    inner: Arc<RwLock<SharedHealthState>>,
}

impl HealthController {
    /// Creates a new independent health controller bound to `authority`.
    ///
    /// Starts fail-closed (`Paused(InsufficientSamples)` or `EmergencyStopped` if
    /// `policy.emergency_stop` is true) until fresh foreground samples and accounting
    /// heartbeats establish safe headroom.
    pub fn new(
        controller_id: impl Into<String>,
        policy: HealthThresholdPolicy,
        authority: &OperatorAuthority,
        initial_now_ms: u64,
    ) -> Result<Self, MiningError> {
        policy.validate()?;
        let controller_id = controller_id.into();
        validate_bounded_mining_id(&controller_id, "controller_id")?;
        validate_bounded_mining_id(&authority.operator_id, "operator_id")?;
        let authority_mac = compute_authority_mac(
            &authority.key_material,
            &authority.operator_id,
            &controller_id,
        );
        let initial_state = if policy.emergency_stop {
            ControllerState::EmergencyStopped {
                reason: "configured emergency_stop=true".into(),
                latched_at_ms: initial_now_ms,
                max_drain_deadline_ms: initial_now_ms.saturating_add(policy.max_inflight_drain_ms),
            }
        } else {
            ControllerState::Paused {
                reason: PauseReason::InsufficientSamples {
                    observed: 0,
                    required: policy.min_samples,
                },
                paused_at_ms: initial_now_ms,
                resume_eligible_at_ms: initial_now_ms,
                max_drain_deadline_ms: initial_now_ms.saturating_add(policy.max_inflight_drain_ms),
            }
        };
        let initial_decision = ControllerDecision {
            evaluated_at_ms: initial_now_ms,
            state: initial_state.clone(),
            mining_permitted: false,
            shed_fraction_bps: BPS_SCALE,
            must_drain_inflight: true,
            max_inflight_drain_ms: policy.max_inflight_drain_ms,
            observed_sample_count: 0,
            observed_percentile_latency_us: None,
            observed_peak_memory_pressure_bps: 0,
            transition_count: 0,
        };
        let shared = SharedHealthState {
            controller_id,
            policy,
            samples: VecDeque::new(),
            last_accounting_heartbeat_ms: None,
            state: initial_state,
            last_decision: initial_decision,
            transition_count: 0,
            pause_events_total: 0,
            resume_events_total: 0,
            emergency_stop_events_total: u64::from(policy.emergency_stop),
        };
        Ok(Self {
            authority_mac,
            inner: Arc::new(RwLock::new(shared)),
        })
    }

    /// Returns a read-only [`MinerHealthView`] safe to hand to untrusted/Tier-2A miners.
    pub fn miner_view(&self) -> MinerHealthView {
        MinerHealthView {
            inner: Arc::clone(&self.inner),
        }
    }

    /// Records a foreground health sample from the independent foreground observer.
    pub fn ingest_foreground_sample(&self, sample: ForegroundHealthSample) {
        let mut guard = self.inner.write().expect("health controller lock poisoned");
        if guard.samples.len() >= MAX_HEALTH_WINDOW_SAMPLES {
            guard.samples.pop_front();
        }
        guard.samples.push_back(sample);
    }

    /// Records an independent supervisor accounting heartbeat timestamp.
    pub fn record_accounting_heartbeat(&self, now_ms: u64) {
        let mut guard = self.inner.write().expect("health controller lock poisoned");
        let next = match guard.last_accounting_heartbeat_ms {
            Some(prev) => prev.max(now_ms),
            None => now_ms,
        };
        guard.last_accounting_heartbeat_ms = Some(next);
    }

    /// Latches the emergency stop immediately (fail-safe: never auto-clears).
    pub fn trigger_emergency_stop(&self, reason: impl Into<String>, now_ms: u64) {
        let mut guard = self.inner.write().expect("health controller lock poisoned");
        let reason_str = reason.into();
        let was_emergency = matches!(guard.state, ControllerState::EmergencyStopped { .. });
        let drain_ms = guard.policy.max_inflight_drain_ms;
        guard.state = ControllerState::EmergencyStopped {
            reason: reason_str,
            latched_at_ms: now_ms,
            max_drain_deadline_ms: now_ms.saturating_add(drain_ms),
        };
        if !was_emergency {
            guard.transition_count = guard.transition_count.saturating_add(1);
            guard.emergency_stop_events_total = guard.emergency_stop_events_total.saturating_add(1);
        }
        guard.last_decision = ControllerDecision {
            evaluated_at_ms: now_ms,
            state: guard.state.clone(),
            mining_permitted: false,
            shed_fraction_bps: BPS_SCALE,
            must_drain_inflight: true,
            max_inflight_drain_ms: drain_ms,
            observed_sample_count: guard.samples.len(),
            observed_percentile_latency_us: guard.last_decision.observed_percentile_latency_us,
            observed_peak_memory_pressure_bps: guard
                .last_decision
                .observed_peak_memory_pressure_bps,
            transition_count: guard.transition_count,
        };
    }

    /// Clears a latched emergency stop ONLY when presented with valid [`OperatorAuthority`].
    ///
    /// Transitions to `Paused` with cooldown rather than immediately `Active`, so foreground
    /// samples and freshness are re-verified before mining resumes.
    pub fn clear_emergency_stop(
        &self,
        authority: &OperatorAuthority,
        now_ms: u64,
    ) -> Result<ControllerDecision, MiningError> {
        let mut guard = self.inner.write().expect("health controller lock poisoned");
        authority.verify_against(self.authority_mac, &guard.controller_id)?;
        let cooldown_ms = guard.policy.cooldown_ms;
        let drain_ms = guard.policy.max_inflight_drain_ms;
        let min_samples = guard.policy.min_samples;
        if matches!(guard.state, ControllerState::EmergencyStopped { .. }) {
            guard.policy.emergency_stop = false;
            guard.state = ControllerState::Paused {
                reason: PauseReason::InsufficientSamples {
                    observed: 0,
                    required: min_samples,
                },
                paused_at_ms: now_ms,
                resume_eligible_at_ms: now_ms.saturating_add(cooldown_ms),
                max_drain_deadline_ms: now_ms.saturating_add(drain_ms),
            };
            guard.transition_count = guard.transition_count.saturating_add(1);
        }
        let decision = evaluate_locked(&mut guard, now_ms);
        Ok(decision)
    }

    /// Updates health thresholds ONLY when presented with valid [`OperatorAuthority`].
    pub fn update_policy(
        &self,
        authority: &OperatorAuthority,
        new_policy: HealthThresholdPolicy,
        now_ms: u64,
    ) -> Result<ControllerDecision, MiningError> {
        new_policy.validate()?;
        let mut guard = self.inner.write().expect("health controller lock poisoned");
        authority.verify_against(self.authority_mac, &guard.controller_id)?;
        guard.policy = new_policy;
        if new_policy.emergency_stop {
            let drain_ms = new_policy.max_inflight_drain_ms;
            guard.state = ControllerState::EmergencyStopped {
                reason: "operator updated policy with emergency_stop=true".into(),
                latched_at_ms: now_ms,
                max_drain_deadline_ms: now_ms.saturating_add(drain_ms),
            };
            guard.transition_count = guard.transition_count.saturating_add(1);
            guard.emergency_stop_events_total = guard.emergency_stop_events_total.saturating_add(1);
        }
        let decision = evaluate_locked(&mut guard, now_ms);
        Ok(decision)
    }

    /// Evaluates the sliding window, freshness deadlines, hysteresis, cooldown, and
    /// emergency-stop latch at `now_ms`, updating and returning the authoritative decision.
    pub fn evaluate(&self, now_ms: u64) -> ControllerDecision {
        let mut guard = self.inner.write().expect("health controller lock poisoned");
        evaluate_locked(&mut guard, now_ms)
    }
}

fn evaluate_locked(st: &mut SharedHealthState, now_ms: u64) -> ControllerDecision {
    let policy = st.policy;
    let window_start = now_ms.saturating_sub(policy.window_ms);
    st.samples.retain(|s| s.timestamp_ms >= window_start);

    let sample_count = st.samples.len();
    let newest_sample_ms = st.samples.iter().map(|s| s.timestamp_ms).max();
    let peak_mem_bps = st
        .samples
        .iter()
        .map(|s| s.memory_pressure_bps)
        .max()
        .unwrap_or(0);
    let pct_latency_us = compute_exact_percentile_us(&st.samples, policy.percentile_bps);

    // 1. Emergency stop latch dominates everything and NEVER auto-clears.
    if matches!(st.state, ControllerState::EmergencyStopped { .. }) {
        let dec = ControllerDecision {
            evaluated_at_ms: now_ms,
            state: st.state.clone(),
            mining_permitted: false,
            shed_fraction_bps: BPS_SCALE,
            must_drain_inflight: true,
            max_inflight_drain_ms: policy.max_inflight_drain_ms,
            observed_sample_count: sample_count,
            observed_percentile_latency_us: pct_latency_us,
            observed_peak_memory_pressure_bps: peak_mem_bps,
            transition_count: st.transition_count,
        };
        st.last_decision = dec.clone();
        return dec;
    }

    // 2. Check hard safety & freshness triggers (always fail closed!).
    let hard_pause_reason = check_hard_pause_trigger(
        st.last_accounting_heartbeat_ms,
        newest_sample_ms,
        sample_count,
        pct_latency_us,
        peak_mem_bps,
        now_ms,
        &policy,
    );

    if let Some(reason) = hard_pause_reason {
        let already_paused = matches!(st.state, ControllerState::Paused { .. });
        let new_resume_at = now_ms.saturating_add(policy.cooldown_ms);
        let (paused_at_ms, resume_eligible_at_ms, max_drain_deadline_ms) = match &st.state {
            ControllerState::Paused {
                paused_at_ms,
                resume_eligible_at_ms,
                max_drain_deadline_ms,
                ..
            } => {
                // While already paused, extend cooldown on fresh breach so repeated crossings
                // cannot resume prematurely, without incrementing oscillation transitions!
                let extended_resume = if matches!(
                    reason,
                    PauseReason::ForegroundLatencyExceeded { .. }
                        | PauseReason::MemoryPressureExceeded { .. }
                ) {
                    (*resume_eligible_at_ms).max(new_resume_at)
                } else {
                    *resume_eligible_at_ms
                };
                (*paused_at_ms, extended_resume, *max_drain_deadline_ms)
            }
            _ => (
                now_ms,
                new_resume_at,
                now_ms.saturating_add(policy.max_inflight_drain_ms),
            ),
        };
        st.state = ControllerState::Paused {
            reason,
            paused_at_ms,
            resume_eligible_at_ms,
            max_drain_deadline_ms,
        };
        if !already_paused {
            st.transition_count = st.transition_count.saturating_add(1);
            st.pause_events_total = st.pause_events_total.saturating_add(1);
        }
        let dec = ControllerDecision {
            evaluated_at_ms: now_ms,
            state: st.state.clone(),
            mining_permitted: false,
            shed_fraction_bps: BPS_SCALE,
            must_drain_inflight: true,
            max_inflight_drain_ms: policy.max_inflight_drain_ms,
            observed_sample_count: sample_count,
            observed_percentile_latency_us: pct_latency_us,
            observed_peak_memory_pressure_bps: peak_mem_bps,
            transition_count: st.transition_count,
        };
        st.last_decision = dec.clone();
        return dec;
    }

    // 3. No hard pause trigger active. Apply hysteresis + cooldown if currently Paused.
    let latency_us = pct_latency_us.unwrap_or(u64::MAX);
    if let ControllerState::Paused {
        resume_eligible_at_ms,
        ..
    } = &st.state
    {
        let cooldown_elapsed = now_ms >= *resume_eligible_at_ms;
        let latency_below_resume = latency_us <= policy.resume_latency_us;
        let memory_below_resume = peak_mem_bps <= policy.resume_memory_pressure_bps;
        if cooldown_elapsed && latency_below_resume && memory_below_resume {
            st.state = ControllerState::Active;
            st.transition_count = st.transition_count.saturating_add(1);
            st.resume_events_total = st.resume_events_total.saturating_add(1);
        } else {
            // Stay Paused: hysteresis / cooldown blocks premature resume (zero flapping).
            let dec = ControllerDecision {
                evaluated_at_ms: now_ms,
                state: st.state.clone(),
                mining_permitted: false,
                shed_fraction_bps: BPS_SCALE,
                must_drain_inflight: true,
                max_inflight_drain_ms: policy.max_inflight_drain_ms,
                observed_sample_count: sample_count,
                observed_percentile_latency_us: pct_latency_us,
                observed_peak_memory_pressure_bps: peak_mem_bps,
                transition_count: st.transition_count,
            };
            st.last_decision = dec.clone();
            return dec;
        }
    }

    // 4. Currently Active or Shedding: check proportional memory pressure shedding band
    //    (between resume_memory_pressure_bps and pause_memory_pressure_bps).
    if peak_mem_bps > policy.resume_memory_pressure_bps {
        let span = u128::from(
            policy
                .pause_memory_pressure_bps
                .saturating_sub(policy.resume_memory_pressure_bps)
                .max(1),
        );
        let excess = u128::from(peak_mem_bps.saturating_sub(policy.resume_memory_pressure_bps));
        // Exact integer linear shedding fraction in 1..=9_500 bps.
        let shed_bps =
            u32::try_from((excess * 9_500).div_ceil(span).clamp(500, 9_500)).unwrap_or(9_500);
        let was_shedding = matches!(st.state, ControllerState::Shedding { .. });
        st.state = ControllerState::Shedding {
            shed_fraction_bps: shed_bps,
            reason: format!(
                "memory pressure {peak_mem_bps}bps in shedding band ({}..={})",
                policy.resume_memory_pressure_bps, policy.pause_memory_pressure_bps
            ),
        };
        if !was_shedding {
            st.transition_count = st.transition_count.saturating_add(1);
        }
        let dec = ControllerDecision {
            evaluated_at_ms: now_ms,
            state: st.state.clone(),
            mining_permitted: true,
            shed_fraction_bps: shed_bps,
            must_drain_inflight: false,
            max_inflight_drain_ms: policy.max_inflight_drain_ms,
            observed_sample_count: sample_count,
            observed_percentile_latency_us: pct_latency_us,
            observed_peak_memory_pressure_bps: peak_mem_bps,
            transition_count: st.transition_count,
        };
        st.last_decision = dec.clone();
        return dec;
    }

    if !matches!(st.state, ControllerState::Active) {
        st.state = ControllerState::Active;
        st.transition_count = st.transition_count.saturating_add(1);
    }

    let dec = ControllerDecision {
        evaluated_at_ms: now_ms,
        state: ControllerState::Active,
        mining_permitted: true,
        shed_fraction_bps: 0,
        must_drain_inflight: false,
        max_inflight_drain_ms: policy.max_inflight_drain_ms,
        observed_sample_count: sample_count,
        observed_percentile_latency_us: pct_latency_us,
        observed_peak_memory_pressure_bps: peak_mem_bps,
        transition_count: st.transition_count,
    };
    st.last_decision = dec.clone();
    dec
}

fn check_hard_pause_trigger(
    last_accounting_ms: Option<u64>,
    newest_sample_ms: Option<u64>,
    sample_count: usize,
    pct_latency_us: Option<u64>,
    peak_mem_bps: u32,
    now_ms: u64,
    policy: &HealthThresholdPolicy,
) -> Option<PauseReason> {
    // Accounting freshness check first: stale accounting pauses mining immediately.
    match last_accounting_ms {
        None => {
            return Some(PauseReason::StaleAccounting {
                age_ms: u64::MAX,
                deadline_ms: policy.accounting_freshness_deadline_ms,
            });
        }
        Some(ts) => {
            if now_ms < ts {
                return Some(PauseReason::StaleAccounting {
                    age_ms: u64::MAX,
                    deadline_ms: policy.accounting_freshness_deadline_ms,
                });
            }
            let age = now_ms - ts;
            if age > policy.accounting_freshness_deadline_ms {
                return Some(PauseReason::StaleAccounting {
                    age_ms: age,
                    deadline_ms: policy.accounting_freshness_deadline_ms,
                });
            }
        }
    }

    // Health sample freshness check.
    match newest_sample_ms {
        None => {
            return Some(PauseReason::StaleHealthSamples {
                age_ms: u64::MAX,
                deadline_ms: policy.sample_freshness_deadline_ms,
            });
        }
        Some(ts) => {
            if now_ms < ts {
                return Some(PauseReason::StaleHealthSamples {
                    age_ms: u64::MAX,
                    deadline_ms: policy.sample_freshness_deadline_ms,
                });
            }
            let age = now_ms - ts;
            if age > policy.sample_freshness_deadline_ms {
                return Some(PauseReason::StaleHealthSamples {
                    age_ms: age,
                    deadline_ms: policy.sample_freshness_deadline_ms,
                });
            }
        }
    }

    if sample_count < policy.min_samples as usize {
        return Some(PauseReason::InsufficientSamples {
            observed: sample_count,
            required: policy.min_samples,
        });
    }

    if let Some(lat) = pct_latency_us
        && lat > policy.pause_latency_us
    {
        return Some(PauseReason::ForegroundLatencyExceeded {
            observed_percentile_us: lat,
            threshold_us: policy.pause_latency_us,
        });
    }

    if peak_mem_bps > policy.pause_memory_pressure_bps {
        return Some(PauseReason::MemoryPressureExceeded {
            observed_pressure_bps: peak_mem_bps,
            threshold_bps: policy.pause_memory_pressure_bps,
        });
    }

    None
}

/// Exact nearest-rank integer percentile over window samples (`percentile_bps` in `1..=10_000`).
pub fn compute_exact_percentile_us(
    samples: &VecDeque<ForegroundHealthSample>,
    percentile_bps: u32,
) -> Option<u64> {
    if samples.is_empty() {
        return None;
    }
    let mut latencies: Vec<u64> = samples.iter().map(|s| s.latency_us).collect();
    latencies.sort_unstable();
    let n = latencies.len();
    let rank_1based = ((n as u128)
        .saturating_mul(u128::from(percentile_bps))
        .div_ceil(u128::from(BPS_SCALE)))
    .clamp(1, n as u128) as usize;
    Some(latencies[rank_1based - 1])
}
