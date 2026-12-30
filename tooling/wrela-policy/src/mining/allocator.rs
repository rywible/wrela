//! Expected marginal-return payback allocator, exploration reserve, signed spending
//! limits, diminishing-return backoff, non-double-crediting attribution, and predicted
//! vs realized payback accounting (`AU-M3`, Design Contract G).
//!
//! Hard invariants:
//! - Zero IEEE-754 floats (`u64`/`u128`/`i128` exact fixed-point integer arithmetic only).
//! - Explicitly schedules all three Contract G investment classes:
//!   `ApplicationExecution`, `ReusableKnowledge`, and `MetaSearch`.
//! - Exact expected value formula:
//!   `expected_value = (prob_qualifying_bps * future_savings) / 10_000 - total_costs`
//!   where `total_costs = search + measurement + proof + rollout + interference`.
//! - Protects a bounded **exploration reserve** for long-term knowledge work so hot
//!   application jobs cannot starve reusable knowledge discovery.
//! - Enforces HMAC-SHA256 authenticated [`SignedSpendingLimit`]s outside miner control.
//! - Applies exponential integer **diminishing-return backoff** to unproductive search
//!   families and returns unused capacity to idle when no policy-eligible work remains.
//! - Prevents **double-crediting** of any realized saving across compiler, lemma, and miner.
//! - Reports compute, energy, and money separately unless policy gives explicit conversion.
//! - Conserves allocations across nested sub-jobs (`parent_unallocated + sum(children) == total`).
//! - Never counts a forecast as proof or realized payback (`forecasts_counted_as_realized == false`).

use std::collections::{BTreeMap, BTreeSet};

use wrela_admit::json::JsonValue;
use wrela_admit::sha256::{BehaviorId, Digest, ct_eq_digest, hmac_sha256};

use crate::mining::health_controller::MinerHealthView;
use crate::mining::policy::{BPS_SCALE, REQUIRED_CHECKER_QUORUM, ResourceUnitConversion};
use crate::mining::{MiningError, validate_bounded_mining_id};

pub const SPENDING_LIMIT_DOMAIN: &str = "wrela.mining.signed_spending_limit.v1";
pub const SAVING_ATTRIBUTION_SCHEMA_VERSION: u64 = 1;

/// The three investment classes explicitly scheduled under Design Contract G.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum InvestmentClass {
    ApplicationExecution,
    ReusableKnowledge,
    MetaSearch,
}

impl InvestmentClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ApplicationExecution => "application_execution",
            Self::ReusableKnowledge => "reusable_knowledge",
            Self::MetaSearch => "meta_search",
        }
    }
}

/// Declared exact integer unit for an expected-value payback calculation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PaybackUnit {
    CpuMicros,
    EnergyMillijoules,
    MoneyMicrocents,
}

impl PaybackUnit {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CpuMicros => "cpu_micros",
            Self::EnergyMillijoules => "energy_millijoules",
            Self::MoneyMicrocents => "money_microcents",
        }
    }
}

/// Separate multi-axis resource cost report (Contract G: never conflates compute, energy,
/// and money unless policy provides an explicit [`ResourceUnitConversion`]).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct MultiAxisCostReport {
    pub compute_cpu_us: u128,
    pub energy_millijoules: u128,
    pub money_microcents: u128,
    pub converted_total_microcents: Option<u128>,
    pub conversion_applied: bool,
}

impl MultiAxisCostReport {
    pub fn build(
        compute_cpu_us: u128,
        energy_millijoules: u128,
        money_microcents: u128,
        conversion: Option<ResourceUnitConversion>,
    ) -> Self {
        let converted_total_microcents = conversion
            .map(|c| c.convert_to_microcents(compute_cpu_us, energy_millijoules, money_microcents));
        Self {
            compute_cpu_us,
            energy_millijoules,
            money_microcents,
            converted_total_microcents,
            conversion_applied: conversion.is_some(),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "compute_cpu_us",
                JsonValue::from(self.compute_cpu_us.to_string()),
            ),
            (
                "energy_millijoules",
                JsonValue::from(self.energy_millijoules.to_string()),
            ),
            (
                "money_microcents",
                JsonValue::from(self.money_microcents.to_string()),
            ),
            (
                "converted_total_microcents",
                match self.converted_total_microcents {
                    Some(v) => JsonValue::from(v.to_string()),
                    None => JsonValue::Null,
                },
            ),
            (
                "conversion_applied",
                JsonValue::Bool(self.conversion_applied),
            ),
        ])
    }
}

/// Operator-signed spending limit authenticated with HMAC-SHA256.
///
/// Miners cannot forge, extend, or widen spending limits without the operator's secret key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedSpendingLimit {
    pub owner_id: String,
    pub policy_epoch: u64,
    pub max_total_cpu_us: u64,
    pub max_energy_millijoules: u64,
    pub max_money_microcents: u64,
    pub max_single_job_cpu_us: u64,
    pub exploration_reserve_bps: u32,
    pub meta_search_cap_bps: u32,
    pub issued_unix_ms: u64,
    pub expires_unix_ms: u64,
    pub signature: Digest,
}

impl SignedSpendingLimit {
    #[allow(clippy::too_many_arguments)]
    pub fn issue(
        owner_id: impl Into<String>,
        policy_epoch: u64,
        max_total_cpu_us: u64,
        max_energy_millijoules: u64,
        max_money_microcents: u64,
        max_single_job_cpu_us: u64,
        exploration_reserve_bps: u32,
        meta_search_cap_bps: u32,
        issued_unix_ms: u64,
        expires_unix_ms: u64,
        operator_signing_key: &[u8],
    ) -> Result<Self, MiningError> {
        let owner_id = owner_id.into();
        let mut limit = Self {
            owner_id,
            policy_epoch,
            max_total_cpu_us,
            max_energy_millijoules,
            max_money_microcents,
            max_single_job_cpu_us,
            exploration_reserve_bps,
            meta_search_cap_bps,
            issued_unix_ms,
            expires_unix_ms,
            signature: Digest([0u8; 32]),
        };
        limit.validate_fields()?;
        limit.signature = limit.compute_mac(operator_signing_key);
        Ok(limit)
    }

    fn validate_fields(&self) -> Result<(), MiningError> {
        validate_bounded_mining_id(&self.owner_id, "signed_spending_limit.owner_id")?;
        if self.policy_epoch == 0 {
            return Err(MiningError::InvalidPolicy(
                "signed spending limit policy_epoch must be >= 1".into(),
            ));
        }
        if self.max_single_job_cpu_us > self.max_total_cpu_us {
            return Err(MiningError::InvalidPolicy(
                "max_single_job_cpu_us cannot exceed max_total_cpu_us".into(),
            ));
        }
        if self.exploration_reserve_bps > BPS_SCALE || self.meta_search_cap_bps > BPS_SCALE {
            return Err(MiningError::InvalidPolicy(
                "exploration_reserve_bps and meta_search_cap_bps must be <= 10_000".into(),
            ));
        }
        if self.expires_unix_ms <= self.issued_unix_ms {
            return Err(MiningError::InvalidPolicy(
                "signed spending limit expires_unix_ms must be > issued_unix_ms".into(),
            ));
        }
        Ok(())
    }

    fn compute_mac(&self, key: &[u8]) -> Digest {
        let mut msg = Vec::new();
        msg.extend_from_slice(SPENDING_LIMIT_DOMAIN.as_bytes());
        msg.push(0);
        msg.extend_from_slice(self.owner_id.as_bytes());
        msg.push(0);
        msg.extend_from_slice(&self.policy_epoch.to_be_bytes());
        msg.extend_from_slice(&self.max_total_cpu_us.to_be_bytes());
        msg.extend_from_slice(&self.max_energy_millijoules.to_be_bytes());
        msg.extend_from_slice(&self.max_money_microcents.to_be_bytes());
        msg.extend_from_slice(&self.max_single_job_cpu_us.to_be_bytes());
        msg.extend_from_slice(&self.exploration_reserve_bps.to_be_bytes());
        msg.extend_from_slice(&self.meta_search_cap_bps.to_be_bytes());
        msg.extend_from_slice(&self.issued_unix_ms.to_be_bytes());
        msg.extend_from_slice(&self.expires_unix_ms.to_be_bytes());
        hmac_sha256(key, &msg)
    }

    /// Verifies authenticity, owner binding, epoch freshness, not-before, and expiry
    /// fail-closed using constant-time MAC.
    pub fn verify(
        &self,
        expected_owner_id: &str,
        operator_signing_key: &[u8],
        expected_policy_epoch: u64,
        now_unix_ms: u64,
    ) -> Result<(), MiningError> {
        self.validate_fields()?;
        let expected_mac = self.compute_mac(operator_signing_key);
        if !ct_eq_digest(self.signature, expected_mac) {
            return Err(MiningError::AuthorityViolation(
                "signed spending limit HMAC verification failed (forged or tampered limit)".into(),
            ));
        }
        if self.owner_id != expected_owner_id {
            return Err(MiningError::AuthorityViolation(format!(
                "signed spending limit owner_id '{}' does not match expected owner '{expected_owner_id}'",
                self.owner_id
            )));
        }
        if self.policy_epoch != expected_policy_epoch {
            return Err(MiningError::AuthorityViolation(format!(
                "signed spending limit epoch {} does not match active policy epoch {expected_policy_epoch}",
                self.policy_epoch
            )));
        }
        if now_unix_ms < self.issued_unix_ms {
            return Err(MiningError::AuthorityViolation(format!(
                "signed spending limit not valid before {}ms (now={}ms)",
                self.issued_unix_ms, now_unix_ms
            )));
        }
        if now_unix_ms >= self.expires_unix_ms {
            return Err(MiningError::AuthorityViolation(format!(
                "signed spending limit expired at {}ms (now={}ms)",
                self.expires_unix_ms, now_unix_ms
            )));
        }
        Ok(())
    }
}

/// Exact integer/fixed-point expected job value model (ZERO floats; forecast only!).
///
/// ```text
/// expected_net_value =
///     (effective_prob_qualifying_bps * gross_future_savings) / 10_000
///   - (search_cost + measurement_cost + proof_cost + rollout_cost + interference_cost)
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpectedPaybackEstimate {
    pub unit: PaybackUnit,
    pub horizon_secs: u64,
    pub useful_lifetime_secs: u64,
    pub raw_prob_qualifying_bps: u32,
    pub effective_prob_qualifying_bps: u32,
    pub incumbent_cost_per_op: u64,
    pub expected_candidate_cost_per_op: u64,
    pub eligible_future_ops: u64,
    pub gross_future_savings: u128,
    pub expected_gross_savings: u128,
    pub search_cost: u64,
    pub measurement_cost: u64,
    pub proof_cost: u64,
    pub rollout_cost: u64,
    pub interference_cost: u64,
    pub total_investment_cost: u128,
    pub expected_net_value: i128,
    /// Marginal return scaled by `10_000`: `(expected_net_value * 10_000) / total_investment_cost`.
    pub expected_marginal_return_bps: i128,
    /// Always `true`: forecasts are NEVER treated as `[PROVED]` or realized payback!
    pub is_forecast_only: bool,
}

impl ExpectedPaybackEstimate {
    #[allow(clippy::too_many_arguments)]
    pub fn compute(
        unit: PaybackUnit,
        horizon_secs: u64,
        useful_lifetime_secs: u64,
        raw_prob_qualifying_bps: u32,
        effective_prob_qualifying_bps: u32,
        incumbent_cost_per_op: u64,
        expected_candidate_cost_per_op: u64,
        eligible_future_ops_in_horizon: u64,
        search_cost: u64,
        measurement_cost: u64,
        proof_cost: u64,
        rollout_cost: u64,
        interference_cost: u64,
    ) -> Result<Self, MiningError> {
        if horizon_secs == 0 {
            return Err(MiningError::InvalidConfig(
                "horizon_secs must be >= 1".into(),
            ));
        }
        if raw_prob_qualifying_bps > BPS_SCALE || effective_prob_qualifying_bps > BPS_SCALE {
            return Err(MiningError::InvalidConfig(format!(
                "probability bps ({raw_prob_qualifying_bps}, {effective_prob_qualifying_bps}) must be <= {BPS_SCALE}"
            )));
        }
        let capped_lifetime = useful_lifetime_secs.min(horizon_secs);
        let effective_ops = (u128::from(eligible_future_ops_in_horizon)
            .saturating_mul(u128::from(capped_lifetime)))
            / u128::from(horizon_secs);
        let per_op_saving = incumbent_cost_per_op.saturating_sub(expected_candidate_cost_per_op);
        let gross_future_savings = u128::from(per_op_saving).saturating_mul(effective_ops);
        let bps_scale = u128::from(BPS_SCALE);
        let prob = u128::from(effective_prob_qualifying_bps);
        let expected_gross_savings = (gross_future_savings / bps_scale)
            .saturating_mul(prob)
            .saturating_add(((gross_future_savings % bps_scale) * prob) / bps_scale);
        let total_investment_cost = u128::from(search_cost)
            .saturating_add(u128::from(measurement_cost))
            .saturating_add(u128::from(proof_cost))
            .saturating_add(u128::from(rollout_cost))
            .saturating_add(u128::from(interference_cost));
        let gross_i128 = i128::try_from(expected_gross_savings).unwrap_or(i128::MAX);
        let cost_i128 = i128::try_from(total_investment_cost).unwrap_or(i128::MAX);
        let expected_net_value = gross_i128.saturating_sub(cost_i128);
        let expected_marginal_return_bps = if total_investment_cost == 0 {
            if expected_net_value > 0 { i128::MAX } else { 0 }
        } else {
            expected_net_value.saturating_mul(i128::from(BPS_SCALE)) / cost_i128
        };

        Ok(Self {
            unit,
            horizon_secs,
            useful_lifetime_secs: capped_lifetime,
            raw_prob_qualifying_bps,
            effective_prob_qualifying_bps,
            incumbent_cost_per_op,
            expected_candidate_cost_per_op,
            eligible_future_ops: u64::try_from(effective_ops).unwrap_or(u64::MAX),
            gross_future_savings,
            expected_gross_savings,
            search_cost,
            measurement_cost,
            proof_cost,
            rollout_cost,
            interference_cost,
            total_investment_cost,
            expected_net_value,
            expected_marginal_return_bps,
            is_forecast_only: true,
        })
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("unit", JsonValue::from(self.unit.as_str())),
            ("horizon_secs", JsonValue::Uint(self.horizon_secs)),
            (
                "useful_lifetime_secs",
                JsonValue::Uint(self.useful_lifetime_secs),
            ),
            (
                "raw_prob_qualifying_bps",
                JsonValue::Uint(u64::from(self.raw_prob_qualifying_bps)),
            ),
            (
                "effective_prob_qualifying_bps",
                JsonValue::Uint(u64::from(self.effective_prob_qualifying_bps)),
            ),
            (
                "gross_future_savings",
                JsonValue::from(self.gross_future_savings.to_string()),
            ),
            (
                "expected_gross_savings",
                JsonValue::from(self.expected_gross_savings.to_string()),
            ),
            (
                "total_investment_cost",
                JsonValue::from(self.total_investment_cost.to_string()),
            ),
            (
                "expected_net_value",
                JsonValue::from(self.expected_net_value.to_string()),
            ),
            (
                "expected_marginal_return_bps",
                JsonValue::from(self.expected_marginal_return_bps.to_string()),
            ),
            ("is_forecast_only", JsonValue::Bool(self.is_forecast_only)),
        ])
    }
}

/// Protected exploration reserve & class allocation bounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExplorationReserveConfig {
    /// Minimum protected share reserved for `ReusableKnowledge` (and `MetaSearch`) in bps.
    pub exploration_reserve_bps: u32,
    /// Upper cap on `MetaSearch` share of total budget in bps.
    pub meta_search_max_bps: u32,
    /// Minimum expected marginal return in bps required to dispatch an application job.
    pub min_application_return_bps: i128,
    /// Minimum expected marginal return in bps required to dispatch a knowledge/meta job.
    pub min_exploration_return_bps: i128,
}

impl Default for ExplorationReserveConfig {
    fn default() -> Self {
        Self {
            exploration_reserve_bps: 1_500, // 15% protected for long-term knowledge work
            meta_search_max_bps: 1_000,     // 10% cap on meta-search
            min_application_return_bps: 1,
            min_exploration_return_bps: 1,
        }
    }
}

impl ExplorationReserveConfig {
    pub fn validate(&self) -> Result<(), MiningError> {
        if self.exploration_reserve_bps > BPS_SCALE || self.meta_search_cap_invalid() {
            return Err(MiningError::InvalidConfig(
                "invalid ExplorationReserveConfig basis-point bounds".into(),
            ));
        }
        Ok(())
    }

    const fn meta_search_cap_invalid(&self) -> bool {
        self.meta_search_max_bps > BPS_SCALE
    }
}

/// Exponential integer diminishing-return backoff configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BackoffConfig {
    /// Multiplicative probability decay per consecutive unproductive attempt in bps
    /// (e.g., `6_000` = retain 60% of previous probability per failure).
    pub prob_decay_factor_bps: u32,
    /// Consecutive unproductive attempts before entering hard cooldown backoff.
    pub max_unproductive_streak: u32,
    /// Base cooldown duration in milliseconds (`base * 2^(streak - max_streak)`).
    pub base_backoff_ms: u64,
    /// Maximum cooldown cap in milliseconds.
    pub max_backoff_ms: u64,
}

impl Default for BackoffConfig {
    fn default() -> Self {
        Self {
            prob_decay_factor_bps: 5_000,
            max_unproductive_streak: 3,
            base_backoff_ms: 5_000,
            max_backoff_ms: 300_000,
        }
    }
}

impl BackoffConfig {
    pub fn validate(&self) -> Result<(), MiningError> {
        if self.prob_decay_factor_bps == 0 || self.prob_decay_factor_bps > BPS_SCALE {
            return Err(MiningError::InvalidConfig(
                "prob_decay_factor_bps must be in 1..=10_000".into(),
            ));
        }
        if self.max_unproductive_streak == 0 || self.base_backoff_ms == 0 {
            return Err(MiningError::InvalidConfig(
                "max_unproductive_streak and base_backoff_ms must be >= 1".into(),
            ));
        }
        if self.max_backoff_ms < self.base_backoff_ms {
            return Err(MiningError::InvalidConfig(format!(
                "max_backoff_ms ({}) must be >= base_backoff_ms ({})",
                self.max_backoff_ms, self.base_backoff_ms
            )));
        }
        Ok(())
    }
}

/// Per-`(behavior_id, search_family, investment_class)` diminishing-return state.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BackoffState {
    pub unproductive_streak: u32,
    pub total_attempts: u64,
    pub productive_attempts: u64,
    pub backoff_until_unix_ms: u64,
    pub last_profile_revision: u64,
}

impl BackoffState {
    /// Applies exact integer exponential probability decay (`(decay_bps / 10_000)^streak`).
    pub fn decayed_probability_bps(&self, raw_prob_bps: u32, cfg: BackoffConfig) -> u32 {
        let mut cur = u128::from(raw_prob_bps);
        let factor = u128::from(cfg.prob_decay_factor_bps);
        let scale = u128::from(BPS_SCALE);
        let steps = self.unproductive_streak.min(16);
        for _ in 0..steps {
            cur = (cur.saturating_mul(factor)) / scale;
            if cur == 0 {
                break;
            }
        }
        u32::try_from(cur).unwrap_or(0)
    }

    pub fn is_in_cooldown(&self, now_unix_ms: u64) -> bool {
        now_unix_ms < self.backoff_until_unix_ms
    }
}

/// Beneficiary class in non-double-crediting attribution of a realized saving.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SavingBeneficiary {
    Execution,
    Compiler,
    Lemma,
    Miner,
}

impl SavingBeneficiary {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Execution => "execution",
            Self::Compiler => "compiler",
            Self::Lemma => "lemma",
            Self::Miner => "miner",
        }
    }
}

/// One attributed share of a single realized saving event.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SavingCreditShare {
    pub beneficiary: SavingBeneficiary,
    pub artifact_id: String,
    pub share_bps: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SavingAttributionEntry {
    _beneficiary: SavingBeneficiary,
    _artifact_id: String,
    _share_bps: u32,
    _credited: u128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SavingAttributionEvent {
    total_realized_saving: u128,
    _entries: Vec<SavingAttributionEntry>,
}

/// Ledger enforcing Contract G's strict non-double-crediting invariant:
/// a single realized application saving can NEVER be credited twice across compiler,
/// lemma, and miner (`sum(share_bps) <= 10_000`, `sum(credited_units) <= realized_saving`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SavingsAttributionLedger {
    events: BTreeMap<String, SavingAttributionEvent>,
    totals_by_beneficiary: BTreeMap<SavingBeneficiary, u128>,
}

impl SavingsAttributionLedger {
    pub fn new() -> Self {
        Self::default()
    }

    /// Attributes `total_realized_saving` for a unique `saving_event_id` across `shares`.
    ///
    /// Fails closed if `saving_event_id` was already attributed (preventing double-counting)
    /// or if `sum(share_bps) > 10_000` (preventing >100% credit inflation).
    pub fn attribute_saving(
        &mut self,
        saving_event_id: impl Into<String>,
        total_realized_saving: u128,
        shares: &[SavingCreditShare],
    ) -> Result<Vec<(SavingBeneficiary, u128)>, MiningError> {
        let event_id = saving_event_id.into();
        validate_bounded_mining_id(&event_id, "saving_event_id")?;
        if self.events.contains_key(&event_id) {
            return Err(MiningError::AccountingError(format!(
                "double-crediting rejected: saving_event_id '{event_id}' has already been attributed"
            )));
        }
        if shares.is_empty() {
            return Err(MiningError::AccountingError(format!(
                "saving_event_id '{event_id}' requires at least one beneficiary share"
            )));
        }
        let mut total_bps: u64 = 0;
        for s in shares {
            validate_bounded_mining_id(&s.artifact_id, "saving share artifact_id")?;
            total_bps = total_bps.saturating_add(u64::from(s.share_bps));
        }
        if total_bps > u64::from(BPS_SCALE) {
            return Err(MiningError::AccountingError(format!(
                "double-crediting rejected for '{event_id}': total share_bps {total_bps} exceeds {BPS_SCALE} (100%)"
            )));
        }

        let mut allocated_sum: u128 = 0;
        let mut entries = Vec::with_capacity(shares.len());
        let mut out = Vec::with_capacity(shares.len());
        let bps_scale = u128::from(BPS_SCALE);
        for s in shares {
            let share = u128::from(s.share_bps);
            let credited = (total_realized_saving / bps_scale)
                .saturating_mul(share)
                .saturating_add(((total_realized_saving % bps_scale) * share) / bps_scale);
            allocated_sum = allocated_sum.saturating_add(credited);
            entries.push(SavingAttributionEntry {
                _beneficiary: s.beneficiary,
                _artifact_id: s.artifact_id.clone(),
                _share_bps: s.share_bps,
                _credited: credited,
            });
            out.push((s.beneficiary, credited));
        }
        debug_assert!(allocated_sum <= total_realized_saving);

        for (b, credited) in &out {
            let entry = self.totals_by_beneficiary.entry(*b).or_insert(0);
            *entry = entry.saturating_add(*credited);
        }
        self.events.insert(
            event_id,
            SavingAttributionEvent {
                total_realized_saving,
                _entries: entries,
            },
        );
        Ok(out)
    }

    pub fn credited_total(&self, beneficiary: SavingBeneficiary) -> u128 {
        self.totals_by_beneficiary
            .get(&beneficiary)
            .copied()
            .unwrap_or(0)
    }

    pub fn total_credited_across_all(&self) -> u128 {
        self.totals_by_beneficiary
            .values()
            .copied()
            .fold(0u128, u128::saturating_add)
    }

    pub fn total_realized_savings_recorded(&self) -> u128 {
        self.events
            .values()
            .map(|ev| ev.total_realized_saving)
            .fold(0u128, u128::saturating_add)
    }
}

/// Conservation-checked hierarchical budget pool for nested sub-jobs.
///
/// Invariant at every step: `unallocated_cpu_us + sum(sub_allocations) == total_cpu_us`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HierarchicalBudgetPool {
    pub pool_id: String,
    pub total_cpu_us: u64,
    pub unallocated_cpu_us: u64,
    pub children: BTreeMap<String, HierarchicalBudgetPool>,
}

impl HierarchicalBudgetPool {
    pub fn new(pool_id: impl Into<String>, total_cpu_us: u64) -> Self {
        Self {
            pool_id: pool_id.into(),
            total_cpu_us,
            unallocated_cpu_us: total_cpu_us,
            children: BTreeMap::new(),
        }
    }

    /// Carves a nested child sub-pool strictly from `self.unallocated_cpu_us`.
    pub fn carve_child(
        &mut self,
        child_id: impl Into<String>,
        child_cpu_us: u64,
    ) -> Result<&mut HierarchicalBudgetPool, MiningError> {
        let cid = child_id.into();
        if self.children.contains_key(&cid) {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "duplicate nested budget child '{cid}' under '{}'",
                self.pool_id
            )));
        }
        if child_cpu_us > self.unallocated_cpu_us {
            return Err(MiningError::InvalidSliceAllocation(format!(
                "child '{cid}' requests {child_cpu_us}us exceeding '{}' unallocated {}us",
                self.pool_id, self.unallocated_cpu_us
            )));
        }
        self.unallocated_cpu_us -= child_cpu_us;
        self.children.insert(
            cid.clone(),
            HierarchicalBudgetPool::new(cid.clone(), child_cpu_us),
        );
        Ok(self.children.get_mut(&cid).expect("just inserted"))
    }

    /// Verifies exact conservation recursively (`unallocated + sum(children.total) == total`).
    pub fn verify_conserved(&self) -> bool {
        let children_sum: u128 = self
            .children
            .values()
            .map(|c| u128::from(c.total_cpu_us))
            .sum();
        if u128::from(self.unallocated_cpu_us).saturating_add(children_sum)
            != u128::from(self.total_cpu_us)
        {
            return false;
        }
        self.children.values().all(Self::verify_conserved)
    }
}

/// One job's predicted vs realized payback record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PaybackJobRecord {
    pub job_id: String,
    pub behavior_id: BehaviorId,
    pub investment_class: InvestmentClass,
    pub search_family: String,
    pub predicted: ExpectedPaybackEstimate,
    pub realized_savings: Option<u128>,
    pub realized_cost: Option<u128>,
    pub realized_net_value: Option<i128>,
    pub realized_cost_axes: Option<MultiAxisCostReport>,
    pub qualified_and_admitted: bool,
}

/// Aggregate comparison of predicted vs realized payback (forecasts NEVER counted as realized!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PaybackComparisonReport {
    pub unit: PaybackUnit,
    pub total_predicted_net_for_realized_jobs: i128,
    pub total_realized_net: i128,
    pub total_realized_savings: u128,
    pub total_realized_cost: u128,
    pub prediction_error_signed: i128,
    pub realized_jobs_count: usize,
    pub pending_unverified_forecasts_count: usize,
    pub failed_jobs_included_in_realized_cost: usize,
    /// Invariant flag: forecasts NEVER count as realized payback or proof!
    pub forecasts_counted_as_realized: bool,
}

impl PaybackComparisonReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("unit", JsonValue::from(self.unit.as_str())),
            (
                "total_predicted_net_for_realized_jobs",
                JsonValue::from(self.total_predicted_net_for_realized_jobs.to_string()),
            ),
            (
                "total_realized_net",
                JsonValue::from(self.total_realized_net.to_string()),
            ),
            (
                "total_realized_savings",
                JsonValue::from(self.total_realized_savings.to_string()),
            ),
            (
                "total_realized_cost",
                JsonValue::from(self.total_realized_cost.to_string()),
            ),
            (
                "prediction_error_signed",
                JsonValue::from(self.prediction_error_signed.to_string()),
            ),
            (
                "realized_jobs_count",
                JsonValue::from(self.realized_jobs_count),
            ),
            (
                "pending_unverified_forecasts_count",
                JsonValue::from(self.pending_unverified_forecasts_count),
            ),
            (
                "failed_jobs_included_in_realized_cost",
                JsonValue::from(self.failed_jobs_included_in_realized_cost),
            ),
            (
                "forecasts_counted_as_realized",
                JsonValue::Bool(self.forecasts_counted_as_realized),
            ),
        ])
    }
}

/// Ledger tracking predicted forecasts separately from observed realized payback.
#[derive(Debug, Clone, Default)]
pub struct PaybackLedger {
    records: BTreeMap<String, PaybackJobRecord>,
}

impl PaybackLedger {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn record_forecast(
        &mut self,
        job_id: impl Into<String>,
        behavior_id: BehaviorId,
        investment_class: InvestmentClass,
        search_family: impl Into<String>,
        predicted: ExpectedPaybackEstimate,
    ) -> Result<(), MiningError> {
        let jid = job_id.into();
        if self.records.contains_key(&jid) {
            return Err(MiningError::AccountingError(format!(
                "duplicate payback forecast for job '{jid}'"
            )));
        }
        self.records.insert(
            jid.clone(),
            PaybackJobRecord {
                job_id: jid,
                behavior_id,
                investment_class,
                search_family: search_family.into(),
                predicted,
                realized_savings: None,
                realized_cost: None,
                realized_net_value: None,
                realized_cost_axes: None,
                qualified_and_admitted: false,
            },
        );
        Ok(())
    }

    /// Records observed realized savings and actual multi-axis costs (including failed attempts!).
    ///
    /// Rejects non-zero `realized_savings` for unqualified/unadmitted jobs and rejects
    /// duplicate overwrites of an already-settled `job_id`.
    pub fn record_realized(
        &mut self,
        job_id: &str,
        qualified_and_admitted: bool,
        realized_savings: u128,
        realized_cost_in_unit: u128,
        cost_axes: MultiAxisCostReport,
    ) -> Result<(), MiningError> {
        if !qualified_and_admitted && realized_savings > 0 {
            return Err(MiningError::AccountingError(format!(
                "unqualified/unadmitted job '{job_id}' cannot record non-zero realized_savings ({realized_savings})"
            )));
        }
        let rec = self.records.get_mut(job_id).ok_or_else(|| {
            MiningError::AccountingError(format!("unknown job_id '{job_id}' in payback ledger"))
        })?;
        if rec.realized_savings.is_some() || rec.realized_cost.is_some() {
            return Err(MiningError::AccountingError(format!(
                "duplicate realized payback record for job '{job_id}' (overwrite rejected)"
            )));
        }
        let sav_i128 = i128::try_from(realized_savings).unwrap_or(i128::MAX);
        let cost_i128 = i128::try_from(realized_cost_in_unit).unwrap_or(i128::MAX);
        rec.qualified_and_admitted = qualified_and_admitted;
        rec.realized_savings = Some(realized_savings);
        rec.realized_cost = Some(realized_cost_in_unit);
        rec.realized_net_value = Some(sav_i128.saturating_sub(cost_i128));
        rec.realized_cost_axes = Some(cost_axes);
        Ok(())
    }

    pub fn compare_report(&self, unit: PaybackUnit) -> PaybackComparisonReport {
        let mut total_predicted_net_for_realized: i128 = 0;
        let mut total_realized_net: i128 = 0;
        let mut total_realized_savings: u128 = 0;
        let mut total_realized_cost: u128 = 0;
        let mut realized_count = 0usize;
        let mut pending_count = 0usize;
        let mut failed_count = 0usize;

        for rec in self.records.values() {
            if rec.predicted.unit != unit {
                continue;
            }
            if let (Some(net), Some(sav), Some(cost)) = (
                rec.realized_net_value,
                rec.realized_savings,
                rec.realized_cost,
            ) {
                realized_count += 1;
                total_predicted_net_for_realized = total_predicted_net_for_realized
                    .saturating_add(rec.predicted.expected_net_value);
                total_realized_net = total_realized_net.saturating_add(net);
                total_realized_savings = total_realized_savings.saturating_add(sav);
                total_realized_cost = total_realized_cost.saturating_add(cost);
                if !rec.qualified_and_admitted {
                    failed_count += 1;
                }
            } else {
                pending_count += 1;
            }
        }

        PaybackComparisonReport {
            unit,
            total_predicted_net_for_realized_jobs: total_predicted_net_for_realized,
            total_realized_net,
            total_realized_savings,
            total_realized_cost,
            prediction_error_signed: total_realized_net
                .saturating_sub(total_predicted_net_for_realized),
            realized_jobs_count: realized_count,
            pending_unverified_forecasts_count: pending_count,
            failed_jobs_included_in_realized_cost: failed_count,
            forecasts_counted_as_realized: false,
        }
    }

    pub fn records(&self) -> &BTreeMap<String, PaybackJobRecord> {
        &self.records
    }
}

/// Demand intensity per behavior (eligible future operations over the declared horizon),
/// keyed by `BehaviorId` alongside a profile revision counter to detect workload shifts.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WorkloadDemandMap {
    pub profile_revision: u64,
    pub eligible_ops_by_behavior: BTreeMap<BehaviorId, u64>,
}

/// Candidate job competing for production mining compute in [`PaybackScheduler`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateJobProposal {
    pub job_id: String,
    pub behavior_id: BehaviorId,
    pub investment_class: InvestmentClass,
    pub search_family: String,
    pub useful_lifetime_secs: u64,
    pub prob_qualifying_bps: u32,
    pub incumbent_cost_per_op_us: u64,
    pub expected_candidate_cost_per_op_us: u64,
    /// Optional explicit affected ops override for cross-behavior `ReusableKnowledge`/`MetaSearch`.
    pub cross_behavior_ops_override: Option<u64>,
    pub search_cost_us: u64,
    pub measurement_cost_us: u64,
    pub proof_cost_us: u64,
    pub rollout_cost_us: u64,
    pub interference_cost_us: u64,
    pub required_energy_millijoules: u64,
    pub required_money_microcents: u64,
    pub checker_quorum: u8,
    pub sandboxed: bool,
}

impl CandidateJobProposal {
    pub fn total_cpu_cost_us(&self) -> u64 {
        self.search_cost_us
            .saturating_add(self.measurement_cost_us)
            .saturating_add(self.proof_cost_us)
            .saturating_add(self.rollout_cost_us)
            .saturating_add(self.interference_cost_us)
    }
}

/// Configuration for [`PaybackScheduler`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AllocatorConfig {
    pub horizon_secs: u64,
    pub reserve: ExplorationReserveConfig,
    pub backoff: BackoffConfig,
    pub unit_conversion: Option<ResourceUnitConversion>,
}

impl Default for AllocatorConfig {
    fn default() -> Self {
        Self {
            horizon_secs: 7 * 24 * 3600,
            reserve: ExplorationReserveConfig::default(),
            backoff: BackoffConfig::default(),
            unit_conversion: None,
        }
    }
}

/// Why a candidate job was NOT scheduled in a round.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SkippedJobReason {
    QuorumWeakeningForbidden,
    HealthControllerPaused(String),
    BackoffCooldown { until_unix_ms: u64 },
    NonPositiveExpectedValue { expected_net_value: i128 },
    ExceedsSingleJobSignedCap { cost_us: u64, cap_us: u64 },
    UnaffordableForRemainingBudget { cost_us: u64, remaining_us: u64 },
    EnergyOrMoneyLimitExceeded,
    MetaSearchCapReached,
    ShedByMemoryPressure,
}

/// A job approved for dispatch with its conserved CPU budget grant and forecast.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScheduledJobGrant {
    pub job_id: String,
    pub behavior_id: BehaviorId,
    pub investment_class: InvestmentClass,
    pub search_family: String,
    pub funded_from_exploration_reserve: bool,
    pub granted_cpu_us: u64,
    pub estimate: ExpectedPaybackEstimate,
}

/// Full deterministic decision produced by [`PaybackScheduler::schedule_round`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScheduleDecision {
    pub effective_budget_cpu_us: u64,
    pub shed_budget_cpu_us: u64,
    pub exploration_reserve_cpu_us: u64,
    pub granted: Vec<ScheduledJobGrant>,
    pub skipped: Vec<(String, SkippedJobReason)>,
    pub total_granted_cpu_us: u64,
    /// Surplus capacity returned to idle when no policy-eligible positive-EV jobs remain!
    pub returned_to_idle_cpu_us: u64,
    pub budget_pool: HierarchicalBudgetPool,
}

/// Marginal-return payback scheduler across all three Contract G investment classes.
#[derive(Debug, Clone)]
pub struct PaybackScheduler {
    config: AllocatorConfig,
    backoff: BTreeMap<(BehaviorId, String, InvestmentClass), BackoffState>,
    payback_ledger: PaybackLedger,
    attribution_ledger: SavingsAttributionLedger,
}

impl PaybackScheduler {
    pub fn new(config: AllocatorConfig) -> Result<Self, MiningError> {
        if config.horizon_secs == 0 {
            return Err(MiningError::InvalidConfig(
                "AllocatorConfig.horizon_secs must be >= 1".into(),
            ));
        }
        config.reserve.validate()?;
        config.backoff.validate()?;
        if let Some(conv) = config.unit_conversion {
            conv.validate()?;
        }
        Ok(Self {
            config,
            backoff: BTreeMap::new(),
            payback_ledger: PaybackLedger::new(),
            attribution_ledger: SavingsAttributionLedger::new(),
        })
    }

    pub fn payback_ledger(&self) -> &PaybackLedger {
        &self.payback_ledger
    }

    pub fn payback_ledger_mut(&mut self) -> &mut PaybackLedger {
        &mut self.payback_ledger
    }

    pub fn attribution_ledger(&self) -> &SavingsAttributionLedger {
        &self.attribution_ledger
    }

    pub fn attribution_ledger_mut(&mut self) -> &mut SavingsAttributionLedger {
        &mut self.attribution_ledger
    }

    pub fn backoff_state(
        &self,
        behavior_id: BehaviorId,
        search_family: &str,
        investment_class: InvestmentClass,
    ) -> BackoffState {
        self.backoff
            .get(&(behavior_id, search_family.to_string(), investment_class))
            .copied()
            .unwrap_or_default()
    }

    /// Records the outcome of a completed attempt, applying exponential integer backoff on
    /// unproductive runs and resetting the streak on a genuinely productive admission.
    pub fn record_attempt_outcome(
        &mut self,
        behavior_id: BehaviorId,
        search_family: impl Into<String>,
        investment_class: InvestmentClass,
        productive: bool,
        profile_revision: u64,
        now_unix_ms: u64,
    ) -> BackoffState {
        let key = (behavior_id, search_family.into(), investment_class);
        let st = self.backoff.entry(key).or_default();
        st.total_attempts = st.total_attempts.saturating_add(1);
        st.last_profile_revision = profile_revision;
        if productive {
            st.productive_attempts = st.productive_attempts.saturating_add(1);
            st.unproductive_streak = 0;
            st.backoff_until_unix_ms = 0;
        } else {
            st.unproductive_streak = st.unproductive_streak.saturating_add(1);
            if st.unproductive_streak >= self.config.backoff.max_unproductive_streak {
                let exp =
                    (st.unproductive_streak - self.config.backoff.max_unproductive_streak).min(20);
                let factor = 1u64 << exp;
                let dur = self
                    .config
                    .backoff
                    .base_backoff_ms
                    .saturating_mul(factor)
                    .min(self.config.backoff.max_backoff_ms);
                st.backoff_until_unix_ms = now_unix_ms.saturating_add(dur);
            }
        }
        *st
    }

    /// Resets diminishing-return cooldowns when a fresh workload regime shift occurs
    /// (new `profile_revision`), allowing previously quiet behaviors to be re-evaluated.
    pub fn notify_workload_shift(&mut self, new_profile_revision: u64) {
        for st in self.backoff.values_mut() {
            if new_profile_revision > st.last_profile_revision {
                st.unproductive_streak /= 2;
                st.backoff_until_unix_ms = 0;
                st.last_profile_revision = new_profile_revision;
            }
        }
    }

    /// Schedules the highest marginal-return policy-eligible jobs within `available_cpu_us`,
    /// enforcing:
    /// - verified [`SignedSpendingLimit`],
    /// - independent [`MinerHealthView`] pause/shedding,
    /// - protected exploration reserve for `ReusableKnowledge` & `MetaSearch`,
    /// - diminishing-return backoff,
    /// - mandatory 6-kernel sandboxed quorum (never weakened to make unaffordable jobs fit!),
    /// - strict allocation conservation across nested sub-jobs,
    /// - returning unused capacity to idle when no positive-EV policy-eligible work remains.
    #[allow(clippy::too_many_arguments)]
    pub fn schedule_round(
        &mut self,
        round_id: &str,
        expected_owner_id: &str,
        available_cpu_us: u64,
        available_energy_mj: u64,
        available_money_mc: u64,
        spending_limit: &SignedSpendingLimit,
        operator_signing_key: &[u8],
        active_policy_epoch: u64,
        health_view: &MinerHealthView,
        demand: &WorkloadDemandMap,
        proposals: &[CandidateJobProposal],
        now_unix_ms: u64,
    ) -> Result<ScheduleDecision, MiningError> {
        spending_limit.verify(
            expected_owner_id,
            operator_signing_key,
            active_policy_epoch,
            now_unix_ms,
        )?;

        // Pre-validate unique bounded job_ids BEFORE any scheduling or ledger mutation!
        let mut seen_job_ids: BTreeSet<&str> = BTreeSet::new();
        for prop in proposals {
            validate_bounded_mining_id(&prop.job_id, "proposal.job_id")?;
            if !seen_job_ids.insert(prop.job_id.as_str()) {
                return Err(MiningError::InvalidSliceAllocation(format!(
                    "duplicate proposal job_id '{}' in schedule_round '{round_id}'",
                    prop.job_id
                )));
            }
        }

        let capped_cpu = available_cpu_us.min(spending_limit.max_total_cpu_us);
        let capped_energy = available_energy_mj.min(spending_limit.max_energy_millijoules);
        let capped_money = available_money_mc.min(spending_limit.max_money_microcents);

        let health_dec = health_view.current_decision();
        if !health_dec.mining_permitted {
            let reason = format!(
                "health controller state={} blocked scheduling",
                health_dec.state.as_str()
            );
            let skipped = proposals
                .iter()
                .map(|p| {
                    (
                        p.job_id.clone(),
                        SkippedJobReason::HealthControllerPaused(reason.clone()),
                    )
                })
                .collect();
            return Ok(ScheduleDecision {
                effective_budget_cpu_us: 0,
                shed_budget_cpu_us: capped_cpu,
                exploration_reserve_cpu_us: 0,
                granted: Vec::new(),
                skipped,
                total_granted_cpu_us: 0,
                returned_to_idle_cpu_us: capped_cpu,
                budget_pool: HierarchicalBudgetPool::new(round_id, 0),
            });
        }

        // Apply independent health controller memory-pressure shedding!
        let shed_bps = u128::from(health_dec.shed_fraction_bps.min(BPS_SCALE));
        let retain_bps = u128::from(BPS_SCALE).saturating_sub(shed_bps);
        let effective_budget_cpu_us =
            u64::try_from((u128::from(capped_cpu) * retain_bps) / u128::from(BPS_SCALE))
                .unwrap_or(0);
        let shed_budget_cpu_us = capped_cpu.saturating_sub(effective_budget_cpu_us);

        // Fail closed when effective budget is zero (prevents zero-cost proposal bypass).
        if effective_budget_cpu_us == 0 {
            let skipped = proposals
                .iter()
                .map(|p| {
                    let reason = if p.checker_quorum != REQUIRED_CHECKER_QUORUM || !p.sandboxed {
                        SkippedJobReason::QuorumWeakeningForbidden
                    } else if shed_budget_cpu_us > 0 {
                        SkippedJobReason::ShedByMemoryPressure
                    } else {
                        SkippedJobReason::UnaffordableForRemainingBudget {
                            cost_us: p.total_cpu_cost_us(),
                            remaining_us: 0,
                        }
                    };
                    (p.job_id.clone(), reason)
                })
                .collect();
            return Ok(ScheduleDecision {
                effective_budget_cpu_us: 0,
                shed_budget_cpu_us,
                exploration_reserve_cpu_us: 0,
                granted: Vec::new(),
                skipped,
                total_granted_cpu_us: 0,
                returned_to_idle_cpu_us: capped_cpu,
                budget_pool: HierarchicalBudgetPool::new(round_id, 0),
            });
        }

        let reserve_bps = self
            .config
            .reserve
            .exploration_reserve_bps
            .min(spending_limit.exploration_reserve_bps);
        let meta_cap_bps = self
            .config
            .reserve
            .meta_search_max_bps
            .min(spending_limit.meta_search_cap_bps);

        let exploration_reserve_cpu_us = u64::try_from(
            (u128::from(effective_budget_cpu_us) * u128::from(reserve_bps)) / u128::from(BPS_SCALE),
        )
        .unwrap_or(0);
        let primary_app_budget_cpu_us =
            effective_budget_cpu_us.saturating_sub(exploration_reserve_cpu_us);
        let meta_search_cap_cpu_us = u64::try_from(
            (u128::from(effective_budget_cpu_us) * u128::from(meta_cap_bps))
                / u128::from(BPS_SCALE),
        )
        .unwrap_or(0);

        let mut skipped: Vec<(String, SkippedJobReason)> = Vec::new();
        let mut eligible_exploration: Vec<(&CandidateJobProposal, ExpectedPaybackEstimate)> =
            Vec::new();
        let mut eligible_application: Vec<(&CandidateJobProposal, ExpectedPaybackEstimate)> =
            Vec::new();

        for prop in proposals {
            if prop.checker_quorum != REQUIRED_CHECKER_QUORUM || !prop.sandboxed {
                skipped.push((
                    prop.job_id.clone(),
                    SkippedJobReason::QuorumWeakeningForbidden,
                ));
                continue;
            }
            let job_cost_us = prop.total_cpu_cost_us();
            if job_cost_us > spending_limit.max_single_job_cpu_us {
                skipped.push((
                    prop.job_id.clone(),
                    SkippedJobReason::ExceedsSingleJobSignedCap {
                        cost_us: job_cost_us,
                        cap_us: spending_limit.max_single_job_cpu_us,
                    },
                ));
                continue;
            }

            let bstate =
                self.backoff_state(prop.behavior_id, &prop.search_family, prop.investment_class);
            if bstate.is_in_cooldown(now_unix_ms) {
                skipped.push((
                    prop.job_id.clone(),
                    SkippedJobReason::BackoffCooldown {
                        until_unix_ms: bstate.backoff_until_unix_ms,
                    },
                ));
                continue;
            }

            let eff_prob_bps =
                bstate.decayed_probability_bps(prop.prob_qualifying_bps, self.config.backoff);
            let eligible_ops = prop.cross_behavior_ops_override.unwrap_or_else(|| {
                demand
                    .eligible_ops_by_behavior
                    .get(&prop.behavior_id)
                    .copied()
                    .unwrap_or(0)
            });

            let est = ExpectedPaybackEstimate::compute(
                PaybackUnit::CpuMicros,
                self.config.horizon_secs,
                prop.useful_lifetime_secs,
                prop.prob_qualifying_bps,
                eff_prob_bps,
                prop.incumbent_cost_per_op_us,
                prop.expected_candidate_cost_per_op_us,
                eligible_ops,
                prop.search_cost_us,
                prop.measurement_cost_us,
                prop.proof_cost_us,
                prop.rollout_cost_us,
                prop.interference_cost_us,
            )?;

            let min_ret = match prop.investment_class {
                InvestmentClass::ApplicationExecution => {
                    self.config.reserve.min_application_return_bps
                }
                InvestmentClass::ReusableKnowledge | InvestmentClass::MetaSearch => {
                    self.config.reserve.min_exploration_return_bps
                }
            };
            if est.expected_net_value <= 0 || est.expected_marginal_return_bps < min_ret {
                skipped.push((
                    prop.job_id.clone(),
                    SkippedJobReason::NonPositiveExpectedValue {
                        expected_net_value: est.expected_net_value,
                    },
                ));
                continue;
            }

            match prop.investment_class {
                InvestmentClass::ApplicationExecution => eligible_application.push((prop, est)),
                InvestmentClass::ReusableKnowledge | InvestmentClass::MetaSearch => {
                    eligible_exploration.push((prop, est))
                }
            }
        }

        // Deterministic descending sort by (expected_marginal_return_bps, expected_net_value, job_id).
        let rank_cmp =
            |a: &(&CandidateJobProposal, ExpectedPaybackEstimate),
             b: &(&CandidateJobProposal, ExpectedPaybackEstimate)| {
                b.1.expected_marginal_return_bps
                    .cmp(&a.1.expected_marginal_return_bps)
                    .then_with(|| b.1.expected_net_value.cmp(&a.1.expected_net_value))
                    .then_with(|| a.0.job_id.cmp(&b.0.job_id))
            };
        eligible_exploration.sort_by(rank_cmp);
        eligible_application.sort_by(rank_cmp);

        let mut pool = HierarchicalBudgetPool::new(round_id, effective_budget_cpu_us);
        let mut rem_reserve_cpu = exploration_reserve_cpu_us;
        let mut rem_primary_cpu = primary_app_budget_cpu_us;
        let mut rem_meta_cpu = meta_search_cap_cpu_us;
        let mut rem_energy = capped_energy;
        let mut rem_money = capped_money;
        let mut granted: Vec<ScheduledJobGrant> = Vec::new();
        let mut spillover_exploration: Vec<(&CandidateJobProposal, ExpectedPaybackEstimate)> =
            Vec::new();

        // Phase 1: Fund protected exploration reserve (`ReusableKnowledge` & `MetaSearch`) FIRST
        // so short-term application jobs can never starve long-term knowledge work!
        for (prop, est) in eligible_exploration {
            let cost_us = prop.total_cpu_cost_us();
            if prop.investment_class == InvestmentClass::MetaSearch && cost_us > rem_meta_cpu {
                skipped.push((prop.job_id.clone(), SkippedJobReason::MetaSearchCapReached));
                continue;
            }
            if prop.required_energy_millijoules > rem_energy
                || prop.required_money_microcents > rem_money
            {
                skipped.push((
                    prop.job_id.clone(),
                    SkippedJobReason::EnergyOrMoneyLimitExceeded,
                ));
                continue;
            }
            if rem_reserve_cpu > 0 && cost_us <= rem_reserve_cpu {
                pool.carve_child(&prop.job_id, cost_us)?;
                rem_reserve_cpu -= cost_us;
                if prop.investment_class == InvestmentClass::MetaSearch {
                    rem_meta_cpu -= cost_us;
                }
                rem_energy -= prop.required_energy_millijoules;
                rem_money -= prop.required_money_microcents;
                granted.push(ScheduledJobGrant {
                    job_id: prop.job_id.clone(),
                    behavior_id: prop.behavior_id,
                    investment_class: prop.investment_class,
                    search_family: prop.search_family.clone(),
                    funded_from_exploration_reserve: true,
                    granted_cpu_us: cost_us,
                    estimate: est,
                });
            } else {
                spillover_exploration.push((prop, est));
            }
        }

        // Phase 2: Combine remaining primary budget with application jobs + any higher-EV spillover
        // exploration jobs, ranking strictly by expected marginal return!
        // Note: unused exploration reserve stays protected (NOT raided by ApplicationExecution)
        // and returns to idle if no eligible exploration work exists!
        let mut phase2 = eligible_application;
        phase2.extend(spillover_exploration);
        phase2.sort_by(rank_cmp);

        for (prop, est) in phase2 {
            let cost_us = prop.total_cpu_cost_us();
            if prop.investment_class == InvestmentClass::MetaSearch && cost_us > rem_meta_cpu {
                skipped.push((prop.job_id.clone(), SkippedJobReason::MetaSearchCapReached));
                continue;
            }
            if prop.required_energy_millijoules > rem_energy
                || prop.required_money_microcents > rem_money
            {
                skipped.push((
                    prop.job_id.clone(),
                    SkippedJobReason::EnergyOrMoneyLimitExceeded,
                ));
                continue;
            }
            let eligible_pool_rem = match prop.investment_class {
                InvestmentClass::ApplicationExecution => rem_primary_cpu,
                InvestmentClass::ReusableKnowledge | InvestmentClass::MetaSearch => {
                    rem_primary_cpu.saturating_add(rem_reserve_cpu)
                }
            };
            if eligible_pool_rem == 0 || cost_us > eligible_pool_rem {
                let reason = if shed_budget_cpu_us > 0 && cost_us <= capped_cpu {
                    SkippedJobReason::ShedByMemoryPressure
                } else {
                    SkippedJobReason::UnaffordableForRemainingBudget {
                        cost_us,
                        remaining_us: eligible_pool_rem,
                    }
                };
                skipped.push((prop.job_id.clone(), reason));
                continue;
            }

            pool.carve_child(&prop.job_id, cost_us)?;
            let from_reserve = if prop.investment_class != InvestmentClass::ApplicationExecution
                && rem_reserve_cpu > 0
            {
                let take_res = cost_us.min(rem_reserve_cpu);
                rem_reserve_cpu -= take_res;
                rem_primary_cpu -= cost_us - take_res;
                take_res > 0
            } else {
                rem_primary_cpu -= cost_us;
                false
            };
            if prop.investment_class == InvestmentClass::MetaSearch {
                rem_meta_cpu -= cost_us;
            }
            rem_energy -= prop.required_energy_millijoules;
            rem_money -= prop.required_money_microcents;
            granted.push(ScheduledJobGrant {
                job_id: prop.job_id.clone(),
                behavior_id: prop.behavior_id,
                investment_class: prop.investment_class,
                search_family: prop.search_family.clone(),
                funded_from_exploration_reserve: from_reserve,
                granted_cpu_us: cost_us,
                estimate: est,
            });
        }

        // Pre-validate all granted job_ids do not collide with existing payback_ledger entries
        // BEFORE mutating self.payback_ledger (all-or-nothing atomic commit).
        for g in &granted {
            if self.payback_ledger.records().contains_key(&g.job_id) {
                return Err(MiningError::AccountingError(format!(
                    "duplicate payback forecast for already-recorded job '{}'",
                    g.job_id
                )));
            }
        }
        for g in &granted {
            self.payback_ledger.record_forecast(
                &g.job_id,
                g.behavior_id,
                g.investment_class,
                &g.search_family,
                g.estimate,
            )?;
        }

        debug_assert!(pool.verify_conserved());
        let total_granted_cpu_us = granted
            .iter()
            .map(|g| g.granted_cpu_us)
            .fold(0u64, u64::saturating_add);
        let returned_to_idle_cpu_us = capped_cpu.saturating_sub(total_granted_cpu_us);

        Ok(ScheduleDecision {
            effective_budget_cpu_us,
            shed_budget_cpu_us,
            exploration_reserve_cpu_us,
            granted,
            skipped,
            total_granted_cpu_us,
            returned_to_idle_cpu_us,
            budget_pool: pool,
        })
    }
}
