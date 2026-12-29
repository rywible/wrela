#![forbid(unsafe_code)]

//! Explicit clock/epoch policy and restart-persistent bounded temporal monitor
//! for Tier 1 (`runtime/wrela-serve-core/`, hashed into `RuntimeId`).
//!
//! Mirrors `WrelaTargets.Domains.ClockMonitor` 1-to-1 in pure safe, zero-dependency Rust:
//! - Explicit `ClockPolicy` (`LogicalTick` or `AuthoritativeEpochClock`) parameterized by
//!   `max_step_delta`, `max_stall_ticks`, `max_skew_ticks`, `max_pending_deadlines`,
//!   and `require_clock`.
//! - Monotonic `(clock_epoch, last_tick)` progression within an epoch: rejects regression,
//!   excessive step skew, excessive peer skew, and excessive stalls as
//!   `TemporalOutcome::FailedEnvironmentAssumption` (never silently clamps!).
//! - Epoch rollback (`sample.epoch < max_observed_epoch || sample.epoch < clock_epoch`)
//!   is strictly rejected to prevent expired-lease resurrection.
//! - Forward epoch transitions (`reboot` / `host_migration`) advance `clock_epoch`
//!   monotonically, reset epoch-local volatile counters, and immediately suspend time-based
//!   authority (`authority_valid = false`) until explicit monotonic `revalidate_epoch`
//!   succeeds.
//! - Bounded `TemporalMonitor` tracks at most `max_pending_deadlines` open obligations
//!   (`O(active_obligations)` memory independent of total trace length), distinguishes
//!   exact deadline boundaries (`tick == deadline_tick` satisfied vs `tick > deadline_tick`
//!   violated), ignores duplicate and unrelated replies idempotently, preserves
//!   outstanding deadlines and correlation keys across kill/restart and host migration,
//!   and persists atomically alongside `outbox.wal` / `CanonicalCheckpoint` (`0600` +
//!   `fsync` + `sync_parent_dir`, SHA-256 authenticated, zero secret bytes).
//! - Explicitly separates all five non-satisfied verdict axes in Rust, CLI, and JSON:
//!   `MissingClock`, `FailedEnvironmentAssumption`, `PendingResponse`,
//!   `ViolatedGuarantee`, and `OperationalFault` (plus `Satisfied`).

use std::collections::{BTreeSet, VecDeque};
use std::ffi::OsString;
use std::fs::OpenOptions;
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

use wrela_admit::cas::reject_path_overlapping_cas;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};

use crate::outbox::{atomic_write_private, reject_symlink_or_non_regular};

pub const CLOCK_MONITOR_SNAPSHOT_FORMAT: &str = "wrela.runtime.clock.monitor";
pub const CLOCK_MONITOR_DIGEST_DOMAIN: &str = "wrela.runtime.clock.monitor.digest";
pub const DEFAULT_MAX_STEP_DELTA: u64 = 1_000;
pub const DEFAULT_MAX_STALL_TICKS: u64 = 8;
pub const DEFAULT_MAX_SKEW_TICKS: u64 = 16;
pub const DEFAULT_MAX_PENDING_DEADLINES: usize = 256;
pub const DEFAULT_DEADLINE_TICKS: u64 = 32;
const RECENT_RESOLVED_FLOOR: usize = 64;

/// Returns the sidecar persistence path `<state_file>.clock_monitor.json`.
pub fn clock_monitor_path(state_file: &Path) -> PathBuf {
    let mut os: OsString = state_file.as_os_str().to_os_string();
    os.push(".clock_monitor.json");
    PathBuf::from(os)
}

/// Clock discipline governing a Tier 1 runtime or replay session.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClockPolicyMode {
    /// Deterministic injected logical ticks (e.g. simulation replay or shared logical port).
    LogicalTick,
    /// Host-bound monotonic epoch clock suspending time-based authority across reboots/migrations.
    AuthoritativeEpochClock,
}

impl ClockPolicyMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LogicalTick => "logical_tick",
            Self::AuthoritativeEpochClock => "authoritative_epoch_clock",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "logical" | "logical_tick" | "logical-tick" => Ok(Self::LogicalTick),
            "epoch"
            | "authoritative"
            | "authoritative_epoch_clock"
            | "authoritative-epoch-clock" => Ok(Self::AuthoritativeEpochClock),
            other => Err(format!(
                "invalid clock policy mode '{other}' (expected logical_tick|authoritative_epoch_clock)"
            )),
        }
    }
}

/// Explicit clock and bounded temporal monitor policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClockPolicy {
    pub mode: ClockPolicyMode,
    /// Maximum permitted forward tick jump in a single sample within an epoch (0 = unbounded).
    pub max_step_delta: u64,
    /// Maximum consecutive identical samples permitted before stalling violates environment assumption.
    pub max_stall_ticks: u64,
    /// Maximum permitted absolute tick skew between local and peer clock samples within the same epoch.
    pub max_skew_ticks: u64,
    /// Strict capacity ceiling on concurrently active pending obligations (`O(active)` memory).
    pub max_pending_deadlines: usize,
    /// Default inclusive tick deadline `K` when a trigger does not supply an explicit deadline.
    pub default_deadline_ticks: u64,
    /// Reject triggering a `correlation_id` that already has an active pending obligation.
    pub reject_active_reuse: bool,
    /// Fail closed with `MissingClock` when no clock port is attached/initialized.
    pub require_clock: bool,
}

impl Default for ClockPolicy {
    fn default() -> Self {
        Self {
            mode: ClockPolicyMode::AuthoritativeEpochClock,
            max_step_delta: DEFAULT_MAX_STEP_DELTA,
            max_stall_ticks: DEFAULT_MAX_STALL_TICKS,
            max_skew_ticks: DEFAULT_MAX_SKEW_TICKS,
            max_pending_deadlines: DEFAULT_MAX_PENDING_DEADLINES,
            default_deadline_ticks: DEFAULT_DEADLINE_TICKS,
            reject_active_reuse: true,
            require_clock: true,
        }
    }
}

impl ClockPolicy {
    pub fn logical_default() -> Self {
        Self {
            mode: ClockPolicyMode::LogicalTick,
            ..Self::default()
        }
    }

    pub fn authoritative_default() -> Self {
        Self::default()
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.max_pending_deadlines == 0 {
            return Err("clock policy max_pending_deadlines must be >= 1".into());
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("mode", JsonValue::from(self.mode.as_str())),
            ("max_step_delta", JsonValue::Uint(self.max_step_delta)),
            ("max_stall_ticks", JsonValue::Uint(self.max_stall_ticks)),
            ("max_skew_ticks", JsonValue::Uint(self.max_skew_ticks)),
            (
                "max_pending_deadlines",
                JsonValue::from(self.max_pending_deadlines),
            ),
            (
                "default_deadline_ticks",
                JsonValue::Uint(self.default_deadline_ticks),
            ),
            (
                "reject_active_reuse",
                JsonValue::Bool(self.reject_active_reuse),
            ),
            ("require_clock", JsonValue::Bool(self.require_clock)),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v.as_object().ok_or("clock policy must be a JSON object")? {
            if !matches!(
                k.as_str(),
                "mode"
                    | "max_step_delta"
                    | "max_stall_ticks"
                    | "max_skew_ticks"
                    | "max_pending_deadlines"
                    | "default_deadline_ticks"
                    | "reject_active_reuse"
                    | "require_clock"
            ) {
                return Err(format!("unknown key '{k}' in clock policy"));
            }
        }
        let mode = ClockPolicyMode::parse(v.req_str("mode")?)?;
        let max_step_delta = v.req_u64("max_step_delta")?;
        let max_stall_ticks = v.req_u64("max_stall_ticks")?;
        let max_skew_ticks = v.req_u64("max_skew_ticks")?;
        let max_pending_deadlines = usize::try_from(v.req_u64("max_pending_deadlines")?)
            .map_err(|_| "clock policy max_pending_deadlines overflow".to_string())?;
        let default_deadline_ticks = v.req_u64("default_deadline_ticks")?;
        let reject_active_reuse = v
            .get("reject_active_reuse")
            .and_then(JsonValue::as_bool)
            .ok_or("missing boolean 'reject_active_reuse' in clock policy")?;
        let require_clock = v
            .get("require_clock")
            .and_then(JsonValue::as_bool)
            .ok_or("missing boolean 'require_clock' in clock policy")?;
        let policy = Self {
            mode,
            max_step_delta,
            max_stall_ticks,
            max_skew_ticks,
            max_pending_deadlines,
            default_deadline_ticks,
            reject_active_reuse,
            require_clock,
        };
        policy.validate()?;
        Ok(policy)
    }
}

/// Monotonic epoch-tagged clock sample mirroring `WrelaCore.Core.TracesAndDist.ClockSample`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClockSample {
    pub epoch: u64,
    pub tick: u64,
}

impl ClockSample {
    pub const fn new(epoch: u64, tick: u64) -> Self {
        Self { epoch, tick }
    }

    pub fn to_json(self) -> JsonValue {
        JsonValue::object(vec![
            ("epoch", JsonValue::Uint(self.epoch)),
            ("tick", JsonValue::Uint(self.tick)),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v.as_object().ok_or("clock sample must be a JSON object")? {
            if !matches!(k.as_str(), "epoch" | "tick") {
                return Err(format!("unknown key '{k}' in clock sample"));
            }
        }
        Ok(Self {
            epoch: v.req_u64("epoch")?,
            tick: v.req_u64("tick")?,
        })
    }
}

/// Explicit evidence required to re-establish time-based authority after a host reboot or migration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EpochRevalidationEvidence {
    pub expected_epoch: u64,
    pub quorum_attested: bool,
    pub epoch_monotone_proof: bool,
    pub drain_completed: bool,
}

impl EpochRevalidationEvidence {
    pub fn to_json(self) -> JsonValue {
        JsonValue::object(vec![
            ("expected_epoch", JsonValue::Uint(self.expected_epoch)),
            ("quorum_attested", JsonValue::Bool(self.quorum_attested)),
            (
                "epoch_monotone_proof",
                JsonValue::Bool(self.epoch_monotone_proof),
            ),
            ("drain_completed", JsonValue::Bool(self.drain_completed)),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("epoch revalidation evidence must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "expected_epoch" | "quorum_attested" | "epoch_monotone_proof" | "drain_completed"
            ) {
                return Err(format!("unknown key '{k}' in epoch revalidation evidence"));
            }
        }
        Ok(Self {
            expected_epoch: v.req_u64("expected_epoch")?,
            quorum_attested: v
                .get("quorum_attested")
                .and_then(JsonValue::as_bool)
                .ok_or("missing boolean 'quorum_attested'")?,
            epoch_monotone_proof: v
                .get("epoch_monotone_proof")
                .and_then(JsonValue::as_bool)
                .ok_or("missing boolean 'epoch_monotone_proof'")?,
            drain_completed: v
                .get("drain_completed")
                .and_then(JsonValue::as_bool)
                .ok_or("missing boolean 'drain_completed'")?,
        })
    }
}

/// Explicit error domain for durable clock transitions and cross-epoch timestamp guards.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClockStepError {
    SameEpochRegression,
    EpochRollback,
    ExcessiveStepSkew,
    ExcessivePeerSkew,
    AuthoritySuspended,
    MissingClock,
    InvalidEpochZero,
    RevalidationFailed,
    CrossEpochComparisonForbidden,
}

impl ClockStepError {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SameEpochRegression => "same_epoch_regression",
            Self::EpochRollback => "epoch_rollback",
            Self::ExcessiveStepSkew => "excessive_step_skew",
            Self::ExcessivePeerSkew => "excessive_peer_skew",
            Self::AuthoritySuspended => "authority_suspended",
            Self::MissingClock => "missing_clock",
            Self::InvalidEpochZero => "invalid_epoch_zero",
            Self::RevalidationFailed => "revalidation_failed",
            Self::CrossEpochComparisonForbidden => "cross_epoch_comparison_forbidden",
        }
    }
}

/// Classification of an accepted durable clock step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClockStepKind {
    Stalled,
    Advanced { delta: u64 },
    EpochChanged { old_epoch: u64, new_epoch: u64 },
}

/// Durable clock and monotonic epoch state persisted atomically with service state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurableClockState {
    pub clock_epoch: u64,
    pub last_authorized_epoch: u64,
    pub max_observed_epoch: u64,
    pub last_tick: u64,
    pub authority_valid: bool,
    pub total_ticks_in_boot: u64,
    pub stall_count: u64,
    pub reboot_count: u64,
    pub host_id: String,
}

impl DurableClockState {
    /// Initializes a well-formed durable clock state at `(epoch, tick)` on `host_id`.
    /// When `epoch == 0`, clock authority is forced `false` (unconfigured/missing clock).
    pub fn init(epoch: u64, tick: u64, host_id: impl Into<String>) -> Self {
        let valid = epoch > 0;
        Self {
            clock_epoch: epoch,
            last_authorized_epoch: if valid { epoch } else { 0 },
            max_observed_epoch: epoch,
            last_tick: tick,
            authority_valid: valid,
            total_ticks_in_boot: 0,
            stall_count: 0,
            reboot_count: 0,
            host_id: host_id.into(),
        }
    }

    /// Returns a missing/unconfigured clock state (`clock_epoch == 0`).
    pub fn missing(host_id: impl Into<String>) -> Self {
        Self::init(0, 0, host_id)
    }

    pub const fn current_sample(&self) -> ClockSample {
        ClockSample {
            epoch: self.clock_epoch,
            tick: self.last_tick,
        }
    }

    /// Validates all persisted clock invariants mirroring `ClockMonitor.clockSnapshotValid`.
    pub fn is_well_formed(&self) -> bool {
        if self.clock_epoch == 0 {
            return !self.authority_valid
                && self.last_authorized_epoch == 0
                && self.max_observed_epoch == 0;
        }
        self.clock_epoch == self.max_observed_epoch
            && self.last_authorized_epoch <= self.max_observed_epoch
            && (!self.authority_valid || self.last_authorized_epoch == self.clock_epoch)
    }

    /// Checked elapsed ticks strictly within a single clock epoch.
    pub fn elapsed_same_epoch(
        earlier: ClockSample,
        later: ClockSample,
    ) -> Result<u64, ClockStepError> {
        if earlier.epoch == 0 || later.epoch == 0 {
            return Err(ClockStepError::InvalidEpochZero);
        }
        if earlier.epoch != later.epoch {
            return Err(ClockStepError::CrossEpochComparisonForbidden);
        }
        if later.tick < earlier.tick {
            return Err(ClockStepError::SameEpochRegression);
        }
        Ok(later.tick - earlier.tick)
    }

    /// Checked peer clock skew strictly within the same epoch.
    pub fn peer_skew_within(
        local_sample: ClockSample,
        peer_sample: ClockSample,
        max_skew: u64,
    ) -> Result<bool, ClockStepError> {
        if local_sample.epoch == 0 || peer_sample.epoch == 0 {
            return Err(ClockStepError::InvalidEpochZero);
        }
        if local_sample.epoch != peer_sample.epoch {
            return Err(ClockStepError::CrossEpochComparisonForbidden);
        }
        Ok(local_sample.tick.abs_diff(peer_sample.tick) <= max_skew)
    }

    /// Advances the durable clock according to `policy`, rejecting epoch 0, epoch rollbacks,
    /// same-epoch regressions, and excessive single-step jumps without ever clamping.
    pub fn step_sample(
        &self,
        sample: ClockSample,
        policy: &ClockPolicy,
    ) -> Result<(Self, ClockStepKind), ClockStepError> {
        if sample.epoch == 0 {
            return Err(ClockStepError::InvalidEpochZero);
        }
        if self.clock_epoch == 0 {
            if policy.require_clock {
                return Err(ClockStepError::MissingClock);
            }
            return Ok((
                Self {
                    clock_epoch: sample.epoch,
                    last_authorized_epoch: sample.epoch,
                    max_observed_epoch: sample.epoch,
                    last_tick: sample.tick,
                    authority_valid: true,
                    total_ticks_in_boot: 0,
                    stall_count: 0,
                    reboot_count: self.reboot_count,
                    host_id: self.host_id.clone(),
                },
                ClockStepKind::EpochChanged {
                    old_epoch: 0,
                    new_epoch: sample.epoch,
                },
            ));
        }
        if sample.epoch < self.max_observed_epoch || sample.epoch < self.clock_epoch {
            return Err(ClockStepError::EpochRollback);
        }
        if sample.epoch == self.clock_epoch {
            if sample.tick < self.last_tick {
                return Err(ClockStepError::SameEpochRegression);
            }
            if sample.tick == self.last_tick {
                let mut next = self.clone();
                next.stall_count = next.stall_count.saturating_add(1);
                return Ok((next, ClockStepKind::Stalled));
            }
            let delta = sample.tick - self.last_tick;
            if policy.max_step_delta > 0 && delta > policy.max_step_delta {
                return Err(ClockStepError::ExcessiveStepSkew);
            }
            let mut next = self.clone();
            next.last_tick = sample.tick;
            next.total_ticks_in_boot = next.total_ticks_in_boot.saturating_add(delta);
            next.stall_count = 0;
            Ok((next, ClockStepKind::Advanced { delta }))
        } else {
            let next = Self {
                clock_epoch: sample.epoch,
                last_authorized_epoch: self.last_authorized_epoch,
                max_observed_epoch: sample.epoch,
                last_tick: sample.tick,
                authority_valid: false,
                total_ticks_in_boot: 0,
                stall_count: 0,
                reboot_count: self.reboot_count.saturating_add(1),
                host_id: self.host_id.clone(),
            };
            Ok((
                next,
                ClockStepKind::EpochChanged {
                    old_epoch: self.clock_epoch,
                    new_epoch: sample.epoch,
                },
            ))
        }
    }

    /// Resumes cleanly after a same-boot process kill/restart.
    pub fn restart_same_boot(
        &self,
        resume_sample: ClockSample,
        policy: &ClockPolicy,
    ) -> Result<(Self, ClockStepKind), ClockStepError> {
        if resume_sample.epoch == 0 {
            return Err(ClockStepError::InvalidEpochZero);
        }
        if self.clock_epoch == 0 {
            return Err(ClockStepError::MissingClock);
        }
        if resume_sample.epoch < self.max_observed_epoch || resume_sample.epoch < self.clock_epoch {
            return Err(ClockStepError::EpochRollback);
        }
        if resume_sample.epoch == self.clock_epoch && resume_sample.tick == self.last_tick {
            return Ok((self.clone(), ClockStepKind::Stalled));
        }
        self.step_sample(resume_sample, policy)
    }

    /// Explicit host reboot or migration onto a strictly newer monotonic epoch.
    /// Resets epoch-local volatile counters and suspends time-based authority until
    /// `revalidate_epoch` succeeds.
    pub fn reboot_or_migrate_epoch(
        &self,
        new_epoch: u64,
        new_tick: u64,
        new_host_id: Option<&str>,
        is_reboot: bool,
    ) -> Result<Self, ClockStepError> {
        if new_epoch == 0 {
            return Err(ClockStepError::InvalidEpochZero);
        }
        if new_epoch < self.max_observed_epoch || new_epoch < self.clock_epoch {
            return Err(ClockStepError::EpochRollback);
        }
        if new_epoch == self.clock_epoch {
            return Err(ClockStepError::RevalidationFailed);
        }
        Ok(Self {
            clock_epoch: new_epoch,
            last_authorized_epoch: self.last_authorized_epoch,
            max_observed_epoch: new_epoch,
            last_tick: new_tick,
            authority_valid: false,
            total_ticks_in_boot: 0,
            stall_count: 0,
            reboot_count: if is_reboot {
                self.reboot_count.saturating_add(1)
            } else {
                self.reboot_count
            },
            host_id: new_host_id
                .map(ToOwned::to_owned)
                .unwrap_or_else(|| self.host_id.clone()),
        })
    }

    /// Explicit monotonic epoch revalidation boundary after host reboot or migration.
    /// Fails closed whenever epoch did not strictly advance above `last_authorized_epoch`
    /// or evidence is incomplete.
    pub fn revalidate_epoch(&self, ev: EpochRevalidationEvidence) -> Result<Self, ClockStepError> {
        if self.clock_epoch == 0 {
            return Err(ClockStepError::InvalidEpochZero);
        }
        if self.clock_epoch == ev.expected_epoch
            && self.clock_epoch == self.max_observed_epoch
            && self.clock_epoch > self.last_authorized_epoch
            && ev.quorum_attested
            && ev.epoch_monotone_proof
            && ev.drain_completed
        {
            let mut next = self.clone();
            next.last_authorized_epoch = self.clock_epoch;
            next.authority_valid = true;
            Ok(next)
        } else {
            Err(ClockStepError::RevalidationFailed)
        }
    }

    /// Epoch-guarded lease authorization mirroring `ClockMonitor.clockAuthorizeLeaseChecked`.
    pub fn authorize_lease_checked(&self, lease_epoch: u64, lease_expiry_tick: u64) -> bool {
        self.authority_valid
            && self.clock_epoch > 0
            && self.clock_epoch == self.last_authorized_epoch
            && self.clock_epoch == self.max_observed_epoch
            && self.clock_epoch == lease_epoch
            && self.last_tick <= lease_expiry_tick
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("clock_epoch", JsonValue::Uint(self.clock_epoch)),
            (
                "last_authorized_epoch",
                JsonValue::Uint(self.last_authorized_epoch),
            ),
            (
                "max_observed_epoch",
                JsonValue::Uint(self.max_observed_epoch),
            ),
            ("last_tick", JsonValue::Uint(self.last_tick)),
            ("authority_valid", JsonValue::Bool(self.authority_valid)),
            (
                "total_ticks_in_boot",
                JsonValue::Uint(self.total_ticks_in_boot),
            ),
            ("stall_count", JsonValue::Uint(self.stall_count)),
            ("reboot_count", JsonValue::Uint(self.reboot_count)),
            ("host_id", JsonValue::from(self.host_id.as_str())),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("durable clock state must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "clock_epoch"
                    | "last_authorized_epoch"
                    | "max_observed_epoch"
                    | "last_tick"
                    | "authority_valid"
                    | "total_ticks_in_boot"
                    | "stall_count"
                    | "reboot_count"
                    | "host_id"
            ) {
                return Err(format!("unknown key '{k}' in durable clock state"));
            }
        }
        let st = Self {
            clock_epoch: v.req_u64("clock_epoch")?,
            last_authorized_epoch: v.req_u64("last_authorized_epoch")?,
            max_observed_epoch: v.req_u64("max_observed_epoch")?,
            last_tick: v.req_u64("last_tick")?,
            authority_valid: v
                .get("authority_valid")
                .and_then(JsonValue::as_bool)
                .ok_or("missing boolean 'authority_valid' in durable clock state")?,
            total_ticks_in_boot: v.req_u64("total_ticks_in_boot")?,
            stall_count: v.req_u64("stall_count")?,
            reboot_count: v.req_u64("reboot_count")?,
            host_id: v.req_str("host_id")?.to_string(),
        };
        if !st.is_well_formed() {
            return Err(format!(
                "invalid durable clock state invariants (epoch={}, last_auth={}, max_obs={}, authority_valid={})",
                st.clock_epoch, st.last_authorized_epoch, st.max_observed_epoch, st.authority_valid
            ));
        }
        Ok(st)
    }
}

/// Single active bounded temporal obligation tracked in `TemporalMonitor`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PendingObligation {
    pub correlation_id: u64,
    pub trigger_tick: u64,
    pub deadline_tick: u64,
    pub clock_epoch: u64,
    pub obligation_tag: String,
    pub trigger_step: u64,
}

impl PendingObligation {
    /// Strict inclusive boundary check (`tick == deadline_tick` satisfied; `tick > deadline_tick` expired).
    /// NEVER compares ticks across unrelated clock epochs.
    pub fn is_expired_at(&self, clk: &DurableClockState) -> bool {
        self.clock_epoch == clk.clock_epoch && clk.last_tick > self.deadline_tick
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("correlation_id", JsonValue::Uint(self.correlation_id)),
            ("trigger_tick", JsonValue::Uint(self.trigger_tick)),
            ("deadline_tick", JsonValue::Uint(self.deadline_tick)),
            ("clock_epoch", JsonValue::Uint(self.clock_epoch)),
            (
                "obligation_tag",
                JsonValue::from(self.obligation_tag.as_str()),
            ),
            ("trigger_step", JsonValue::Uint(self.trigger_step)),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("pending obligation must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "correlation_id"
                    | "trigger_tick"
                    | "deadline_tick"
                    | "clock_epoch"
                    | "obligation_tag"
                    | "trigger_step"
            ) {
                return Err(format!("unknown key '{k}' in pending obligation"));
            }
        }
        let trigger_tick = v.req_u64("trigger_tick")?;
        let deadline_tick = v.req_u64("deadline_tick")?;
        if deadline_tick < trigger_tick {
            return Err(format!(
                "invalid pending obligation: deadline_tick ({deadline_tick}) < trigger_tick ({trigger_tick})"
            ));
        }
        Ok(Self {
            correlation_id: v.req_u64("correlation_id")?,
            trigger_tick,
            deadline_tick,
            clock_epoch: v.req_u64("clock_epoch")?,
            obligation_tag: v.req_str("obligation_tag")?.to_string(),
            trigger_step: v.req_u64("trigger_step")?,
        })
    }
}

/// Concrete witness emitted whenever a tracked obligation misses its deadline under
/// an admissible environment (`observed_tick > deadline_tick`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViolationWitness {
    pub correlation_id: u64,
    pub trigger_tick: u64,
    pub deadline_tick: u64,
    pub observed_tick: u64,
    pub clock_epoch: u64,
    pub obligation_tag: String,
}

impl ViolationWitness {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("correlation_id", JsonValue::Uint(self.correlation_id)),
            ("trigger_tick", JsonValue::Uint(self.trigger_tick)),
            ("deadline_tick", JsonValue::Uint(self.deadline_tick)),
            ("observed_tick", JsonValue::Uint(self.observed_tick)),
            ("clock_epoch", JsonValue::Uint(self.clock_epoch)),
            (
                "obligation_tag",
                JsonValue::from(self.obligation_tag.as_str()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("violation witness must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "correlation_id"
                    | "trigger_tick"
                    | "deadline_tick"
                    | "observed_tick"
                    | "clock_epoch"
                    | "obligation_tag"
            ) {
                return Err(format!("unknown key '{k}' in violation witness"));
            }
        }
        Ok(Self {
            correlation_id: v.req_u64("correlation_id")?,
            trigger_tick: v.req_u64("trigger_tick")?,
            deadline_tick: v.req_u64("deadline_tick")?,
            observed_tick: v.req_u64("observed_tick")?,
            clock_epoch: v.req_u64("clock_epoch")?,
            obligation_tag: v.req_str("obligation_tag")?.to_string(),
        })
    }
}

/// Structured witness emitted when the environment violates declared clock/timing assumptions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnvironmentAssumptionFault {
    pub kind: String,
    pub detail: String,
    pub observed_epoch: u64,
    pub observed_tick: u64,
}

impl EnvironmentAssumptionFault {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("kind", JsonValue::from(self.kind.as_str())),
            ("detail", JsonValue::from(self.detail.as_str())),
            ("observed_epoch", JsonValue::Uint(self.observed_epoch)),
            ("observed_tick", JsonValue::Uint(self.observed_tick)),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("environment assumption fault must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "kind" | "detail" | "observed_epoch" | "observed_tick"
            ) {
                return Err(format!("unknown key '{k}' in environment assumption fault"));
            }
        }
        Ok(Self {
            kind: v.req_str("kind")?.to_string(),
            detail: v.req_str("detail")?.to_string(),
            observed_epoch: v.req_u64("observed_epoch")?,
            observed_tick: v.req_u64("observed_tick")?,
        })
    }
}

/// Five distinct non-satisfied verdict classes (plus `Satisfied`), never conflated.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TemporalOutcome {
    /// Clock port absent or unconfigured when required by `ClockPolicy`.
    MissingClock { reason: String },
    /// Environment broke declared clock/timing assumptions (regression, skew, stall,
    /// epoch rollback, or external assumption failure) — inadmissible environment, NOT a guest failure.
    FailedEnvironmentAssumption { fault: EnvironmentAssumptionFault },
    /// Operational I/O error, persistence corruption, capacity overflow, or failed revalidation.
    OperationalFault { reason: String },
    /// Concrete deadline violation (`observed_tick > deadline_tick`) under an admissible environment.
    ViolatedGuarantee { witness: ViolationWitness },
    /// Trace ended with at least one obligation still open within its deadline (never reported satisfied!).
    PendingResponse {
        pending_count: usize,
        oldest_correlation_id: u64,
        next_deadline_tick: u64,
    },
    /// Every triggered obligation met its deadline under an admissible environment.
    Satisfied {
        resolved_count: u64,
        ticks_observed: u64,
    },
}

impl TemporalOutcome {
    pub const fn kind_str(&self) -> &'static str {
        match self {
            Self::MissingClock { .. } => "missing_clock",
            Self::FailedEnvironmentAssumption { .. } => "failed_environment_assumption",
            Self::OperationalFault { .. } => "operational_fault",
            Self::ViolatedGuarantee { .. } => "violated_guarantee",
            Self::PendingResponse { .. } => "pending_response",
            Self::Satisfied { .. } => "satisfied",
        }
    }

    pub const fn is_satisfied(&self) -> bool {
        matches!(self, Self::Satisfied { .. })
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::MissingClock { reason } => JsonValue::object(vec![
                ("verdict", JsonValue::from(self.kind_str())),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
            Self::FailedEnvironmentAssumption { fault } => JsonValue::object(vec![
                ("verdict", JsonValue::from(self.kind_str())),
                ("environment_fault", fault.to_json()),
            ]),
            Self::OperationalFault { reason } => JsonValue::object(vec![
                ("verdict", JsonValue::from(self.kind_str())),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
            Self::ViolatedGuarantee { witness } => JsonValue::object(vec![
                ("verdict", JsonValue::from(self.kind_str())),
                ("violation_witness", witness.to_json()),
            ]),
            Self::PendingResponse {
                pending_count,
                oldest_correlation_id,
                next_deadline_tick,
            } => JsonValue::object(vec![
                ("verdict", JsonValue::from(self.kind_str())),
                ("pending_count", JsonValue::from(*pending_count)),
                (
                    "oldest_correlation_id",
                    JsonValue::Uint(*oldest_correlation_id),
                ),
                ("next_deadline_tick", JsonValue::Uint(*next_deadline_tick)),
            ]),
            Self::Satisfied {
                resolved_count,
                ticks_observed,
            } => JsonValue::object(vec![
                ("verdict", JsonValue::from(self.kind_str())),
                ("resolved_count", JsonValue::Uint(*resolved_count)),
                ("ticks_observed", JsonValue::Uint(*ticks_observed)),
            ]),
        }
    }
}

/// Complete 5-axis diagnostic report for CLI and JSON surfaces.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TemporalMonitorDiagnostics {
    pub outcome: TemporalOutcome,
    pub missing_clock: bool,
    pub failed_environment_assumption: bool,
    pub operational_fault: bool,
    pub guarantee_violated: bool,
    pub pending_response: bool,
    pub active_obligations: usize,
    pub max_active_obligations_seen: usize,
    pub resolved_count: u64,
    pub aborted_by_epoch_change: u64,
    pub duplicate_replies_ignored: u64,
    pub unrelated_replies_ignored: u64,
    pub out_of_order_replies: u64,
    pub authority_valid: bool,
    pub clock_epoch: u64,
    pub last_tick: u64,
    pub stall_count: u64,
    pub reboot_count: u64,
    pub step_count: u64,
    pub estimated_memory_bytes: usize,
}

impl TemporalMonitorDiagnostics {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("verdict", JsonValue::from(self.outcome.kind_str())),
            ("outcome", self.outcome.to_json()),
            ("missing_clock", JsonValue::Bool(self.missing_clock)),
            (
                "failed_environment_assumption",
                JsonValue::Bool(self.failed_environment_assumption),
            ),
            ("operational_fault", JsonValue::Bool(self.operational_fault)),
            (
                "guarantee_violated",
                JsonValue::Bool(self.guarantee_violated),
            ),
            ("pending_response", JsonValue::Bool(self.pending_response)),
            (
                "active_obligations",
                JsonValue::from(self.active_obligations),
            ),
            (
                "max_active_obligations_seen",
                JsonValue::from(self.max_active_obligations_seen),
            ),
            ("resolved_count", JsonValue::Uint(self.resolved_count)),
            (
                "aborted_by_epoch_change",
                JsonValue::Uint(self.aborted_by_epoch_change),
            ),
            (
                "duplicate_replies_ignored",
                JsonValue::Uint(self.duplicate_replies_ignored),
            ),
            (
                "unrelated_replies_ignored",
                JsonValue::Uint(self.unrelated_replies_ignored),
            ),
            (
                "out_of_order_replies",
                JsonValue::Uint(self.out_of_order_replies),
            ),
            ("authority_valid", JsonValue::Bool(self.authority_valid)),
            ("clock_epoch", JsonValue::Uint(self.clock_epoch)),
            ("last_tick", JsonValue::Uint(self.last_tick)),
            ("stall_count", JsonValue::Uint(self.stall_count)),
            ("reboot_count", JsonValue::Uint(self.reboot_count)),
            ("step_count", JsonValue::Uint(self.step_count)),
            (
                "estimated_memory_bytes",
                JsonValue::from(self.estimated_memory_bytes),
            ),
        ])
    }
}

/// Chronological event alphabet mirroring `WrelaTargets.Domains.ClockMonitor.MonitorEvent`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClockMonitorEvent {
    ClockTick {
        sample: ClockSample,
        env_ok: bool,
    },
    PeerSkewCheck {
        peer_sample: ClockSample,
    },
    MissingClockStep {
        reason: String,
    },
    Trigger {
        correlation_id: u64,
        deadline_ticks: Option<u64>,
        obligation_tag: String,
        sample: Option<ClockSample>,
    },
    Response {
        correlation_id: u64,
        sample: Option<ClockSample>,
    },
    Cancel {
        correlation_id: u64,
        sample: Option<ClockSample>,
    },
    EnvAssumptionFail {
        kind: String,
        detail: String,
        sample: Option<ClockSample>,
    },
    NetworkPartition {
        duration_ticks: u64,
        sample: Option<ClockSample>,
    },
    ProcessRestart {
        resume_sample: ClockSample,
    },
    HostReboot {
        new_epoch: u64,
        new_tick: u64,
        new_host_id: Option<String>,
    },
    HostMigrate {
        new_epoch: Option<u64>,
        new_tick: Option<u64>,
        new_host_id: String,
        preserve_deadlines: bool,
    },
    RevalidateEpoch {
        evidence: EpochRevalidationEvidence,
    },
    OperationalError {
        reason: String,
    },
}

/// Restart-persistent bounded temporal monitor (`O(active_obligations)` memory).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TemporalMonitor {
    behavior_id: BehaviorId,
    policy: ClockPolicy,
    clock: DurableClockState,
    step_count: u64,
    ticks_observed: u64,
    active_obligations: Vec<PendingObligation>,
    recent_resolved: VecDeque<(u64, u64)>,
    max_active_obligations_seen: usize,
    resolved_count: u64,
    aborted_by_epoch_change: u64,
    duplicate_replies_ignored: u64,
    unrelated_replies_ignored: u64,
    out_of_order_replies: u64,
    missing_clock_reason: Option<String>,
    environment_fault: Option<EnvironmentAssumptionFault>,
    violation_witness: Option<ViolationWitness>,
    operational_fault_reason: Option<String>,
}

impl TemporalMonitor {
    pub fn new(
        behavior_id: BehaviorId,
        policy: ClockPolicy,
        clock: DurableClockState,
    ) -> Result<Self, String> {
        policy.validate()?;
        if !clock.is_well_formed() {
            return Err(
                "cannot initialize TemporalMonitor with malformed DurableClockState".into(),
            );
        }
        let missing_clock_reason = if clock.clock_epoch == 0 && policy.require_clock {
            Some("clock port unconfigured (clock_epoch == 0)".into())
        } else {
            None
        };
        Ok(Self {
            behavior_id,
            policy,
            clock,
            step_count: 0,
            ticks_observed: 0,
            active_obligations: Vec::new(),
            recent_resolved: VecDeque::new(),
            max_active_obligations_seen: 0,
            resolved_count: 0,
            aborted_by_epoch_change: 0,
            duplicate_replies_ignored: 0,
            unrelated_replies_ignored: 0,
            out_of_order_replies: 0,
            missing_clock_reason,
            environment_fault: None,
            violation_witness: None,
            operational_fault_reason: None,
        })
    }

    pub const fn behavior_id(&self) -> BehaviorId {
        self.behavior_id
    }

    pub const fn policy(&self) -> &ClockPolicy {
        &self.policy
    }

    pub const fn clock(&self) -> &DurableClockState {
        &self.clock
    }

    pub fn active_obligations(&self) -> &[PendingObligation] {
        &self.active_obligations
    }

    pub const fn step_count(&self) -> u64 {
        self.step_count
    }

    pub const fn ticks_observed(&self) -> u64 {
        self.ticks_observed
    }

    pub const fn resolved_count(&self) -> u64 {
        self.resolved_count
    }

    pub const fn duplicate_replies_ignored(&self) -> u64 {
        self.duplicate_replies_ignored
    }

    pub const fn unrelated_replies_ignored(&self) -> u64 {
        self.unrelated_replies_ignored
    }

    pub const fn out_of_order_replies(&self) -> u64 {
        self.out_of_order_replies
    }

    pub const fn aborted_by_epoch_change(&self) -> u64 {
        self.aborted_by_epoch_change
    }

    fn recent_resolved_cap(&self) -> usize {
        self.policy.max_pending_deadlines.max(RECENT_RESOLVED_FLOOR)
    }

    fn record_resolved(&mut self, epoch: u64, corr_id: u64) {
        let cap = self.recent_resolved_cap();
        if self.recent_resolved.len() >= cap {
            self.recent_resolved.pop_front();
        }
        self.recent_resolved.push_back((epoch, corr_id));
    }

    /// Computes a deterministic upper-bound estimate of heap + struct bytes owned by this monitor.
    /// Strictly `O(active_obligations + max_pending_deadlines)` independent of total trace length.
    pub fn estimated_memory_bytes(&self) -> usize {
        let active_bytes: usize = self
            .active_obligations
            .iter()
            .map(|o| std::mem::size_of::<PendingObligation>() + o.obligation_tag.len())
            .sum();
        let recent_bytes = self.recent_resolved.len() * std::mem::size_of::<(u64, u64)>();
        std::mem::size_of::<Self>() + self.clock.host_id.len() + active_bytes + recent_bytes
    }

    fn record_env_fault(&mut self, kind: &str, detail: String, epoch: u64, tick: u64) {
        if self.environment_fault.is_none() {
            self.environment_fault = Some(EnvironmentAssumptionFault {
                kind: kind.to_string(),
                detail,
                observed_epoch: epoch,
                observed_tick: tick,
            });
        }
    }

    fn record_op_fault(&mut self, reason: String) {
        if self.operational_fault_reason.is_none() {
            self.operational_fault_reason = Some(reason);
        }
    }

    /// Evaluates the current typed verdict without conflating any of the 5 verdict axes.
    pub fn outcome(&self) -> TemporalOutcome {
        if let Some(ref reason) = self.missing_clock_reason {
            return TemporalOutcome::MissingClock {
                reason: reason.clone(),
            };
        }
        if self.clock.clock_epoch == 0 && self.policy.require_clock {
            return TemporalOutcome::MissingClock {
                reason: "clock port unconfigured (clock_epoch == 0)".into(),
            };
        }
        if let Some(ref fault) = self.environment_fault {
            return TemporalOutcome::FailedEnvironmentAssumption {
                fault: fault.clone(),
            };
        }
        if let Some(ref reason) = self.operational_fault_reason {
            return TemporalOutcome::OperationalFault {
                reason: reason.clone(),
            };
        }
        if let Some(ref witness) = self.violation_witness {
            return TemporalOutcome::ViolatedGuarantee {
                witness: witness.clone(),
            };
        }
        if let Some(oldest) = self.active_obligations.first() {
            let next_deadline_tick = self
                .active_obligations
                .iter()
                .map(|o| o.deadline_tick)
                .min()
                .unwrap_or(oldest.deadline_tick);
            return TemporalOutcome::PendingResponse {
                pending_count: self.active_obligations.len(),
                oldest_correlation_id: oldest.correlation_id,
                next_deadline_tick,
            };
        }
        TemporalOutcome::Satisfied {
            resolved_count: self.resolved_count,
            ticks_observed: self.ticks_observed,
        }
    }

    pub fn diagnostics(&self) -> TemporalMonitorDiagnostics {
        let outcome = self.outcome();
        let missing_clock = self.missing_clock_reason.is_some()
            || (self.clock.clock_epoch == 0 && self.policy.require_clock);
        TemporalMonitorDiagnostics {
            missing_clock,
            failed_environment_assumption: self.environment_fault.is_some(),
            operational_fault: self.operational_fault_reason.is_some(),
            guarantee_violated: self.violation_witness.is_some(),
            pending_response: matches!(outcome, TemporalOutcome::PendingResponse { .. }),
            active_obligations: self.active_obligations.len(),
            max_active_obligations_seen: self.max_active_obligations_seen,
            resolved_count: self.resolved_count,
            aborted_by_epoch_change: self.aborted_by_epoch_change,
            duplicate_replies_ignored: self.duplicate_replies_ignored,
            unrelated_replies_ignored: self.unrelated_replies_ignored,
            out_of_order_replies: self.out_of_order_replies,
            authority_valid: self.clock.authority_valid,
            clock_epoch: self.clock.clock_epoch,
            last_tick: self.clock.last_tick,
            stall_count: self.clock.stall_count,
            reboot_count: self.clock.reboot_count,
            step_count: self.step_count,
            estimated_memory_bytes: self.estimated_memory_bytes(),
            outcome,
        }
    }

    fn apply_clock_sample(&mut self, sample: ClockSample) -> bool {
        match self.clock.step_sample(sample, &self.policy) {
            Err(ClockStepError::MissingClock) => {
                if self.missing_clock_reason.is_none() {
                    self.missing_clock_reason =
                        Some("clock sample received while clock port is unconfigured".into());
                }
                false
            }
            Err(ClockStepError::SameEpochRegression) => {
                self.record_env_fault(
                    "clock_regression",
                    format!(
                        "clock regressed within epoch {}: sample tick {} < last_tick {}",
                        sample.epoch, sample.tick, self.clock.last_tick
                    ),
                    sample.epoch,
                    sample.tick,
                );
                false
            }
            Err(ClockStepError::ExcessiveStepSkew) => {
                let delta = sample.tick.saturating_sub(self.clock.last_tick);
                self.record_env_fault(
                    "clock_skew",
                    format!(
                        "single-step clock jump {} exceeds max_step_delta {} within epoch {}",
                        delta, self.policy.max_step_delta, sample.epoch
                    ),
                    sample.epoch,
                    sample.tick,
                );
                false
            }
            Err(ClockStepError::EpochRollback) => {
                self.record_env_fault(
                    "epoch_rollback",
                    format!(
                        "clock epoch rollback rejected: sample epoch {} < max_observed_epoch {}",
                        sample.epoch, self.clock.max_observed_epoch
                    ),
                    sample.epoch,
                    sample.tick,
                );
                self.record_op_fault(format!(
                    "clock epoch rollback ({} < {})",
                    sample.epoch, self.clock.max_observed_epoch
                ));
                false
            }
            Err(other) => {
                self.record_op_fault(format!("clock step error: {}", other.as_str()));
                false
            }
            Ok((next_clk, ClockStepKind::Stalled)) => {
                self.clock = next_clk;
                self.ticks_observed = self.ticks_observed.saturating_add(1);
                if self.clock.stall_count > self.policy.max_stall_ticks {
                    self.record_env_fault(
                        "stalled_time",
                        format!(
                            "clock stalled for {} consecutive samples (limit {}) at epoch {} tick {}",
                            self.clock.stall_count,
                            self.policy.max_stall_ticks,
                            self.clock.clock_epoch,
                            self.clock.last_tick
                        ),
                        self.clock.clock_epoch,
                        self.clock.last_tick,
                    );
                }
                true
            }
            Ok((next_clk, ClockStepKind::Advanced { .. })) => {
                self.clock = next_clk;
                self.ticks_observed = self.ticks_observed.saturating_add(1);
                self.expire_overdue_same_epoch();
                true
            }
            Ok((next_clk, ClockStepKind::EpochChanged { .. })) => {
                self.clock = next_clk;
                self.ticks_observed = self.ticks_observed.saturating_add(1);
                let retired = self.active_obligations.len() as u64;
                self.active_obligations.clear();
                self.aborted_by_epoch_change = self.aborted_by_epoch_change.saturating_add(retired);
                true
            }
        }
    }

    fn expire_overdue_same_epoch(&mut self) {
        let mut remaining = Vec::with_capacity(self.active_obligations.len());
        for entry in self.active_obligations.drain(..) {
            if entry.is_expired_at(&self.clock) {
                if self.violation_witness.is_none() {
                    self.violation_witness = Some(ViolationWitness {
                        correlation_id: entry.correlation_id,
                        trigger_tick: entry.trigger_tick,
                        deadline_tick: entry.deadline_tick,
                        observed_tick: self.clock.last_tick,
                        clock_epoch: self.clock.clock_epoch,
                        obligation_tag: entry.obligation_tag,
                    });
                }
            } else {
                remaining.push(entry);
            }
        }
        self.active_obligations = remaining;
    }

    fn apply_opt_sample(&mut self, sample: Option<ClockSample>) -> bool {
        match sample {
            None => true,
            Some(s) => self.apply_clock_sample(s),
        }
    }

    /// Processes one chronological event through the bounded temporal monitor.
    pub fn step(&mut self, event: ClockMonitorEvent) {
        match event {
            ClockMonitorEvent::ClockTick { sample, env_ok } => {
                let _ = self.apply_clock_sample(sample);
                if !env_ok {
                    self.record_env_fault(
                        "external_env_assumption",
                        format!(
                            "environment assumption marked inadmissible at epoch {} tick {}",
                            sample.epoch, sample.tick
                        ),
                        sample.epoch,
                        sample.tick,
                    );
                }
            }
            ClockMonitorEvent::PeerSkewCheck { peer_sample } => {
                match DurableClockState::peer_skew_within(
                    self.clock.current_sample(),
                    peer_sample,
                    self.policy.max_skew_ticks,
                ) {
                    Ok(true) => {}
                    Ok(false) => {
                        let diff = self.clock.last_tick.abs_diff(peer_sample.tick);
                        self.record_env_fault(
                            "clock_skew",
                            format!(
                                "peer clock skew {} exceeds max_skew_ticks {} (local={}, peer={})",
                                diff,
                                self.policy.max_skew_ticks,
                                self.clock.last_tick,
                                peer_sample.tick
                            ),
                            peer_sample.epoch,
                            peer_sample.tick,
                        );
                    }
                    Err(e) => {
                        self.record_env_fault(
                            "clock_skew",
                            format!("peer skew comparison rejected: {}", e.as_str()),
                            peer_sample.epoch,
                            peer_sample.tick,
                        );
                    }
                }
            }
            ClockMonitorEvent::MissingClockStep { reason } => {
                if self.missing_clock_reason.is_none() {
                    self.missing_clock_reason = Some(reason);
                }
            }
            ClockMonitorEvent::Trigger {
                correlation_id,
                deadline_ticks,
                obligation_tag,
                sample,
            } => {
                if !self.apply_opt_sample(sample) {
                    self.step_count = self.step_count.saturating_add(1);
                    return;
                }
                if self.clock.clock_epoch == 0 {
                    if self.missing_clock_reason.is_none() {
                        self.missing_clock_reason =
                            Some("cannot arm deadline without configured clock port".into());
                    }
                } else if self.policy.reject_active_reuse
                    && self
                        .active_obligations
                        .iter()
                        .any(|e| e.correlation_id == correlation_id)
                {
                    self.record_op_fault(format!(
                        "duplicate active correlation_id {correlation_id} rejected"
                    ));
                } else if self.active_obligations.len() >= self.policy.max_pending_deadlines {
                    self.record_op_fault(format!(
                        "pending deadline table full ({}/{})",
                        self.active_obligations.len(),
                        self.policy.max_pending_deadlines
                    ));
                } else {
                    let k = deadline_ticks.unwrap_or(self.policy.default_deadline_ticks);
                    match self.clock.last_tick.checked_add(k) {
                        Some(deadline_tick) => {
                            self.active_obligations.push(PendingObligation {
                                correlation_id,
                                trigger_tick: self.clock.last_tick,
                                deadline_tick,
                                clock_epoch: self.clock.clock_epoch,
                                obligation_tag,
                                trigger_step: self.step_count,
                            });
                            self.max_active_obligations_seen = self
                                .max_active_obligations_seen
                                .max(self.active_obligations.len());
                        }
                        None => {
                            self.record_op_fault(format!(
                                "deadline tick overflow: last_tick ({}) + deadline_ticks ({k}) exceeds u64::MAX",
                                self.clock.last_tick
                            ));
                        }
                    }
                }
            }
            ClockMonitorEvent::Response {
                correlation_id,
                sample,
            } => {
                if !self.apply_opt_sample(sample) {
                    self.step_count = self.step_count.saturating_add(1);
                    return;
                }
                if let Some(pos) = self.active_obligations.iter().position(|e| {
                    e.correlation_id == correlation_id && e.clock_epoch == self.clock.clock_epoch
                }) {
                    if pos > 0 {
                        self.out_of_order_replies = self.out_of_order_replies.saturating_add(1);
                    }
                    let removed = self.active_obligations.remove(pos);
                    self.resolved_count = self.resolved_count.saturating_add(1);
                    self.record_resolved(removed.clock_epoch, removed.correlation_id);
                } else if self
                    .recent_resolved
                    .iter()
                    .any(|&(ep, id)| ep == self.clock.clock_epoch && id == correlation_id)
                {
                    self.duplicate_replies_ignored =
                        self.duplicate_replies_ignored.saturating_add(1);
                } else {
                    self.unrelated_replies_ignored =
                        self.unrelated_replies_ignored.saturating_add(1);
                }
            }
            ClockMonitorEvent::Cancel {
                correlation_id,
                sample,
            } => {
                if !self.apply_opt_sample(sample) {
                    self.step_count = self.step_count.saturating_add(1);
                    return;
                }
                if let Some(pos) = self.active_obligations.iter().position(|e| {
                    e.correlation_id == correlation_id && e.clock_epoch == self.clock.clock_epoch
                }) {
                    self.active_obligations.remove(pos);
                }
            }
            ClockMonitorEvent::EnvAssumptionFail {
                kind,
                detail,
                sample,
            } => {
                let _ = self.apply_opt_sample(sample);
                self.record_env_fault(&kind, detail, self.clock.clock_epoch, self.clock.last_tick);
            }
            ClockMonitorEvent::NetworkPartition {
                duration_ticks,
                sample,
            } => {
                let target_sample = match sample {
                    Some(s) => Some(s),
                    None => match self.clock.last_tick.checked_add(duration_ticks) {
                        Some(tick) => Some(ClockSample {
                            epoch: self.clock.clock_epoch,
                            tick,
                        }),
                        None => {
                            self.record_op_fault(format!(
                                "network partition tick overflow: last_tick ({}) + duration_ticks ({duration_ticks}) exceeds u64::MAX",
                                self.clock.last_tick
                            ));
                            None
                        }
                    },
                };
                if let Some(target_sample) = target_sample {
                    let _ = self.apply_clock_sample(target_sample);
                }
            }
            ClockMonitorEvent::ProcessRestart { resume_sample } => {
                // Verify lossless round-trip serialization across process restart.
                let snap = self.to_snapshot();
                match Self::from_snapshot(&snap) {
                    Err(e) => {
                        self.record_op_fault(format!("restart snapshot verification failed: {e}"));
                    }
                    Ok(mut restored) => {
                        match restored
                            .clock
                            .restart_same_boot(resume_sample, &restored.policy)
                        {
                            Err(ClockStepError::SameEpochRegression) => {
                                restored.record_env_fault(
                                    "clock_regression",
                                    format!(
                                        "restart resume sample regressed: {} < {}",
                                        resume_sample.tick, restored.clock.last_tick
                                    ),
                                    resume_sample.epoch,
                                    resume_sample.tick,
                                );
                            }
                            Err(ClockStepError::ExcessiveStepSkew) => {
                                restored.record_env_fault(
                                    "clock_skew",
                                    format!(
                                        "restart resume sample jump exceeded max_step_delta {}",
                                        restored.policy.max_step_delta
                                    ),
                                    resume_sample.epoch,
                                    resume_sample.tick,
                                );
                            }
                            Err(ClockStepError::EpochRollback) => {
                                restored.record_env_fault(
                                    "epoch_rollback",
                                    format!(
                                        "restart resume epoch rollback: {} < {}",
                                        resume_sample.epoch, restored.clock.max_observed_epoch
                                    ),
                                    resume_sample.epoch,
                                    resume_sample.tick,
                                );
                                restored.record_op_fault("restart epoch rollback".into());
                            }
                            Err(other) => {
                                restored.record_op_fault(format!(
                                    "restart clock error: {}",
                                    other.as_str()
                                ));
                            }
                            Ok((clk_next, ClockStepKind::Stalled)) => {
                                restored.clock = clk_next;
                            }
                            Ok((clk_next, ClockStepKind::Advanced { .. })) => {
                                restored.clock = clk_next;
                                restored.expire_overdue_same_epoch();
                            }
                            Ok((clk_next, ClockStepKind::EpochChanged { .. })) => {
                                restored.clock = clk_next;
                                let retired = restored.active_obligations.len() as u64;
                                restored.active_obligations.clear();
                                restored.aborted_by_epoch_change =
                                    restored.aborted_by_epoch_change.saturating_add(retired);
                            }
                        }
                        *self = restored;
                    }
                }
            }
            ClockMonitorEvent::HostReboot {
                new_epoch,
                new_tick,
                new_host_id,
            } => {
                match self.clock.reboot_or_migrate_epoch(
                    new_epoch,
                    new_tick,
                    new_host_id.as_deref(),
                    true,
                ) {
                    Ok(clk_next) => {
                        self.clock = clk_next;
                        let retired = self.active_obligations.len() as u64;
                        self.active_obligations.clear();
                        self.aborted_by_epoch_change =
                            self.aborted_by_epoch_change.saturating_add(retired);
                    }
                    Err(ClockStepError::EpochRollback) => {
                        self.record_env_fault(
                            "epoch_rollback",
                            format!(
                                "host reboot epoch rollback rejected: {new_epoch} <= {}",
                                self.clock.clock_epoch
                            ),
                            new_epoch,
                            new_tick,
                        );
                        self.record_op_fault("host reboot epoch rollback".into());
                    }
                    Err(other) => {
                        self.record_op_fault(format!("host reboot error: {}", other.as_str()));
                    }
                }
            }
            ClockMonitorEvent::HostMigrate {
                new_epoch,
                new_tick,
                new_host_id,
                preserve_deadlines,
            } => {
                match new_epoch {
                    // Same logical epoch host migration (e.g. rv64im <-> wasm_int sharing
                    // authoritative logical clock port): preserves active deadlines & keys intact!
                    None => {
                        self.clock.host_id = new_host_id;
                        if let Some(tick) = new_tick {
                            let sample = ClockSample {
                                epoch: self.clock.clock_epoch,
                                tick,
                            };
                            let _ = self.apply_clock_sample(sample);
                        }
                    }
                    // Cross-epoch host migration: increments epoch monotonically, suspends
                    // authority until revalidate_epoch, and either re-anchors remaining deadline
                    // budgets onto the new epoch or retires prior-epoch deadlines cleanly.
                    Some(ep) => {
                        let old_tick = self.clock.last_tick;
                        let tick = new_tick.unwrap_or(0);
                        match self.clock.reboot_or_migrate_epoch(
                            ep,
                            tick,
                            Some(&new_host_id),
                            false,
                        ) {
                            Ok(clk_next) => {
                                if preserve_deadlines {
                                    let mut new_deadlines =
                                        Vec::with_capacity(self.active_obligations.len());
                                    let mut overflow_entry = None;
                                    for entry in &self.active_obligations {
                                        let remaining =
                                            entry.deadline_tick.saturating_sub(old_tick);
                                        match tick.checked_add(remaining) {
                                            Some(new_deadline) => new_deadlines.push(new_deadline),
                                            None => {
                                                overflow_entry =
                                                    Some((entry.correlation_id, remaining));
                                                break;
                                            }
                                        }
                                    }
                                    if let Some((corr_id, remaining)) = overflow_entry {
                                        self.record_op_fault(format!(
                                            "host migration deadline overflow for correlation_id {corr_id}: new_tick ({tick}) + remaining ({remaining}) exceeds u64::MAX"
                                        ));
                                    } else {
                                        self.clock = clk_next;
                                        for (entry, new_deadline) in
                                            self.active_obligations.iter_mut().zip(new_deadlines)
                                        {
                                            entry.clock_epoch = ep;
                                            entry.trigger_tick = tick;
                                            entry.deadline_tick = new_deadline;
                                        }
                                    }
                                } else {
                                    self.clock = clk_next;
                                    let retired = self.active_obligations.len() as u64;
                                    self.active_obligations.clear();
                                    self.aborted_by_epoch_change =
                                        self.aborted_by_epoch_change.saturating_add(retired);
                                }
                            }
                            Err(ClockStepError::EpochRollback) => {
                                self.record_env_fault(
                                    "epoch_rollback",
                                    format!(
                                        "host migration epoch rollback rejected: {ep} <= {}",
                                        self.clock.clock_epoch
                                    ),
                                    ep,
                                    tick,
                                );
                                self.record_op_fault("host migration epoch rollback".into());
                            }
                            Err(other) => {
                                self.record_op_fault(format!(
                                    "host migration error: {}",
                                    other.as_str()
                                ));
                            }
                        }
                    }
                }
            }
            ClockMonitorEvent::RevalidateEpoch { evidence } => {
                match self.clock.revalidate_epoch(evidence) {
                    Ok(clk_next) => self.clock = clk_next,
                    Err(e) => {
                        self.clock.authority_valid = false;
                        self.record_op_fault(format!("epoch revalidation failed: {}", e.as_str()));
                    }
                }
            }
            ClockMonitorEvent::OperationalError { reason } => {
                self.record_op_fault(reason);
            }
        }
        self.step_count = self.step_count.saturating_add(1);
    }

    /// Exports a self-authenticating, secret-free `ClockMonitorSnapshot`.
    pub fn to_snapshot(&self) -> ClockMonitorSnapshot {
        ClockMonitorSnapshot::build(
            self.behavior_id,
            self.policy.clone(),
            self.clock.clone(),
            self.step_count,
            self.ticks_observed,
            self.active_obligations.clone(),
            self.recent_resolved.iter().copied().collect(),
            self.max_active_obligations_seen,
            self.resolved_count,
            self.aborted_by_epoch_change,
            self.duplicate_replies_ignored,
            self.unrelated_replies_ignored,
            self.out_of_order_replies,
            self.missing_clock_reason.clone(),
            self.environment_fault.clone(),
            self.violation_witness.clone(),
            self.operational_fault_reason.clone(),
        )
    }

    /// Restores a `TemporalMonitor` from a verified `ClockMonitorSnapshot`.
    pub fn from_snapshot(snap: &ClockMonitorSnapshot) -> Result<Self, String> {
        snap.verify_integrity()?;
        Ok(Self {
            behavior_id: snap.behavior_id,
            policy: snap.policy.clone(),
            clock: snap.clock.clone(),
            step_count: snap.step_count,
            ticks_observed: snap.ticks_observed,
            active_obligations: snap.active_obligations.clone(),
            recent_resolved: snap.recent_resolved.iter().copied().collect(),
            max_active_obligations_seen: snap.max_active_obligations_seen,
            resolved_count: snap.resolved_count,
            aborted_by_epoch_change: snap.aborted_by_epoch_change,
            duplicate_replies_ignored: snap.duplicate_replies_ignored,
            unrelated_replies_ignored: snap.unrelated_replies_ignored,
            out_of_order_replies: snap.out_of_order_replies,
            missing_clock_reason: snap.missing_clock_reason.clone(),
            environment_fault: snap.environment_fault.clone(),
            violation_witness: snap.violation_witness.clone(),
            operational_fault_reason: snap.operational_fault_reason.clone(),
        })
    }

    /// Persists the monitor state atomically (`0600` + `fsync` + `sync_parent_dir`).
    pub fn save_atomic(&self, path: &Path, cas_root: &Path) -> Result<usize, String> {
        self.to_snapshot().save_atomic(path, cas_root)
    }

    /// Loads and verifies persisted monitor state from disk (fail-closed).
    pub fn load_and_verify(path: &Path, expected_behavior_id: BehaviorId) -> Result<Self, String> {
        let snap = ClockMonitorSnapshot::load_and_verify(path)?;
        if snap.behavior_id != expected_behavior_id {
            return Err(format!(
                "clock monitor snapshot behavior_id ({}) != expected ({expected_behavior_id})",
                snap.behavior_id
            ));
        }
        Self::from_snapshot(&snap)
    }
}

/// Self-authenticating, secret-free persisted snapshot of `TemporalMonitor` and `DurableClockState`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClockMonitorSnapshot {
    pub format: String,
    pub behavior_id: BehaviorId,
    pub policy: ClockPolicy,
    pub clock: DurableClockState,
    pub step_count: u64,
    pub ticks_observed: u64,
    pub active_obligations: Vec<PendingObligation>,
    pub recent_resolved: Vec<(u64, u64)>,
    pub max_active_obligations_seen: usize,
    pub resolved_count: u64,
    pub aborted_by_epoch_change: u64,
    pub duplicate_replies_ignored: u64,
    pub unrelated_replies_ignored: u64,
    pub out_of_order_replies: u64,
    pub missing_clock_reason: Option<String>,
    pub environment_fault: Option<EnvironmentAssumptionFault>,
    pub violation_witness: Option<ViolationWitness>,
    pub operational_fault_reason: Option<String>,
    pub snapshot_sha256: Digest,
}

impl ClockMonitorSnapshot {
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        behavior_id: BehaviorId,
        policy: ClockPolicy,
        clock: DurableClockState,
        step_count: u64,
        ticks_observed: u64,
        active_obligations: Vec<PendingObligation>,
        recent_resolved: Vec<(u64, u64)>,
        max_active_obligations_seen: usize,
        resolved_count: u64,
        aborted_by_epoch_change: u64,
        duplicate_replies_ignored: u64,
        unrelated_replies_ignored: u64,
        out_of_order_replies: u64,
        missing_clock_reason: Option<String>,
        environment_fault: Option<EnvironmentAssumptionFault>,
        violation_witness: Option<ViolationWitness>,
        operational_fault_reason: Option<String>,
    ) -> Self {
        let mut snap = Self {
            format: CLOCK_MONITOR_SNAPSHOT_FORMAT.into(),
            behavior_id,
            policy,
            clock,
            step_count,
            ticks_observed,
            active_obligations,
            recent_resolved,
            max_active_obligations_seen,
            resolved_count,
            aborted_by_epoch_change,
            duplicate_replies_ignored,
            unrelated_replies_ignored,
            out_of_order_replies,
            missing_clock_reason,
            environment_fault,
            violation_witness,
            operational_fault_reason,
            snapshot_sha256: Digest::from_bytes([0u8; 32]),
        };
        snap.snapshot_sha256 = snap.compute_digest();
        snap
    }

    fn payload_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("format", JsonValue::from(self.format.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("policy", self.policy.to_json()),
            ("clock", self.clock.to_json()),
            ("step_count", JsonValue::Uint(self.step_count)),
            ("ticks_observed", JsonValue::Uint(self.ticks_observed)),
            (
                "active_obligations",
                JsonValue::Array(
                    self.active_obligations
                        .iter()
                        .map(PendingObligation::to_json)
                        .collect(),
                ),
            ),
            (
                "recent_resolved",
                JsonValue::Array(
                    self.recent_resolved
                        .iter()
                        .map(|&(ep, id)| {
                            JsonValue::object(vec![
                                ("epoch", JsonValue::Uint(ep)),
                                ("correlation_id", JsonValue::Uint(id)),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "max_active_obligations_seen",
                JsonValue::from(self.max_active_obligations_seen),
            ),
            ("resolved_count", JsonValue::Uint(self.resolved_count)),
            (
                "aborted_by_epoch_change",
                JsonValue::Uint(self.aborted_by_epoch_change),
            ),
            (
                "duplicate_replies_ignored",
                JsonValue::Uint(self.duplicate_replies_ignored),
            ),
            (
                "unrelated_replies_ignored",
                JsonValue::Uint(self.unrelated_replies_ignored),
            ),
            (
                "out_of_order_replies",
                JsonValue::Uint(self.out_of_order_replies),
            ),
            (
                "missing_clock_reason",
                self.missing_clock_reason
                    .as_deref()
                    .map_or(JsonValue::Null, JsonValue::from),
            ),
            (
                "environment_fault",
                self.environment_fault
                    .as_ref()
                    .map_or(JsonValue::Null, EnvironmentAssumptionFault::to_json),
            ),
            (
                "violation_witness",
                self.violation_witness
                    .as_ref()
                    .map_or(JsonValue::Null, ViolationWitness::to_json),
            ),
            (
                "operational_fault_reason",
                self.operational_fault_reason
                    .as_deref()
                    .map_or(JsonValue::Null, JsonValue::from),
            ),
        ])
    }

    pub fn compute_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(CLOCK_MONITOR_DIGEST_DOMAIN);
        h.update(self.payload_json().to_canonical_string().as_bytes());
        h.finalize()
    }

    pub fn verify_integrity(&self) -> Result<(), String> {
        if self.format != CLOCK_MONITOR_SNAPSHOT_FORMAT {
            return Err(format!(
                "unsupported clock monitor format '{}' (expected '{CLOCK_MONITOR_SNAPSHOT_FORMAT}')",
                self.format
            ));
        }
        self.policy.validate()?;
        if !self.clock.is_well_formed() {
            return Err("clock monitor snapshot contains malformed DurableClockState".into());
        }
        if self.clock.clock_epoch == 0
            && self.policy.require_clock
            && self.missing_clock_reason.is_none()
        {
            return Err(
                "clock monitor snapshot has clock_epoch == 0 with require_clock == true but missing_clock_reason is None"
                    .into(),
            );
        }
        if self.clock.clock_epoch == 0 && !self.active_obligations.is_empty() {
            return Err(
                "clock monitor snapshot has active_obligations while clock_epoch == 0".into(),
            );
        }
        let mut seen_corr_ids = BTreeSet::new();
        for entry in &self.active_obligations {
            if entry.clock_epoch == 0 || entry.clock_epoch != self.clock.clock_epoch {
                return Err(format!(
                    "clock monitor snapshot obligation correlation_id={} has clock_epoch {} != clock.clock_epoch {}",
                    entry.correlation_id, entry.clock_epoch, self.clock.clock_epoch
                ));
            }
            if entry.deadline_tick < entry.trigger_tick {
                return Err(format!(
                    "clock monitor snapshot obligation correlation_id={} has deadline_tick {} < trigger_tick {}",
                    entry.correlation_id, entry.deadline_tick, entry.trigger_tick
                ));
            }
            if self.policy.reject_active_reuse && !seen_corr_ids.insert(entry.correlation_id) {
                return Err(format!(
                    "clock monitor snapshot contains duplicate active correlation_id={} while reject_active_reuse is true",
                    entry.correlation_id
                ));
            }
        }
        if self.active_obligations.len() > self.policy.max_pending_deadlines {
            return Err(format!(
                "clock monitor snapshot active_obligations ({}) exceeds max_pending_deadlines ({})",
                self.active_obligations.len(),
                self.policy.max_pending_deadlines
            ));
        }
        let max_recent = self.policy.max_pending_deadlines.max(RECENT_RESOLVED_FLOOR);
        if self.recent_resolved.len() > max_recent {
            return Err(format!(
                "clock monitor snapshot recent_resolved ({}) exceeds bound ({max_recent})",
                self.recent_resolved.len()
            ));
        }
        let expected = self.compute_digest();
        if self.snapshot_sha256 != expected {
            return Err(format!(
                "clock monitor snapshot integrity mismatch: stored {} != computed {expected}",
                self.snapshot_sha256
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut fields = match self.payload_json() {
            JsonValue::Object(entries) => entries,
            _ => Vec::new(),
        };
        fields.push((
            "snapshot_sha256".to_string(),
            JsonValue::Str(self.snapshot_sha256.to_hex()),
        ));
        JsonValue::Object(fields)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        for (k, _) in v
            .as_object()
            .ok_or("clock monitor snapshot must be a JSON object")?
        {
            if !matches!(
                k.as_str(),
                "format"
                    | "behavior_id"
                    | "policy"
                    | "clock"
                    | "step_count"
                    | "ticks_observed"
                    | "active_obligations"
                    | "recent_resolved"
                    | "max_active_obligations_seen"
                    | "resolved_count"
                    | "aborted_by_epoch_change"
                    | "duplicate_replies_ignored"
                    | "unrelated_replies_ignored"
                    | "out_of_order_replies"
                    | "missing_clock_reason"
                    | "environment_fault"
                    | "violation_witness"
                    | "operational_fault_reason"
                    | "snapshot_sha256"
            ) {
                return Err(format!("unknown key '{k}' in clock monitor snapshot"));
            }
        }
        let format = v.req_str("format")?.to_string();
        let behavior_id = BehaviorId::from_hex(v.req_str("behavior_id")?)
            .map_err(|e| format!("invalid clock monitor behavior_id: {e}"))?;
        let policy =
            ClockPolicy::from_json(v.get("policy").ok_or("missing 'policy' in snapshot")?)?;
        let clock =
            DurableClockState::from_json(v.get("clock").ok_or("missing 'clock' in snapshot")?)?;
        let step_count = v.req_u64("step_count")?;
        let ticks_observed = v.req_u64("ticks_observed")?;
        let active_obligations = v
            .req_array("active_obligations")?
            .iter()
            .map(PendingObligation::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let recent_resolved = v
            .req_array("recent_resolved")?
            .iter()
            .map(|item| {
                for (k, _) in item
                    .as_object()
                    .ok_or("recent_resolved entry must be a JSON object")?
                {
                    if !matches!(k.as_str(), "epoch" | "correlation_id") {
                        return Err(format!("unknown key '{k}' in recent_resolved entry"));
                    }
                }
                Ok((item.req_u64("epoch")?, item.req_u64("correlation_id")?))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let max_active_obligations_seen =
            usize::try_from(v.req_u64("max_active_obligations_seen")?)
                .map_err(|_| "max_active_obligations_seen overflow".to_string())?;
        let resolved_count = v.req_u64("resolved_count")?;
        let aborted_by_epoch_change = v.req_u64("aborted_by_epoch_change")?;
        let duplicate_replies_ignored = v.req_u64("duplicate_replies_ignored")?;
        let unrelated_replies_ignored = v.req_u64("unrelated_replies_ignored")?;
        let out_of_order_replies = v.req_u64("out_of_order_replies")?;
        let missing_clock_reason = match v.get("missing_clock_reason") {
            None | Some(JsonValue::Null) => None,
            Some(s) => Some(
                s.as_str()
                    .ok_or("missing_clock_reason must be string or null")?
                    .to_string(),
            ),
        };
        let environment_fault = match v.get("environment_fault") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some(EnvironmentAssumptionFault::from_json(obj)?),
        };
        let violation_witness = match v.get("violation_witness") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some(ViolationWitness::from_json(obj)?),
        };
        let operational_fault_reason = match v.get("operational_fault_reason") {
            None | Some(JsonValue::Null) => None,
            Some(s) => Some(
                s.as_str()
                    .ok_or("operational_fault_reason must be string or null")?
                    .to_string(),
            ),
        };
        let snapshot_sha256 = Digest::from_hex(v.req_str("snapshot_sha256")?)
            .map_err(|e| format!("invalid clock monitor snapshot_sha256: {e}"))?;
        let snap = Self {
            format,
            behavior_id,
            policy,
            clock,
            step_count,
            ticks_observed,
            active_obligations,
            recent_resolved,
            max_active_obligations_seen,
            resolved_count,
            aborted_by_epoch_change,
            duplicate_replies_ignored,
            unrelated_replies_ignored,
            out_of_order_replies,
            missing_clock_reason,
            environment_fault,
            violation_witness,
            operational_fault_reason,
            snapshot_sha256,
        };
        snap.verify_integrity()?;
        Ok(snap)
    }

    pub fn save_atomic(&self, path: &Path, cas_root: &Path) -> Result<usize, String> {
        let _ = reject_path_overlapping_cas(path, "clock monitor snapshot", cas_root, false)?;
        let _ = reject_symlink_or_non_regular(path, "clock monitor snapshot")?;
        self.verify_integrity()?;
        let bytes = self.to_json().to_pretty_string().into_bytes();
        let len = bytes.len();
        atomic_write_private(path, &bytes)
            .map_err(|e| format!("failed to persist clock monitor snapshot: {e}"))?;
        Ok(len)
    }

    pub fn load_and_verify(path: &Path) -> Result<Self, String> {
        let mut opts = OpenOptions::new();
        opts.read(true);
        #[cfg(unix)]
        opts.custom_flags(crate::secret::O_NOFOLLOW);
        let mut file = opts.open(path).map_err(|e| {
            format!(
                "failed to open clock monitor snapshot {}: {e}",
                path.display()
            )
        })?;
        let meta = file.metadata().map_err(|e| {
            format!(
                "failed to stat clock monitor snapshot {}: {e}",
                path.display()
            )
        })?;
        if !meta.file_type().is_file() {
            return Err(format!(
                "refusing non-regular file for clock monitor snapshot {}",
                path.display()
            ));
        }
        let mut content = String::new();
        file.read_to_string(&mut content).map_err(|e| {
            format!(
                "failed to read clock monitor snapshot {}: {e}",
                path.display()
            )
        })?;
        let val = parse_json(&content)
            .map_err(|e| format!("malformed clock monitor snapshot {}: {e}", path.display()))?;
        Self::from_json(&val)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_admit::sha256::sha256;

    #[test]
    fn outcome_and_diagnostics_defensively_report_missing_clock_when_reason_is_none() {
        let bid = BehaviorId::new(sha256(b"defensive_missing_clock"));
        let mut policy = ClockPolicy::authoritative_default();
        policy.require_clock = true;
        let mut mon =
            TemporalMonitor::new(bid, policy, DurableClockState::missing("host")).unwrap();
        // Simulate corrupted/cleared internal reason field; outcome() and diagnostics() must
        // still fail closed as MissingClock whenever clock_epoch == 0 && policy.require_clock.
        mon.missing_clock_reason = None;
        assert!(matches!(
            mon.outcome(),
            TemporalOutcome::MissingClock { .. }
        ));
        let diag = mon.diagnostics();
        assert!(diag.missing_clock);
        assert!(matches!(diag.outcome, TemporalOutcome::MissingClock { .. }));
    }
}
