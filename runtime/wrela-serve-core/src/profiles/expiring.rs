//! Tier 1 expiring leased command profile (`runtime/wrela-serve-core/src/profiles/expiring.rs`).
//! Mirrors `WrelaTargets.Domains.InteractionExpiring` in pure safe, zero-dependency Rust.

use std::collections::{BTreeSet, VecDeque};
use wrela_admit::sha256::{Digest, Hasher};

pub const EXPIRING_CMD_DIGEST_DOMAIN: &str = "wrela.interaction.expiring.cmd.v1";
pub const DEFAULT_DEDUP_RING_CAPACITY: usize = 256;
pub const DEFAULT_MAX_SKEW_TICKS: u64 = 16;

macro_rules! unit_str_enum {
    ($name:ident, $fn_name:ident { $($var:ident => $s:expr),+ $(,)? }) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $name { $($var),+ }
        impl $name {
            pub const ALL: &'static [Self] = &[$(Self::$var),+];
            pub const fn $fn_name(self) -> &'static str { match self { $(Self::$var => $s),+ } }
        }
    };
}
unit_str_enum!(RejectReason, as_str {
    ClockDiscontinuity => "clock_discontinuity", AuthoritySuspended => "authority_suspended",
    OwnerMismatch => "owner_mismatch", CapabilityDenied => "capability_denied",
    UnrelatedClockOrigin => "unrelated_clock_origin", EpochMismatch => "epoch_mismatch",
    ExpiredAtReceipt => "expired_at_receipt", SkewExceeded => "skew_exceeded",
    StaleSequence => "stale_sequence", DuplicateCommand => "duplicate_command",
    InvalidWindow => "invalid_window",
});
unit_str_enum!(EnforcementCheck, assumption_name {
    OwnerCheck => "external_receiver_owner_binding",
    EpochCheck => "external_receiver_monotonic_epoch_check",
    SequenceDedupCheck => "external_receiver_sequence_dedup_suppression",
    CapabilityCheck => "external_receiver_capability_gate",
    ClockOriginCheck => "external_receiver_clock_origin_isolation",
    ReceiptDeadlineCheck => "external_receiver_deadline_at_receipt",
    DiscontinuityLatchCheck => "external_receiver_clock_discontinuity_latch",
});
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpiringCommand {
    pub owner_id: u64,
    pub epoch: u64,
    pub request_id: u64,
    pub sequence: u64,
    pub capability: String,
    pub clock_origin_id: String,
    pub issued_tick: u64,
    pub deadline_tick: u64,
    pub inclusive: bool,
    pub max_skew_ticks: u64,
    pub payload_digest: Digest,
    pub compensation_code: Option<u64>,
}
impl ExpiringCommand {
    pub fn command_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(EXPIRING_CMD_DIGEST_DOMAIN);
        let a = [self.owner_id, self.epoch, self.request_id, self.sequence];
        let b = [self.issued_tick, self.deadline_tick, self.max_skew_ticks];
        for w in a.into_iter().chain(b) {
            h.update(&w.to_be_bytes());
        }
        h.update_len_prefixed(self.capability.as_bytes());
        h.update_len_prefixed(self.clock_origin_id.as_bytes());
        h.update(&[self.inclusive as u8, self.compensation_code.is_some() as u8]);
        if let Some(c) = self.compensation_code {
            h.update(&c.to_be_bytes());
        }
        h.update(self.payload_digest.as_bytes());
        h.finalize()
    }
    pub const fn within_deadline(&self, t: u64) -> bool {
        (self.inclusive && t <= self.deadline_tick) || (!self.inclusive && t < self.deadline_tick)
    }
    pub fn enqueue_valid(&self, s: &ClockSample) -> bool {
        s.clock_origin_id == self.clock_origin_id
            && s.epoch == self.epoch
            && self.within_deadline(self.issued_tick)
            && self.issued_tick.saturating_sub(s.tick) <= self.max_skew_ticks
            && self.within_deadline(s.tick)
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClockSample {
    pub clock_origin_id: String,
    pub epoch: u64,
    pub tick: u64,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpochEvidence {
    pub clock_origin_id: String,
    pub new_epoch: u64,
    pub initial_tick: u64,
    pub quorum_attested: bool,
    pub monotone_proof: bool,
    pub drain_completed: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiscontinuityKind {
    None,
    StalledClock,
    RegressedClock,
    EpochJumped(u64, u64),
    UnrelatedOrigin(String, String),
}
impl DiscontinuityKind {
    pub const fn tag(&self) -> &'static str {
        match self {
            Self::None => "none",
            Self::StalledClock => "stalled_clock",
            Self::RegressedClock => "regressed_clock",
            Self::EpochJumped(..) => "epoch_jumped",
            Self::UnrelatedOrigin(..) => "unrelated_origin",
        }
    }
}
/// Safe response on rejection: `(request_id, sequence, [code], reason)` or `(request_id, kind)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SafeResponse {
    RejectStale(u64, u64, RejectReason),
    Compensate(u64, u64, u64, RejectReason),
    HoldUntilFreshEpoch(u64, DiscontinuityKind),
}
/// Authoritative decision: `Accepted(request_id, sequence, receipt_tick, command_digest)` or `Rejected`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CommandDecision {
    Accepted(u64, u64, u64, Digest),
    Rejected(SafeResponse),
}
impl CommandDecision {
    pub const fn is_accepted(&self) -> bool {
        matches!(self, Self::Accepted(..))
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReceiverEnforcementCaps {
    pub enforces_owner: bool,
    pub enforces_epoch: bool,
    pub enforces_sequence_dedup: bool,
    pub enforces_capability: bool,
    pub enforces_clock_origin: bool,
    pub enforces_receipt_deadline: bool,
    pub enforces_discontinuity_latch: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenAssumption {
    pub missing_check: EnforcementCheck,
    pub assumption_name: &'static str,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingPolicy {
    StrictRefuseGaps,
    AllowDeclaredOpenAssumptions,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BindingDecision {
    FullyEnforced,
    BoundWithOpenAssumptions(Vec<OpenAssumption>),
    Refuse(Vec<EnforcementCheck>),
}
impl ReceiverEnforcementCaps {
    pub const fn full() -> Self {
        Self {
            enforces_owner: true,
            enforces_epoch: true,
            enforces_sequence_dedup: true,
            enforces_capability: true,
            enforces_clock_origin: true,
            enforces_receipt_deadline: true,
            enforces_discontinuity_latch: true,
        }
    }
    pub fn missing_checks(&self) -> Vec<EnforcementCheck> {
        let bits = [
            self.enforces_owner,
            self.enforces_epoch,
            self.enforces_sequence_dedup,
            self.enforces_capability,
            self.enforces_clock_origin,
            self.enforces_receipt_deadline,
            self.enforces_discontinuity_latch,
        ];
        bits.into_iter()
            .zip(EnforcementCheck::ALL)
            .filter_map(|(ok, &k)| (!ok).then_some(k))
            .collect()
    }
    pub fn evaluate_binding(&self, policy: BindingPolicy) -> BindingDecision {
        let m = self.missing_checks();
        if m.is_empty() {
            BindingDecision::FullyEnforced
        } else if policy == BindingPolicy::StrictRefuseGaps {
            BindingDecision::Refuse(m)
        } else {
            let f = |c: EnforcementCheck| OpenAssumption {
                missing_check: c,
                assumption_name: c.assumption_name(),
            };
            BindingDecision::BoundWithOpenAssumptions(m.into_iter().map(f).collect())
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpiringCommandGuard {
    pub owner_id: u64,
    pub allowed_capabilities: BTreeSet<String>,
    pub clock_origin_id: String,
    pub epoch: u64,
    pub last_authorized_epoch: u64,
    pub max_observed_epoch: u64,
    pub last_tick: u64,
    pub stall_count: u64,
    pub max_stall_ticks: u64,
    pub max_skew_ticks: u64,
    pub authority_valid: bool,
    pub discontinuity: DiscontinuityKind,
    pub last_executed_seq: u64,
    pub dedup_ring: VecDeque<(u64, u64)>,
    pub dedup_capacity: usize,
    pub executed_count: u64,
}
impl ExpiringCommandGuard {
    pub fn new(owner: u64, caps: BTreeSet<String>, clk: ClockSample, stall: u64, d: usize) -> Self {
        let (ep, ok) = (clk.epoch, clk.epoch > 0);
        Self {
            owner_id: owner,
            allowed_capabilities: caps,
            clock_origin_id: clk.clock_origin_id,
            epoch: ep,
            last_authorized_epoch: if ok { ep } else { 0 },
            max_observed_epoch: ep,
            last_tick: clk.tick,
            stall_count: 0,
            max_stall_ticks: stall,
            max_skew_ticks: DEFAULT_MAX_SKEW_TICKS,
            authority_valid: ok,
            discontinuity: DiscontinuityKind::None,
            last_executed_seq: 0,
            dedup_ring: VecDeque::new(),
            dedup_capacity: d.max(1),
            executed_count: 0,
        }
    }
    fn auth_ok(&self) -> bool {
        let e = self.epoch;
        let eq = (e, e) == (self.last_authorized_epoch, self.max_observed_epoch);
        let ok = self.discontinuity == DiscontinuityKind::None;
        e > 0 && eq && ok && self.stall_count <= self.max_stall_ticks
    }
    pub fn validate_invariants(&self) -> Result<(), String> {
        let (m, seq) = (self.max_observed_epoch, self.last_executed_seq);
        let (n, mut seen) = (self.dedup_ring.len(), BTreeSet::new());
        let r = self
            .dedup_ring
            .iter()
            .all(|&(i, s)| s > 0 && s <= seq && seen.insert(i));
        let cap_ok = self.dedup_capacity > 0 && n <= self.dedup_capacity;
        let ep_ok = self.epoch <= m && self.last_authorized_epoch <= m;
        let ok = cap_ok && ep_ok && r && self.executed_count >= n as u64;
        (ok && (!self.authority_valid || self.auth_ok()))
            .then_some(())
            .ok_or_else(|| "invalid guard invariants".into())
    }
    pub fn observe_clock(&mut self, s: &ClockSample) {
        use DiscontinuityKind as D;
        let (e, t, floor) = (s.epoch, s.tick, self.max_observed_epoch.max(self.epoch));
        let reg = e == 0 || e < floor || (e == self.epoch && t < self.last_tick);
        if s.clock_origin_id != self.clock_origin_id {
            let (exp, obs) = (self.clock_origin_id.clone(), s.clock_origin_id.clone());
            (self.authority_valid, self.discontinuity) = (false, D::UnrelatedOrigin(exp, obs));
        } else if reg {
            (self.authority_valid, self.discontinuity) = (false, D::RegressedClock);
        } else if e > self.epoch {
            self.discontinuity = D::EpochJumped(self.epoch, e);
            (self.epoch, self.max_observed_epoch, self.last_tick) = (e, e, t);
            (self.stall_count, self.authority_valid) = (0, false);
        } else if t == self.last_tick {
            let tripped = self.stall_count >= self.max_stall_ticks;
            self.stall_count = self.stall_count.saturating_add(1);
            if tripped {
                (self.authority_valid, self.discontinuity) = (false, D::StalledClock);
            }
        } else {
            (self.last_tick, self.stall_count) = (t, 0);
        }
    }
    pub fn resume_after_restart(&mut self, s: &ClockSample) {
        if (s.epoch, s.tick) != (self.epoch, self.last_tick)
            || s.clock_origin_id != self.clock_origin_id
        {
            self.observe_clock(s);
        }
    }
    pub fn revalidate_epoch(&mut self, ev: &EpochEvidence) -> Result<(), String> {
        use DiscontinuityKind as D;
        let (e, m) = (ev.new_epoch, self.max_observed_epoch);
        let strict = !matches!(self.discontinuity, D::None | D::EpochJumped(..));
        let ep_ok = e > self.last_authorized_epoch && (e > m || (!strict && e == m));
        let att_ok = ev.quorum_attested && ev.monotone_proof && ev.drain_completed;
        if !(ev.clock_origin_id == self.clock_origin_id && ep_ok && att_ok) {
            return Err("fresh monotonic attested epoch evidence required".into());
        }
        (self.epoch, self.last_authorized_epoch) = (e, e);
        (self.max_observed_epoch, self.last_tick) = (e, ev.initial_tick);
        (self.stall_count, self.authority_valid, self.discontinuity) = (0, true, D::None);
        Ok(())
    }
    pub fn validate_and_accept(&mut self, c: &ExpiringCommand) -> CommandDecision {
        use RejectReason as R;
        let (r, s) = (c.request_id, c.sequence);
        if self.discontinuity != DiscontinuityKind::None {
            let d = self.discontinuity.clone();
            return CommandDecision::Rejected(SafeResponse::HoldUntilFreshEpoch(r, d));
        }
        let bad = !self.authority_valid || !self.auth_ok();
        let orig = c.clock_origin_id != self.clock_origin_id;
        let cap = !self.allowed_capabilities.contains(&c.capability);
        let dup = self.dedup_ring.iter().any(|&(id, _)| id == r);
        let lim = c.max_skew_ticks.min(self.max_skew_ticks);
        let skew = c.max_skew_ticks > self.max_skew_ticks
            || c.issued_tick.saturating_sub(self.last_tick) > lim;
        let checks = [
            (bad, R::AuthoritySuspended),
            (orig, R::UnrelatedClockOrigin),
            (c.owner_id != self.owner_id, R::OwnerMismatch),
            (cap, R::CapabilityDenied),
            (c.epoch != self.epoch, R::EpochMismatch),
            (!c.within_deadline(c.issued_tick), R::InvalidWindow),
            (dup, R::DuplicateCommand),
            (s <= self.last_executed_seq, R::StaleSequence),
            (skew, R::SkewExceeded),
            (!c.within_deadline(self.last_tick), R::ExpiredAtReceipt),
        ];
        if let Some((_, why)) = checks.into_iter().find(|&(failed, _)| failed) {
            return CommandDecision::Rejected(match c.compensation_code {
                Some(code) => SafeResponse::Compensate(r, s, code, why),
                None => SafeResponse::RejectStale(r, s, why),
            });
        }
        if self.dedup_ring.len() >= self.dedup_capacity {
            self.dedup_ring.pop_front();
        }
        self.dedup_ring.push_back((r, s));
        self.last_executed_seq = s;
        self.executed_count = self.executed_count.saturating_add(1);
        CommandDecision::Accepted(r, s, self.last_tick, c.command_digest())
    }
}
