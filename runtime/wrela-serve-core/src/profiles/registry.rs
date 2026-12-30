//! Closed 4-profile interaction registry and `Observe -> Transition -> Commit -> Interact`
//! mixed-decision validator for Tier 1 (`runtime/wrela-serve-core/`).
//! Zero unsafe code, zero third-party crates, zero dynamic user hooks or policy callbacks.

use crate::CapabilityManifest;
use std::collections::BTreeMap;
use wrela_admit::elf::EffectRecord;
use wrela_admit::sha256::{Digest, Hasher};

pub const PROFILE_LAW_DIGEST_DOMAIN: &str = "wrela.interaction.profile.law.v1";
pub const DEPLOYMENT_BINDING_DIGEST_DOMAIN: &str = "wrela.interaction.deploy.binding.v1";

macro_rules! closed_enum {
    ($name:ident { $($var:ident = $tag:expr),+ $(,)? }) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(u8)]
        pub enum $name { $($var = $tag),+ }
    };
}
closed_enum!(ProfileKind { Durable = 1, Supersedable = 2, BestEffort = 3, Expiring = 4 });
closed_enum!(ObligationStatus { Required = 1, Optional = 2 });
closed_enum!(RecoveryRule { PersistAndReplayIdempotent = 1, DiscardPartialRetainLastComplete = 2, DropAndCount = 3, RejectStaleOrCompensate = 4 });
closed_enum!(LossSemantics { ZeroLoss = 1, SupersedeUnpresentedOnly = 2, BoundedDropWithAccounting = 3, ExpireWithSafeResponse = 4 });
closed_enum!(VisibilityClass { PublicOnly = 1, RedactedPublic = 2, ScopedSecretIsolated = 3 });
closed_enum!(BoundaryPhase { Observe = 1, Transition = 2, Commit = 3, Interact = 4 });
closed_enum!(ProfileLawError { CapabilityRequired = 1, InvalidPayloadBounds = 2, ContradictoryDeadlineRecovery = 3, LossySubstituteForRequired = 4, SecretDisclosureWidening = 5, ProfileLawMismatch = 6, DuplicateOrEmptyPort = 7, UnknownPort = 8 });

use {
    DeadlineSemantics as Dl, LossSemantics as Ls, ObligationStatus as St, ProfileKind as Pk,
    ProfileLawError as ErrKind, RecoveryRule as Rec, VisibilityClass as Vis,
};

impl ProfileKind {
    pub const ALL: [Self; 4] = [Pk::Durable, Pk::Supersedable, Pk::BestEffort, Pk::Expiring];
    pub const fn as_str(self) -> &'static str {
        match self {
            Pk::Durable => "durable",
            Pk::Supersedable => "supersedable",
            Pk::BestEffort => "best_effort",
            Pk::Expiring => "expiring",
        }
    }
}
/// Deadline law; `EpochValidityWindow(inclusive, max_skew_ticks)` binds clock-epoch expiry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeadlineSemantics {
    NoExpiry,
    SupersedeBeforePresent,
    DropOnPressure,
    EpochValidityWindow(bool, u64),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObservableProfileLaw {
    pub profile_kind: ProfileKind,
    pub status: ObligationStatus,
    pub max_payload_bytes: u64,
    pub fixed_initialized: bool,
    pub deadline: DeadlineSemantics,
    pub recovery: RecoveryRule,
    pub loss: LossSemantics,
    pub visibility: VisibilityClass,
    pub requires_capability: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeploymentBinding {
    pub label: String,
    pub endpoint: String,
    pub buffer_capacity: u32,
    pub physical_sla_ticks: u64,
}
impl DeploymentBinding {
    pub fn deployment_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(DEPLOYMENT_BINDING_DIGEST_DOMAIN);
        for s in [&self.label, &self.endpoint] {
            h.update_len_prefixed(s.as_bytes());
        }
        h.update(&self.buffer_capacity.to_be_bytes());
        h.update(&self.physical_sla_ticks.to_be_bytes());
        h.finalize()
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortDescriptor {
    pub port_name: String,
    pub law: ObservableProfileLaw,
    pub deployment: DeploymentBinding,
}
impl PortDescriptor {
    pub fn semantic_digest(&self) -> Digest {
        self.law.semantic_digest()
    }
}
impl ObservableProfileLaw {
    pub const fn canonical(k: ProfileKind) -> Self {
        let mut l = Self {
            profile_kind: k,
            status: St::Required,
            max_payload_bytes: 1024,
            fixed_initialized: true,
            deadline: Dl::NoExpiry,
            recovery: Rec::PersistAndReplayIdempotent,
            loss: Ls::ZeroLoss,
            visibility: Vis::PublicOnly,
            requires_capability: true,
        };
        match k {
            Pk::Durable => (l.max_payload_bytes, l.visibility) = (4096, Vis::RedactedPublic),
            Pk::Supersedable => {
                (l.max_payload_bytes, l.deadline) = (65536, Dl::SupersedeBeforePresent);
                l.recovery = Rec::DiscardPartialRetainLastComplete;
                l.loss = Ls::SupersedeUnpresentedOnly;
            }
            Pk::BestEffort => {
                (l.status, l.fixed_initialized) = (St::Optional, false);
                (l.deadline, l.recovery) = (Dl::DropOnPressure, Rec::DropAndCount);
                l.loss = Ls::BoundedDropWithAccounting;
            }
            Pk::Expiring => {
                l.deadline = Dl::EpochValidityWindow(true, 16);
                (l.recovery, l.loss) = (Rec::RejectStaleOrCompensate, Ls::ExpireWithSafeResponse);
            }
        }
        l
    }
    pub fn validate(&self) -> Result<(), ProfileLawError> {
        let (k, b) = (self.profile_kind, Self::canonical(self.profile_kind));
        let win = matches!(self.deadline, Dl::EpochValidityWindow(..));
        let dl_ok = (k == Pk::Expiring && win) || self.deadline == b.deadline;
        let init_ok = !matches!(k, Pk::Supersedable | Pk::Expiring) || self.fixed_initialized;
        if !self.requires_capability {
            Err(ErrKind::CapabilityRequired)
        } else if self.max_payload_bytes == 0 {
            Err(ErrKind::InvalidPayloadBounds)
        } else if self.status == St::Required && self.loss == Ls::BoundedDropWithAccounting {
            Err(ErrKind::LossySubstituteForRequired)
        } else if (win && self.recovery == Rec::PersistAndReplayIdempotent)
            || !dl_ok
            || self.recovery != b.recovery
        {
            Err(ErrKind::ContradictoryDeadlineRecovery)
        } else if (k == Pk::BestEffort && self.visibility != Vis::PublicOnly)
            || (k == Pk::Supersedable && self.visibility == Vis::ScopedSecretIsolated)
        {
            Err(ErrKind::SecretDisclosureWidening)
        } else if (k != Pk::Supersedable && self.status != b.status)
            || self.loss != b.loss
            || !init_ok
        {
            Err(ErrKind::ProfileLawMismatch)
        } else {
            Ok(())
        }
    }
    pub fn check_slot_compatible(req: &Self, cand: &Self) -> Result<(), ProfileLawError> {
        req.validate()?;
        cand.validate()?;
        if req.status == St::Required && cand.loss == Ls::BoundedDropWithAccounting {
            return Err(ErrKind::LossySubstituteForRequired);
        }
        let mut norm = *cand;
        norm.max_payload_bytes = req.max_payload_bytes;
        if *req != norm || req.max_payload_bytes > cand.max_payload_bytes {
            return Err(ErrKind::ProfileLawMismatch);
        }
        Ok(())
    }
    pub fn semantic_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(PROFILE_LAW_DIGEST_DOMAIN);
        let (dt, di, ds) = match self.deadline {
            Dl::NoExpiry => (1u8, 0u8, 0u64),
            Dl::SupersedeBeforePresent => (2, 0, 0),
            Dl::DropOnPressure => (3, 0, 0),
            Dl::EpochValidityWindow(inc, skew) => (4, u8::from(inc), skew),
        };
        h.update(&[self.profile_kind as u8, self.status as u8, dt, di]);
        h.update(&[self.recovery as u8, self.loss as u8, self.visibility as u8]);
        h.update(&[self.fixed_initialized as u8, self.requires_capability as u8]);
        for w in [self.max_payload_bytes, ds] {
            h.update(&w.to_be_bytes());
        }
        h.finalize()
    }
    fn expiring_ok(&self, o: &BoundaryObs, dl: Option<(u64, u64)>) -> bool {
        let ok = |inc, d| (inc && o.clock_tick <= d) || (!inc && o.clock_tick < d);
        matches!((self.deadline, dl), (Dl::EpochValidityWindow(i, _), Some((ep, d))) if o.authority_valid && ep == o.clock_epoch && ok(i, d))
    }
    fn chk(
        &self,
        o: &BoundaryObs,
        c: &CapabilityManifest,
        e: &ProposedEffect,
    ) -> Result<(), String> {
        self.validate().map_err(|x| format!("{x:?}"))?;
        let mut max_b = self.max_payload_bytes;
        if let Some(ref exp) = e.expected_law {
            Self::check_slot_compatible(exp, self).map_err(|x| format!("{x:?}"))?;
            max_b = max_b.min(exp.max_payload_bytes);
        }
        c.check_effect_port(&e.port_name, &e.record)?;
        if e.payload_bytes > max_b {
            Err("payload exceeds bound".into())
        } else if self.fixed_initialized && !e.initialized {
            Err("uninitialized partial payload".into())
        } else if e.secret_present && self.visibility != Vis::ScopedSecretIsolated {
            Err("secret on non-secret port".into())
        } else if self.profile_kind == Pk::Expiring && !self.expiring_ok(o, e.epoch_deadline) {
            Err("expiring outside window".into())
        } else {
            Ok(())
        }
    }
}
#[derive(Debug, Clone, Default)]
pub struct ProfileRegistry(BTreeMap<String, PortDescriptor>);
impl ProfileRegistry {
    pub fn register(&mut self, d: PortDescriptor) -> Result<(), ProfileLawError> {
        if d.port_name.is_empty() || self.0.contains_key(&d.port_name) {
            return Err(ErrKind::DuplicateOrEmptyPort);
        }
        d.law.validate()?;
        self.0.insert(d.port_name.clone(), d);
        Ok(())
    }
    pub fn get(&self, p: &str) -> Option<&PortDescriptor> {
        self.0.get(p)
    }
    pub fn check_slot(&self, p: &str, r: &ObservableProfileLaw) -> Result<(), ProfileLawError> {
        let d = self.0.get(p).ok_or(ErrKind::UnknownPort)?;
        ObservableProfileLaw::check_slot_compatible(r, &d.law)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryObs {
    pub owner_epoch: u64,
    pub clock_epoch: u64,
    pub clock_tick: u64,
    pub authority_valid: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProposedEffect {
    pub effect_id: u64,
    pub port_name: String,
    pub record: EffectRecord,
    pub payload_bytes: u64,
    pub initialized: bool,
    pub epoch_deadline: Option<(u64, u64)>,
    pub secret_present: bool,
    pub expected_law: Option<ObservableProfileLaw>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MixedTransitionRequest {
    pub pre_state: Vec<u64>,
    pub prev_seq: u64,
    pub obs: BoundaryObs,
    pub business_accepted: bool,
    pub candidate_post_state: Vec<u64>,
    pub proposed_effects: Vec<ProposedEffect>,
    pub optional_sink_ready: bool,
}
/// Accounted drop record for an optional effect: `(effect_id, port_name, reason)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DroppedOptionalEffect(pub u64, pub String, pub String);
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MixedDecisionOutcome {
    Committed {
        post_state: Vec<u64>,
        commit_seq: u64,
        emitted_effects: Vec<ProposedEffect>,
        dropped_optional: Vec<DroppedOptionalEffect>,
        phases: &'static [BoundaryPhase],
    },
    AtomicRejected {
        preserved_state: Vec<u64>,
        commit_seq: u64,
        reason: String,
        phases: &'static [BoundaryPhase],
    },
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostCommitExpiryAction {
    RetainedActive,
    ExpiredCompensated(u64, u64),
    ExpiredRejectedStale(u64),
}
/// Unified `Observe -> Transition -> Commit -> Interact` mixed-decision validator.
pub fn validate_mixed_transition(
    reg: &ProfileRegistry,
    caps: &CapabilityManifest,
    req: &MixedTransitionRequest,
) -> MixedDecisionOutcome {
    use BoundaryPhase::*;
    let rej = |reason: String| MixedDecisionOutcome::AtomicRejected {
        preserved_state: req.pre_state.clone(),
        commit_seq: req.prev_seq,
        reason,
        phases: &[Observe, Transition],
    };
    if !req.business_accepted {
        return rej("business transition rejected".into());
    }
    let (mut emitted_effects, mut dropped_optional) = (Vec::new(), Vec::new());
    for e in &req.proposed_effects {
        let Some(d) = reg.get(&e.port_name) else {
            return rej(format!("unregistered port '{}'", e.port_name));
        };
        let drop = |r| DroppedOptionalEffect(e.effect_id, e.port_name.clone(), r);
        let req_slot = e.expected_law.is_some_and(|l| {
            l.status == St::Required || matches!(l.profile_kind, Pk::Durable | Pk::Expiring)
        });
        let st = if req_slot { St::Required } else { d.law.status };
        let chk = d.law.chk(&req.obs, caps, e);
        match (st, req.optional_sink_ready, chk) {
            (St::Required, _, Err(r)) => return rej(format!("required '{}': {r}", e.port_name)),
            (St::Optional, false, _) => dropped_optional.push(drop("sink unavailable".into())),
            (St::Optional, true, Err(r)) => dropped_optional.push(drop(r)),
            (_, _, Ok(())) => emitted_effects.push(e.clone()),
        }
    }
    let Some(commit_seq) = req.prev_seq.checked_add(1) else {
        return rej("commit sequence overflow".into());
    };
    MixedDecisionOutcome::Committed {
        post_state: req.candidate_post_state.clone(),
        commit_seq,
        emitted_effects,
        dropped_optional,
        phases: &[Observe, Transition, Commit, Interact],
    }
}
pub fn evaluate_post_commit_expiry(
    o: &BoundaryObs,
    l: &ObservableProfileLaw,
    e: &ProposedEffect,
    comp: Option<u64>,
) -> PostCommitExpiryAction {
    use PostCommitExpiryAction as Act;
    match (l.profile_kind, l.expiring_ok(o, e.epoch_deadline), comp) {
        (Pk::Expiring, false, Some(c)) => Act::ExpiredCompensated(e.effect_id, c),
        (Pk::Expiring, false, None) => Act::ExpiredRejectedStale(e.effect_id),
        _ => Act::RetainedActive,
    }
}
