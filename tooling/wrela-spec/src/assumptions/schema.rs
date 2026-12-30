use std::collections::BTreeSet;
use std::fmt;
use std::str::FromStr;

use crate::audit::AuditZoom;
use crate::sha256::{Digest, DigestParseError};
use crate::token::Span;

use super::codec::{compute_requirement_id, encode_core_tlv};
use super::english::render_obligation_english;
use super::validate::{ObligationValidationError, validate_obligation};

/// Domain separator for canonical content-addressed port obligation requirement IDs.
pub const REQUIREMENT_ID_DOMAIN: &str = "wrela.obligation.v1";

/// Schema version tag for canonical port obligation wire JSON documents.
pub const OBLIGATION_SCHEMA_VERSION: &str = "wrela.obligation.v1";

/// Deterministic domain-separated SHA-256 identity (`wrela.obligation.v1`) of a port
/// obligation's canonical semantic core.
///
/// Explicitly excludes non-semantic authoring and deployment fields (`human_label`,
/// `deployed_provider_name`, and `source_map`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RequirementId(pub Digest);

impl RequirementId {
    pub const fn new(digest: Digest) -> Self {
        Self(digest)
    }

    pub const fn digest(&self) -> Digest {
        self.0
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    pub const fn into_bytes(self) -> [u8; 32] {
        self.0.into_bytes()
    }

    pub fn to_hex(&self) -> String {
        self.0.to_hex()
    }

    pub fn short_hex(&self) -> String {
        self.to_hex()[..16].to_string()
    }

    pub fn from_hex(hex: &str) -> Result<Self, DigestParseError> {
        Digest::from_hex(hex).map(Self)
    }
}

impl fmt::Display for RequirementId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for RequirementId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RequirementId({})", self.0.to_hex())
    }
}

impl FromStr for RequirementId {
    type Err = DigestParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_hex(s)
    }
}

/// Direction and trust role of a port obligation.
///
/// Explicitly distinguishes:
/// - [`PortDirection::RequiredSupplier`]: requires discharge by a checked supplier binding
///   (fails closed if undischarged);
/// - [`PortDirection::Guaranteed`]: exported guarantee provided by a component or supplier;
/// - [`PortDirection::DeclaredExternal`]: explicit external environmental premise, permitted
///   only by explicit activation policy (never conflated with an unknown binding or an
///   undischarged required supplier).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortDirection {
    RequiredSupplier,
    Guaranteed,
    DeclaredExternal,
}

impl PortDirection {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RequiredSupplier => "required_supplier",
            Self::Guaranteed => "guaranteed",
            Self::DeclaredExternal => "declared_external",
        }
    }

    pub const fn badge(self) -> &'static str {
        match self {
            Self::RequiredSupplier => "[REQUIRED SUPPLIER]",
            Self::Guaranteed => "[GUARANTEED]",
            Self::DeclaredExternal => "[DECLARED EXTERNAL]",
        }
    }

    pub const fn is_assumption(self) -> bool {
        matches!(self, Self::RequiredSupplier | Self::DeclaredExternal)
    }

    pub const fn requires_checked_supplier(self) -> bool {
        matches!(self, Self::RequiredSupplier)
    }

    pub const fn is_declared_external(self) -> bool {
        matches!(self, Self::DeclaredExternal)
    }
}

/// Granularity and isolation scope of a port obligation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScopeKind {
    PerCall,
    PerKey { key_space: String },
    PerSession,
    PerEpoch,
    ServiceWide,
}

/// Canonical scope binding a port identifier, semantic domain, and isolation granularity.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortScope {
    pub port_id: String,
    pub domain: String,
    pub scope_kind: ScopeKind,
}

/// Quantification discipline of a port obligation over projected histories.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QuantifierKind {
    Universal,
    Existential,
    BoundedUniversal { bound: u64 },
    ConditionalResponse,
    SafetyAlways,
}

/// Bounded trigger/input domain of a port obligation.
///
/// `upper_inclusive == true` denotes `[lower_bound, upper_bound]`;
/// `upper_inclusive == false` denotes `[lower_bound, upper_bound)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TriggerDomain {
    pub trigger_event_tag: String,
    pub lower_bound: u64,
    pub upper_bound: u64,
    pub upper_inclusive: bool,
}

impl TriggerDomain {
    pub const fn contains(&self, value: u64) -> bool {
        if value < self.lower_bound {
            return false;
        }
        if self.upper_inclusive {
            value <= self.upper_bound
        } else {
            value < self.upper_bound
        }
    }

    pub fn is_non_empty(&self) -> bool {
        if self.trigger_event_tag.is_empty() {
            return false;
        }
        if self.upper_inclusive {
            self.lower_bound <= self.upper_bound
        } else {
            self.lower_bound < self.upper_bound
        }
    }
}

/// Explicit environmental or supplier failure model covering crash-stop, omission,
/// duplicate delivery, reordering, and optional bounded clock skew / clock stall.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FailureModel {
    pub crash_stop: bool,
    pub omission: bool,
    pub duplicate: bool,
    pub reorder: bool,
    pub clock_skew_ticks: Option<u64>,
    pub clock_stall_ticks: Option<u64>,
}

/// Clock/time domain over which temporal predicates are evaluated.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TemporalDomain {
    Timeless,
    LogicalTick,
    EpochBound,
}

impl TemporalDomain {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Timeless => "timeless",
            Self::LogicalTick => "logical_tick",
            Self::EpochBound => "epoch_bound",
        }
    }
}

/// Deadline window with explicit inclusive (`<= ticks`) vs exclusive (`< ticks`) semantics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeadlineBound {
    None,
    Within { ticks: u64, inclusive: bool },
}

impl DeadlineBound {
    pub const fn is_satisfied_by(self, elapsed: u64) -> bool {
        match self {
            Self::None => true,
            Self::Within {
                ticks,
                inclusive: true,
            } => elapsed <= ticks,
            Self::Within {
                ticks,
                inclusive: false,
            } => elapsed < ticks,
        }
    }
}

/// Temporal basis binding time domain, epoch fencing requirement, and deadline bound.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TemporalBasis {
    pub domain: TemporalDomain,
    pub epoch_fence_required: bool,
    pub deadline: DeadlineBound,
}

/// Authority side producing an execution history event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EventActor {
    Consumer,
    Supplier,
    Environment,
}

/// Full execution history event prior to port projection.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct HistoryEvent {
    pub actor: EventActor,
    pub port_id: String,
    pub event_tag: String,
    pub correlation_key: String,
    pub correlation_val: u64,
    pub epoch: u64,
    pub tick: u64,
    pub payload_digest: u64,
    pub is_consumer_success: bool,
}

/// Port-visible event produced by applying [`EventProjection::project`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProjectedEvent {
    pub actor: EventActor,
    pub event_tag: String,
    pub correlation_val: u64,
    pub epoch: u64,
    pub tick: u64,
    pub payload_digest: u64,
}

/// Typed projection descriptor from full execution history to port-visible events
/// with explicit correlation key schema and private-state hiding.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EventProjection {
    pub port_id: String,
    pub correlation_key: String,
    pub visible_event_tags: Vec<String>,
    pub preserves_order: bool,
    pub hides_private_state: bool,
}

impl EventProjection {
    /// Returns a canonically sorted, deduplicated copy of `visible_event_tags`.
    pub fn canonical_visible_tags(&self) -> Vec<String> {
        let unique: BTreeSet<&str> = self.visible_event_tags.iter().map(String::as_str).collect();
        unique.into_iter().map(str::to_string).collect()
    }

    pub fn accepts_event(&self, ev: &HistoryEvent) -> bool {
        ev.port_id == self.port_id
            && ev.correlation_key == self.correlation_key
            && self.visible_event_tags.iter().any(|t| t == &ev.event_tag)
            && (!self.hides_private_state || !ev.is_consumer_success)
    }

    pub fn project(&self, history: &[HistoryEvent]) -> Vec<ProjectedEvent> {
        history
            .iter()
            .filter(|ev| self.accepts_event(ev))
            .map(|ev| ProjectedEvent {
                actor: ev.actor,
                event_tag: ev.event_tag.clone(),
                correlation_val: ev.correlation_val,
                epoch: ev.epoch,
                tick: ev.tick,
                payload_digest: ev.payload_digest,
            })
            .collect()
    }
}

/// Canonical obligation predicate forms over projected port histories.
///
/// Mirrors `WrelaCore.Assumptions.PortObligations.PredicateForm` 1-to-1.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PredicateForm {
    PrincipalAuthentic {
        claim_tag: String,
    },
    OrderedPersistentFlush {
        write_tag: String,
        flush_ack_tag: String,
    },
    IdempotentDedup {
        effect_tag: String,
        commit_tag: String,
    },
    BoundedTickProgress {
        arm_tag: String,
        tick_tag: String,
    },
    CorrelatedResponse {
        req_tag: String,
        resp_tag: String,
    },
    CausalOrder {
        before_tag: String,
        after_tag: String,
    },
    ConsumerProgressSelf {
        target_tag: String,
    },
    ConsumerStateInvariantSelf {
        invariant_name: String,
    },
    ConsumerSelfSuccess {
        goal_name: String,
    },
    DischargeNonVacuity {
        spec_name: String,
    },
    ContradictoryFalse,
}

/// Canonical semantic core of a port obligation.
///
/// Contains exclusively meaning-bearing fields used to derive [`RequirementId`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortObligationCore {
    pub direction: PortDirection,
    pub predicate: PredicateForm,
    pub scope: PortScope,
    pub quantifier: QuantifierKind,
    pub trigger: TriggerDomain,
    pub failure_model: FailureModel,
    pub temporal_basis: TemporalBasis,
    pub projection: EventProjection,
}

impl PortObligationCore {
    /// Returns a canonically normalized copy of this core (sorted deduplicated visible tags).
    pub fn canonicalized(&self) -> Self {
        let mut out = self.clone();
        out.projection.visible_event_tags = out.projection.canonical_visible_tags();
        out
    }

    /// Computes the deterministic domain-separated [`RequirementId`] (`wrela.obligation.v1`).
    pub fn requirement_id(&self) -> RequirementId {
        compute_requirement_id(self)
    }

    /// Encodes the canonical binary TLV wire representation (`WRLOBL\0\0`).
    pub fn canonical_tlv(&self) -> Vec<u8> {
        encode_core_tlv(self)
    }
}

/// Non-semantic source map linking a port obligation back to its `.wrela` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ObligationSourceMap {
    pub source_file: String,
    pub span: Span,
    pub spec_item: String,
}

/// Full typed port obligation descriptor pairing its canonical semantic core with
/// non-semantic authoring and deployment annotations.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PortObligationDescriptor {
    pub core: PortObligationCore,
    pub human_label: String,
    pub deployed_provider_name: Option<String>,
    pub source_map: Option<ObligationSourceMap>,
}

impl PortObligationDescriptor {
    /// Computes the deterministic domain-separated [`RequirementId`] strictly from `self.core`.
    ///
    /// Mutating `human_label`, `deployed_provider_name`, or `source_map` NEVER changes this ID.
    pub fn requirement_id(&self) -> RequirementId {
        self.core.requirement_id()
    }

    /// Returns `true` iff two descriptors share identical canonical semantic content
    /// (ignoring `human_label`, `deployed_provider_name`, `source_map`, and visible tag order).
    pub fn semantically_equivalent(&self, other: &Self) -> bool {
        self.core.canonicalized() == other.core.canonicalized()
    }

    /// Returns a cloned descriptor with an updated non-semantic `human_label`.
    pub fn with_human_label(&self, label: impl Into<String>) -> Self {
        let mut cloned = self.clone();
        cloned.human_label = label.into();
        cloned
    }

    /// Returns a cloned descriptor with an updated non-semantic `deployed_provider_name`.
    pub fn with_deployed_provider(&self, provider: Option<String>) -> Self {
        let mut cloned = self.clone();
        cloned.deployed_provider_name = provider;
        cloned
    }

    /// Returns a cloned descriptor with an updated non-semantic `source_map`.
    pub fn with_source_map(&self, source_map: Option<ObligationSourceMap>) -> Self {
        let mut cloned = self.clone();
        cloned.source_map = source_map;
        cloned
    }

    /// Runs strict Contract C static admissibility validation.
    pub fn validate(&self) -> Result<(), ObligationValidationError> {
        validate_obligation(self)
    }

    /// Renders deterministic Zoomable Controlled-English output for this obligation.
    pub fn render_english(&self, zoom: AuditZoom) -> String {
        render_obligation_english(self, zoom)
    }
}
