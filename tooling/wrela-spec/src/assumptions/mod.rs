//! Canonical Port Obligation Descriptors, Semantic Requirement IDs, Wire Codecs,
//! Static Anti-Vacuity Validation, and Zoomable Controlled-English Rendering
//! (Design Contract C / Work Package AU-A1).
//!
//! Zero soundness trust: Tier 2A public frontend tooling mirroring Tier 0A
//! `WrelaCore.Assumptions.PortObligations`.

pub mod codec;
pub mod english;
pub mod schema;
pub mod validate;
pub mod witnesses;

pub use codec::{
    MAX_OBLIGATION_IDENT_LEN, MAX_OBLIGATION_JSON_BYTES, MAX_OBLIGATION_TLV_BYTES,
    MAX_VISIBLE_TAGS, OBLIGATION_TLV_MAGIC, OBLIGATION_TLV_VERSION, ObligationCodecError,
    compute_requirement_id, decode_core_json, decode_core_tlv, decode_descriptor_json,
    encode_core_json, encode_core_tlv, encode_descriptor_json,
};
pub use english::{render_obligation_english, render_obligations_report};
pub use schema::{
    DeadlineBound, EventActor, EventProjection, FailureModel, HistoryEvent,
    OBLIGATION_SCHEMA_VERSION, ObligationSourceMap, PortDirection, PortObligationCore,
    PortObligationDescriptor, PortScope, PredicateForm, ProjectedEvent, QuantifierKind,
    REQUIREMENT_ID_DOMAIN, RequirementId, ScopeKind, TemporalBasis, TemporalDomain, TriggerDomain,
};
pub use validate::{ObligationValidationError, validate_obligation, validate_obligation_core};
pub use witnesses::{
    buyer_authentication_obligation, canonical_a1_witnesses, receiver_deduplication_obligation,
    storage_flush_obligation, tick_advancement_obligation, tick_advancement_supplier_obligation,
};
