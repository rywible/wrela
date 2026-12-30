use crate::token::Span;

use super::schema::{
    DeadlineBound, EventProjection, FailureModel, ObligationSourceMap, PortDirection,
    PortObligationCore, PortObligationDescriptor, PortScope, PredicateForm, QuantifierKind,
    ScopeKind, TemporalBasis, TemporalDomain, TriggerDomain,
};

/// Canonical AU-A1 Witness 1: **Buyer authentication** (`[DECLARED EXTERNAL]`).
///
/// Expresses principal authenticity on the buyer identity boundary without hardcoding
/// any deployed IdP name into the semantic core.
pub fn buyer_authentication_obligation() -> PortObligationDescriptor {
    PortObligationDescriptor {
        core: PortObligationCore {
            direction: PortDirection::DeclaredExternal,
            predicate: PredicateForm::PrincipalAuthentic {
                claim_tag: "buyer_auth_present".to_string(),
            },
            scope: PortScope {
                port_id: "buyer_auth".to_string(),
                domain: "principal_identity".to_string(),
                scope_kind: ScopeKind::PerCall,
            },
            quantifier: QuantifierKind::Universal,
            trigger: TriggerDomain {
                trigger_event_tag: "buyer_auth_present".to_string(),
                lower_bound: 1,
                upper_bound: 1_000_000,
                upper_inclusive: true,
            },
            failure_model: FailureModel {
                crash_stop: false,
                omission: true,
                duplicate: false,
                reorder: false,
                clock_skew_ticks: None,
                clock_stall_ticks: None,
            },
            temporal_basis: TemporalBasis {
                domain: TemporalDomain::Timeless,
                epoch_fence_required: false,
                deadline: DeadlineBound::None,
            },
            projection: EventProjection {
                port_id: "buyer_auth".to_string(),
                correlation_key: "principal_id".to_string(),
                visible_event_tags: vec!["buyer_auth_present".to_string()],
                preserves_order: true,
                hides_private_state: true,
            },
        },
        human_label: "The principal presented as buyer is authentic".to_string(),
        deployed_provider_name: Some("oidc_edge_gateway_v1".to_string()),
        source_map: Some(ObligationSourceMap {
            source_file: "specs/machines/booking_service.wrela".to_string(),
            span: Span::new(14, 5, 320, 92),
            spec_item: "booking_service".to_string(),
        }),
    }
}

/// Canonical AU-A1 Witness 2: **Storage flush** (`[REQUIRED SUPPLIER]`).
///
/// Expresses ordered persistent write/flush durability across crash-stop failures.
pub fn storage_flush_obligation() -> PortObligationDescriptor {
    PortObligationDescriptor {
        core: PortObligationCore {
            direction: PortDirection::RequiredSupplier,
            predicate: PredicateForm::OrderedPersistentFlush {
                write_tag: "journal_write".to_string(),
                flush_ack_tag: "flush_complete".to_string(),
            },
            scope: PortScope {
                port_id: "storage_journal".to_string(),
                domain: "durable_storage".to_string(),
                scope_kind: ScopeKind::PerKey {
                    key_space: "tx_id".to_string(),
                },
            },
            quantifier: QuantifierKind::SafetyAlways,
            trigger: TriggerDomain {
                trigger_event_tag: "journal_write".to_string(),
                lower_bound: 1,
                upper_bound: 1_000_000,
                upper_inclusive: true,
            },
            failure_model: FailureModel {
                crash_stop: true,
                omission: true,
                duplicate: false,
                reorder: false,
                clock_skew_ticks: None,
                clock_stall_ticks: None,
            },
            temporal_basis: TemporalBasis {
                domain: TemporalDomain::LogicalTick,
                epoch_fence_required: false,
                deadline: DeadlineBound::None,
            },
            projection: EventProjection {
                port_id: "storage_journal".to_string(),
                correlation_key: "tx_id".to_string(),
                visible_event_tags: vec!["flush_complete".to_string(), "journal_write".to_string()],
                preserves_order: true,
                hides_private_state: true,
            },
        },
        human_label:
            "Completed storage flushes durably preserve prior ordered writes across restart"
                .to_string(),
        deployed_provider_name: Some("nvme_ext4_wal_journal".to_string()),
        source_map: Some(ObligationSourceMap {
            source_file: "specs/machines/booking_service.wrela".to_string(),
            span: Span::new(28, 5, 640, 120),
            spec_item: "booking_service".to_string(),
        }),
    }
}

/// Canonical AU-A1 Witness 3: **Receiver deduplication** (`[REQUIRED SUPPLIER]`).
///
/// Expresses idempotent effect deduplication keyed strictly on stable `msg_id`
/// (aligned with `specs/machines/rmq_pg_worker.wrela` and `stdlib/postgres.wrela`).
pub fn receiver_deduplication_obligation() -> PortObligationDescriptor {
    PortObligationDescriptor {
        core: PortObligationCore {
            direction: PortDirection::RequiredSupplier,
            predicate: PredicateForm::IdempotentDedup {
                effect_tag: "effect_dispatch".to_string(),
                commit_tag: "logical_commit".to_string(),
            },
            scope: PortScope {
                port_id: "effect_receiver".to_string(),
                domain: "outbound_effect".to_string(),
                scope_kind: ScopeKind::PerKey {
                    key_space: "msg_id".to_string(),
                },
            },
            quantifier: QuantifierKind::SafetyAlways,
            trigger: TriggerDomain {
                trigger_event_tag: "effect_dispatch".to_string(),
                lower_bound: 0,
                upper_bound: 64,
                upper_inclusive: false,
            },
            failure_model: FailureModel {
                crash_stop: true,
                omission: true,
                duplicate: true,
                reorder: true,
                clock_skew_ticks: None,
                clock_stall_ticks: None,
            },
            temporal_basis: TemporalBasis {
                domain: TemporalDomain::LogicalTick,
                epoch_fence_required: false,
                deadline: DeadlineBound::None,
            },
            projection: EventProjection {
                port_id: "effect_receiver".to_string(),
                correlation_key: "msg_id".to_string(),
                visible_event_tags: vec![
                    "effect_dispatch".to_string(),
                    "logical_commit".to_string(),
                ],
                preserves_order: false,
                hides_private_state: true,
            },
        },
        human_label: "Receiver deduplicates retried effects by stable msg_id correlation key"
            .to_string(),
        deployed_provider_name: Some("postgres_16_unique_dedup_sink".to_string()),
        source_map: Some(ObligationSourceMap {
            source_file: "specs/machines/rmq_pg_worker.wrela".to_string(),
            span: Span::new(29, 3, 1280, 210),
            spec_item: "rmq_pg_worker".to_string(),
        }),
    }
}

/// Canonical AU-A1 Witness 4: **Tick advancement** (`[DECLARED EXTERNAL]`).
///
/// Expresses epoch-fenced bounded tick advancement with an inclusive `<= 5` tick deadline
/// (aligned with `specs/machines/lease_timer.wrela`).
pub fn tick_advancement_obligation() -> PortObligationDescriptor {
    PortObligationDescriptor {
        core: PortObligationCore {
            direction: PortDirection::DeclaredExternal,
            predicate: PredicateForm::BoundedTickProgress {
                arm_tag: "lease_armed".to_string(),
                tick_tag: "clock_tick".to_string(),
            },
            scope: PortScope {
                port_id: "lease_clock".to_string(),
                domain: "clock_epoch".to_string(),
                scope_kind: ScopeKind::PerEpoch,
            },
            quantifier: QuantifierKind::ConditionalResponse,
            trigger: TriggerDomain {
                trigger_event_tag: "lease_armed".to_string(),
                lower_bound: 1,
                upper_bound: 1_000_000_000,
                upper_inclusive: true,
            },
            failure_model: FailureModel {
                crash_stop: true,
                omission: false,
                duplicate: false,
                reorder: false,
                clock_skew_ticks: Some(0),
                clock_stall_ticks: Some(2),
            },
            temporal_basis: TemporalBasis {
                domain: TemporalDomain::EpochBound,
                epoch_fence_required: true,
                deadline: DeadlineBound::Within {
                    ticks: 5,
                    inclusive: true,
                },
            },
            projection: EventProjection {
                port_id: "lease_clock".to_string(),
                correlation_key: "lease_id".to_string(),
                visible_event_tags: vec!["clock_tick".to_string(), "lease_armed".to_string()],
                preserves_order: true,
                hides_private_state: true,
            },
        },
        human_label: "Monotonic epoch clock delivers an advancing tick within 5 ticks (inclusive)"
            .to_string(),
        deployed_provider_name: Some("linux_clock_monotonic_raw".to_string()),
        source_map: Some(ObligationSourceMap {
            source_file: "specs/machines/lease_timer.wrela".to_string(),
            span: Span::new(58, 3, 2740, 240),
            spec_item: "lease_timer".to_string(),
        }),
    }
}

/// Checked-supplier variant of Witness 4 (`[REQUIRED SUPPLIER]`): identical semantics to
/// [`tick_advancement_obligation`] except its direction requires a checked supplier rather
/// than an external premise, yielding a strictly distinct [`super::RequirementId`].
pub fn tick_advancement_supplier_obligation() -> PortObligationDescriptor {
    let mut desc = tick_advancement_obligation();
    desc.core.direction = PortDirection::RequiredSupplier;
    desc.human_label =
        "Checked clock supplier delivers an advancing tick within 5 ticks (inclusive)".to_string();
    desc.deployed_provider_name = Some("verified_clock_adapter_v1".to_string());
    desc
}

/// Returns all four canonical AU-A1 port obligation witnesses in stable order.
pub fn canonical_a1_witnesses() -> Vec<PortObligationDescriptor> {
    vec![
        buyer_authentication_obligation(),
        storage_flush_obligation(),
        receiver_deduplication_obligation(),
        tick_advancement_obligation(),
    ]
}
