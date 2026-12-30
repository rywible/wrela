use std::fmt::Write as _;

use crate::audit::AuditZoom;

use super::schema::{
    DeadlineBound, FailureModel, PortDirection, PortObligationDescriptor, PredicateForm,
    QuantifierKind, ScopeKind, TemporalBasis,
};

fn escape_untrusted_annotation(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        match b {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            other => {
                let _ = write!(out, "\\x{other:02x}");
            }
        }
    }
    out
}

fn describe_scope_kind(kind: &ScopeKind) -> String {
    match kind {
        ScopeKind::PerCall => "per-call".to_string(),
        ScopeKind::PerKey { key_space } => format!("per-key({key_space})"),
        ScopeKind::PerSession => "per-session".to_string(),
        ScopeKind::PerEpoch => "per-epoch".to_string(),
        ScopeKind::ServiceWide => "service-wide".to_string(),
    }
}

fn describe_quantifier(q: &QuantifierKind) -> String {
    match q {
        QuantifierKind::Universal => "for all matching events".to_string(),
        QuantifierKind::Existential => "there exists a matching continuation".to_string(),
        QuantifierKind::BoundedUniversal { bound } => {
            format!("for all matching events within bound {bound}")
        }
        QuantifierKind::ConditionalResponse => {
            "for every trigger, there exists a correlated response".to_string()
        }
        QuantifierKind::SafetyAlways => "always across every projected history prefix".to_string(),
    }
}

fn describe_predicate(pred: &PredicateForm) -> String {
    match pred {
        PredicateForm::PrincipalAuthentic { claim_tag } => {
            format!(
                "every projected '{claim_tag}' event carries an authentic non-consumer principal"
            )
        }
        PredicateForm::OrderedPersistentFlush {
            write_tag,
            flush_ack_tag,
        } => format!(
            "every supplier '{flush_ack_tag}' durably preserves prior ordered '{write_tag}' writes across crash-stop"
        ),
        PredicateForm::IdempotentDedup {
            effect_tag,
            commit_tag,
        } => format!(
            "retries of '{effect_tag}' produce at most one logical '{commit_tag}' per correlation key"
        ),
        PredicateForm::BoundedTickProgress { arm_tag, tick_tag } => format!(
            "after '{arm_tag}', an advancing correlated '{tick_tag}' arrives within the declared deadline"
        ),
        PredicateForm::CorrelatedResponse { req_tag, resp_tag } => format!(
            "every '{req_tag}' receives a correlated '{resp_tag}' within the declared temporal basis"
        ),
        PredicateForm::CausalOrder {
            before_tag,
            after_tag,
        } => format!("every '{after_tag}' is causally preceded by a correlated '{before_tag}'"),
        PredicateForm::ConsumerProgressSelf { target_tag } => {
            format!("FORBIDDEN self-supporting consumer progress on '{target_tag}'")
        }
        PredicateForm::ConsumerStateInvariantSelf { invariant_name } => {
            format!("FORBIDDEN self-supporting consumer invariant '{invariant_name}'")
        }
        PredicateForm::ConsumerSelfSuccess { goal_name } => {
            format!("FORBIDDEN self-supporting consumer success '{goal_name}'")
        }
        PredicateForm::DischargeNonVacuity { spec_name } => {
            format!("FORBIDDEN non-vacuity discharge for '{spec_name}'")
        }
        PredicateForm::ContradictoryFalse => "FORBIDDEN contradictory premise (False)".to_string(),
    }
}

fn describe_temporal_basis(tb: &TemporalBasis) -> String {
    let fence = if tb.epoch_fence_required {
        "epoch-fenced"
    } else {
        "un-fenced"
    };
    let dl = match tb.deadline {
        DeadlineBound::None => "no deadline".to_string(),
        DeadlineBound::Within {
            ticks,
            inclusive: true,
        } => format!("inclusive deadline <= {ticks} ticks"),
        DeadlineBound::Within {
            ticks,
            inclusive: false,
        } => format!("exclusive deadline < {ticks} ticks"),
    };
    format!("{}, {fence}, {dl}", tb.domain.as_str())
}

fn describe_failure_model(fm: &FailureModel) -> String {
    let skew = match fm.clock_skew_ticks {
        None => "skew=disallowed".to_string(),
        Some(k) => format!("skew<={k}"),
    };
    let stall = match fm.clock_stall_ticks {
        None => "stall=disallowed".to_string(),
        Some(k) => format!("stall<={k}"),
    };
    format!(
        "crash_stop={}, omission={}, duplicate={}, reorder={}, {skew}, {stall}",
        fm.crash_stop, fm.omission, fm.duplicate, fm.reorder
    )
}

fn describe_trust_role(direction: PortDirection) -> &'static str {
    match direction {
        PortDirection::RequiredSupplier => {
            "requires checked supplier discharge (fails closed if undischarged)"
        }
        PortDirection::DeclaredExternal => {
            "explicit external premise (requires explicit activation policy approval)"
        }
        PortDirection::Guaranteed => "exported component/supplier guarantee",
    }
}

/// Renders a deterministic Zoomable Controlled-English reading of a port obligation.
///
/// - `AuditZoom::Summary` (Zoom Level 0): strictly derived from `desc.core` (100% invariant
///   to `human_label`, `deployed_provider_name`, and `source_map`).
/// - `AuditZoom::Full` (Zoom Level 1): expands every canonical semantic axis plus a clearly
///   demarcated, sanitized non-semantic annotation block.
pub fn render_obligation_english(desc: &PortObligationDescriptor, zoom: AuditZoom) -> String {
    let core = &desc.core;
    let req_id = desc.requirement_id();
    let badge = core.direction.badge();
    let scope_desc = describe_scope_kind(&core.scope.scope_kind);
    let pred_desc = describe_predicate(&core.predicate);
    let temporal_desc = describe_temporal_basis(&core.temporal_basis);

    match zoom {
        AuditZoom::Summary => format!(
            "{badge} req={} port=\"{}\" domain=\"{}\" scope={} corr_key=\"{}\" | {} ({}) [{}].",
            req_id.short_hex(),
            core.scope.port_id,
            core.scope.domain,
            scope_desc,
            core.projection.correlation_key,
            pred_desc,
            temporal_desc,
            describe_trust_role(core.direction),
        ),
        AuditZoom::Full => {
            let mut out = String::new();
            let upper_bracket = if core.trigger.upper_inclusive {
                "]"
            } else {
                ")"
            };
            let tags = core.projection.canonical_visible_tags().join(", ");

            let _ = writeln!(out, "{badge} Port Obligation (RequirementId: {req_id})");
            let _ = writeln!(
                out,
                "  Direction:      {} ({})",
                core.direction.as_str(),
                describe_trust_role(core.direction)
            );
            let _ = writeln!(
                out,
                "  Scope:          port=\"{}\" domain=\"{}\" granularity={scope_desc}",
                core.scope.port_id, core.scope.domain
            );
            let _ = writeln!(
                out,
                "  Quantifier:     {}",
                describe_quantifier(&core.quantifier)
            );
            let _ = writeln!(out, "  Predicate:      {pred_desc}");
            let _ = writeln!(
                out,
                "  Trigger Domain: event=\"{}\" range=[{}, {}{upper_bracket}",
                core.trigger.trigger_event_tag, core.trigger.lower_bound, core.trigger.upper_bound
            );
            let _ = writeln!(
                out,
                "  Failure Model:  {}",
                describe_failure_model(&core.failure_model)
            );
            let _ = writeln!(out, "  Temporal Basis: {temporal_desc}");
            let _ = writeln!(
                out,
                "  Projection:     port=\"{}\" corr_key=\"{}\" visible=[{tags}] preserves_order={} hides_private_state={}",
                core.projection.port_id,
                core.projection.correlation_key,
                core.projection.preserves_order,
                core.projection.hides_private_state
            );
            let _ = writeln!(
                out,
                "  Annotations (non-semantic; excluded from RequirementId):"
            );
            let _ = writeln!(
                out,
                "    human_label:      \"{}\"",
                escape_untrusted_annotation(&desc.human_label)
            );
            let provider_str = desc
                .deployed_provider_name
                .as_deref()
                .map(escape_untrusted_annotation)
                .unwrap_or_else(|| "<unbound>".to_string());
            let _ = writeln!(out, "    deployed_provider: \"{provider_str}\"");
            if let Some(sm) = &desc.source_map {
                let _ = writeln!(
                    out,
                    "    source_map:       \"{}\" @ {} (item \"{}\")",
                    escape_untrusted_annotation(&sm.source_file),
                    sm.span,
                    escape_untrusted_annotation(&sm.spec_item)
                );
            } else {
                let _ = writeln!(out, "    source_map:       <none>");
            }
            out
        }
    }
}

/// Renders a deterministic grouped report of multiple port obligations at the requested zoom.
pub fn render_obligations_report(descs: &[PortObligationDescriptor], zoom: AuditZoom) -> String {
    let mut out = String::new();
    let zoom_label = match zoom {
        AuditZoom::Summary => "Zoom Level 0 — Summary",
        AuditZoom::Full => "Zoom Level 1 — Full",
    };
    let _ = writeln!(
        out,
        "=== Port Obligations Audit ({zoom_label}): {} obligation(s) ===",
        descs.len()
    );
    for (idx, desc) in descs.iter().enumerate() {
        if idx > 0 && zoom == AuditZoom::Full {
            out.push('\n');
        }
        let rendered = render_obligation_english(desc, zoom);
        out.push_str(&rendered);
        if !rendered.ends_with('\n') {
            out.push('\n');
        }
    }
    out
}
