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
        ScopeKind::PerKey { key_space } => {
            format!("per-key({})", escape_untrusted_annotation(key_space))
        }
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
                "every projected '{}' event carries an authentic non-consumer principal",
                escape_untrusted_annotation(claim_tag)
            )
        }
        PredicateForm::OrderedPersistentFlush {
            write_tag,
            flush_ack_tag,
        } => format!(
            "every supplier '{}' durably preserves prior ordered '{}' writes across crash-stop",
            escape_untrusted_annotation(flush_ack_tag),
            escape_untrusted_annotation(write_tag)
        ),
        PredicateForm::IdempotentDedup {
            effect_tag,
            commit_tag,
        } => format!(
            "retries of '{}' produce at most one logical '{}' per correlation key",
            escape_untrusted_annotation(effect_tag),
            escape_untrusted_annotation(commit_tag)
        ),
        PredicateForm::BoundedTickProgress { arm_tag, tick_tag } => format!(
            "after '{}', an advancing correlated '{}' arrives within the declared deadline",
            escape_untrusted_annotation(arm_tag),
            escape_untrusted_annotation(tick_tag)
        ),
        PredicateForm::CorrelatedResponse { req_tag, resp_tag } => format!(
            "every '{}' receives a correlated '{}' within the declared temporal basis",
            escape_untrusted_annotation(req_tag),
            escape_untrusted_annotation(resp_tag)
        ),
        PredicateForm::CausalOrder {
            before_tag,
            after_tag,
        } => format!(
            "every '{}' is causally preceded by a correlated '{}'",
            escape_untrusted_annotation(after_tag),
            escape_untrusted_annotation(before_tag)
        ),
        PredicateForm::ConsumerProgressSelf { target_tag } => {
            format!(
                "FORBIDDEN self-supporting consumer progress on '{}'",
                escape_untrusted_annotation(target_tag)
            )
        }
        PredicateForm::ConsumerStateInvariantSelf { invariant_name } => {
            format!(
                "FORBIDDEN self-supporting consumer invariant '{}'",
                escape_untrusted_annotation(invariant_name)
            )
        }
        PredicateForm::ConsumerSelfSuccess { goal_name } => {
            format!(
                "FORBIDDEN self-supporting consumer success '{}'",
                escape_untrusted_annotation(goal_name)
            )
        }
        PredicateForm::DischargeNonVacuity { spec_name } => {
            format!(
                "FORBIDDEN non-vacuity discharge for '{}'",
                escape_untrusted_annotation(spec_name)
            )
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

    let scope_port = escape_untrusted_annotation(&core.scope.port_id);
    let scope_domain = escape_untrusted_annotation(&core.scope.domain);
    let proj_port = escape_untrusted_annotation(&core.projection.port_id);
    let corr_key = escape_untrusted_annotation(&core.projection.correlation_key);

    match zoom {
        AuditZoom::Summary => format!(
            "{badge} req={} port=\"{scope_port}\" domain=\"{scope_domain}\" scope={scope_desc} corr_key=\"{corr_key}\" | {} ({}) [{}].",
            req_id.short_hex(),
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
            let tags = core
                .projection
                .canonical_visible_tags()
                .into_iter()
                .map(|t| escape_untrusted_annotation(&t))
                .collect::<Vec<_>>()
                .join(", ");
            let trigger_tag = escape_untrusted_annotation(&core.trigger.trigger_event_tag);

            let _ = writeln!(out, "{badge} Port Obligation (RequirementId: {req_id})");
            let _ = writeln!(
                out,
                "  Direction:      {} ({})",
                core.direction.as_str(),
                describe_trust_role(core.direction)
            );
            let _ = writeln!(
                out,
                "  Scope:          port=\"{scope_port}\" domain=\"{scope_domain}\" granularity={scope_desc}",
            );
            let _ = writeln!(
                out,
                "  Quantifier:     {}",
                describe_quantifier(&core.quantifier)
            );
            let _ = writeln!(out, "  Predicate:      {pred_desc}");
            let _ = writeln!(
                out,
                "  Trigger Domain: event=\"{trigger_tag}\" range=[{}, {}{upper_bracket}",
                core.trigger.lower_bound, core.trigger.upper_bound
            );
            let _ = writeln!(
                out,
                "  Failure Model:  {}",
                describe_failure_model(&core.failure_model)
            );
            let _ = writeln!(out, "  Temporal Basis: {temporal_desc}");
            let _ = writeln!(
                out,
                "  Projection:     port=\"{proj_port}\" corr_key=\"{corr_key}\" visible=[{tags}] preserves_order={} hides_private_state={}",
                core.projection.preserves_order, core.projection.hides_private_state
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
            match desc.deployed_provider_name.as_deref() {
                Some(provider) => {
                    let _ = writeln!(
                        out,
                        "    deployed_provider: \"{}\"",
                        escape_untrusted_annotation(provider)
                    );
                }
                None => {
                    let _ = writeln!(out, "    deployed_provider: <unbound>");
                }
            }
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
