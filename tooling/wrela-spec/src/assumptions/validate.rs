use std::collections::BTreeSet;
use std::fmt;

use super::codec::{MAX_OBLIGATION_IDENT_LEN, MAX_VISIBLE_TAGS};
use super::schema::{
    DeadlineBound, PortObligationCore, PortObligationDescriptor, PredicateForm, QuantifierKind,
    ScopeKind, TemporalDomain,
};

/// Structured static validation errors enforcing Design Contract C's anti-vacuity
/// and projection-coherence laws.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObligationValidationError {
    SelfSupportingConsumerProgress {
        port_id: String,
        target_tag: String,
    },
    SelfSupportingStateInvariant {
        port_id: String,
        invariant_name: String,
    },
    SelfSupportingSelfSuccess {
        port_id: String,
        goal_name: String,
    },
    AssumptionExposesPrivateState {
        port_id: String,
    },
    NonVacuityDischargeForbidden {
        port_id: String,
        spec_name: String,
    },
    ContradictoryPremiseForbidden {
        port_id: String,
    },
    UnreachableInputDomain {
        port_id: String,
        reason: String,
    },
    ImpossibleTemporalDeadline {
        port_id: String,
        reason: String,
    },
    VacuousQuantifier {
        port_id: String,
        reason: String,
    },
    ProjectionMismatch {
        port_id: String,
        reason: String,
    },
    InvalidIdentifier {
        field: String,
        reason: String,
    },
}

impl ObligationValidationError {
    /// Stable machine-readable diagnostic error code for public CLI/JSON surfaces.
    pub const fn error_code(&self) -> &'static str {
        match self {
            Self::SelfSupportingConsumerProgress { .. } => "self_supporting_consumer_progress",
            Self::SelfSupportingStateInvariant { .. } => "self_supporting_state_invariant",
            Self::SelfSupportingSelfSuccess { .. } => "self_supporting_self_success",
            Self::AssumptionExposesPrivateState { .. } => "assumption_exposes_private_state",
            Self::NonVacuityDischargeForbidden { .. } => "non_vacuity_discharge_forbidden",
            Self::ContradictoryPremiseForbidden { .. } => "contradictory_premise_forbidden",
            Self::UnreachableInputDomain { .. } => "unreachable_input_domain",
            Self::ImpossibleTemporalDeadline { .. } => "impossible_temporal_deadline",
            Self::VacuousQuantifier { .. } => "vacuous_quantifier",
            Self::ProjectionMismatch { .. } => "projection_mismatch",
            Self::InvalidIdentifier { .. } => "invalid_identifier",
        }
    }
}

impl fmt::Display for ObligationValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SelfSupportingConsumerProgress {
                port_id,
                target_tag,
            } => write!(
                f,
                "port obligation '{port_id}' violates Contract C (NonSelfSupporting): \
                 an assumption cannot require the consumer to make progress on '{target_tag}'"
            ),
            Self::SelfSupportingStateInvariant {
                port_id,
                invariant_name,
            } => write!(
                f,
                "port obligation '{port_id}' violates Contract C (NonSelfSupporting): \
                 an assumption cannot assert the consumer's own state invariant '{invariant_name}'"
            ),
            Self::SelfSupportingSelfSuccess { port_id, goal_name } => write!(
                f,
                "port obligation '{port_id}' violates Contract C (NonSelfSupporting): \
                 an assumption cannot assume the consumer's own success on '{goal_name}'"
            ),
            Self::AssumptionExposesPrivateState { port_id } => write!(
                f,
                "port obligation '{port_id}' violates Contract C (NonSelfSupporting): \
                 an assumption projection must set hides_private_state = true"
            ),
            Self::NonVacuityDischargeForbidden { port_id, spec_name } => write!(
                f,
                "port obligation '{port_id}' violates Contract C (NonVacuousPremise): \
                 cannot discharge non-vacuity of '{spec_name}' via an assumption"
            ),
            Self::ContradictoryPremiseForbidden { port_id } => write!(
                f,
                "port obligation '{port_id}' violates Contract C (NonVacuousPremise): \
                 contradictory False premise is vacuously invalid"
            ),
            Self::UnreachableInputDomain { port_id, reason } => write!(
                f,
                "port obligation '{port_id}' violates Contract C (ReachableInputDomain): {reason}"
            ),
            Self::ImpossibleTemporalDeadline { port_id, reason } => write!(
                f,
                "port obligation '{port_id}' has an unsatisfiable temporal deadline: {reason}"
            ),
            Self::VacuousQuantifier { port_id, reason } => write!(
                f,
                "port obligation '{port_id}' has a vacuous quantifier: {reason}"
            ),
            Self::ProjectionMismatch { port_id, reason } => write!(
                f,
                "port obligation '{port_id}' has an incoherent event projection: {reason}"
            ),
            Self::InvalidIdentifier { field, reason } => {
                write!(f, "invalid obligation identifier in '{field}': {reason}")
            }
        }
    }
}

impl std::error::Error for ObligationValidationError {}

fn validate_ident(field: &str, value: &str) -> Result<(), ObligationValidationError> {
    if value.is_empty() {
        return Err(ObligationValidationError::InvalidIdentifier {
            field: field.to_string(),
            reason: "identifier must not be empty".to_string(),
        });
    }
    if value.len() > MAX_OBLIGATION_IDENT_LEN {
        return Err(ObligationValidationError::InvalidIdentifier {
            field: field.to_string(),
            reason: format!(
                "identifier length {} exceeds maximum {MAX_OBLIGATION_IDENT_LEN}",
                value.len()
            ),
        });
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':'))
    {
        return Err(ObligationValidationError::InvalidIdentifier {
            field: field.to_string(),
            reason: "identifier must contain only ASCII [A-Za-z0-9_.-:]".to_string(),
        });
    }
    Ok(())
}

/// Validates a full [`PortObligationDescriptor`] against all Contract C admissibility laws.
pub fn validate_obligation(
    desc: &PortObligationDescriptor,
) -> Result<(), ObligationValidationError> {
    validate_obligation_core(&desc.core)
}

/// Validates a [`PortObligationCore`] against all Contract C admissibility laws:
/// - `NonSelfSupporting`
/// - `ReachableInputDomain`
/// - `NonVacuousPremise`
/// - Projection / tag / temporal coherence.
pub fn validate_obligation_core(
    core: &PortObligationCore,
) -> Result<(), ObligationValidationError> {
    let port_id = core.scope.port_id.clone();

    // 1. Validate canonical identifiers on scope and projection.
    validate_ident("scope.port_id", &core.scope.port_id)?;
    validate_ident("scope.domain", &core.scope.domain)?;
    if let ScopeKind::PerKey { key_space } = &core.scope.scope_kind {
        validate_ident("scope.scope_kind.key_space", key_space)?;
    }
    validate_ident("projection.port_id", &core.projection.port_id)?;
    validate_ident(
        "projection.correlation_key",
        &core.projection.correlation_key,
    )?;

    // 2. Contract C Anti-Vacuity Law 1: NonSelfSupporting.
    if core.direction.is_assumption() {
        match &core.predicate {
            PredicateForm::ConsumerProgressSelf { target_tag } => {
                return Err(ObligationValidationError::SelfSupportingConsumerProgress {
                    port_id,
                    target_tag: target_tag.clone(),
                });
            }
            PredicateForm::ConsumerStateInvariantSelf { invariant_name } => {
                return Err(ObligationValidationError::SelfSupportingStateInvariant {
                    port_id,
                    invariant_name: invariant_name.clone(),
                });
            }
            PredicateForm::ConsumerSelfSuccess { goal_name } => {
                return Err(ObligationValidationError::SelfSupportingSelfSuccess {
                    port_id,
                    goal_name: goal_name.clone(),
                });
            }
            _ => {}
        }
        if !core.projection.hides_private_state {
            return Err(ObligationValidationError::AssumptionExposesPrivateState { port_id });
        }
    }

    // 3. Contract C Anti-Vacuity Law 3 (structural): NonVacuousPremise.
    match &core.predicate {
        PredicateForm::DischargeNonVacuity { spec_name } => {
            return Err(ObligationValidationError::NonVacuityDischargeForbidden {
                port_id,
                spec_name: spec_name.clone(),
            });
        }
        PredicateForm::ContradictoryFalse => {
            return Err(ObligationValidationError::ContradictoryPremiseForbidden { port_id });
        }
        _ => {}
    }

    // 4. Contract C Anti-Vacuity Law 2: ReachableInputDomain.
    if core.trigger.trigger_event_tag.is_empty() {
        return Err(ObligationValidationError::UnreachableInputDomain {
            port_id,
            reason: "trigger_event_tag must not be empty".to_string(),
        });
    }
    validate_ident("trigger.trigger_event_tag", &core.trigger.trigger_event_tag)?;
    if !core.trigger.is_non_empty() {
        let cmp = if core.trigger.upper_inclusive {
            "<="
        } else {
            "<"
        };
        return Err(ObligationValidationError::UnreachableInputDomain {
            port_id,
            reason: format!(
                "trigger domain [{}, {}{} is empty (requires lower_bound {cmp} upper_bound)",
                core.trigger.lower_bound,
                core.trigger.upper_bound,
                if core.trigger.upper_inclusive {
                    "]"
                } else {
                    ")"
                }
            ),
        });
    }
    if matches!(core.predicate, PredicateForm::PrincipalAuthentic { .. })
        && (core.trigger.upper_bound == 0
            || (!core.trigger.upper_inclusive && core.trigger.upper_bound <= 1))
    {
        return Err(ObligationValidationError::UnreachableInputDomain {
            port_id,
            reason: "principal_authentic requires at least one positive principal_id (>= 1) in trigger domain"
                .to_string(),
        });
    }

    // 5. Quantifier non-vacuity.
    if let QuantifierKind::BoundedUniversal { bound: 0 } = core.quantifier {
        return Err(ObligationValidationError::VacuousQuantifier {
            port_id,
            reason: "bounded universal quantifier bound must be >= 1".to_string(),
        });
    }

    // 6. Projection coherence (port match, bounded unique visible tags, trigger & predicate visibility).
    if core.projection.port_id != core.scope.port_id {
        return Err(ObligationValidationError::ProjectionMismatch {
            port_id,
            reason: format!(
                "projection port_id '{}' does not match scope port_id '{}'",
                core.projection.port_id, core.scope.port_id
            ),
        });
    }
    if core.projection.visible_event_tags.is_empty() {
        return Err(ObligationValidationError::ProjectionMismatch {
            port_id,
            reason: "projection visible_event_tags must not be empty".to_string(),
        });
    }
    if core.projection.visible_event_tags.len() > MAX_VISIBLE_TAGS {
        return Err(ObligationValidationError::ProjectionMismatch {
            port_id,
            reason: format!(
                "projection visible_event_tags count {} exceeds maximum {MAX_VISIBLE_TAGS}",
                core.projection.visible_event_tags.len()
            ),
        });
    }
    let mut tag_set: BTreeSet<&str> = BTreeSet::new();
    for tag in &core.projection.visible_event_tags {
        validate_ident("projection.visible_event_tags", tag)?;
        if !tag_set.insert(tag.as_str()) {
            return Err(ObligationValidationError::ProjectionMismatch {
                port_id,
                reason: format!("duplicate tag '{tag}' in projection visible_event_tags"),
            });
        }
    }
    if !tag_set.contains(core.trigger.trigger_event_tag.as_str()) {
        return Err(ObligationValidationError::ProjectionMismatch {
            port_id,
            reason: format!(
                "trigger_event_tag '{}' is not present in projection visible_event_tags",
                core.trigger.trigger_event_tag
            ),
        });
    }

    struct PredicateTagSpec<'a> {
        required: Vec<(&'static str, &'a str)>,
        distinct_pair: Option<(&'static str, &'a str, &'static str, &'a str)>,
        expected_trigger: Option<(&'static str, &'a str)>,
    }

    let pred_tags = match &core.predicate {
        PredicateForm::PrincipalAuthentic { claim_tag } => PredicateTagSpec {
            required: vec![("claim_tag", claim_tag)],
            distinct_pair: None,
            expected_trigger: Some(("claim_tag", claim_tag)),
        },
        PredicateForm::OrderedPersistentFlush {
            write_tag,
            flush_ack_tag,
        } => PredicateTagSpec {
            required: vec![("write_tag", write_tag), ("flush_ack_tag", flush_ack_tag)],
            distinct_pair: Some(("write_tag", write_tag, "flush_ack_tag", flush_ack_tag)),
            expected_trigger: Some(("write_tag", write_tag)),
        },
        PredicateForm::IdempotentDedup {
            effect_tag,
            commit_tag,
        } => PredicateTagSpec {
            required: vec![("effect_tag", effect_tag), ("commit_tag", commit_tag)],
            distinct_pair: Some(("effect_tag", effect_tag, "commit_tag", commit_tag)),
            expected_trigger: Some(("effect_tag", effect_tag)),
        },
        PredicateForm::BoundedTickProgress { arm_tag, tick_tag } => PredicateTagSpec {
            required: vec![("arm_tag", arm_tag), ("tick_tag", tick_tag)],
            distinct_pair: Some(("arm_tag", arm_tag, "tick_tag", tick_tag)),
            expected_trigger: Some(("arm_tag", arm_tag)),
        },
        PredicateForm::CorrelatedResponse { req_tag, resp_tag } => PredicateTagSpec {
            required: vec![("req_tag", req_tag), ("resp_tag", resp_tag)],
            distinct_pair: Some(("req_tag", req_tag, "resp_tag", resp_tag)),
            expected_trigger: Some(("req_tag", req_tag)),
        },
        PredicateForm::CausalOrder {
            before_tag,
            after_tag,
        } => PredicateTagSpec {
            required: vec![("before_tag", before_tag), ("after_tag", after_tag)],
            distinct_pair: Some(("before_tag", before_tag, "after_tag", after_tag)),
            expected_trigger: Some(("before_tag", before_tag)),
        },
        PredicateForm::ConsumerProgressSelf { target_tag } => PredicateTagSpec {
            required: vec![("target_tag", target_tag)],
            distinct_pair: None,
            expected_trigger: Some(("target_tag", target_tag)),
        },
        PredicateForm::ConsumerStateInvariantSelf { invariant_name } => {
            validate_ident("predicate.invariant_name", invariant_name)?;
            PredicateTagSpec {
                required: vec![],
                distinct_pair: None,
                expected_trigger: None,
            }
        }
        PredicateForm::ConsumerSelfSuccess { goal_name } => {
            validate_ident("predicate.goal_name", goal_name)?;
            PredicateTagSpec {
                required: vec![],
                distinct_pair: None,
                expected_trigger: None,
            }
        }
        PredicateForm::DischargeNonVacuity { .. } | PredicateForm::ContradictoryFalse => {
            PredicateTagSpec {
                required: vec![],
                distinct_pair: None,
                expected_trigger: None,
            }
        }
    };
    for (field, tag) in pred_tags.required {
        validate_ident(&format!("predicate.{field}"), tag)?;
        if !tag_set.contains(tag) {
            return Err(ObligationValidationError::ProjectionMismatch {
                port_id,
                reason: format!(
                    "predicate tag {field}='{tag}' is not observable in projection visible_event_tags"
                ),
            });
        }
    }
    if let Some((f1, t1, f2, t2)) = pred_tags.distinct_pair
        && t1 == t2
    {
        return Err(ObligationValidationError::ProjectionMismatch {
            port_id,
            reason: format!("predicate tags {f1} and {f2} must be distinct (both are '{t1}')"),
        });
    }
    if let Some((field, expected_tag)) = pred_tags.expected_trigger
        && core.trigger.trigger_event_tag != expected_tag
    {
        return Err(ObligationValidationError::ProjectionMismatch {
            port_id,
            reason: format!(
                "trigger_event_tag '{}' does not match predicate triggering tag {field}='{expected_tag}'",
                core.trigger.trigger_event_tag
            ),
        });
    }

    // 7. Temporal basis and deadline realizability (mirrors Lean `NonVacuousPremise`).
    if core.temporal_basis.domain == TemporalDomain::Timeless {
        if core.temporal_basis.deadline != DeadlineBound::None {
            return Err(ObligationValidationError::ImpossibleTemporalDeadline {
                port_id,
                reason: "timeless temporal domain cannot carry a tick deadline window".to_string(),
            });
        }
        if core.temporal_basis.epoch_fence_required {
            return Err(ObligationValidationError::ImpossibleTemporalDeadline {
                port_id,
                reason: "timeless temporal domain cannot require epoch fencing".to_string(),
            });
        }
        if core.failure_model.clock_skew_ticks.is_some() {
            return Err(ObligationValidationError::ImpossibleTemporalDeadline {
                port_id,
                reason: "timeless temporal domain cannot declare clock_skew_ticks".to_string(),
            });
        }
        if core.failure_model.clock_stall_ticks.is_some() {
            return Err(ObligationValidationError::ImpossibleTemporalDeadline {
                port_id,
                reason: "timeless temporal domain cannot declare clock_stall_ticks".to_string(),
            });
        }
    }
    if let DeadlineBound::Within {
        ticks: 0,
        inclusive: false,
    } = core.temporal_basis.deadline
    {
        return Err(ObligationValidationError::ImpossibleTemporalDeadline {
            port_id,
            reason: "exclusive deadline '< 0' ticks is unsatisfiable".to_string(),
        });
    }
    if let PredicateForm::BoundedTickProgress { .. } = core.predicate {
        if core.temporal_basis.domain == TemporalDomain::Timeless {
            return Err(ObligationValidationError::ImpossibleTemporalDeadline {
                port_id,
                reason:
                    "bounded_tick_progress requires logical_tick or epoch_bound temporal domain"
                        .to_string(),
            });
        }
        match core.temporal_basis.deadline {
            DeadlineBound::None => {
                return Err(ObligationValidationError::ImpossibleTemporalDeadline {
                    port_id,
                    reason: "bounded_tick_progress requires an explicit finite deadline bound"
                        .to_string(),
                });
            }
            DeadlineBound::Within {
                ticks: 0,
                inclusive: true,
            } => {
                return Err(ObligationValidationError::ImpossibleTemporalDeadline {
                    port_id,
                    reason:
                        "bounded_tick_progress with inclusive deadline <= 0 cannot advance strictly"
                            .to_string(),
                });
            }
            DeadlineBound::Within {
                ticks,
                inclusive: false,
            } if ticks <= 1 => {
                return Err(ObligationValidationError::ImpossibleTemporalDeadline {
                    port_id,
                    reason: format!(
                        "bounded_tick_progress with exclusive deadline < {ticks} admits no strictly advancing tick (elapsed >= 1)"
                    ),
                });
            }
            DeadlineBound::Within { .. } => {}
        }
    }

    Ok(())
}
