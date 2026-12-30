use std::collections::BTreeMap;
use std::fmt::{self, Write as _};

use crate::sha256::Hasher;
use crate::token::Span;

use super::schema::{
    DeadlineBound, EventProjection, FailureModel, OBLIGATION_SCHEMA_VERSION, ObligationSourceMap,
    PortDirection, PortObligationCore, PortObligationDescriptor, PortScope, PredicateForm,
    QuantifierKind, REQUIREMENT_ID_DOMAIN, RequirementId, ScopeKind, TemporalBasis, TemporalDomain,
    TriggerDomain,
};

/// Canonical binary wire magic for serialized `PortObligationCore` TLV payloads.
pub const OBLIGATION_TLV_MAGIC: &[u8; 8] = b"WRLOBL\0\0";
/// Canonical TLV format version.
pub const OBLIGATION_TLV_VERSION: u64 = 1;
/// Hard maximum TLV byte length (fail closed on oversize inputs).
pub const MAX_OBLIGATION_TLV_BYTES: usize = 65_536;
/// Hard maximum JSON byte length (fail closed on oversize inputs).
pub const MAX_OBLIGATION_JSON_BYTES: usize = 131_072;
/// Hard maximum canonical identifier length.
pub const MAX_OBLIGATION_IDENT_LEN: usize = 128;
/// Hard maximum visible event tags per port projection.
pub const MAX_VISIBLE_TAGS: usize = 64;

const MAX_JSON_DEPTH: usize = 32;

/// Fail-closed encoding/decoding error for canonical port obligation wire formats.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObligationCodecError {
    Oversize {
        limit: usize,
        found: usize,
    },
    InvalidMagic,
    UnsupportedVersion(u64),
    UnexpectedEof,
    TrailingBytes(usize),
    InvalidTag {
        field: &'static str,
        tag: u8,
    },
    InvalidBool {
        field: &'static str,
        byte: u8,
    },
    InvalidUtf8(&'static str),
    NonCanonicalOrder(&'static str),
    LimitExceeded {
        field: &'static str,
        limit: usize,
        found: usize,
    },
    JsonSyntax(String),
    JsonSchema(String),
    RequirementIdMismatch {
        expected: String,
        found: String,
    },
}

impl fmt::Display for ObligationCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Oversize { limit, found } => {
                write!(
                    f,
                    "obligation wire payload exceeds max {limit} bytes ({found})"
                )
            }
            Self::InvalidMagic => write!(f, "invalid obligation TLV magic (expected WRLOBL\\0\\0)"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported obligation TLV version {v}"),
            Self::UnexpectedEof => write!(f, "unexpected end of obligation TLV payload"),
            Self::TrailingBytes(n) => write!(f, "obligation TLV payload has {n} trailing byte(s)"),
            Self::InvalidTag { field, tag } => {
                write!(f, "invalid enum discriminant {tag} for '{field}'")
            }
            Self::InvalidBool { field, byte } => {
                write!(f, "invalid canonical bool byte 0x{byte:02x} for '{field}'")
            }
            Self::InvalidUtf8(field) => write!(f, "invalid UTF-8 string in '{field}'"),
            Self::NonCanonicalOrder(field) => {
                write!(f, "non-canonical ordering or duplicate entry in '{field}'")
            }
            Self::LimitExceeded {
                field,
                limit,
                found,
            } => write!(f, "field '{field}' exceeds limit {limit} (found {found})"),
            Self::JsonSyntax(m) => write!(f, "obligation JSON syntax error: {m}"),
            Self::JsonSchema(m) => write!(f, "obligation JSON schema error: {m}"),
            Self::RequirementIdMismatch { expected, found } => write!(
                f,
                "requirement_id mismatch: semantic core hashes to '{expected}', payload claimed '{found}'"
            ),
        }
    }
}

impl std::error::Error for ObligationCodecError {}

/// Computes the deterministic domain-separated [`RequirementId`] (`wrela.obligation.v1`)
/// strictly over the canonical TLV encoding of `core`.
pub fn compute_requirement_id(core: &PortObligationCore) -> RequirementId {
    let tlv = encode_core_tlv(core);
    let mut hasher = Hasher::new();
    hasher.update_domain(REQUIREMENT_ID_DOMAIN);
    hasher.update_len_prefixed(&tlv);
    RequirementId::new(hasher.finalize())
}

// ---------------------------------------------------------------------------
// Canonical Binary TLV Codec (`WRLOBL\0\0`)
// ---------------------------------------------------------------------------

fn push_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_be_bytes());
}

fn push_bool(out: &mut Vec<u8>, b: bool) {
    out.push(if b { 1 } else { 0 });
}

fn push_opt_u64(out: &mut Vec<u8>, v: Option<u64>) {
    match v {
        None => out.push(0),
        Some(n) => {
            out.push(1);
            push_u64(out, n);
        }
    }
}

fn push_str(out: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    push_u64(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

/// Encodes a [`PortObligationCore`] into its injective, deterministic canonical TLV bytes.
///
/// `visible_event_tags` are sorted and deduplicated canonically so permutation of visible
/// event tag sets yields identical TLV bytes and identical [`RequirementId`].
pub fn encode_core_tlv(core: &PortObligationCore) -> Vec<u8> {
    let mut out = Vec::with_capacity(256);
    out.extend_from_slice(OBLIGATION_TLV_MAGIC);
    push_u64(&mut out, OBLIGATION_TLV_VERSION);

    // 1. Direction
    out.push(match core.direction {
        PortDirection::RequiredSupplier => 0,
        PortDirection::Guaranteed => 1,
        PortDirection::DeclaredExternal => 2,
    });

    // 2. PredicateForm
    match &core.predicate {
        PredicateForm::PrincipalAuthentic { claim_tag } => {
            out.push(0);
            push_str(&mut out, claim_tag);
        }
        PredicateForm::OrderedPersistentFlush {
            write_tag,
            flush_ack_tag,
        } => {
            out.push(1);
            push_str(&mut out, write_tag);
            push_str(&mut out, flush_ack_tag);
        }
        PredicateForm::IdempotentDedup {
            effect_tag,
            commit_tag,
        } => {
            out.push(2);
            push_str(&mut out, effect_tag);
            push_str(&mut out, commit_tag);
        }
        PredicateForm::BoundedTickProgress { arm_tag, tick_tag } => {
            out.push(3);
            push_str(&mut out, arm_tag);
            push_str(&mut out, tick_tag);
        }
        PredicateForm::CorrelatedResponse { req_tag, resp_tag } => {
            out.push(4);
            push_str(&mut out, req_tag);
            push_str(&mut out, resp_tag);
        }
        PredicateForm::CausalOrder {
            before_tag,
            after_tag,
        } => {
            out.push(5);
            push_str(&mut out, before_tag);
            push_str(&mut out, after_tag);
        }
        PredicateForm::ConsumerProgressSelf { target_tag } => {
            out.push(6);
            push_str(&mut out, target_tag);
        }
        PredicateForm::ConsumerStateInvariantSelf { invariant_name } => {
            out.push(7);
            push_str(&mut out, invariant_name);
        }
        PredicateForm::ConsumerSelfSuccess { goal_name } => {
            out.push(8);
            push_str(&mut out, goal_name);
        }
        PredicateForm::DischargeNonVacuity { spec_name } => {
            out.push(9);
            push_str(&mut out, spec_name);
        }
        PredicateForm::ContradictoryFalse => {
            out.push(10);
        }
    }

    // 3. PortScope
    push_str(&mut out, &core.scope.port_id);
    push_str(&mut out, &core.scope.domain);
    match &core.scope.scope_kind {
        ScopeKind::PerCall => out.push(0),
        ScopeKind::PerKey { key_space } => {
            out.push(1);
            push_str(&mut out, key_space);
        }
        ScopeKind::PerSession => out.push(2),
        ScopeKind::PerEpoch => out.push(3),
        ScopeKind::ServiceWide => out.push(4),
    }

    // 4. QuantifierKind
    match core.quantifier {
        QuantifierKind::Universal => out.push(0),
        QuantifierKind::Existential => out.push(1),
        QuantifierKind::BoundedUniversal { bound } => {
            out.push(2);
            push_u64(&mut out, bound);
        }
        QuantifierKind::ConditionalResponse => out.push(3),
        QuantifierKind::SafetyAlways => out.push(4),
    }

    // 5. TriggerDomain
    push_str(&mut out, &core.trigger.trigger_event_tag);
    push_u64(&mut out, core.trigger.lower_bound);
    push_u64(&mut out, core.trigger.upper_bound);
    push_bool(&mut out, core.trigger.upper_inclusive);

    // 6. FailureModel
    push_bool(&mut out, core.failure_model.crash_stop);
    push_bool(&mut out, core.failure_model.omission);
    push_bool(&mut out, core.failure_model.duplicate);
    push_bool(&mut out, core.failure_model.reorder);
    push_opt_u64(&mut out, core.failure_model.clock_skew_ticks);
    push_opt_u64(&mut out, core.failure_model.clock_stall_ticks);

    // 7. TemporalBasis
    out.push(match core.temporal_basis.domain {
        TemporalDomain::Timeless => 0,
        TemporalDomain::LogicalTick => 1,
        TemporalDomain::EpochBound => 2,
    });
    push_bool(&mut out, core.temporal_basis.epoch_fence_required);
    match core.temporal_basis.deadline {
        DeadlineBound::None => out.push(0),
        DeadlineBound::Within { ticks, inclusive } => {
            out.push(1);
            push_u64(&mut out, ticks);
            push_bool(&mut out, inclusive);
        }
    }

    // 8. EventProjection
    push_str(&mut out, &core.projection.port_id);
    push_str(&mut out, &core.projection.correlation_key);
    let canon_tags = core.projection.canonical_visible_tags();
    push_u64(&mut out, canon_tags.len() as u64);
    for tag in &canon_tags {
        push_str(&mut out, tag);
    }
    push_bool(&mut out, core.projection.preserves_order);
    push_bool(&mut out, core.projection.hides_private_state);

    out
}

struct TlvReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> TlvReader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn read_exact(&mut self, n: usize) -> Result<&'a [u8], ObligationCodecError> {
        if self.remaining() < n {
            return Err(ObligationCodecError::UnexpectedEof);
        }
        let slice = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, ObligationCodecError> {
        Ok(self.read_exact(1)?[0])
    }

    fn read_bool(&mut self, field: &'static str) -> Result<bool, ObligationCodecError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(ObligationCodecError::InvalidBool { field, byte: other }),
        }
    }

    fn read_u64(&mut self) -> Result<u64, ObligationCodecError> {
        let bytes = self.read_exact(8)?;
        let mut arr = [0u8; 8];
        arr.copy_from_slice(bytes);
        Ok(u64::from_be_bytes(arr))
    }

    fn read_opt_u64(&mut self, field: &'static str) -> Result<Option<u64>, ObligationCodecError> {
        match self.read_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.read_u64()?)),
            tag => Err(ObligationCodecError::InvalidTag { field, tag }),
        }
    }

    fn read_str(&mut self, field: &'static str) -> Result<String, ObligationCodecError> {
        let len_u64 = self.read_u64()?;
        let len = usize::try_from(len_u64).map_err(|_| ObligationCodecError::LimitExceeded {
            field,
            limit: MAX_OBLIGATION_IDENT_LEN,
            found: usize::MAX,
        })?;
        if len > MAX_OBLIGATION_IDENT_LEN {
            return Err(ObligationCodecError::LimitExceeded {
                field,
                limit: MAX_OBLIGATION_IDENT_LEN,
                found: len,
            });
        }
        let bytes = self.read_exact(len)?;
        let s = std::str::from_utf8(bytes).map_err(|_| ObligationCodecError::InvalidUtf8(field))?;
        Ok(s.to_string())
    }
}

/// Strictly decodes canonical TLV bytes into a [`PortObligationCore`], failing closed on
/// malformed headers, unknown tags, non-canonical tag order, bounds violations, or trailing bytes.
pub fn decode_core_tlv(bytes: &[u8]) -> Result<PortObligationCore, ObligationCodecError> {
    if bytes.len() > MAX_OBLIGATION_TLV_BYTES {
        return Err(ObligationCodecError::Oversize {
            limit: MAX_OBLIGATION_TLV_BYTES,
            found: bytes.len(),
        });
    }
    let mut r = TlvReader::new(bytes);
    if r.read_exact(8)? != OBLIGATION_TLV_MAGIC {
        return Err(ObligationCodecError::InvalidMagic);
    }
    let version = r.read_u64()?;
    if version != OBLIGATION_TLV_VERSION {
        return Err(ObligationCodecError::UnsupportedVersion(version));
    }

    let direction = match r.read_u8()? {
        0 => PortDirection::RequiredSupplier,
        1 => PortDirection::Guaranteed,
        2 => PortDirection::DeclaredExternal,
        tag => {
            return Err(ObligationCodecError::InvalidTag {
                field: "direction",
                tag,
            });
        }
    };

    let predicate = match r.read_u8()? {
        0 => PredicateForm::PrincipalAuthentic {
            claim_tag: r.read_str("predicate.claim_tag")?,
        },
        1 => PredicateForm::OrderedPersistentFlush {
            write_tag: r.read_str("predicate.write_tag")?,
            flush_ack_tag: r.read_str("predicate.flush_ack_tag")?,
        },
        2 => PredicateForm::IdempotentDedup {
            effect_tag: r.read_str("predicate.effect_tag")?,
            commit_tag: r.read_str("predicate.commit_tag")?,
        },
        3 => PredicateForm::BoundedTickProgress {
            arm_tag: r.read_str("predicate.arm_tag")?,
            tick_tag: r.read_str("predicate.tick_tag")?,
        },
        4 => PredicateForm::CorrelatedResponse {
            req_tag: r.read_str("predicate.req_tag")?,
            resp_tag: r.read_str("predicate.resp_tag")?,
        },
        5 => PredicateForm::CausalOrder {
            before_tag: r.read_str("predicate.before_tag")?,
            after_tag: r.read_str("predicate.after_tag")?,
        },
        6 => PredicateForm::ConsumerProgressSelf {
            target_tag: r.read_str("predicate.target_tag")?,
        },
        7 => PredicateForm::ConsumerStateInvariantSelf {
            invariant_name: r.read_str("predicate.invariant_name")?,
        },
        8 => PredicateForm::ConsumerSelfSuccess {
            goal_name: r.read_str("predicate.goal_name")?,
        },
        9 => PredicateForm::DischargeNonVacuity {
            spec_name: r.read_str("predicate.spec_name")?,
        },
        10 => PredicateForm::ContradictoryFalse,
        tag => {
            return Err(ObligationCodecError::InvalidTag {
                field: "predicate",
                tag,
            });
        }
    };

    let scope_port_id = r.read_str("scope.port_id")?;
    let scope_domain = r.read_str("scope.domain")?;
    let scope_kind = match r.read_u8()? {
        0 => ScopeKind::PerCall,
        1 => ScopeKind::PerKey {
            key_space: r.read_str("scope.scope_kind.key_space")?,
        },
        2 => ScopeKind::PerSession,
        3 => ScopeKind::PerEpoch,
        4 => ScopeKind::ServiceWide,
        tag => {
            return Err(ObligationCodecError::InvalidTag {
                field: "scope.scope_kind",
                tag,
            });
        }
    };
    let scope = PortScope {
        port_id: scope_port_id,
        domain: scope_domain,
        scope_kind,
    };

    let quantifier = match r.read_u8()? {
        0 => QuantifierKind::Universal,
        1 => QuantifierKind::Existential,
        2 => QuantifierKind::BoundedUniversal {
            bound: r.read_u64()?,
        },
        3 => QuantifierKind::ConditionalResponse,
        4 => QuantifierKind::SafetyAlways,
        tag => {
            return Err(ObligationCodecError::InvalidTag {
                field: "quantifier",
                tag,
            });
        }
    };

    let trigger = TriggerDomain {
        trigger_event_tag: r.read_str("trigger.trigger_event_tag")?,
        lower_bound: r.read_u64()?,
        upper_bound: r.read_u64()?,
        upper_inclusive: r.read_bool("trigger.upper_inclusive")?,
    };

    let failure_model = FailureModel {
        crash_stop: r.read_bool("failure_model.crash_stop")?,
        omission: r.read_bool("failure_model.omission")?,
        duplicate: r.read_bool("failure_model.duplicate")?,
        reorder: r.read_bool("failure_model.reorder")?,
        clock_skew_ticks: r.read_opt_u64("failure_model.clock_skew_ticks")?,
        clock_stall_ticks: r.read_opt_u64("failure_model.clock_stall_ticks")?,
    };

    let temporal_domain = match r.read_u8()? {
        0 => TemporalDomain::Timeless,
        1 => TemporalDomain::LogicalTick,
        2 => TemporalDomain::EpochBound,
        tag => {
            return Err(ObligationCodecError::InvalidTag {
                field: "temporal_basis.domain",
                tag,
            });
        }
    };
    let epoch_fence_required = r.read_bool("temporal_basis.epoch_fence_required")?;
    let deadline = match r.read_u8()? {
        0 => DeadlineBound::None,
        1 => DeadlineBound::Within {
            ticks: r.read_u64()?,
            inclusive: r.read_bool("temporal_basis.deadline.inclusive")?,
        },
        tag => {
            return Err(ObligationCodecError::InvalidTag {
                field: "temporal_basis.deadline",
                tag,
            });
        }
    };
    let temporal_basis = TemporalBasis {
        domain: temporal_domain,
        epoch_fence_required,
        deadline,
    };

    let proj_port_id = r.read_str("projection.port_id")?;
    let correlation_key = r.read_str("projection.correlation_key")?;
    let tag_count_u64 = r.read_u64()?;
    let tag_count =
        usize::try_from(tag_count_u64).map_err(|_| ObligationCodecError::LimitExceeded {
            field: "projection.visible_event_tags",
            limit: MAX_VISIBLE_TAGS,
            found: usize::MAX,
        })?;
    if tag_count > MAX_VISIBLE_TAGS {
        return Err(ObligationCodecError::LimitExceeded {
            field: "projection.visible_event_tags",
            limit: MAX_VISIBLE_TAGS,
            found: tag_count,
        });
    }
    let mut visible_event_tags = Vec::with_capacity(tag_count);
    for _ in 0..tag_count {
        let tag = r.read_str("projection.visible_event_tags[]")?;
        if let Some(prev) = visible_event_tags.last()
            && tag <= *prev
        {
            return Err(ObligationCodecError::NonCanonicalOrder(
                "projection.visible_event_tags",
            ));
        }
        visible_event_tags.push(tag);
    }
    let preserves_order = r.read_bool("projection.preserves_order")?;
    let hides_private_state = r.read_bool("projection.hides_private_state")?;

    if r.remaining() != 0 {
        return Err(ObligationCodecError::TrailingBytes(r.remaining()));
    }

    Ok(PortObligationCore {
        direction,
        predicate,
        scope,
        quantifier,
        trigger,
        failure_model,
        temporal_basis,
        projection: EventProjection {
            port_id: proj_port_id,
            correlation_key,
            visible_event_tags,
            preserves_order,
            hides_private_state,
        },
    })
}

// ---------------------------------------------------------------------------
// Deterministic Canonical Wire JSON Codec (zero external dependencies)
// ---------------------------------------------------------------------------

fn json_escape(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_opt_u64_json(v: Option<u64>, out: &mut String) {
    match v {
        None => out.push_str("null"),
        Some(n) => {
            let _ = write!(out, "{n}");
        }
    }
}

fn write_core_json(core: &PortObligationCore, out: &mut String) {
    out.push_str("{\"direction\":");
    json_escape(core.direction.as_str(), out);

    out.push_str(",\"failure_model\":{\"clock_skew_ticks\":");
    write_opt_u64_json(core.failure_model.clock_skew_ticks, out);
    out.push_str(",\"clock_stall_ticks\":");
    write_opt_u64_json(core.failure_model.clock_stall_ticks, out);
    let _ = write!(
        out,
        ",\"crash_stop\":{},\"duplicate\":{},\"omission\":{},\"reorder\":{}}}",
        core.failure_model.crash_stop,
        core.failure_model.duplicate,
        core.failure_model.omission,
        core.failure_model.reorder
    );

    out.push_str(",\"predicate\":");
    match &core.predicate {
        PredicateForm::PrincipalAuthentic { claim_tag } => {
            out.push_str("{\"claim_tag\":");
            json_escape(claim_tag, out);
            out.push_str(",\"kind\":\"principal_authentic\"}");
        }
        PredicateForm::OrderedPersistentFlush {
            write_tag,
            flush_ack_tag,
        } => {
            out.push_str("{\"flush_ack_tag\":");
            json_escape(flush_ack_tag, out);
            out.push_str(",\"kind\":\"ordered_persistent_flush\",\"write_tag\":");
            json_escape(write_tag, out);
            out.push('}');
        }
        PredicateForm::IdempotentDedup {
            effect_tag,
            commit_tag,
        } => {
            out.push_str("{\"commit_tag\":");
            json_escape(commit_tag, out);
            out.push_str(",\"effect_tag\":");
            json_escape(effect_tag, out);
            out.push_str(",\"kind\":\"idempotent_dedup\"}");
        }
        PredicateForm::BoundedTickProgress { arm_tag, tick_tag } => {
            out.push_str("{\"arm_tag\":");
            json_escape(arm_tag, out);
            out.push_str(",\"kind\":\"bounded_tick_progress\",\"tick_tag\":");
            json_escape(tick_tag, out);
            out.push('}');
        }
        PredicateForm::CorrelatedResponse { req_tag, resp_tag } => {
            out.push_str("{\"kind\":\"correlated_response\",\"req_tag\":");
            json_escape(req_tag, out);
            out.push_str(",\"resp_tag\":");
            json_escape(resp_tag, out);
            out.push('}');
        }
        PredicateForm::CausalOrder {
            before_tag,
            after_tag,
        } => {
            out.push_str("{\"after_tag\":");
            json_escape(after_tag, out);
            out.push_str(",\"before_tag\":");
            json_escape(before_tag, out);
            out.push_str(",\"kind\":\"causal_order\"}");
        }
        PredicateForm::ConsumerProgressSelf { target_tag } => {
            out.push_str("{\"kind\":\"consumer_progress_self\",\"target_tag\":");
            json_escape(target_tag, out);
            out.push('}');
        }
        PredicateForm::ConsumerStateInvariantSelf { invariant_name } => {
            out.push_str("{\"invariant_name\":");
            json_escape(invariant_name, out);
            out.push_str(",\"kind\":\"consumer_state_invariant_self\"}");
        }
        PredicateForm::ConsumerSelfSuccess { goal_name } => {
            out.push_str("{\"goal_name\":");
            json_escape(goal_name, out);
            out.push_str(",\"kind\":\"consumer_self_success\"}");
        }
        PredicateForm::DischargeNonVacuity { spec_name } => {
            out.push_str("{\"kind\":\"discharge_non_vacuity\",\"spec_name\":");
            json_escape(spec_name, out);
            out.push('}');
        }
        PredicateForm::ContradictoryFalse => {
            out.push_str("{\"kind\":\"contradictory_false\"}");
        }
    }

    out.push_str(",\"projection\":{\"correlation_key\":");
    json_escape(&core.projection.correlation_key, out);
    let _ = write!(
        out,
        ",\"hides_private_state\":{},\"port_id\":",
        core.projection.hides_private_state
    );
    json_escape(&core.projection.port_id, out);
    let _ = write!(
        out,
        ",\"preserves_order\":{},\"visible_event_tags\":[",
        core.projection.preserves_order
    );
    let canon_tags = core.projection.canonical_visible_tags();
    for (idx, tag) in canon_tags.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        json_escape(tag, out);
    }
    out.push_str("]}");

    out.push_str(",\"quantifier\":");
    match core.quantifier {
        QuantifierKind::Universal => out.push_str("{\"kind\":\"universal\"}"),
        QuantifierKind::Existential => out.push_str("{\"kind\":\"existential\"}"),
        QuantifierKind::BoundedUniversal { bound } => {
            let _ = write!(out, "{{\"bound\":{bound},\"kind\":\"bounded_universal\"}}");
        }
        QuantifierKind::ConditionalResponse => out.push_str("{\"kind\":\"conditional_response\"}"),
        QuantifierKind::SafetyAlways => out.push_str("{\"kind\":\"safety_always\"}"),
    }

    out.push_str(",\"scope\":{\"domain\":");
    json_escape(&core.scope.domain, out);
    out.push_str(",\"port_id\":");
    json_escape(&core.scope.port_id, out);
    out.push_str(",\"scope_kind\":");
    match &core.scope.scope_kind {
        ScopeKind::PerCall => out.push_str("{\"kind\":\"per_call\"}"),
        ScopeKind::PerKey { key_space } => {
            out.push_str("{\"key_space\":");
            json_escape(key_space, out);
            out.push_str(",\"kind\":\"per_key\"}");
        }
        ScopeKind::PerSession => out.push_str("{\"kind\":\"per_session\"}"),
        ScopeKind::PerEpoch => out.push_str("{\"kind\":\"per_epoch\"}"),
        ScopeKind::ServiceWide => out.push_str("{\"kind\":\"service_wide\"}"),
    }
    out.push('}');

    out.push_str(",\"temporal_basis\":{\"deadline\":");
    match core.temporal_basis.deadline {
        DeadlineBound::None => out.push_str("{\"kind\":\"none\"}"),
        DeadlineBound::Within { ticks, inclusive } => {
            let _ = write!(
                out,
                "{{\"inclusive\":{inclusive},\"kind\":\"within\",\"ticks\":{ticks}}}"
            );
        }
    }
    out.push_str(",\"domain\":");
    json_escape(core.temporal_basis.domain.as_str(), out);
    let _ = write!(
        out,
        ",\"epoch_fence_required\":{}}}",
        core.temporal_basis.epoch_fence_required
    );

    let _ = write!(
        out,
        ",\"trigger\":{{\"lower_bound\":{},\"trigger_event_tag\":",
        core.trigger.lower_bound
    );
    json_escape(&core.trigger.trigger_event_tag, out);
    let _ = write!(
        out,
        ",\"upper_bound\":{},\"upper_inclusive\":{}}}}}",
        core.trigger.upper_bound, core.trigger.upper_inclusive
    );
}

/// Encodes a [`PortObligationCore`] as deterministic key-sorted canonical JSON.
pub fn encode_core_json(core: &PortObligationCore) -> String {
    let mut out = String::with_capacity(512);
    write_core_json(core, &mut out);
    out
}

/// Encodes a full [`PortObligationDescriptor`] as deterministic key-sorted canonical JSON,
/// binding `"schema_version"`, `"requirement_id"`, `"semantic_core"`, and `"annotations"`.
pub fn encode_descriptor_json(desc: &PortObligationDescriptor) -> String {
    let req_id = desc.requirement_id().to_hex();
    let mut out = String::with_capacity(768);
    out.push_str("{\"annotations\":{\"deployed_provider_name\":");
    match &desc.deployed_provider_name {
        None => out.push_str("null"),
        Some(p) => json_escape(p, &mut out),
    }
    out.push_str(",\"human_label\":");
    json_escape(&desc.human_label, &mut out);
    out.push_str(",\"source_map\":");
    match &desc.source_map {
        None => out.push_str("null"),
        Some(sm) => {
            out.push_str("{\"source_file\":");
            json_escape(&sm.source_file, &mut out);
            let _ = write!(
                out,
                ",\"span\":{{\"col\":{},\"len\":{},\"line\":{},\"offset\":{}}},\"spec_item\":",
                sm.span.col, sm.span.len, sm.span.line, sm.span.offset
            );
            json_escape(&sm.spec_item, &mut out);
            out.push('}');
        }
    }
    out.push_str("},\"requirement_id\":");
    json_escape(&req_id, &mut out);
    out.push_str(",\"schema_version\":");
    json_escape(OBLIGATION_SCHEMA_VERSION, &mut out);
    out.push_str(",\"semantic_core\":");
    write_core_json(&desc.core, &mut out);
    out.push('}');
    out
}

// ---------------------------------------------------------------------------
// Strict Zero-Dependency JSON Parser (no floats, no duplicate keys, bounded depth)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum JVal {
    Null,
    Bool(bool),
    U64(u64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

struct JsonParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_root(mut self) -> Result<JVal, ObligationCodecError> {
        self.skip_ws();
        let val = self.parse_value(0)?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(ObligationCodecError::JsonSyntax(format!(
                "trailing token at byte {}",
                self.pos
            )));
        }
        Ok(val)
    }

    fn parse_value(&mut self, depth: usize) -> Result<JVal, ObligationCodecError> {
        if depth > MAX_JSON_DEPTH {
            return Err(ObligationCodecError::JsonSyntax(
                "JSON nesting depth limit exceeded".to_string(),
            ));
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'"') => self.parse_string().map(JVal::Str),
            Some(b't') => self.parse_literal(b"true").map(|()| JVal::Bool(true)),
            Some(b'f') => self.parse_literal(b"false").map(|()| JVal::Bool(false)),
            Some(b'n') => self.parse_literal(b"null").map(|()| JVal::Null),
            Some(b'0'..=b'9') => self.parse_u64().map(JVal::U64),
            Some(b'-') => Err(ObligationCodecError::JsonSyntax(
                "negative numbers are forbidden in canonical obligation JSON".to_string(),
            )),
            Some(ch) => Err(ObligationCodecError::JsonSyntax(format!(
                "unexpected byte 0x{ch:02x} at {}",
                self.pos
            ))),
            None => Err(ObligationCodecError::JsonSyntax(
                "unexpected end of JSON input".to_string(),
            )),
        }
    }

    fn parse_literal(&mut self, lit: &[u8]) -> Result<(), ObligationCodecError> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(ObligationCodecError::JsonSyntax(format!(
                "invalid literal at byte {}",
                self.pos
            )))
        }
    }

    fn parse_u64(&mut self) -> Result<u64, ObligationCodecError> {
        let start = self.pos;
        if self.bytes[self.pos] == b'0' {
            self.pos += 1;
            if matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(ObligationCodecError::JsonSyntax(
                    "leading zeros forbidden in JSON integer".to_string(),
                ));
            }
        } else {
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(ObligationCodecError::JsonSyntax(
                "floating-point numbers are strictly forbidden in canonical obligation JSON"
                    .to_string(),
            ));
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| ObligationCodecError::JsonSyntax("invalid integer UTF-8".to_string()))?;
        s.parse::<u64>()
            .map_err(|_| ObligationCodecError::JsonSyntax(format!("u64 overflow: '{s}'")))
    }

    fn parse_hex4(&mut self) -> Result<u16, ObligationCodecError> {
        if self.pos + 4 > self.bytes.len() {
            return Err(ObligationCodecError::JsonSyntax(
                "truncated \\u escape".to_string(),
            ));
        }
        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| ObligationCodecError::JsonSyntax("invalid \\u escape".to_string()))?;
        self.pos += 4;
        u16::from_str_radix(hex, 16)
            .map_err(|_| ObligationCodecError::JsonSyntax(format!("invalid \\u{hex}")))
    }

    fn parse_string(&mut self) -> Result<String, ObligationCodecError> {
        if self.peek() != Some(b'"') {
            return Err(ObligationCodecError::JsonSyntax(
                "expected '\"'".to_string(),
            ));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self.peek().ok_or_else(|| {
                        ObligationCodecError::JsonSyntax("truncated escape sequence".to_string())
                    })?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            let ch = char::from_u32(u32::from(code)).ok_or_else(|| {
                                ObligationCodecError::JsonSyntax(format!(
                                    "unsupported surrogate \\u{code:04x}"
                                ))
                            })?;
                            out.push(ch);
                        }
                        other => {
                            return Err(ObligationCodecError::JsonSyntax(format!(
                                "invalid escape \\0x{other:02x}"
                            )));
                        }
                    }
                }
                0x00..=0x1f => {
                    return Err(ObligationCodecError::JsonSyntax(
                        "unescaped control character in JSON string".to_string(),
                    ));
                }
                0x20..=0x7f => {
                    out.push(b as char);
                    self.pos += 1;
                }
                _ => {
                    let ch = self
                        .src
                        .get(self.pos..)
                        .and_then(|rest| rest.chars().next())
                        .ok_or_else(|| {
                            ObligationCodecError::JsonSyntax("invalid UTF-8 in string".to_string())
                        })?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(ObligationCodecError::JsonSyntax(
            "unterminated JSON string".to_string(),
        ))
    }

    fn parse_array(&mut self, depth: usize) -> Result<JVal, ObligationCodecError> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JVal::Arr(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JVal::Arr(items));
                }
                _ => {
                    return Err(ObligationCodecError::JsonSyntax(format!(
                        "expected ',' or ']' at byte {}",
                        self.pos
                    )));
                }
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JVal, ObligationCodecError> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(ObligationCodecError::JsonSyntax(format!(
                    "expected ':' after key '{key}'"
                )));
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            if map.insert(key.clone(), val).is_some() {
                return Err(ObligationCodecError::JsonSchema(format!(
                    "duplicate JSON key '{key}'"
                )));
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JVal::Obj(map));
                }
                _ => {
                    return Err(ObligationCodecError::JsonSyntax(format!(
                        "expected ',' or '}}' at byte {}",
                        self.pos
                    )));
                }
            }
        }
    }
}

fn expect_obj<'a>(
    v: &'a JVal,
    ctx: &str,
) -> Result<&'a BTreeMap<String, JVal>, ObligationCodecError> {
    match v {
        JVal::Obj(m) => Ok(m),
        _ => Err(ObligationCodecError::JsonSchema(format!(
            "expected object for '{ctx}'"
        ))),
    }
}

fn check_allowed_keys(
    obj: &BTreeMap<String, JVal>,
    allowed: &[&str],
    ctx: &str,
) -> Result<(), ObligationCodecError> {
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(ObligationCodecError::JsonSchema(format!(
                "unknown field '{key}' in '{ctx}'"
            )));
        }
    }
    Ok(())
}

fn req_str<'a>(
    obj: &'a BTreeMap<String, JVal>,
    key: &str,
    ctx: &str,
) -> Result<&'a str, ObligationCodecError> {
    match obj.get(key) {
        Some(JVal::Str(s)) => Ok(s.as_str()),
        Some(_) => Err(ObligationCodecError::JsonSchema(format!(
            "field '{ctx}.{key}' must be a string"
        ))),
        None => Err(ObligationCodecError::JsonSchema(format!(
            "missing required field '{ctx}.{key}'"
        ))),
    }
}

fn req_opt_str(
    obj: &BTreeMap<String, JVal>,
    key: &str,
    ctx: &str,
) -> Result<Option<String>, ObligationCodecError> {
    match obj.get(key) {
        Some(JVal::Null) => Ok(None),
        Some(JVal::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(ObligationCodecError::JsonSchema(format!(
            "field '{ctx}.{key}' must be string or null"
        ))),
        None => Err(ObligationCodecError::JsonSchema(format!(
            "missing required field '{ctx}.{key}'"
        ))),
    }
}

fn req_bool(
    obj: &BTreeMap<String, JVal>,
    key: &str,
    ctx: &str,
) -> Result<bool, ObligationCodecError> {
    match obj.get(key) {
        Some(JVal::Bool(b)) => Ok(*b),
        Some(_) => Err(ObligationCodecError::JsonSchema(format!(
            "field '{ctx}.{key}' must be a boolean"
        ))),
        None => Err(ObligationCodecError::JsonSchema(format!(
            "missing required field '{ctx}.{key}'"
        ))),
    }
}

fn req_u64(
    obj: &BTreeMap<String, JVal>,
    key: &str,
    ctx: &str,
) -> Result<u64, ObligationCodecError> {
    match obj.get(key) {
        Some(JVal::U64(n)) => Ok(*n),
        Some(_) => Err(ObligationCodecError::JsonSchema(format!(
            "field '{ctx}.{key}' must be an unsigned integer"
        ))),
        None => Err(ObligationCodecError::JsonSchema(format!(
            "missing required field '{ctx}.{key}'"
        ))),
    }
}

fn req_opt_u64(
    obj: &BTreeMap<String, JVal>,
    key: &str,
    ctx: &str,
) -> Result<Option<u64>, ObligationCodecError> {
    match obj.get(key) {
        Some(JVal::Null) => Ok(None),
        Some(JVal::U64(n)) => Ok(Some(*n)),
        Some(_) => Err(ObligationCodecError::JsonSchema(format!(
            "field '{ctx}.{key}' must be an unsigned integer or null"
        ))),
        None => Err(ObligationCodecError::JsonSchema(format!(
            "missing required field '{ctx}.{key}'"
        ))),
    }
}

fn req_ident(
    obj: &BTreeMap<String, JVal>,
    key: &str,
    ctx: &str,
    field: &'static str,
) -> Result<String, ObligationCodecError> {
    let s = req_str(obj, key, ctx)?;
    if s.len() > MAX_OBLIGATION_IDENT_LEN {
        return Err(ObligationCodecError::LimitExceeded {
            field,
            limit: MAX_OBLIGATION_IDENT_LEN,
            found: s.len(),
        });
    }
    Ok(s.to_string())
}

fn parse_core_from_jval(val: &JVal) -> Result<PortObligationCore, ObligationCodecError> {
    let obj = expect_obj(val, "semantic_core")?;
    check_allowed_keys(
        obj,
        &[
            "direction",
            "failure_model",
            "predicate",
            "projection",
            "quantifier",
            "scope",
            "temporal_basis",
            "trigger",
        ],
        "semantic_core",
    )?;

    let direction = match req_str(obj, "direction", "semantic_core")? {
        "required_supplier" => PortDirection::RequiredSupplier,
        "guaranteed" => PortDirection::Guaranteed,
        "declared_external" => PortDirection::DeclaredExternal,
        other => {
            return Err(ObligationCodecError::JsonSchema(format!(
                "unknown direction '{other}'"
            )));
        }
    };

    let pred_obj = expect_obj(
        obj.get("predicate")
            .ok_or_else(|| ObligationCodecError::JsonSchema("missing predicate".to_string()))?,
        "predicate",
    )?;
    let predicate = match req_str(pred_obj, "kind", "predicate")? {
        "principal_authentic" => {
            check_allowed_keys(pred_obj, &["kind", "claim_tag"], "predicate")?;
            PredicateForm::PrincipalAuthentic {
                claim_tag: req_ident(pred_obj, "claim_tag", "predicate", "predicate.claim_tag")?,
            }
        }
        "ordered_persistent_flush" => {
            check_allowed_keys(
                pred_obj,
                &["kind", "write_tag", "flush_ack_tag"],
                "predicate",
            )?;
            PredicateForm::OrderedPersistentFlush {
                write_tag: req_ident(pred_obj, "write_tag", "predicate", "predicate.write_tag")?,
                flush_ack_tag: req_ident(
                    pred_obj,
                    "flush_ack_tag",
                    "predicate",
                    "predicate.flush_ack_tag",
                )?,
            }
        }
        "idempotent_dedup" => {
            check_allowed_keys(pred_obj, &["kind", "effect_tag", "commit_tag"], "predicate")?;
            PredicateForm::IdempotentDedup {
                effect_tag: req_ident(pred_obj, "effect_tag", "predicate", "predicate.effect_tag")?,
                commit_tag: req_ident(pred_obj, "commit_tag", "predicate", "predicate.commit_tag")?,
            }
        }
        "bounded_tick_progress" => {
            check_allowed_keys(pred_obj, &["kind", "arm_tag", "tick_tag"], "predicate")?;
            PredicateForm::BoundedTickProgress {
                arm_tag: req_ident(pred_obj, "arm_tag", "predicate", "predicate.arm_tag")?,
                tick_tag: req_ident(pred_obj, "tick_tag", "predicate", "predicate.tick_tag")?,
            }
        }
        "correlated_response" => {
            check_allowed_keys(pred_obj, &["kind", "req_tag", "resp_tag"], "predicate")?;
            PredicateForm::CorrelatedResponse {
                req_tag: req_ident(pred_obj, "req_tag", "predicate", "predicate.req_tag")?,
                resp_tag: req_ident(pred_obj, "resp_tag", "predicate", "predicate.resp_tag")?,
            }
        }
        "causal_order" => {
            check_allowed_keys(pred_obj, &["kind", "before_tag", "after_tag"], "predicate")?;
            PredicateForm::CausalOrder {
                before_tag: req_ident(pred_obj, "before_tag", "predicate", "predicate.before_tag")?,
                after_tag: req_ident(pred_obj, "after_tag", "predicate", "predicate.after_tag")?,
            }
        }
        "consumer_progress_self" => {
            check_allowed_keys(pred_obj, &["kind", "target_tag"], "predicate")?;
            PredicateForm::ConsumerProgressSelf {
                target_tag: req_ident(pred_obj, "target_tag", "predicate", "predicate.target_tag")?,
            }
        }
        "consumer_state_invariant_self" => {
            check_allowed_keys(pred_obj, &["kind", "invariant_name"], "predicate")?;
            PredicateForm::ConsumerStateInvariantSelf {
                invariant_name: req_ident(
                    pred_obj,
                    "invariant_name",
                    "predicate",
                    "predicate.invariant_name",
                )?,
            }
        }
        "consumer_self_success" => {
            check_allowed_keys(pred_obj, &["kind", "goal_name"], "predicate")?;
            PredicateForm::ConsumerSelfSuccess {
                goal_name: req_ident(pred_obj, "goal_name", "predicate", "predicate.goal_name")?,
            }
        }
        "discharge_non_vacuity" => {
            check_allowed_keys(pred_obj, &["kind", "spec_name"], "predicate")?;
            PredicateForm::DischargeNonVacuity {
                spec_name: req_ident(pred_obj, "spec_name", "predicate", "predicate.spec_name")?,
            }
        }
        "contradictory_false" => {
            check_allowed_keys(pred_obj, &["kind"], "predicate")?;
            PredicateForm::ContradictoryFalse
        }
        other => {
            return Err(ObligationCodecError::JsonSchema(format!(
                "unknown predicate kind '{other}'"
            )));
        }
    };

    let scope_obj = expect_obj(
        obj.get("scope")
            .ok_or_else(|| ObligationCodecError::JsonSchema("missing scope".to_string()))?,
        "scope",
    )?;
    check_allowed_keys(scope_obj, &["domain", "port_id", "scope_kind"], "scope")?;
    let sk_obj = expect_obj(
        scope_obj
            .get("scope_kind")
            .ok_or_else(|| ObligationCodecError::JsonSchema("missing scope_kind".to_string()))?,
        "scope.scope_kind",
    )?;
    let scope_kind = match req_str(sk_obj, "kind", "scope.scope_kind")? {
        "per_call" => {
            check_allowed_keys(sk_obj, &["kind"], "scope.scope_kind")?;
            ScopeKind::PerCall
        }
        "per_key" => {
            check_allowed_keys(sk_obj, &["kind", "key_space"], "scope.scope_kind")?;
            ScopeKind::PerKey {
                key_space: req_ident(
                    sk_obj,
                    "key_space",
                    "scope.scope_kind",
                    "scope.scope_kind.key_space",
                )?,
            }
        }
        "per_session" => {
            check_allowed_keys(sk_obj, &["kind"], "scope.scope_kind")?;
            ScopeKind::PerSession
        }
        "per_epoch" => {
            check_allowed_keys(sk_obj, &["kind"], "scope.scope_kind")?;
            ScopeKind::PerEpoch
        }
        "service_wide" => {
            check_allowed_keys(sk_obj, &["kind"], "scope.scope_kind")?;
            ScopeKind::ServiceWide
        }
        other => {
            return Err(ObligationCodecError::JsonSchema(format!(
                "unknown scope_kind '{other}'"
            )));
        }
    };
    let scope = PortScope {
        port_id: req_ident(scope_obj, "port_id", "scope", "scope.port_id")?,
        domain: req_ident(scope_obj, "domain", "scope", "scope.domain")?,
        scope_kind,
    };

    let q_obj = expect_obj(
        obj.get("quantifier")
            .ok_or_else(|| ObligationCodecError::JsonSchema("missing quantifier".to_string()))?,
        "quantifier",
    )?;
    let quantifier = match req_str(q_obj, "kind", "quantifier")? {
        "universal" => {
            check_allowed_keys(q_obj, &["kind"], "quantifier")?;
            QuantifierKind::Universal
        }
        "existential" => {
            check_allowed_keys(q_obj, &["kind"], "quantifier")?;
            QuantifierKind::Existential
        }
        "bounded_universal" => {
            check_allowed_keys(q_obj, &["kind", "bound"], "quantifier")?;
            QuantifierKind::BoundedUniversal {
                bound: req_u64(q_obj, "bound", "quantifier")?,
            }
        }
        "conditional_response" => {
            check_allowed_keys(q_obj, &["kind"], "quantifier")?;
            QuantifierKind::ConditionalResponse
        }
        "safety_always" => {
            check_allowed_keys(q_obj, &["kind"], "quantifier")?;
            QuantifierKind::SafetyAlways
        }
        other => {
            return Err(ObligationCodecError::JsonSchema(format!(
                "unknown quantifier kind '{other}'"
            )));
        }
    };

    let trig_obj = expect_obj(
        obj.get("trigger")
            .ok_or_else(|| ObligationCodecError::JsonSchema("missing trigger".to_string()))?,
        "trigger",
    )?;
    check_allowed_keys(
        trig_obj,
        &[
            "lower_bound",
            "trigger_event_tag",
            "upper_bound",
            "upper_inclusive",
        ],
        "trigger",
    )?;
    let trigger = TriggerDomain {
        trigger_event_tag: req_ident(
            trig_obj,
            "trigger_event_tag",
            "trigger",
            "trigger.trigger_event_tag",
        )?,
        lower_bound: req_u64(trig_obj, "lower_bound", "trigger")?,
        upper_bound: req_u64(trig_obj, "upper_bound", "trigger")?,
        upper_inclusive: req_bool(trig_obj, "upper_inclusive", "trigger")?,
    };

    let fm_obj = expect_obj(
        obj.get("failure_model")
            .ok_or_else(|| ObligationCodecError::JsonSchema("missing failure_model".to_string()))?,
        "failure_model",
    )?;
    check_allowed_keys(
        fm_obj,
        &[
            "clock_skew_ticks",
            "clock_stall_ticks",
            "crash_stop",
            "duplicate",
            "omission",
            "reorder",
        ],
        "failure_model",
    )?;
    let failure_model = FailureModel {
        crash_stop: req_bool(fm_obj, "crash_stop", "failure_model")?,
        omission: req_bool(fm_obj, "omission", "failure_model")?,
        duplicate: req_bool(fm_obj, "duplicate", "failure_model")?,
        reorder: req_bool(fm_obj, "reorder", "failure_model")?,
        clock_skew_ticks: req_opt_u64(fm_obj, "clock_skew_ticks", "failure_model")?,
        clock_stall_ticks: req_opt_u64(fm_obj, "clock_stall_ticks", "failure_model")?,
    };

    let tb_obj = expect_obj(
        obj.get("temporal_basis").ok_or_else(|| {
            ObligationCodecError::JsonSchema("missing temporal_basis".to_string())
        })?,
        "temporal_basis",
    )?;
    check_allowed_keys(
        tb_obj,
        &["deadline", "domain", "epoch_fence_required"],
        "temporal_basis",
    )?;
    let tb_domain = match req_str(tb_obj, "domain", "temporal_basis")? {
        "timeless" => TemporalDomain::Timeless,
        "logical_tick" => TemporalDomain::LogicalTick,
        "epoch_bound" => TemporalDomain::EpochBound,
        other => {
            return Err(ObligationCodecError::JsonSchema(format!(
                "unknown temporal_basis.domain '{other}'"
            )));
        }
    };
    let dl_obj = expect_obj(
        tb_obj.get("deadline").ok_or_else(|| {
            ObligationCodecError::JsonSchema("missing temporal_basis.deadline".to_string())
        })?,
        "temporal_basis.deadline",
    )?;
    let deadline = match req_str(dl_obj, "kind", "temporal_basis.deadline")? {
        "none" => {
            check_allowed_keys(dl_obj, &["kind"], "temporal_basis.deadline")?;
            DeadlineBound::None
        }
        "within" => {
            check_allowed_keys(
                dl_obj,
                &["inclusive", "kind", "ticks"],
                "temporal_basis.deadline",
            )?;
            DeadlineBound::Within {
                ticks: req_u64(dl_obj, "ticks", "temporal_basis.deadline")?,
                inclusive: req_bool(dl_obj, "inclusive", "temporal_basis.deadline")?,
            }
        }
        other => {
            return Err(ObligationCodecError::JsonSchema(format!(
                "unknown deadline kind '{other}'"
            )));
        }
    };
    let temporal_basis = TemporalBasis {
        domain: tb_domain,
        epoch_fence_required: req_bool(tb_obj, "epoch_fence_required", "temporal_basis")?,
        deadline,
    };

    let proj_obj = expect_obj(
        obj.get("projection")
            .ok_or_else(|| ObligationCodecError::JsonSchema("missing projection".to_string()))?,
        "projection",
    )?;
    check_allowed_keys(
        proj_obj,
        &[
            "correlation_key",
            "hides_private_state",
            "port_id",
            "preserves_order",
            "visible_event_tags",
        ],
        "projection",
    )?;
    let tags_arr = match proj_obj.get("visible_event_tags") {
        Some(JVal::Arr(a)) => a,
        _ => {
            return Err(ObligationCodecError::JsonSchema(
                "projection.visible_event_tags must be an array".to_string(),
            ));
        }
    };
    if tags_arr.len() > MAX_VISIBLE_TAGS {
        return Err(ObligationCodecError::LimitExceeded {
            field: "projection.visible_event_tags",
            limit: MAX_VISIBLE_TAGS,
            found: tags_arr.len(),
        });
    }
    let mut visible_event_tags = Vec::with_capacity(tags_arr.len());
    for item in tags_arr {
        match item {
            JVal::Str(s) => {
                if s.len() > MAX_OBLIGATION_IDENT_LEN {
                    return Err(ObligationCodecError::LimitExceeded {
                        field: "projection.visible_event_tags[]",
                        limit: MAX_OBLIGATION_IDENT_LEN,
                        found: s.len(),
                    });
                }
                if let Some(prev) = visible_event_tags.last()
                    && s <= prev
                {
                    return Err(ObligationCodecError::NonCanonicalOrder(
                        "projection.visible_event_tags",
                    ));
                }
                visible_event_tags.push(s.clone());
            }
            _ => {
                return Err(ObligationCodecError::JsonSchema(
                    "projection.visible_event_tags items must be strings".to_string(),
                ));
            }
        }
    }
    let projection = EventProjection {
        port_id: req_ident(proj_obj, "port_id", "projection", "projection.port_id")?,
        correlation_key: req_ident(
            proj_obj,
            "correlation_key",
            "projection",
            "projection.correlation_key",
        )?,
        visible_event_tags,
        preserves_order: req_bool(proj_obj, "preserves_order", "projection")?,
        hides_private_state: req_bool(proj_obj, "hides_private_state", "projection")?,
    };

    Ok(PortObligationCore {
        direction,
        predicate,
        scope,
        quantifier,
        trigger,
        failure_model,
        temporal_basis,
        projection,
    })
}

/// Strictly decodes canonical JSON into a [`PortObligationCore`].
pub fn decode_core_json(input: &str) -> Result<PortObligationCore, ObligationCodecError> {
    if input.len() > MAX_OBLIGATION_JSON_BYTES {
        return Err(ObligationCodecError::Oversize {
            limit: MAX_OBLIGATION_JSON_BYTES,
            found: input.len(),
        });
    }
    let val = JsonParser::new(input).parse_root()?;
    parse_core_from_jval(&val)
}

/// Strictly decodes canonical JSON into a [`PortObligationDescriptor`], verifying
/// `schema_version` and recomputing `requirement_id` against `semantic_core` (failing closed
/// on any tampered or mismatched `requirement_id`).
pub fn decode_descriptor_json(
    input: &str,
) -> Result<PortObligationDescriptor, ObligationCodecError> {
    if input.len() > MAX_OBLIGATION_JSON_BYTES {
        return Err(ObligationCodecError::Oversize {
            limit: MAX_OBLIGATION_JSON_BYTES,
            found: input.len(),
        });
    }
    let root = JsonParser::new(input).parse_root()?;
    let obj = expect_obj(&root, "obligation_descriptor")?;
    check_allowed_keys(
        obj,
        &[
            "annotations",
            "requirement_id",
            "schema_version",
            "semantic_core",
        ],
        "obligation_descriptor",
    )?;

    let schema_ver = req_str(obj, "schema_version", "obligation_descriptor")?;
    if schema_ver != OBLIGATION_SCHEMA_VERSION {
        return Err(ObligationCodecError::JsonSchema(format!(
            "unsupported schema_version '{schema_ver}' (expected '{OBLIGATION_SCHEMA_VERSION}')"
        )));
    }

    let claimed_req_id = req_str(obj, "requirement_id", "obligation_descriptor")?;
    let core_val = obj
        .get("semantic_core")
        .ok_or_else(|| ObligationCodecError::JsonSchema("missing semantic_core".to_string()))?;
    let core = parse_core_from_jval(core_val)?;

    let computed = core.requirement_id().to_hex();
    if claimed_req_id != computed {
        return Err(ObligationCodecError::RequirementIdMismatch {
            expected: computed,
            found: claimed_req_id.to_string(),
        });
    }

    let ann_obj = expect_obj(
        obj.get("annotations")
            .ok_or_else(|| ObligationCodecError::JsonSchema("missing annotations".to_string()))?,
        "annotations",
    )?;
    check_allowed_keys(
        ann_obj,
        &["deployed_provider_name", "human_label", "source_map"],
        "annotations",
    )?;
    let human_label = req_str(ann_obj, "human_label", "annotations")?.to_string();
    let deployed_provider_name = req_opt_str(ann_obj, "deployed_provider_name", "annotations")?;
    let source_map = match ann_obj.get("source_map") {
        Some(JVal::Null) => None,
        Some(sm_val) => {
            let sm_obj = expect_obj(sm_val, "annotations.source_map")?;
            check_allowed_keys(
                sm_obj,
                &["source_file", "span", "spec_item"],
                "annotations.source_map",
            )?;
            let span_obj = expect_obj(
                sm_obj.get("span").ok_or_else(|| {
                    ObligationCodecError::JsonSchema("missing source_map.span".to_string())
                })?,
                "annotations.source_map.span",
            )?;
            check_allowed_keys(
                span_obj,
                &["col", "len", "line", "offset"],
                "annotations.source_map.span",
            )?;
            let line = usize::try_from(req_u64(span_obj, "line", "span")?).map_err(|_| {
                ObligationCodecError::JsonSchema("span.line out of range".to_string())
            })?;
            let col = usize::try_from(req_u64(span_obj, "col", "span")?).map_err(|_| {
                ObligationCodecError::JsonSchema("span.col out of range".to_string())
            })?;
            let offset = usize::try_from(req_u64(span_obj, "offset", "span")?).map_err(|_| {
                ObligationCodecError::JsonSchema("span.offset out of range".to_string())
            })?;
            let len = usize::try_from(req_u64(span_obj, "len", "span")?).map_err(|_| {
                ObligationCodecError::JsonSchema("span.len out of range".to_string())
            })?;
            Some(ObligationSourceMap {
                source_file: req_str(sm_obj, "source_file", "source_map")?.to_string(),
                span: Span::new(line, col, offset, len),
                spec_item: req_str(sm_obj, "spec_item", "source_map")?.to_string(),
            })
        }
        None => {
            return Err(ObligationCodecError::JsonSchema(
                "missing annotations.source_map".to_string(),
            ));
        }
    };

    Ok(PortObligationDescriptor {
        core,
        human_label,
        deployed_provider_name,
        source_map,
    })
}
