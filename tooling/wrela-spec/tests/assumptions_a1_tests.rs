//! End-to-end tests for AU-A1: Canonical Port Obligation Descriptors, Semantic RequirementIds,
//! Projections, Wire Codecs (TLV & JSON), Controlled-English Rendering, Anti-Vacuity Validation,
//! and Pinned Interoperability Vectors (`cas_seed/assumptions/a1_vectors.json`).

use std::collections::BTreeSet;
use std::path::PathBuf;

use wrela_spec::assumptions::{
    DeadlineBound, EventActor, HistoryEvent, MAX_OBLIGATION_IDENT_LEN, OBLIGATION_SCHEMA_VERSION,
    OBLIGATION_TLV_MAGIC, ObligationCodecError, ObligationSourceMap, ObligationValidationError,
    PortDirection, PredicateForm, QuantifierKind, ScopeKind, TemporalDomain,
    buyer_authentication_obligation, canonical_a1_witnesses, decode_core_json, decode_core_tlv,
    decode_descriptor_json, encode_core_json, encode_core_tlv, encode_descriptor_json,
    receiver_deduplication_obligation, render_obligation_english, render_obligations_report,
    storage_flush_obligation, tick_advancement_obligation, tick_advancement_supplier_obligation,
    validate_obligation,
};
use wrela_spec::canonical::check_canonical_bytes;
use wrela_spec::{AuditZoom, Span};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tooling/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

#[test]
fn all_four_canonical_witnesses_validate_and_have_distinct_requirement_ids() {
    let witnesses = canonical_a1_witnesses();
    assert_eq!(witnesses.len(), 4);

    let mut ids = BTreeSet::new();
    for w in &witnesses {
        w.validate().unwrap_or_else(|e| {
            panic!("witness '{}' failed validation: {e}", w.core.scope.port_id)
        });
        let rid = w.requirement_id();
        assert!(
            ids.insert(rid),
            "duplicate RequirementId for witness '{}'",
            w.core.scope.port_id
        );
    }

    // Explicit direction distinction: buyer auth + tick advancement are DeclaredExternal;
    // storage flush + receiver dedup are RequiredSupplier.
    let buyer = buyer_authentication_obligation();
    let flush = storage_flush_obligation();
    let dedup = receiver_deduplication_obligation();
    let tick = tick_advancement_obligation();
    let tick_sup = tick_advancement_supplier_obligation();

    assert!(buyer.core.direction.is_declared_external());
    assert!(!buyer.core.direction.requires_checked_supplier());
    assert!(flush.core.direction.requires_checked_supplier());
    assert!(dedup.core.direction.requires_checked_supplier());
    assert!(tick.core.direction.is_declared_external());
    assert!(tick_sup.core.direction.requires_checked_supplier());
    tick_sup.validate().expect("tick supplier variant valid");

    // Switching DeclaredExternal <-> RequiredSupplier strictly changes RequirementId.
    assert_ne!(tick.requirement_id(), tick_sup.requirement_id());
    assert!(!tick.semantically_equivalent(&tick_sup));
}

#[test]
fn renaming_human_label_provider_and_source_map_preserves_requirement_id_and_unrelated_identities()
{
    let root = repo_root();
    let defaults = std::fs::read(root.join("wrela/defaults.wrela")).expect("read defaults.wrela");
    let worker_src =
        std::fs::read(root.join("specs/machines/rmq_pg_worker.wrela")).expect("read rmq_pg_worker");
    let lease_src =
        std::fs::read(root.join("specs/machines/lease_timer.wrela")).expect("read lease_timer");
    let worker_before =
        check_canonical_bytes(&worker_src, &defaults, &[]).expect("check rmq_pg_worker.wrela");
    let lease_before =
        check_canonical_bytes(&lease_src, &defaults, &[]).expect("check lease_timer.wrela");

    let witnesses = canonical_a1_witnesses();
    let baseline_ids: Vec<_> = witnesses.iter().map(|w| w.requirement_id()).collect();

    for (idx, w) in witnesses.iter().enumerate() {
        let relabeled = w.with_human_label("Completely rewritten prose label [PROVED] fake");
        let reprovided = w.with_deployed_provider(Some("alternate_cloud_provider_v99".to_string()));
        let unbound = w.with_deployed_provider(None);
        let relocated = w.with_source_map(Some(ObligationSourceMap {
            source_file: "specs/other/relocated.wrela".to_string(),
            span: Span::new(999, 12, 12345, 12456),
            spec_item: "other_item".to_string(),
        }));
        let all_changed = relabeled
            .with_deployed_provider(Some("third_party_vendor".to_string()))
            .with_source_map(None);

        for variant in [&relabeled, &reprovided, &unbound, &relocated, &all_changed] {
            assert_eq!(
                w.requirement_id(),
                variant.requirement_id(),
                "non-semantic edit changed RequirementId for witness #{idx}"
            );
            assert!(w.semantically_equivalent(variant));
            assert_eq!(
                render_obligation_english(w, AuditZoom::Summary),
                render_obligation_english(variant, AuditZoom::Summary),
                "Summary Controlled-English must ignore non-semantic label/provider/source edits"
            );
            variant.validate().expect("variant must remain valid");
        }
    }

    // Permuting visible_event_tags order leaves RequirementId unchanged (canonical set semantics).
    let mut permuted_flush = storage_flush_obligation();
    permuted_flush.core.projection.visible_event_tags.reverse();
    assert_eq!(
        storage_flush_obligation().requirement_id(),
        permuted_flush.requirement_id()
    );
    assert!(storage_flush_obligation().semantically_equivalent(&permuted_flush));

    // Unrelated obligation IDs and unrelated spec BehaviorId/DeployId are 100% preserved.
    let witnesses_after = canonical_a1_witnesses();
    let after_ids: Vec<_> = witnesses_after.iter().map(|w| w.requirement_id()).collect();
    assert_eq!(baseline_ids, after_ids);

    let worker_after =
        check_canonical_bytes(&worker_src, &defaults, &[]).expect("recheck rmq_pg_worker.wrela");
    let lease_after =
        check_canonical_bytes(&lease_src, &defaults, &[]).expect("recheck lease_timer.wrela");
    assert_eq!(worker_before.behavior_id, worker_after.behavior_id);
    assert_eq!(worker_before.deploy_id, worker_after.deploy_id);
    assert_eq!(lease_before.behavior_id, lease_after.behavior_id);
    assert_eq!(lease_before.deploy_id, lease_after.deploy_id);
}

#[test]
fn independent_semantic_mutations_produce_strictly_distinct_requirement_ids() {
    let buyer = buyer_authentication_obligation();
    let flush = storage_flush_obligation();
    let dedup = receiver_deduplication_obligation();
    let tick = tick_advancement_obligation();

    // 1. Mutate SCOPE independently (PerKey("msg_id") -> ServiceWide) on receiver dedup.
    let mut dedup_scope = dedup.clone();
    dedup_scope.core.scope.scope_kind = ScopeKind::ServiceWide;
    dedup_scope.validate().expect("scope-mutated witness valid");
    assert_ne!(dedup.requirement_id(), dedup_scope.requirement_id());
    assert!(!dedup.semantically_equivalent(&dedup_scope));

    // 2. Mutate CORRELATION KEY independently ("msg_id" -> "delivery_tag") on receiver dedup.
    let mut dedup_corr = dedup.clone();
    dedup_corr.core.projection.correlation_key = "delivery_tag".to_string();
    dedup_corr
        .validate()
        .expect("corr-key-mutated witness valid");
    assert_ne!(dedup.requirement_id(), dedup_corr.requirement_id());
    assert_ne!(dedup_scope.requirement_id(), dedup_corr.requirement_id());

    // 3. Mutate DEADLINE INCLUSIVITY independently (inclusive: true -> false) on tick advancement.
    let mut tick_excl = tick.clone();
    tick_excl.core.temporal_basis.deadline = DeadlineBound::Within {
        ticks: 5,
        inclusive: false,
    };
    tick_excl
        .validate()
        .expect("exclusive deadline <= 5 -> < 5 witness valid");
    assert_ne!(tick.requirement_id(), tick_excl.requirement_id());
    // Boundary behavior: elapsed == 5 satisfies inclusive, violates exclusive.
    assert!(tick.core.temporal_basis.deadline.is_satisfied_by(5));
    assert!(!tick_excl.core.temporal_basis.deadline.is_satisfied_by(5));
    assert!(tick_excl.core.temporal_basis.deadline.is_satisfied_by(4));

    // 4. Mutate FAILURE MODEL independently (crash_stop: true -> false) on storage flush.
    let mut flush_no_crash = flush.clone();
    flush_no_crash.core.failure_model.crash_stop = false;
    flush_no_crash
        .validate()
        .expect("failure-model-mutated witness valid");
    assert_ne!(flush.requirement_id(), flush_no_crash.requirement_id());

    // 5. Mutate EPOCH FENCING independently on tick advancement.
    let mut tick_unfence = tick.clone();
    tick_unfence.core.temporal_basis.epoch_fence_required = false;
    tick_unfence.validate().expect("un-fenced witness valid");
    assert_ne!(tick.requirement_id(), tick_unfence.requirement_id());

    // Unrelated witness RequirementIds remain untouched.
    assert_eq!(
        buyer.requirement_id(),
        buyer_authentication_obligation().requirement_id()
    );
    assert_eq!(
        flush.requirement_id(),
        storage_flush_obligation().requirement_id()
    );
}

#[test]
fn validator_rejects_self_supporting_unreachable_and_non_vacuity_cheats() {
    // 1. Self-assuming success (RequiredSupplier)
    let mut self_success = storage_flush_obligation();
    self_success.core.predicate = PredicateForm::ConsumerSelfSuccess {
        goal_name: "booking_always_succeeds".to_string(),
    };
    let err = validate_obligation(&self_success).unwrap_err();
    assert_eq!(err.error_code(), "self_supporting_self_success");
    assert!(matches!(
        err,
        ObligationValidationError::SelfSupportingSelfSuccess { .. }
    ));

    // 2. Self-assuming consumer progress (DeclaredExternal)
    let mut self_progress = tick_advancement_obligation();
    self_progress.core.predicate = PredicateForm::ConsumerProgressSelf {
        target_tag: "lease_armed".to_string(),
    };
    let err = validate_obligation(&self_progress).unwrap_err();
    assert_eq!(err.error_code(), "self_supporting_consumer_progress");

    // 3. Self-assuming consumer state invariant (RequiredSupplier)
    let mut self_inv = receiver_deduplication_obligation();
    self_inv.core.predicate = PredicateForm::ConsumerStateInvariantSelf {
        invariant_name: "committed_count_le_64".to_string(),
    };
    let err = validate_obligation(&self_inv).unwrap_err();
    assert_eq!(err.error_code(), "self_supporting_state_invariant");

    // 4. Assumption projection exposing private consumer state
    let mut expose_priv = buyer_authentication_obligation();
    expose_priv.core.projection.hides_private_state = false;
    let err = validate_obligation(&expose_priv).unwrap_err();
    assert_eq!(err.error_code(), "assumption_exposes_private_state");

    // 5. Unreachable input domain (inverted bounds: 100..=10)
    let mut inv_dom = buyer_authentication_obligation();
    inv_dom.core.trigger.lower_bound = 100;
    inv_dom.core.trigger.upper_bound = 10;
    inv_dom.core.trigger.upper_inclusive = true;
    let err = validate_obligation(&inv_dom).unwrap_err();
    assert_eq!(err.error_code(), "unreachable_input_domain");

    // 6. Unreachable input domain (empty half-open bounds: [64, 64))
    let mut empty_half_open = receiver_deduplication_obligation();
    empty_half_open.core.trigger.lower_bound = 64;
    empty_half_open.core.trigger.upper_bound = 64;
    empty_half_open.core.trigger.upper_inclusive = false;
    let err = validate_obligation(&empty_half_open).unwrap_err();
    assert_eq!(err.error_code(), "unreachable_input_domain");

    // 7. Non-vacuity discharge via assumption
    let mut vac_discharge = buyer_authentication_obligation();
    vac_discharge.core.predicate = PredicateForm::DischargeNonVacuity {
        spec_name: "booking_service".to_string(),
    };
    let err = validate_obligation(&vac_discharge).unwrap_err();
    assert_eq!(err.error_code(), "non_vacuity_discharge_forbidden");

    // 8. Contradictory False premise
    let mut false_prem = storage_flush_obligation();
    false_prem.core.predicate = PredicateForm::ContradictoryFalse;
    let err = validate_obligation(&false_prem).unwrap_err();
    assert_eq!(err.error_code(), "contradictory_premise_forbidden");

    // 9. Impossible tick deadlines (<= 0 and < 1 on BoundedTickProgress)
    let mut zero_inc = tick_advancement_obligation();
    zero_inc.core.temporal_basis.deadline = DeadlineBound::Within {
        ticks: 0,
        inclusive: true,
    };
    assert_eq!(
        validate_obligation(&zero_inc).unwrap_err().error_code(),
        "impossible_temporal_deadline"
    );

    let mut one_excl = tick_advancement_obligation();
    one_excl.core.temporal_basis.deadline = DeadlineBound::Within {
        ticks: 1,
        inclusive: false,
    };
    assert_eq!(
        validate_obligation(&one_excl).unwrap_err().error_code(),
        "impossible_temporal_deadline"
    );

    // 10. Timeless domain paired with a deadline window
    let mut bad_timeless = buyer_authentication_obligation();
    bad_timeless.core.temporal_basis.domain = TemporalDomain::Timeless;
    bad_timeless.core.temporal_basis.deadline = DeadlineBound::Within {
        ticks: 10,
        inclusive: true,
    };
    assert_eq!(
        validate_obligation(&bad_timeless).unwrap_err().error_code(),
        "impossible_temporal_deadline"
    );

    // 11. Vacuous zero-bound universal quantifier
    let mut zero_quant = buyer_authentication_obligation();
    zero_quant.core.quantifier = QuantifierKind::BoundedUniversal { bound: 0 };
    assert_eq!(
        validate_obligation(&zero_quant).unwrap_err().error_code(),
        "vacuous_quantifier"
    );

    // 12. Projection mismatch (wrong port_id or unobservable predicate tag)
    let mut wrong_port = storage_flush_obligation();
    wrong_port.core.projection.port_id = "other_port".to_string();
    assert_eq!(
        validate_obligation(&wrong_port).unwrap_err().error_code(),
        "projection_mismatch"
    );

    let mut hidden_tag = storage_flush_obligation();
    hidden_tag.core.projection.visible_event_tags = vec!["journal_write".to_string()];
    assert_eq!(
        validate_obligation(&hidden_tag).unwrap_err().error_code(),
        "projection_mismatch"
    );

    let mut dup_tags = storage_flush_obligation();
    dup_tags.core.projection.visible_event_tags = vec![
        "flush_complete".to_string(),
        "journal_write".to_string(),
        "journal_write".to_string(),
    ];
    assert_eq!(
        validate_obligation(&dup_tags).unwrap_err().error_code(),
        "projection_mismatch"
    );

    // 13. PrincipalAuthentic with zero-only domain [0, 0] admits no positive principal_id
    let mut zero_principal = buyer_authentication_obligation();
    zero_principal.core.trigger.lower_bound = 0;
    zero_principal.core.trigger.upper_bound = 0;
    zero_principal.core.trigger.upper_inclusive = true;
    assert_eq!(
        validate_obligation(&zero_principal)
            .unwrap_err()
            .error_code(),
        "unreachable_input_domain"
    );

    // 14. Probe R1: Equal-tag pairs on all two-tag predicates must be rejected!
    let mut eq_tick = tick_advancement_obligation();
    eq_tick.core.predicate = PredicateForm::BoundedTickProgress {
        arm_tag: "lease_armed".to_string(),
        tick_tag: "lease_armed".to_string(),
    };
    assert_eq!(
        validate_obligation(&eq_tick).unwrap_err().error_code(),
        "projection_mismatch"
    );

    let mut eq_flush = storage_flush_obligation();
    eq_flush.core.predicate = PredicateForm::OrderedPersistentFlush {
        write_tag: "journal_write".to_string(),
        flush_ack_tag: "journal_write".to_string(),
    };
    assert_eq!(
        validate_obligation(&eq_flush).unwrap_err().error_code(),
        "projection_mismatch"
    );

    let mut eq_dedup = receiver_deduplication_obligation();
    eq_dedup.core.predicate = PredicateForm::IdempotentDedup {
        effect_tag: "effect_dispatch".to_string(),
        commit_tag: "effect_dispatch".to_string(),
    };
    assert_eq!(
        validate_obligation(&eq_dedup).unwrap_err().error_code(),
        "projection_mismatch"
    );

    let mut eq_resp = storage_flush_obligation();
    eq_resp.core.predicate = PredicateForm::CorrelatedResponse {
        req_tag: "journal_write".to_string(),
        resp_tag: "journal_write".to_string(),
    };
    assert_eq!(
        validate_obligation(&eq_resp).unwrap_err().error_code(),
        "projection_mismatch"
    );

    let mut eq_causal = storage_flush_obligation();
    eq_causal.core.predicate = PredicateForm::CausalOrder {
        before_tag: "journal_write".to_string(),
        after_tag: "journal_write".to_string(),
    };
    assert_eq!(
        validate_obligation(&eq_causal).unwrap_err().error_code(),
        "projection_mismatch"
    );

    // 15. Probe R1b: Disconnected trigger_event_tag (present in visible_event_tags, but not matching predicate trigger)!
    let mut disconnected_trig = tick_advancement_obligation();
    disconnected_trig.core.trigger.trigger_event_tag = "unrelated_tag".to_string();
    disconnected_trig
        .core
        .projection
        .visible_event_tags
        .push("unrelated_tag".to_string());
    assert_eq!(
        validate_obligation(&disconnected_trig)
            .unwrap_err()
            .error_code(),
        "projection_mismatch"
    );

    // Also reject setting trigger_event_tag to the second/response tag instead of the initiating trigger tag.
    let mut swapped_trig = storage_flush_obligation();
    swapped_trig.core.trigger.trigger_event_tag = "flush_complete".to_string();
    assert_eq!(
        validate_obligation(&swapped_trig).unwrap_err().error_code(),
        "projection_mismatch"
    );

    // 16. Probe R2: TemporalDomain::Timeless with epoch_fence_required or clock skew/stall must be rejected!
    let mut timeless_fence = buyer_authentication_obligation();
    timeless_fence.core.temporal_basis.epoch_fence_required = true;
    assert_eq!(
        validate_obligation(&timeless_fence)
            .unwrap_err()
            .error_code(),
        "impossible_temporal_deadline"
    );

    let mut timeless_skew = buyer_authentication_obligation();
    timeless_skew.core.failure_model.clock_skew_ticks = Some(0);
    assert_eq!(
        validate_obligation(&timeless_skew)
            .unwrap_err()
            .error_code(),
        "impossible_temporal_deadline"
    );

    let mut timeless_stall = buyer_authentication_obligation();
    timeless_stall.core.failure_model.clock_stall_ticks = Some(1);
    assert_eq!(
        validate_obligation(&timeless_stall)
            .unwrap_err()
            .error_code(),
        "impossible_temporal_deadline"
    );

    // Note: a Guaranteed obligation CAN state a component guarantee over its own progress,
    // while still being forbidden from discharging non-vacuity or asserting False.
    let mut guaranteed_vac = buyer_authentication_obligation();
    guaranteed_vac.core.direction = PortDirection::Guaranteed;
    guaranteed_vac.core.predicate = PredicateForm::DischargeNonVacuity {
        spec_name: "svc".to_string(),
    };
    assert_eq!(
        validate_obligation(&guaranteed_vac)
            .unwrap_err()
            .error_code(),
        "non_vacuity_discharge_forbidden"
    );
}

#[test]
fn canonical_tlv_and_json_roundtrip_and_fail_closed_rejections() {
    for w in canonical_a1_witnesses() {
        // TLV round-trip
        let tlv = encode_core_tlv(&w.core);
        assert!(tlv.starts_with(OBLIGATION_TLV_MAGIC));
        let decoded_core = decode_core_tlv(&tlv).expect("decode_core_tlv");
        assert_eq!(w.core.canonicalized(), decoded_core);
        assert_eq!(w.requirement_id(), decoded_core.requirement_id());

        // Core JSON round-trip
        let core_json = encode_core_json(&w.core);
        let decoded_core_json = decode_core_json(&core_json).expect("decode_core_json");
        assert_eq!(w.core.canonicalized(), decoded_core_json);

        // Full Descriptor JSON round-trip
        let desc_json = encode_descriptor_json(&w);
        assert!(desc_json.contains(OBLIGATION_SCHEMA_VERSION));
        let decoded_desc = decode_descriptor_json(&desc_json).expect("decode_descriptor_json");
        assert_eq!(w.core.canonicalized(), decoded_desc.core);
        assert_eq!(w.human_label, decoded_desc.human_label);
        assert_eq!(
            w.deployed_provider_name,
            decoded_desc.deployed_provider_name
        );
        assert_eq!(w.source_map, decoded_desc.source_map);
        assert_eq!(w.requirement_id(), decoded_desc.requirement_id());
    }

    // Fail-closed TLV rejections
    let valid_tlv = encode_core_tlv(&storage_flush_obligation().core);

    let mut bad_magic = valid_tlv.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(
        decode_core_tlv(&bad_magic),
        Err(ObligationCodecError::InvalidMagic)
    );

    let mut bad_ver = valid_tlv.clone();
    bad_ver[15] = 2;
    assert_eq!(
        decode_core_tlv(&bad_ver),
        Err(ObligationCodecError::UnsupportedVersion(2))
    );

    let mut trailing = valid_tlv.clone();
    trailing.push(0x00);
    assert_eq!(
        decode_core_tlv(&trailing),
        Err(ObligationCodecError::TrailingBytes(1))
    );

    let truncated = &valid_tlv[..valid_tlv.len() - 1];
    assert_eq!(
        decode_core_tlv(truncated),
        Err(ObligationCodecError::UnexpectedEof)
    );

    // Invalid bool byte in TLV (last byte is hides_private_state)
    let mut bad_bool = valid_tlv.clone();
    let last_idx = bad_bool.len() - 1;
    bad_bool[last_idx] = 0x02;
    assert_eq!(
        decode_core_tlv(&bad_bool),
        Err(ObligationCodecError::InvalidBool {
            field: "projection.hides_private_state",
            byte: 0x02,
        })
    );

    // Non-canonical unsorted visible_event_tags order in TLV must be rejected!
    let mut unsorted_tlv = valid_tlv.clone();
    let flush_pos = unsorted_tlv
        .windows(b"flush_complete".len())
        .rposition(|w| w == b"flush_complete")
        .expect("locate flush_complete in projection tags");
    // Swap "flush_complete" (14B) and "journal_write" (13B) with their u64 lengths.
    let len_start = flush_pos - 8;
    let tail_start = flush_pos + b"flush_complete".len() + 8 + b"journal_write".len();
    let mut rebuilt = unsorted_tlv[..len_start].to_vec();
    rebuilt.extend_from_slice(&(b"journal_write".len() as u64).to_be_bytes());
    rebuilt.extend_from_slice(b"journal_write");
    rebuilt.extend_from_slice(&(b"flush_complete".len() as u64).to_be_bytes());
    rebuilt.extend_from_slice(b"flush_complete");
    rebuilt.extend_from_slice(&unsorted_tlv[tail_start..]);
    unsorted_tlv = rebuilt;
    assert_eq!(
        decode_core_tlv(&unsorted_tlv),
        Err(ObligationCodecError::NonCanonicalOrder(
            "projection.visible_event_tags"
        ))
    );

    // Fail-closed JSON rejections: tampered requirement_id, float number, duplicate key, unknown key
    let desc_json = encode_descriptor_json(&tick_advancement_obligation());
    let tampered = desc_json.replace(
        &tick_advancement_obligation().requirement_id().to_hex(),
        &"0".repeat(64),
    );
    assert!(matches!(
        decode_descriptor_json(&tampered),
        Err(ObligationCodecError::RequirementIdMismatch { .. })
    ));

    let float_json = desc_json.replace("\"ticks\":5", "\"ticks\":5.5");
    assert!(matches!(
        decode_descriptor_json(&float_json),
        Err(ObligationCodecError::JsonSyntax(_))
    ));

    let dup_key = desc_json.replacen(
        "\"schema_version\":\"wrela.obligation.v1\"",
        "\"schema_version\":\"wrela.obligation.v1\",\"schema_version\":\"wrela.obligation.v1\"",
        1,
    );
    assert!(matches!(
        decode_descriptor_json(&dup_key),
        Err(ObligationCodecError::JsonSchema(_))
    ));

    let extra_key = desc_json.replacen(
        "\"schema_version\":\"wrela.obligation.v1\"",
        "\"schema_version\":\"wrela.obligation.v1\",\"rogue_field\":1",
        1,
    );
    assert!(matches!(
        decode_descriptor_json(&extra_key),
        Err(ObligationCodecError::JsonSchema(_))
    ));

    // Probe R3a: JSON decode MUST enforce MAX_OBLIGATION_IDENT_LEN on every canonical identifier!
    let overlong = "a".repeat(MAX_OBLIGATION_IDENT_LEN + 1);
    let buyer_core_json = encode_core_json(&buyer_authentication_obligation().core);
    let overlong_port = buyer_core_json.replacen(
        "\"port_id\":\"buyer_auth\"",
        &format!("\"port_id\":\"{overlong}\""),
        1,
    );
    assert_eq!(
        decode_core_json(&overlong_port),
        Err(ObligationCodecError::LimitExceeded {
            field: "projection.port_id",
            limit: MAX_OBLIGATION_IDENT_LEN,
            found: MAX_OBLIGATION_IDENT_LEN + 1,
        })
    );

    let overlong_claim = buyer_core_json.replacen(
        "\"claim_tag\":\"buyer_auth_present\"",
        &format!("\"claim_tag\":\"{overlong}\""),
        1,
    );
    assert_eq!(
        decode_core_json(&overlong_claim),
        Err(ObligationCodecError::LimitExceeded {
            field: "predicate.claim_tag",
            limit: MAX_OBLIGATION_IDENT_LEN,
            found: MAX_OBLIGATION_IDENT_LEN + 1,
        })
    );

    let overlong_vis = buyer_core_json.replacen(
        "\"visible_event_tags\":[\"buyer_auth_present\"]",
        &format!("\"visible_event_tags\":[\"{overlong}\"]"),
        1,
    );
    assert_eq!(
        decode_core_json(&overlong_vis),
        Err(ObligationCodecError::LimitExceeded {
            field: "projection.visible_event_tags[]",
            limit: MAX_OBLIGATION_IDENT_LEN,
            found: MAX_OBLIGATION_IDENT_LEN + 1,
        })
    );

    // Probe R3b: JSON decode MUST enforce strict sorted-unique visible_event_tags (matching TLV)!
    let flush_core_json = encode_core_json(&storage_flush_obligation().core);
    let unsorted_tags_json = flush_core_json.replace(
        "\"visible_event_tags\":[\"flush_complete\",\"journal_write\"]",
        "\"visible_event_tags\":[\"journal_write\",\"flush_complete\"]",
    );
    assert_eq!(
        decode_core_json(&unsorted_tags_json),
        Err(ObligationCodecError::NonCanonicalOrder(
            "projection.visible_event_tags"
        ))
    );

    let dup_tags_json = flush_core_json.replace(
        "\"visible_event_tags\":[\"flush_complete\",\"journal_write\"]",
        "\"visible_event_tags\":[\"flush_complete\",\"flush_complete\"]",
    );
    assert_eq!(
        decode_core_json(&dup_tags_json),
        Err(ObligationCodecError::NonCanonicalOrder(
            "projection.visible_event_tags"
        ))
    );

    // Probe R5: Large multi-byte UTF-8 JSON string decodes cleanly in O(N) time.
    let big_utf8_label = "café-🚀-".repeat(4000);
    let big_desc = buyer_authentication_obligation().with_human_label(big_utf8_label.clone());
    let big_json = encode_descriptor_json(&big_desc);
    let decoded_big = decode_descriptor_json(&big_json).expect("decode large UTF-8 JSON");
    assert_eq!(decoded_big.human_label, big_utf8_label);
    assert_eq!(
        decoded_big.requirement_id(),
        buyer_authentication_obligation().requirement_id()
    );
}

#[test]
fn zoomable_controlled_english_badges_and_injection_resistance() {
    let buyer = buyer_authentication_obligation();
    let flush = storage_flush_obligation();
    let mut guaranteed = storage_flush_obligation();
    guaranteed.core.direction = PortDirection::Guaranteed;

    let buyer_sum = buyer.render_english(AuditZoom::Summary);
    let flush_sum = flush.render_english(AuditZoom::Summary);
    let guar_sum = guaranteed.render_english(AuditZoom::Summary);

    assert!(buyer_sum.starts_with("[DECLARED EXTERNAL]"));
    assert!(flush_sum.starts_with("[REQUIRED SUPPLIER]"));
    assert!(guar_sum.starts_with("[GUARANTEED]"));

    // Untrusted human_label containing newlines and fake `[GUARANTEED]` badge cannot spoof lines!
    let injected = buyer.with_human_label("innocent\n[GUARANTEED] fake proof line");
    assert_eq!(
        buyer.render_english(AuditZoom::Summary),
        injected.render_english(AuditZoom::Summary)
    );
    let full = injected.render_english(AuditZoom::Full);
    assert!(full.contains("Annotations (non-semantic; excluded from RequirementId):"));
    assert!(full.contains("\\n[GUARANTEED] fake proof line"));
    assert!(
        !full.lines().any(|ln| ln.starts_with("[GUARANTEED]")),
        "label injection must never create a top-level [GUARANTEED] audit line"
    );

    // Probe R4: Every core string field must also escape newlines/control chars so an unvalidated
    // or crafted descriptor can NEVER spoof a `[GUARANTEED]` badge line in Summary or Full output!
    let mut core_injected = storage_flush_obligation();
    core_injected.core.scope.port_id = "port\n[GUARANTEED] spoofed_port".to_string();
    core_injected.core.scope.domain = "dom\n[GUARANTEED] spoofed_dom".to_string();
    core_injected.core.scope.scope_kind = ScopeKind::PerKey {
        key_space: "k)\n[GUARANTEED] spoofed_key".to_string(),
    };
    core_injected.core.projection.port_id = "pproj\n[GUARANTEED] spoofed_proj".to_string();
    core_injected.core.projection.correlation_key = "ck\n[GUARANTEED] spoofed_ck".to_string();
    core_injected.core.trigger.trigger_event_tag = "trig\n[GUARANTEED] spoofed_trig".to_string();
    core_injected.core.projection.visible_event_tags = vec![
        "vis1\n[GUARANTEED] spoofed_vis".to_string(),
        "vis2\r[GUARANTEED] spoofed_cr".to_string(),
    ];
    core_injected.core.predicate = PredicateForm::OrderedPersistentFlush {
        write_tag: "wr\n[GUARANTEED] spoofed_wr".to_string(),
        flush_ack_tag: "ack\n[GUARANTEED] spoofed_ack".to_string(),
    };
    let sum_inj = core_injected.render_english(AuditZoom::Summary);
    let full_inj = core_injected.render_english(AuditZoom::Full);
    assert_eq!(
        sum_inj.lines().count(),
        1,
        "Summary rendering must remain single-line even with embedded newlines"
    );
    assert!(
        !sum_inj.lines().any(|ln| ln.starts_with("[GUARANTEED]")),
        "core field injection spoofed [GUARANTEED] in Summary"
    );
    assert!(
        !full_inj.lines().any(|ln| ln.starts_with("[GUARANTEED]")),
        "core field injection spoofed [GUARANTEED] in Full"
    );
    assert!(full_inj.contains("\\n[GUARANTEED] spoofed_port"));
    assert!(full_inj.contains("\\n[GUARANTEED] spoofed_key"));
    assert!(full_inj.contains("\\n[GUARANTEED] spoofed_ck"));
    assert!(full_inj.contains("\\n[GUARANTEED] spoofed_trig"));
    assert!(full_inj.contains("\\n[GUARANTEED] spoofed_vis"));
    assert!(full_inj.contains("\\n[GUARANTEED] spoofed_ack"));

    // Unbound deployed_provider_name renders unquoted `<unbound>`, distinct from literal `"<unbound>"`.
    let unbound_full = buyer
        .with_deployed_provider(None)
        .render_english(AuditZoom::Full);
    let literal_unbound_full = buyer
        .with_deployed_provider(Some("<unbound>".to_string()))
        .render_english(AuditZoom::Full);
    assert!(unbound_full.contains("    deployed_provider: <unbound>\n"));
    assert!(literal_unbound_full.contains("    deployed_provider: \"<unbound>\"\n"));

    let report_sum = render_obligations_report(&canonical_a1_witnesses(), AuditZoom::Summary);
    let report_full = render_obligations_report(&canonical_a1_witnesses(), AuditZoom::Full);
    assert!(report_sum.contains("Zoom Level 0"));
    assert!(report_full.contains("Zoom Level 1"));
    assert!(report_sum.contains("[DECLARED EXTERNAL]"));
    assert!(report_sum.contains("[REQUIRED SUPPLIER]"));
}

#[test]
fn event_projection_filters_by_port_key_tags_and_hides_consumer_success() {
    let flush = storage_flush_obligation();
    let proj = &flush.core.projection;

    let history = vec![
        HistoryEvent {
            actor: EventActor::Consumer,
            port_id: "storage_journal".to_string(),
            event_tag: "journal_write".to_string(),
            correlation_key: "tx_id".to_string(),
            correlation_val: 10,
            epoch: 1,
            tick: 1,
            payload_digest: 2001,
            is_consumer_success: false,
        },
        // Consumer internal success event — MUST be erased by hides_private_state = true!
        HistoryEvent {
            actor: EventActor::Consumer,
            port_id: "storage_journal".to_string(),
            event_tag: "journal_write".to_string(),
            correlation_key: "tx_id".to_string(),
            correlation_val: 10,
            epoch: 1,
            tick: 2,
            payload_digest: 9999,
            is_consumer_success: true,
        },
        // Wrong correlation key — MUST be filtered out!
        HistoryEvent {
            actor: EventActor::Supplier,
            port_id: "storage_journal".to_string(),
            event_tag: "flush_complete".to_string(),
            correlation_key: "wrong_key".to_string(),
            correlation_val: 10,
            epoch: 1,
            tick: 2,
            payload_digest: 2001,
            is_consumer_success: false,
        },
        HistoryEvent {
            actor: EventActor::Supplier,
            port_id: "storage_journal".to_string(),
            event_tag: "flush_complete".to_string(),
            correlation_key: "tx_id".to_string(),
            correlation_val: 10,
            epoch: 1,
            tick: 3,
            payload_digest: 2001,
            is_consumer_success: false,
        },
    ];

    let projected = proj.project(&history);
    assert_eq!(projected.len(), 2);
    assert_eq!(projected[0].event_tag, "journal_write");
    assert_eq!(projected[1].event_tag, "flush_complete");
    assert_eq!(projected[0].correlation_val, 10);
    assert_eq!(projected[1].correlation_val, 10);
}

#[test]
fn pinned_a1_vectors_json_matches_live_descriptors_and_requirement_ids() {
    let path = repo_root().join("cas_seed/assumptions/a1_vectors.json");
    let raw = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));

    // Verify every canonical witness's live RequirementId and canonical TLV hex appear pinned
    // in cas_seed/assumptions/a1_vectors.json, and every serialized descriptor JSON round-trips.
    let expected_witnesses = [
        ("buyer_authentication", buyer_authentication_obligation()),
        ("storage_flush", storage_flush_obligation()),
        (
            "receiver_deduplication",
            receiver_deduplication_obligation(),
        ),
        ("tick_advancement", tick_advancement_obligation()),
        (
            "tick_advancement_supplier",
            tick_advancement_supplier_obligation(),
        ),
    ];

    for (name, desc) in &expected_witnesses {
        let rid_hex = desc.requirement_id().to_hex();
        let tlv = encode_core_tlv(&desc.core);
        let tlv_hex = bytes_to_hex(&tlv);
        let tlv_len = tlv.len();
        assert!(
            raw.contains(&format!("\"id\": \"{name}\"")),
            "a1_vectors.json missing witness id '{name}'"
        );
        assert!(
            raw.contains(&format!("\"requirement_id\": \"{rid_hex}\"")),
            "a1_vectors.json missing pinned requirement_id {rid_hex} for '{name}'"
        );
        assert!(
            raw.contains(&format!("\"canonical_tlv_hex\": \"{tlv_hex}\"")),
            "a1_vectors.json missing pinned canonical_tlv_hex for '{name}'"
        );
        assert!(
            raw.contains(&format!("\"canonical_tlv_bytes\": {tlv_len}")),
            "a1_vectors.json missing pinned canonical_tlv_bytes {tlv_len} for '{name}'"
        );
        // Verify descriptor JSON round-trip matches pinned requirement_id
        let json_wire = encode_descriptor_json(desc);
        let decoded = decode_descriptor_json(&json_wire).expect("roundtrip pinned descriptor");
        assert_eq!(decoded.requirement_id().to_hex(), rid_hex);
    }

    // Live-decode every `"descriptor": { ... }` block directly from cas_seed/assumptions/a1_vectors.json
    let descriptors = extract_json_objects_after_key(&raw, "\"descriptor\":");
    assert_eq!(
        descriptors.len(),
        expected_witnesses.len(),
        "expected {} embedded descriptor objects in a1_vectors.json",
        expected_witnesses.len()
    );
    for (idx, ((name, expected_desc), raw_obj)) in expected_witnesses
        .iter()
        .zip(descriptors.iter())
        .enumerate()
    {
        let parsed = decode_descriptor_json(raw_obj).unwrap_or_else(|e| {
            panic!("a1_vectors.json descriptor #{idx} ('{name}') failed strict JSON decode: {e}")
        });
        parsed.validate().unwrap_or_else(|e| {
            panic!("a1_vectors.json descriptor #{idx} ('{name}') failed validation: {e}")
        });
        assert_eq!(parsed.requirement_id(), expected_desc.requirement_id());
        assert_eq!(parsed.core, expected_desc.core.canonicalized());
        assert_eq!(parsed.human_label, expected_desc.human_label);
        assert_eq!(
            parsed.deployed_provider_name,
            expected_desc.deployed_provider_name
        );
        assert_eq!(parsed.source_map, expected_desc.source_map);
    }

    // Verify mutated requirement IDs are also pinned and distinct from their bases.
    let mut dedup_scope = receiver_deduplication_obligation();
    dedup_scope.core.scope.scope_kind = ScopeKind::ServiceWide;
    let mut dedup_corr = receiver_deduplication_obligation();
    dedup_corr.core.projection.correlation_key = "delivery_tag".to_string();
    let mut tick_excl = tick_advancement_obligation();
    tick_excl.core.temporal_basis.deadline = DeadlineBound::Within {
        ticks: 5,
        inclusive: false,
    };
    let mut flush_no_crash = storage_flush_obligation();
    flush_no_crash.core.failure_model.crash_stop = false;

    let tick_supplier = tick_advancement_supplier_obligation();

    for (mut_name, base, mutated) in [
        (
            "mutate_scope_receiver_dedup",
            receiver_deduplication_obligation(),
            dedup_scope,
        ),
        (
            "mutate_correlation_key_receiver_dedup",
            receiver_deduplication_obligation(),
            dedup_corr,
        ),
        (
            "mutate_deadline_inclusivity_tick_advancement",
            tick_advancement_obligation(),
            tick_excl,
        ),
        (
            "mutate_failure_model_storage_flush",
            storage_flush_obligation(),
            flush_no_crash,
        ),
        (
            "mutate_direction_tick_advancement",
            tick_advancement_obligation(),
            tick_supplier,
        ),
    ] {
        let base_rid = base.requirement_id().to_hex();
        let mut_rid = mutated.requirement_id().to_hex();
        let mut_tlv_len = encode_core_tlv(&mutated.core).len();
        assert_ne!(
            base_rid, mut_rid,
            "mutation '{mut_name}' failed to alter RequirementId"
        );
        assert!(
            raw.contains(&format!("\"id\": \"{mut_name}\"")),
            "a1_vectors.json missing mutation vector '{mut_name}'"
        );
        assert!(
            raw.contains(&format!("\"base_requirement_id\": \"{base_rid}\"")),
            "a1_vectors.json missing pinned base_requirement_id {base_rid} for '{mut_name}'"
        );
        assert!(
            raw.contains(&format!("\"mutated_requirement_id\": \"{mut_rid}\"")),
            "a1_vectors.json missing pinned mutated_requirement_id {mut_rid} for '{mut_name}'"
        );
        assert!(
            raw.contains(&format!("\"mutated_tlv_bytes\": {mut_tlv_len}")),
            "a1_vectors.json missing pinned mutated_tlv_bytes {mut_tlv_len} for '{mut_name}'"
        );
    }
}

fn extract_json_objects_after_key<'a>(src: &'a str, key: &str) -> Vec<&'a str> {
    let mut out = Vec::new();
    let mut search_from = 0usize;
    let bytes = src.as_bytes();
    while let Some(rel) = src[search_from..].find(key) {
        let mut pos = search_from + rel + key.len();
        while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
            pos += 1;
        }
        assert_eq!(bytes[pos], b'{', "expected '{{' after {key}");
        let start = pos;
        let mut depth = 0usize;
        let mut in_str = false;
        let mut escaped = false;
        while pos < bytes.len() {
            let b = bytes[pos];
            if in_str {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    in_str = false;
                }
            } else {
                match b {
                    b'"' => in_str = true,
                    b'{' => depth += 1,
                    b'}' => {
                        depth -= 1;
                        if depth == 0 {
                            out.push(&src[start..=pos]);
                            pos += 1;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            pos += 1;
        }
        search_from = pos;
    }
    out
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}
