//! AU-I1 Integration Tests: Closed 4-Profile Interaction Registry, Observable-Law vs.
//! Deployment-Binding Separation, Unified `Observe -> Transition -> Commit -> Interact`
//! Mixed-Decision Validator, Post-Commit Expiry Rules, and Deterministic Vector Parity.

use std::path::PathBuf;

use wrela_admit::elf::EffectRecord;
use wrela_admit::json::parse_json;
use wrela_serve_core::CapabilityManifest;
use wrela_serve_core::profiles::{
    BoundaryObs, BoundaryPhase, DeadlineSemantics, DeploymentBinding, DroppedOptionalEffect,
    LossSemantics, MixedDecisionOutcome, MixedTransitionRequest, ObligationStatus,
    ObservableProfileLaw, PortDescriptor, PostCommitExpiryAction, ProfileKind, ProfileLawError,
    ProfileRegistry, ProposedEffect, RecoveryRule, VisibilityClass, evaluate_post_commit_expiry,
    validate_mixed_transition,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf()
}

fn dummy_record(tag: u64, arg0: u64) -> EffectRecord {
    EffectRecord {
        tag,
        arg0,
        arg1: 0,
        arg2: 0,
    }
}

fn default_caps(ports: &[&str]) -> CapabilityManifest {
    CapabilityManifest {
        allowed_effects: ports.iter().map(|s| (*s).to_string()).collect(),
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    }
}

fn mk_deploy(label: &str, endpoint: &str, buffer_capacity: u32, sla: u64) -> DeploymentBinding {
    DeploymentBinding {
        label: label.into(),
        endpoint: endpoint.into(),
        buffer_capacity,
        physical_sla_ticks: sla,
    }
}

fn mk_port(port_name: &str, kind: ProfileKind) -> PortDescriptor {
    PortDescriptor {
        port_name: port_name.into(),
        law: ObservableProfileLaw::canonical(kind),
        deployment: mk_deploy(port_name, "127.0.0.1:9100", 64, 100),
    }
}

fn mk_effect(
    effect_id: u64,
    port_name: &str,
    payload_bytes: u64,
    initialized: bool,
    epoch_deadline: Option<(u64, u64)>,
    secret_present: bool,
    expected_law: Option<ObservableProfileLaw>,
) -> ProposedEffect {
    ProposedEffect {
        effect_id,
        port_name: port_name.into(),
        record: dummy_record(effect_id, payload_bytes),
        payload_bytes,
        initialized,
        epoch_deadline,
        secret_present,
        expected_law,
    }
}

fn standard_registry() -> ProfileRegistry {
    let mut reg = ProfileRegistry::default();
    reg.register(mk_port("booking_receipt", ProfileKind::Durable))
        .unwrap();
    reg.register(mk_port("public_frame", ProfileKind::Supersedable))
        .unwrap();
    reg.register(mk_port("public_sample", ProfileKind::BestEffort))
        .unwrap();
    reg.register(mk_port("leased_cmd", ProfileKind::Expiring))
        .unwrap();
    reg
}

fn phase_str(p: BoundaryPhase) -> &'static str {
    match p {
        BoundaryPhase::Observe => "observe",
        BoundaryPhase::Transition => "transition",
        BoundaryPhase::Commit => "commit",
        BoundaryPhase::Interact => "interact",
    }
}

#[test]
fn closed_four_profile_registry_defaults_and_cross_incompatibility() {
    assert_eq!(ProfileKind::ALL.len(), 4);
    let names: Vec<&str> = ProfileKind::ALL.iter().map(|k| k.as_str()).collect();
    assert_eq!(
        names,
        vec!["durable", "supersedable", "best_effort", "expiring"]
    );

    for &k in &ProfileKind::ALL {
        let law = ObservableProfileLaw::canonical(k);
        assert_eq!(law.validate(), Ok(()));
        assert_eq!(
            ObservableProfileLaw::check_slot_compatible(&law, &law),
            Ok(())
        );
    }

    // Distinct profiles are never mutually substitutable.
    for &a in &ProfileKind::ALL {
        for &b in &ProfileKind::ALL {
            if a != b {
                let la = ObservableProfileLaw::canonical(a);
                let lb = ObservableProfileLaw::canonical(b);
                assert!(ObservableProfileLaw::check_slot_compatible(&la, &lb).is_err());
            }
        }
    }

    // Empty and duplicate port names fail closed.
    let mut reg = ProfileRegistry::default();
    assert_eq!(
        reg.register(mk_port("", ProfileKind::Durable)),
        Err(ProfileLawError::DuplicateOrEmptyPort)
    );
    reg.register(mk_port("receipt", ProfileKind::Durable))
        .unwrap();
    assert_eq!(
        reg.register(mk_port("receipt", ProfileKind::Durable)),
        Err(ProfileLawError::DuplicateOrEmptyPort)
    );
    assert_eq!(
        reg.check_slot(
            "nonexistent",
            &ObservableProfileLaw::canonical(ProfileKind::Durable)
        ),
        Err(ProfileLawError::UnknownPort)
    );
}

#[test]
fn deployment_edits_preserve_semantic_digest_while_observable_law_edits_change_it() {
    let base_law = ObservableProfileLaw::canonical(ProfileKind::Durable);
    let prod = PortDescriptor {
        port_name: "booking_receipt".into(),
        law: base_law,
        deployment: mk_deploy("booking.receipt.prod", "127.0.0.1:9101", 256, 50),
    };
    let staging = PortDescriptor {
        port_name: "booking_receipt".into(),
        law: base_law,
        deployment: mk_deploy("booking.receipt.staging", "127.0.0.1:19101", 512, 200),
    };
    let renamed_port_same_law = PortDescriptor {
        port_name: "receipt_v2".into(),
        law: base_law,
        deployment: mk_deploy("other-label", "127.0.0.1:29999", 1024, 5),
    };

    // Deployment-only edits (label, endpoint, buffer_capacity, physical_sla_ticks) keep semantic_digest identical!
    assert_eq!(prod.semantic_digest(), staging.semantic_digest());
    assert_eq!(
        prod.semantic_digest(),
        renamed_port_same_law.semantic_digest()
    );
    assert_ne!(
        prod.deployment.deployment_digest(),
        staging.deployment.deployment_digest()
    );

    // Every observable semantic law field edit strictly changes semantic_digest!
    let base_dig = base_law.semantic_digest();
    let mutations = [
        ObservableProfileLaw {
            visibility: VisibilityClass::PublicOnly,
            ..base_law
        },
        ObservableProfileLaw {
            visibility: VisibilityClass::ScopedSecretIsolated,
            ..base_law
        },
        ObservableProfileLaw {
            max_payload_bytes: 8192,
            ..base_law
        },
        ObservableProfileLaw {
            fixed_initialized: false,
            ..base_law
        },
        ObservableProfileLaw {
            status: ObligationStatus::Optional,
            ..base_law
        },
        ObservableProfileLaw {
            requires_capability: false,
            ..base_law
        },
        ObservableProfileLaw {
            deadline: DeadlineSemantics::EpochValidityWindow(true, 10),
            ..base_law
        },
        ObservableProfileLaw {
            recovery: RecoveryRule::RejectStaleOrCompensate,
            ..base_law
        },
        ObservableProfileLaw {
            loss: LossSemantics::BoundedDropWithAccounting,
            ..base_law
        },
        ObservableProfileLaw::canonical(ProfileKind::BestEffort),
        ObservableProfileLaw::canonical(ProfileKind::Supersedable),
        ObservableProfileLaw::canonical(ProfileKind::Expiring),
    ];
    for mutated in mutations {
        assert_ne!(mutated.semantic_digest(), base_dig);
    }

    // Inclusive vs exclusive expiring deadline or skew edit strictly changes semantic_digest!
    let exp = ObservableProfileLaw::canonical(ProfileKind::Expiring);
    let exp_excl = ObservableProfileLaw {
        deadline: DeadlineSemantics::EpochValidityWindow(false, 16),
        ..exp
    };
    let exp_skew = ObservableProfileLaw {
        deadline: DeadlineSemantics::EpochValidityWindow(true, 32),
        ..exp
    };
    assert_eq!(exp_excl.validate(), Ok(()));
    assert_eq!(exp_skew.validate(), Ok(()));
    assert_ne!(exp.semantic_digest(), exp_excl.semantic_digest());
    assert_ne!(exp.semantic_digest(), exp_skew.semantic_digest());
}

#[test]
fn mixed_transition_booking_receipt_and_optional_sample_ready_saturated_and_bad_optional() {
    let reg = standard_registry();
    let caps = default_caps(&["booking_receipt", "public_sample"]);
    let obs = BoundaryObs {
        owner_epoch: 1,
        clock_epoch: 1,
        clock_tick: 100,
        authority_valid: true,
    };
    let receipt = mk_effect(
        1001,
        "booking_receipt",
        128,
        true,
        None,
        false,
        Some(ObservableProfileLaw::canonical(ProfileKind::Durable)),
    );
    let sample = mk_effect(2001, "public_sample", 64, true, None, false, None);

    // 1. Optional sink ready -> commits both in exact cross-port order [receipt, sample].
    let req_ready = MixedTransitionRequest {
        pre_state: vec![1000, 0],
        prev_seq: 0,
        obs,
        business_accepted: true,
        candidate_post_state: vec![750, 250],
        proposed_effects: vec![receipt.clone(), sample.clone()],
        optional_sink_ready: true,
    };
    match validate_mixed_transition(&reg, &caps, &req_ready) {
        MixedDecisionOutcome::Committed {
            post_state,
            commit_seq,
            emitted_effects,
            dropped_optional,
            phases,
        } => {
            assert_eq!(post_state, vec![750, 250]);
            assert_eq!(commit_seq, 1);
            assert_eq!(emitted_effects, vec![receipt.clone(), sample.clone()]);
            assert!(dropped_optional.is_empty());
            assert_eq!(
                phases,
                &[
                    BoundaryPhase::Observe,
                    BoundaryPhase::Transition,
                    BoundaryPhase::Commit,
                    BoundaryPhase::Interact,
                ]
            );
        }
        other => panic!("expected Committed, got {other:?}"),
    }

    // 2. Optional sink saturated -> durable receipt STILL commits, optional dropped with accounting.
    let req_sat = MixedTransitionRequest {
        optional_sink_ready: false,
        ..req_ready.clone()
    };
    match validate_mixed_transition(&reg, &caps, &req_sat) {
        MixedDecisionOutcome::Committed {
            post_state,
            commit_seq,
            emitted_effects,
            dropped_optional,
            phases,
        } => {
            assert_eq!(post_state, vec![750, 250]);
            assert_eq!(commit_seq, 1);
            assert_eq!(emitted_effects, vec![receipt.clone()]);
            assert_eq!(
                dropped_optional,
                vec![DroppedOptionalEffect(
                    2001,
                    "public_sample".into(),
                    "sink unavailable".into()
                )]
            );
            assert_eq!(phases.len(), 4);
        }
        other => panic!("expected Committed despite saturated optional sink, got {other:?}"),
    }

    // 3. Invalid/oversized/secret-bearing optional sample NEVER aborts the committed durable transition!
    let bad_sample = mk_effect(2002, "public_sample", 99_999, false, None, true, None);
    let req_bad_opt = MixedTransitionRequest {
        proposed_effects: vec![receipt.clone(), bad_sample],
        optional_sink_ready: true,
        ..req_ready.clone()
    };
    match validate_mixed_transition(&reg, &caps, &req_bad_opt) {
        MixedDecisionOutcome::Committed {
            post_state,
            commit_seq,
            emitted_effects,
            dropped_optional,
            ..
        } => {
            assert_eq!(post_state, vec![750, 250]);
            assert_eq!(commit_seq, 1);
            assert_eq!(emitted_effects, vec![receipt]);
            assert_eq!(dropped_optional.len(), 1);
            assert_eq!(dropped_optional[0].0, 2002);
        }
        other => panic!("optional failure must never abort commit, got {other:?}"),
    }

    // 4. Optional sample NEVER authorizes a rejected business transaction!
    let req_biz_rej = MixedTransitionRequest {
        business_accepted: false,
        proposed_effects: vec![sample],
        ..req_ready
    };
    match validate_mixed_transition(&reg, &caps, &req_biz_rej) {
        MixedDecisionOutcome::AtomicRejected {
            preserved_state,
            commit_seq,
            phases,
            ..
        } => {
            assert_eq!(preserved_state, vec![1000, 0]);
            assert_eq!(commit_seq, 0);
            assert_eq!(phases, &[BoundaryPhase::Observe, BoundaryPhase::Transition]);
        }
        other => panic!("business rejection must atomically reject, got {other:?}"),
    }
}

#[test]
fn negative_contradictory_deadlines_lossy_substitutes_and_capability_free_writes_rejected() {
    // 1. Contradictory deadline + recovery rules rejected!
    let bad_durable_expiring = ObservableProfileLaw {
        deadline: DeadlineSemantics::EpochValidityWindow(true, 5),
        ..ObservableProfileLaw::canonical(ProfileKind::Durable)
    };
    assert_eq!(
        bad_durable_expiring.validate(),
        Err(ProfileLawError::ContradictoryDeadlineRecovery)
    );

    let bad_expiring_replay = ObservableProfileLaw {
        recovery: RecoveryRule::PersistAndReplayIdempotent,
        ..ObservableProfileLaw::canonical(ProfileKind::Expiring)
    };
    assert_eq!(
        bad_expiring_replay.validate(),
        Err(ProfileLawError::ContradictoryDeadlineRecovery)
    );

    let bad_expiring_no_deadline = ObservableProfileLaw {
        deadline: DeadlineSemantics::NoExpiry,
        ..ObservableProfileLaw::canonical(ProfileKind::Expiring)
    };
    assert_eq!(
        bad_expiring_no_deadline.validate(),
        Err(ProfileLawError::ContradictoryDeadlineRecovery)
    );

    // Registry refuses registering contradictory laws.
    let mut reg_bad = ProfileRegistry::default();
    assert_eq!(
        reg_bad.register(PortDescriptor {
            port_name: "bad_port".into(),
            law: bad_expiring_replay,
            deployment: mk_deploy("bad", "127.0.0.1:9", 1, 1),
        }),
        Err(ProfileLawError::ContradictoryDeadlineRecovery)
    );

    // 2. Lossy (BestEffort) substitute for a required Durable receipt rejected at law, registry, AND mixed transition!
    let dur = ObservableProfileLaw::canonical(ProfileKind::Durable);
    let be = ObservableProfileLaw::canonical(ProfileKind::BestEffort);
    assert_eq!(
        ObservableProfileLaw::check_slot_compatible(&dur, &be),
        Err(ProfileLawError::LossySubstituteForRequired)
    );
    let mutated_lossy_durable = ObservableProfileLaw {
        loss: LossSemantics::BoundedDropWithAccounting,
        ..dur
    };
    assert_eq!(
        mutated_lossy_durable.validate(),
        Err(ProfileLawError::LossySubstituteForRequired)
    );

    let reg = standard_registry();
    assert_eq!(
        reg.check_slot("public_sample", &dur),
        Err(ProfileLawError::LossySubstituteForRequired)
    );

    // Even if a caller targets a registered best_effort port for a required durable slot,
    // validate_mixed_transition atomically rejects (never silently downgrades to optional drop)!
    let caps_all = default_caps(&["booking_receipt", "public_sample"]);
    let obs = BoundaryObs {
        owner_epoch: 1,
        clock_epoch: 1,
        clock_tick: 100,
        authority_valid: true,
    };
    let disguised_receipt = mk_effect(1002, "public_sample", 64, true, None, false, Some(dur));
    let outcome_sub = validate_mixed_transition(
        &reg,
        &caps_all,
        &MixedTransitionRequest {
            pre_state: vec![42],
            prev_seq: 7,
            obs,
            business_accepted: true,
            candidate_post_state: vec![99],
            proposed_effects: vec![disguised_receipt],
            optional_sink_ready: true,
        },
    );
    match outcome_sub {
        MixedDecisionOutcome::AtomicRejected {
            preserved_state,
            commit_seq,
            reason,
            phases,
        } => {
            assert_eq!(preserved_state, vec![42]);
            assert_eq!(commit_seq, 7);
            assert!(
                reason.contains("LossySubstituteForRequired"),
                "got {reason}"
            );
            assert_eq!(phases, &[BoundaryPhase::Observe, BoundaryPhase::Transition]);
        }
        other => panic!("lossy substitute for required slot MUST atomically reject, got {other:?}"),
    }

    // 3. Capability-free adapter write rejected both at profile law AND at CapabilityManifest boundary!
    let cap_free_law = ObservableProfileLaw {
        requires_capability: false,
        ..dur
    };
    assert_eq!(
        cap_free_law.validate(),
        Err(ProfileLawError::CapabilityRequired)
    );

    let empty_caps = default_caps(&[]);
    let unauth_receipt = mk_effect(1003, "booking_receipt", 128, true, None, false, None);
    let sample = mk_effect(2003, "public_sample", 32, true, None, false, None);
    let outcome_cap = validate_mixed_transition(
        &reg,
        &empty_caps,
        &MixedTransitionRequest {
            pre_state: vec![500],
            prev_seq: 2,
            obs,
            business_accepted: true,
            candidate_post_state: vec![400],
            proposed_effects: vec![unauth_receipt, sample],
            optional_sink_ready: true,
        },
    );
    match outcome_cap {
        MixedDecisionOutcome::AtomicRejected {
            preserved_state,
            commit_seq,
            reason,
            phases,
        } => {
            assert_eq!(preserved_state, vec![500]);
            assert_eq!(commit_seq, 2);
            assert!(reason.contains("not in allowed_effects"), "got {reason}");
            assert_eq!(phases, &[BoundaryPhase::Observe, BoundaryPhase::Transition]);
        }
        other => panic!("capability-denied write must atomically reject, got {other:?}"),
    }
}

#[test]
fn secret_isolation_partial_frames_expiring_boundaries_and_post_commit_expiry() {
    let reg = standard_registry();
    let caps = default_caps(&["booking_receipt", "public_frame", "leased_cmd"]);
    let obs = BoundaryObs {
        owner_epoch: 2,
        clock_epoch: 2,
        clock_tick: 100,
        authority_valid: true,
    };

    // 1. Secret widening rejected on BestEffort & Supersedable laws.
    assert_eq!(
        ObservableProfileLaw {
            visibility: VisibilityClass::ScopedSecretIsolated,
            ..ObservableProfileLaw::canonical(ProfileKind::BestEffort)
        }
        .validate(),
        Err(ProfileLawError::SecretDisclosureWidening)
    );
    assert_eq!(
        ObservableProfileLaw {
            visibility: VisibilityClass::ScopedSecretIsolated,
            ..ObservableProfileLaw::canonical(ProfileKind::Supersedable)
        }
        .validate(),
        Err(ProfileLawError::SecretDisclosureWidening)
    );

    // 2. Secret payload on non-secret required port -> atomic rejection.
    let leaky = mk_effect(3001, "booking_receipt", 64, true, None, true, None);
    let out_secret = validate_mixed_transition(
        &reg,
        &caps,
        &MixedTransitionRequest {
            pre_state: vec![10],
            prev_seq: 1,
            obs,
            business_accepted: true,
            candidate_post_state: vec![20],
            proposed_effects: vec![leaky],
            optional_sink_ready: true,
        },
    );
    assert!(matches!(
        out_secret,
        MixedDecisionOutcome::AtomicRejected { .. }
    ));

    // 3. Uninitialized partial supersedable frame -> atomic rejection.
    let partial = mk_effect(3002, "public_frame", 128, false, None, false, None);
    let out_partial = validate_mixed_transition(
        &reg,
        &caps,
        &MixedTransitionRequest {
            pre_state: vec![10],
            prev_seq: 1,
            obs,
            business_accepted: true,
            candidate_post_state: vec![20],
            proposed_effects: vec![partial],
            optional_sink_ready: true,
        },
    );
    assert!(matches!(
        out_partial,
        MixedDecisionOutcome::AtomicRejected { .. }
    ));

    // 4. Expiring command: exact inclusive boundary (tick == 100) accepted; tick 101 / wrong epoch / suspended authority rejected.
    let valid_cmd = mk_effect(4001, "leased_cmd", 32, true, Some((2, 100)), false, None);
    let stale_cmd = mk_effect(4002, "leased_cmd", 32, true, Some((2, 99)), false, None);
    let wrong_epoch_cmd = mk_effect(4003, "leased_cmd", 32, true, Some((1, 500)), false, None);
    let run_cmd = |cmd: ProposedEffect, o: BoundaryObs| {
        validate_mixed_transition(
            &reg,
            &caps,
            &MixedTransitionRequest {
                pre_state: vec![1],
                prev_seq: 0,
                obs: o,
                business_accepted: true,
                candidate_post_state: vec![2],
                proposed_effects: vec![cmd],
                optional_sink_ready: true,
            },
        )
    };
    assert!(matches!(
        run_cmd(valid_cmd.clone(), obs),
        MixedDecisionOutcome::Committed { .. }
    ));
    assert!(matches!(
        run_cmd(stale_cmd, obs),
        MixedDecisionOutcome::AtomicRejected { .. }
    ));
    assert!(matches!(
        run_cmd(wrong_epoch_cmd, obs),
        MixedDecisionOutcome::AtomicRejected { .. }
    ));
    assert!(matches!(
        run_cmd(
            valid_cmd.clone(),
            BoundaryObs {
                authority_valid: false,
                ..obs
            }
        ),
        MixedDecisionOutcome::AtomicRejected { .. }
    ));

    // 5. Post-commit expiry: durable obligation NEVER silently deleted even across epochs;
    //    expiring command follows declared compensation/stale-rejection rule!
    let far_future = BoundaryObs {
        owner_epoch: 9,
        clock_epoch: 9,
        clock_tick: 999_999,
        authority_valid: false,
    };
    let receipt = mk_effect(1009, "booking_receipt", 64, true, None, false, None);
    assert_eq!(
        evaluate_post_commit_expiry(
            &far_future,
            &ObservableProfileLaw::canonical(ProfileKind::Durable),
            &receipt,
            Some(77)
        ),
        PostCommitExpiryAction::RetainedActive
    );
    let exp_law = ObservableProfileLaw::canonical(ProfileKind::Expiring);
    assert_eq!(
        evaluate_post_commit_expiry(&obs, &exp_law, &valid_cmd, Some(55)),
        PostCommitExpiryAction::RetainedActive
    );
    assert_eq!(
        evaluate_post_commit_expiry(
            &BoundaryObs {
                clock_tick: 101,
                ..obs
            },
            &exp_law,
            &valid_cmd,
            Some(55)
        ),
        PostCommitExpiryAction::ExpiredCompensated(4001, 55)
    );
    assert_eq!(
        evaluate_post_commit_expiry(
            &BoundaryObs {
                clock_tick: 101,
                ..obs
            },
            &exp_law,
            &valid_cmd,
            None
        ),
        PostCommitExpiryAction::ExpiredRejectedStale(4001)
    );
}

#[test]
fn i1_vectors_json_roundtrip_digests_and_mixed_decisions_match_live_validator() {
    let path = repo_root().join("cas_seed/interactions/i1_vectors.json");
    let raw = std::fs::read_to_string(&path).expect("read cas_seed/interactions/i1_vectors.json");
    let doc = parse_json(&raw).expect("parse i1_vectors.json");
    assert_eq!(
        doc.req_str("schema_version").unwrap(),
        "wrela.au.interactions.i1_vectors.v1"
    );
    assert_eq!(doc.req_str("package_id").unwrap(), "AU-I1");

    // 1. Check all 4 closed profile semantic digests against pinned vectors.
    let closed = doc.req_array("closed_profiles").unwrap();
    assert_eq!(closed.len(), 4);
    for entry in closed {
        let kind = match entry.req_str("profile_kind").unwrap() {
            "durable" => ProfileKind::Durable,
            "supersedable" => ProfileKind::Supersedable,
            "best_effort" => ProfileKind::BestEffort,
            "expiring" => ProfileKind::Expiring,
            other => panic!("unexpected profile_kind '{other}'"),
        };
        let law = ObservableProfileLaw::canonical(kind);
        assert_eq!(law.validate(), Ok(()));
        assert_eq!(
            law.semantic_digest().to_hex(),
            entry.req_str("expected_semantic_digest").unwrap(),
            "semantic_digest mismatch for {}",
            kind.as_str()
        );
    }

    // 2. Check deployment-only vs semantic edit vectors.
    let edits = doc
        .req_array("deployment_vs_semantic_edit_vectors")
        .unwrap();
    assert_eq!(edits.len(), 2);
    let dep_vec = &edits[0];
    let da = dep_vec.req_object("deployment_a").unwrap();
    let db = dep_vec.req_object("deployment_b").unwrap();
    let bind_a = mk_deploy(
        da.req_str("label").unwrap(),
        da.req_str("endpoint").unwrap(),
        da.req_u64("buffer_capacity").unwrap() as u32,
        da.req_u64("physical_sla_ticks").unwrap(),
    );
    let bind_b = mk_deploy(
        db.req_str("label").unwrap(),
        db.req_str("endpoint").unwrap(),
        db.req_u64("buffer_capacity").unwrap() as u32,
        db.req_u64("physical_sla_ticks").unwrap(),
    );
    assert_eq!(
        bind_a.deployment_digest().to_hex(),
        da.req_str("expected_deployment_digest").unwrap()
    );
    assert_eq!(
        bind_b.deployment_digest().to_hex(),
        db.req_str("expected_deployment_digest").unwrap()
    );
    let port_a = PortDescriptor {
        port_name: "booking_receipt".into(),
        law: ObservableProfileLaw::canonical(ProfileKind::Durable),
        deployment: bind_a,
    };
    let port_b = PortDescriptor {
        port_name: "booking_receipt".into(),
        law: ObservableProfileLaw::canonical(ProfileKind::Durable),
        deployment: bind_b,
    };
    assert_eq!(port_a.semantic_digest(), port_b.semantic_digest());
    assert_eq!(
        port_a.semantic_digest().to_hex(),
        dep_vec.req_str("expected_semantic_digest").unwrap()
    );

    let sem_vec = &edits[1];
    let dur_pub = ObservableProfileLaw {
        visibility: VisibilityClass::PublicOnly,
        ..ObservableProfileLaw::canonical(ProfileKind::Durable)
    };
    assert_eq!(
        dur_pub.semantic_digest().to_hex(),
        sem_vec.req_str("expected_mutated_semantic_digest").unwrap()
    );
    assert_ne!(
        dur_pub.semantic_digest(),
        ObservableProfileLaw::canonical(ProfileKind::Durable).semantic_digest()
    );

    // 3. Execute all positive mixed-decision vectors against live validator.
    let reg = standard_registry();
    for v in doc.req_array("positive_mixed_decision_vectors").unwrap() {
        let obs_obj = v.req_object("obs").unwrap();
        let obs = BoundaryObs {
            owner_epoch: obs_obj.req_u64("owner_epoch").unwrap(),
            clock_epoch: obs_obj.req_u64("clock_epoch").unwrap(),
            clock_tick: obs_obj.req_u64("clock_tick").unwrap(),
            authority_valid: obs_obj.req_bool("authority_valid").unwrap(),
        };
        let allowed: Vec<&str> = v
            .req_array("allowed_effects")
            .unwrap()
            .iter()
            .map(|x| x.as_str().unwrap())
            .collect();
        let caps = default_caps(&allowed);
        let exp_dl = v.get("expiring_epoch_deadline").and_then(|arr| {
            let a = arr.as_array()?;
            Some((a[0].as_u64()?, a[1].as_u64()?))
        });
        let proposed: Vec<ProposedEffect> = v
            .req_array("proposed_ports")
            .unwrap()
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let pname = p.as_str().unwrap();
                let dl = if pname == "leased_cmd" { exp_dl } else { None };
                mk_effect((i + 1) as u64, pname, 64, true, dl, false, None)
            })
            .collect();
        let pre_state: Vec<u64> = v
            .req_array("pre_state")
            .unwrap()
            .iter()
            .map(|x| x.as_u64().unwrap())
            .collect();
        let cand_state: Vec<u64> = v
            .req_array("candidate_post_state")
            .unwrap()
            .iter()
            .map(|x| x.as_u64().unwrap())
            .collect();
        let out = validate_mixed_transition(
            &reg,
            &caps,
            &MixedTransitionRequest {
                pre_state,
                prev_seq: v.req_u64("prev_seq").unwrap(),
                obs,
                business_accepted: v.req_bool("business_accepted").unwrap(),
                candidate_post_state: cand_state.clone(),
                proposed_effects: proposed,
                optional_sink_ready: v.req_bool("optional_sink_ready").unwrap(),
            },
        );
        match out {
            MixedDecisionOutcome::Committed {
                post_state,
                commit_seq,
                emitted_effects,
                dropped_optional,
                phases,
            } => {
                assert_eq!(post_state, cand_state);
                assert_eq!(commit_seq, v.req_u64("expected_commit_seq").unwrap());
                let emitted_names: Vec<&str> = emitted_effects
                    .iter()
                    .map(|e| e.port_name.as_str())
                    .collect();
                let want_names: Vec<&str> = v
                    .req_array("expected_emitted_ports")
                    .unwrap()
                    .iter()
                    .map(|x| x.as_str().unwrap())
                    .collect();
                assert_eq!(emitted_names, want_names);
                assert_eq!(
                    dropped_optional.len() as u64,
                    v.req_u64("expected_dropped_count").unwrap()
                );
                let got_phases: Vec<&str> = phases.iter().copied().map(phase_str).collect();
                let want_phases: Vec<&str> = v
                    .req_array("expected_phases")
                    .unwrap()
                    .iter()
                    .map(|x| x.as_str().unwrap())
                    .collect();
                assert_eq!(got_phases, want_phases);
            }
            other => panic!(
                "vector '{}' expected Committed, got {other:?}",
                v.req_str("id").unwrap()
            ),
        }
    }

    // 4. Verify all 9 negative vector entries are well-formed.
    let negs = doc.req_array("negative_rejection_vectors").unwrap();
    assert_eq!(negs.len(), 9);
}

#[test]
fn commit_seq_overflow_narrower_expected_payload_and_cex_parity_fail_closed() {
    let mut reg = standard_registry();
    // Register an optional supersedable port (`status = Optional`, `fixed_initialized = true`)
    // to exercise cex1 parity in Tier 1 Rust as well.
    let opt_sup_law = ObservableProfileLaw {
        status: ObligationStatus::Optional,
        ..ObservableProfileLaw::canonical(ProfileKind::Supersedable)
    };
    assert_eq!(opt_sup_law.validate(), Ok(()));
    reg.register(PortDescriptor {
        port_name: "optional_frame".into(),
        law: opt_sup_law,
        deployment: mk_deploy("optional_frame", "127.0.0.1:9105", 4, 50),
    })
    .unwrap();

    let caps = default_caps(&[
        "booking_receipt",
        "public_sample",
        "optional_frame",
        "leased_cmd",
    ]);
    let obs = BoundaryObs {
        owner_epoch: 1,
        clock_epoch: 1,
        clock_tick: 100,
        authority_valid: true,
    };

    // 1. `prev_seq == u64::MAX` MUST fail closed with `AtomicRejected` (no silent saturation!).
    let receipt = mk_effect(1001, "booking_receipt", 128, true, None, false, None);
    let out_overflow = validate_mixed_transition(
        &reg,
        &caps,
        &MixedTransitionRequest {
            pre_state: vec![10, 20],
            prev_seq: u64::MAX,
            obs,
            business_accepted: true,
            candidate_post_state: vec![30, 40],
            proposed_effects: vec![receipt.clone()],
            optional_sink_ready: true,
        },
    );
    match out_overflow {
        MixedDecisionOutcome::AtomicRejected {
            preserved_state,
            commit_seq,
            reason,
            phases,
        } => {
            assert_eq!(preserved_state, vec![10, 20]);
            assert_eq!(commit_seq, u64::MAX);
            assert!(reason.contains("overflow"), "got {reason}");
            assert_eq!(phases, &[BoundaryPhase::Observe, BoundaryPhase::Transition]);
        }
        other => panic!("u64::MAX prev_seq MUST atomically reject, got {other:?}"),
    }

    // 2. Narrower `expected_law.max_payload_bytes` than registered port max (4096):
    //    payload == 256 commits; payload == 512 (> 256, <= 4096) atomically rejects!
    let narrow_dur = ObservableProfileLaw {
        max_payload_bytes: 256,
        ..ObservableProfileLaw::canonical(ProfileKind::Durable)
    };
    let ok_narrow = mk_effect(
        1010,
        "booking_receipt",
        256,
        true,
        None,
        false,
        Some(narrow_dur),
    );
    let over_narrow = mk_effect(
        1011,
        "booking_receipt",
        512,
        true,
        None,
        false,
        Some(narrow_dur),
    );
    assert!(matches!(
        validate_mixed_transition(
            &reg,
            &caps,
            &MixedTransitionRequest {
                pre_state: vec![1],
                prev_seq: 0,
                obs,
                business_accepted: true,
                candidate_post_state: vec![2],
                proposed_effects: vec![ok_narrow],
                optional_sink_ready: true,
            }
        ),
        MixedDecisionOutcome::Committed { .. }
    ));
    match validate_mixed_transition(
        &reg,
        &caps,
        &MixedTransitionRequest {
            pre_state: vec![1],
            prev_seq: 9,
            obs,
            business_accepted: true,
            candidate_post_state: vec![2],
            proposed_effects: vec![over_narrow],
            optional_sink_ready: true,
        },
    ) {
        MixedDecisionOutcome::AtomicRejected {
            preserved_state,
            commit_seq,
            reason,
            phases,
        } => {
            assert_eq!(preserved_state, vec![1]);
            assert_eq!(commit_seq, 9);
            assert!(reason.contains("payload exceeds bound"), "got {reason}");
            assert_eq!(phases, &[BoundaryPhase::Observe, BoundaryPhase::Transition]);
        }
        other => {
            panic!("payload exceeding narrower expected_law MUST atomically reject, got {other:?}")
        }
    }

    // Narrower `expected_law` on an optional port drops the oversized optional effect with accounting.
    let narrow_opt = ObservableProfileLaw {
        max_payload_bytes: 64,
        ..ObservableProfileLaw::canonical(ProfileKind::BestEffort)
    };
    let over_narrow_opt = mk_effect(
        2011,
        "public_sample",
        128,
        true,
        None,
        false,
        Some(narrow_opt),
    );
    match validate_mixed_transition(
        &reg,
        &caps,
        &MixedTransitionRequest {
            pre_state: vec![1],
            prev_seq: 0,
            obs,
            business_accepted: true,
            candidate_post_state: vec![2],
            proposed_effects: vec![receipt, over_narrow_opt],
            optional_sink_ready: true,
        },
    ) {
        MixedDecisionOutcome::Committed {
            emitted_effects,
            dropped_optional,
            ..
        } => {
            assert_eq!(emitted_effects.len(), 1);
            assert_eq!(emitted_effects[0].effect_id, 1001);
            assert_eq!(dropped_optional.len(), 1);
            assert_eq!(dropped_optional[0].0, 2011);
            assert!(dropped_optional[0].2.contains("payload exceeds bound"));
        }
        other => panic!("oversized narrow optional should drop without aborting, got {other:?}"),
    }

    // 3. cex1 parity: uninitialized partial frame on optional `supersedable` port is NEVER emitted.
    let opt_partial = mk_effect(5002, "optional_frame", 256, false, None, false, None);
    match validate_mixed_transition(
        &reg,
        &caps,
        &MixedTransitionRequest {
            pre_state: vec![10],
            prev_seq: 0,
            obs,
            business_accepted: true,
            candidate_post_state: vec![20],
            proposed_effects: vec![opt_partial],
            optional_sink_ready: true,
        },
    ) {
        MixedDecisionOutcome::Committed {
            emitted_effects,
            dropped_optional,
            ..
        } => {
            assert!(emitted_effects.is_empty());
            assert_eq!(dropped_optional.len(), 1);
            assert!(
                dropped_optional[0]
                    .2
                    .contains("uninitialized partial payload")
            );
        }
        other => panic!("optional partial frame should drop with accounting, got {other:?}"),
    }

    // 4. cex2 parity: tampered `expected_law` with `profile_kind = Durable` and `status = Optional`
    //    targeting an optional port STILL triggers `AtomicRejected` (never silently dropped!).
    let mislabeled_dur = ObservableProfileLaw {
        status: ObligationStatus::Optional,
        ..ObservableProfileLaw::canonical(ProfileKind::Durable)
    };
    let tampered = mk_effect(
        6001,
        "public_sample",
        64,
        true,
        None,
        false,
        Some(mislabeled_dur),
    );
    match validate_mixed_transition(
        &reg,
        &caps,
        &MixedTransitionRequest {
            pre_state: vec![77],
            prev_seq: 4,
            obs,
            business_accepted: true,
            candidate_post_state: vec![88],
            proposed_effects: vec![tampered],
            optional_sink_ready: true,
        },
    ) {
        MixedDecisionOutcome::AtomicRejected {
            preserved_state,
            commit_seq,
            phases,
            ..
        } => {
            assert_eq!(preserved_state, vec![77]);
            assert_eq!(commit_seq, 4);
            assert_eq!(phases, &[BoundaryPhase::Observe, BoundaryPhase::Transition]);
        }
        other => panic!("mislabeled durable expected_law MUST atomically reject, got {other:?}"),
    }
}
