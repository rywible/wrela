//! AU-I4 Tier 1 Unit & Integration Tests (`runtime/wrela-serve-core/src/profiles/expiring.rs`).
//! Covers canonical expiring command digests, exact inclusive/exclusive boundaries,
//! receipt-boundary authority over enqueue-time validity, clock discontinuity latching,
//! bounded dedup ring wraparound, device capability checks, guard invariant validation,
//! and exact parity with `cas_seed/interactions/i4/i4_vectors.json`.

use std::collections::BTreeSet;
use std::path::PathBuf;

use wrela_admit::json::parse_json;
use wrela_admit::sha256::{Digest, sha256};
use wrela_serve_core::profiles::expiring::{
    BindingDecision, BindingPolicy, ClockSample, CommandDecision, DiscontinuityKind,
    EnforcementCheck, EpochEvidence, ExpiringCommand, ExpiringCommandGuard, OpenAssumption,
    ReceiverEnforcementCaps, RejectReason, SafeResponse,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf()
}

fn base_clock(tick: u64) -> ClockSample {
    ClockSample {
        clock_origin_id: "rx-mono-clock-a".into(),
        epoch: 1,
        tick,
    }
}

fn base_guard(initial_tick: u64, max_stall: u64, dedup_cap: usize) -> ExpiringCommandGuard {
    ExpiringCommandGuard::new(
        7,
        BTreeSet::from(["leased_cmd".to_string()]),
        base_clock(initial_tick),
        max_stall,
        dedup_cap,
    )
}

fn base_cmd(req: u64, seq: u64, deadline: u64, inclusive: bool) -> ExpiringCommand {
    ExpiringCommand {
        owner_id: 7,
        epoch: 1,
        request_id: req,
        sequence: seq,
        capability: "leased_cmd".into(),
        clock_origin_id: "rx-mono-clock-a".into(),
        issued_tick: 95,
        deadline_tick: deadline,
        inclusive,
        max_skew_ticks: 5,
        payload_digest: sha256(b"payload"),
        compensation_code: None,
    }
}

#[test]
fn canonical_command_digest_commits_every_envelope_field() {
    let base = base_cmd(1001, 1, 100, true);
    let d0 = base.command_digest();
    assert_eq!(d0, base.command_digest());

    let mutations = [
        ExpiringCommand {
            owner_id: 8,
            ..base.clone()
        },
        ExpiringCommand {
            epoch: 2,
            ..base.clone()
        },
        ExpiringCommand {
            request_id: 1002,
            ..base.clone()
        },
        ExpiringCommand {
            sequence: 2,
            ..base.clone()
        },
        ExpiringCommand {
            capability: "other_cap".into(),
            ..base.clone()
        },
        ExpiringCommand {
            clock_origin_id: "rx-mono-clock-b".into(),
            ..base.clone()
        },
        ExpiringCommand {
            issued_tick: 94,
            ..base.clone()
        },
        ExpiringCommand {
            deadline_tick: 101,
            ..base.clone()
        },
        ExpiringCommand {
            inclusive: false,
            ..base.clone()
        },
        ExpiringCommand {
            max_skew_ticks: 6,
            ..base.clone()
        },
        ExpiringCommand {
            payload_digest: sha256(b"other-payload"),
            ..base.clone()
        },
        ExpiringCommand {
            compensation_code: Some(77),
            ..base.clone()
        },
    ];
    for (idx, mutated) in mutations.iter().enumerate() {
        assert_ne!(
            d0,
            mutated.command_digest(),
            "mutation index {idx} must alter command_digest"
        );
    }
}

#[test]
fn exact_deadline_boundary_inclusive_accepted_exclusive_rejected() {
    let mut g = base_guard(100, 1, 16);
    let inc = base_cmd(1001, 1, 100, true);
    let mut exc = base_cmd(1002, 2, 100, false);
    exc.compensation_code = Some(77);

    let d_inc = g.validate_and_accept(&inc);
    assert_eq!(
        d_inc,
        CommandDecision::Accepted(1001, 1, 100, inc.command_digest())
    );
    assert_eq!(g.executed_count, 1);

    let d_exc = g.validate_and_accept(&exc);
    assert_eq!(
        d_exc,
        CommandDecision::Rejected(SafeResponse::Compensate(
            1002,
            2,
            77,
            RejectReason::ExpiredAtReceipt
        ))
    );
    assert_eq!(g.executed_count, 1);
    assert_eq!(g.last_executed_seq, 1);
}

#[test]
fn receipt_boundary_authority_rejects_enqueue_valid_command_after_delay_or_epoch_change() {
    let mut cmd = base_cmd(1003, 1, 100, true);
    cmd.issued_tick = 90;
    cmd.compensation_code = Some(88);

    // Valid at enqueue (tick 98).
    assert!(cmd.enqueue_valid(&base_clock(98)));

    // Delayed in transit until authoritative receiver is at tick 101.
    let mut g = base_guard(98, 1, 16);
    g.observe_clock(&base_clock(101));
    assert_eq!(
        g.validate_and_accept(&cmd),
        CommandDecision::Rejected(SafeResponse::Compensate(
            1003,
            1,
            88,
            RejectReason::ExpiredAtReceipt
        ))
    );
    assert_eq!(g.executed_count, 0);

    // Epoch change after enqueue (even after fresh epoch revalidation at tick 10 <= deadline 100).
    let mut g2 = base_guard(98, 1, 16);
    g2.observe_clock(&ClockSample {
        clock_origin_id: "rx-mono-clock-a".into(),
        epoch: 2,
        tick: 10,
    });
    assert!(!g2.authority_valid);
    g2.revalidate_epoch(&EpochEvidence {
        clock_origin_id: "rx-mono-clock-a".into(),
        new_epoch: 2,
        initial_tick: 10,
        quorum_attested: true,
        monotone_proof: true,
        drain_completed: true,
    })
    .unwrap();
    assert_eq!(
        g2.validate_and_accept(&cmd),
        CommandDecision::Rejected(SafeResponse::Compensate(
            1003,
            1,
            88,
            RejectReason::EpochMismatch
        ))
    );
    assert_eq!(g2.executed_count, 0);
}

#[test]
fn clock_discontinuities_latch_across_ticks_and_restart_until_fresh_epoch_evidence() {
    // 1. Stalled clock past max_stall_ticks=1.
    let mut g = base_guard(100, 1, 16);
    let cmd = base_cmd(1001, 1, 110, true);
    g.observe_clock(&base_clock(100)); // stall_count=1 <= max_stall=1 (still valid)
    assert!(g.authority_valid);
    g.observe_clock(&base_clock(100)); // stall_count=2 > max_stall=1 -> latched!
    assert!(!g.authority_valid);
    assert_eq!(g.discontinuity, DiscontinuityKind::StalledClock);

    // Advancing ticks or restarting NEVER clears the latch silently.
    g.observe_clock(&base_clock(105));
    g.resume_after_restart(&base_clock(105));
    assert!(!g.authority_valid);
    assert_eq!(
        g.validate_and_accept(&cmd),
        CommandDecision::Rejected(SafeResponse::HoldUntilFreshEpoch(
            1001,
            DiscontinuityKind::StalledClock
        ))
    );
    assert_eq!(g.executed_count, 0);

    // Stale epoch 1 witness, wrong-origin witness, or missing attestation bits MUST fail.
    let stale_ev = EpochEvidence {
        clock_origin_id: "rx-mono-clock-a".into(),
        new_epoch: 1,
        initial_tick: 10,
        quorum_attested: true,
        monotone_proof: true,
        drain_completed: true,
    };
    assert!(g.revalidate_epoch(&stale_ev).is_err());
    let wrong_origin_ev = EpochEvidence {
        clock_origin_id: "foreign-origin".into(),
        new_epoch: 2,
        ..stale_ev.clone()
    };
    assert!(g.revalidate_epoch(&wrong_origin_ev).is_err());
    let unattested_ev = EpochEvidence {
        new_epoch: 2,
        drain_completed: false,
        ..stale_ev.clone()
    };
    assert!(g.revalidate_epoch(&unattested_ev).is_err());

    // Fresh attested monotonic epoch 2 witness restores authority cleanly.
    let fresh_ev = EpochEvidence {
        new_epoch: 2,
        ..stale_ev
    };
    g.revalidate_epoch(&fresh_ev).unwrap();
    assert!(g.authority_valid);
    assert_eq!(g.epoch, 2);
    assert_eq!(g.discontinuity, DiscontinuityKind::None);
    assert!(g.validate_invariants().is_ok());

    // Old epoch-1 command is still rejected; fresh epoch-2 command is accepted!
    assert_eq!(
        g.validate_and_accept(&cmd),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            1001,
            1,
            RejectReason::EpochMismatch
        ))
    );
    let ep2_cmd = ExpiringCommand {
        epoch: 2,
        request_id: 2001,
        sequence: 1,
        issued_tick: 10,
        deadline_tick: 25,
        ..cmd
    };
    assert!(g.validate_and_accept(&ep2_cmd).is_accepted());

    // 2. Regressed tick and epoch rollback (2 -> 1) both latch RegressedClock.
    g.observe_clock(&ClockSample {
        clock_origin_id: "rx-mono-clock-a".into(),
        epoch: 2,
        tick: 9,
    });
    assert_eq!(g.discontinuity, DiscontinuityKind::RegressedClock);
    assert!(!g.authority_valid);

    let mut g_rb = base_guard(100, 1, 16);
    g_rb.observe_clock(&ClockSample {
        clock_origin_id: "rx-mono-clock-a".into(),
        epoch: 2,
        tick: 5,
    });
    assert_eq!(g_rb.discontinuity, DiscontinuityKind::EpochJumped(1, 2));
    g_rb.observe_clock(&base_clock(101)); // rollback epoch 2 -> 1!
    assert_eq!(g_rb.discontinuity, DiscontinuityKind::RegressedClock);
    assert!(!g_rb.authority_valid);
    // Witness for new_epoch == max_observed_epoch (2) MUST fail after rollback inside jumped epoch!
    let ep2_ev = EpochEvidence {
        clock_origin_id: "rx-mono-clock-a".into(),
        new_epoch: 2,
        initial_tick: 10,
        quorum_attested: true,
        monotone_proof: true,
        drain_completed: true,
    };
    assert!(g_rb.revalidate_epoch(&ep2_ev).is_err());

    // 3. Faults inside an unvalidated jumped epoch (regression, stall, unrelated origin)
    //    MUST reject new_epoch == max_observed_epoch (2) and accept ONLY new_epoch > 2!
    let jump_sample = ClockSample {
        clock_origin_id: "rx-mono-clock-a".into(),
        epoch: 2,
        tick: 10,
    };
    let ep3_ev = EpochEvidence {
        new_epoch: 3,
        ..ep2_ev.clone()
    };

    // 3a. Pure epoch jump (no fault) still allows witnessing epoch 2.
    let mut g_pure_jump = base_guard(100, 1, 16);
    g_pure_jump.observe_clock(&jump_sample);
    assert_eq!(
        g_pure_jump.discontinuity,
        DiscontinuityKind::EpochJumped(1, 2)
    );
    assert!(g_pure_jump.revalidate_epoch(&ep2_ev).is_ok());

    // 3b. Regression inside jumped epoch 2 rejects epoch 2 witness, accepts epoch 3.
    let mut g_reg_jump = base_guard(100, 1, 16);
    g_reg_jump.observe_clock(&jump_sample);
    g_reg_jump.observe_clock(&ClockSample {
        clock_origin_id: "rx-mono-clock-a".into(),
        epoch: 2,
        tick: 9,
    });
    assert_eq!(g_reg_jump.discontinuity, DiscontinuityKind::RegressedClock);
    assert!(g_reg_jump.revalidate_epoch(&ep2_ev).is_err());
    assert!(g_reg_jump.revalidate_epoch(&ep3_ev).is_ok());

    // 3c. Stall inside jumped epoch 2 rejects epoch 2 witness, accepts epoch 3.
    let mut g_stall_jump = base_guard(100, 1, 16);
    g_stall_jump.observe_clock(&jump_sample);
    g_stall_jump.observe_clock(&jump_sample);
    g_stall_jump.observe_clock(&jump_sample);
    assert_eq!(g_stall_jump.discontinuity, DiscontinuityKind::StalledClock);
    assert!(g_stall_jump.revalidate_epoch(&ep2_ev).is_err());
    assert!(g_stall_jump.revalidate_epoch(&ep3_ev).is_ok());

    // 3d. Unrelated origin inside jumped epoch 2 rejects epoch 2 witness, accepts epoch 3.
    let mut g_orig_jump = base_guard(100, 1, 16);
    g_orig_jump.observe_clock(&jump_sample);
    g_orig_jump.observe_clock(&ClockSample {
        clock_origin_id: "foreign-origin".into(),
        epoch: 2,
        tick: 11,
    });
    assert!(matches!(
        g_orig_jump.discontinuity,
        DiscontinuityKind::UnrelatedOrigin(..)
    ));
    assert!(g_orig_jump.revalidate_epoch(&ep2_ev).is_err());
    assert!(g_orig_jump.revalidate_epoch(&ep3_ev).is_ok());

    // 4. u64::MAX stall saturation parity with Lean Nat: once stall_count == max_stall_ticks == u64::MAX,
    //    one more identical tick MUST latch StalledClock!
    let mut g_sat = base_guard(100, u64::MAX, 16);
    g_sat.stall_count = u64::MAX;
    g_sat.observe_clock(&base_clock(100));
    assert!(!g_sat.authority_valid);
    assert_eq!(g_sat.discontinuity, DiscontinuityKind::StalledClock);
    assert!(g_sat.validate_invariants().is_ok());
}

#[test]
fn unrelated_origin_skew_bounds_owner_cap_and_dedup_ring_wraparound() {
    let mut g = base_guard(100, 1, 2); // tiny dedup_capacity=2 to test wraparound!

    // Unrelated clock origin rejected.
    let bad_orig = ExpiringCommand {
        clock_origin_id: "other-origin".into(),
        ..base_cmd(10, 1, 120, true)
    };
    assert_eq!(
        g.validate_and_accept(&bad_orig),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            10,
            1,
            RejectReason::UnrelatedClockOrigin
        ))
    );

    // Wrong owner / wrong capability / invalid window / excessive skew rejected.
    let bad_owner = ExpiringCommand {
        owner_id: 99,
        ..base_cmd(11, 1, 120, true)
    };
    assert_eq!(
        g.validate_and_accept(&bad_owner),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            11,
            1,
            RejectReason::OwnerMismatch
        ))
    );
    let bad_cap = ExpiringCommand {
        capability: "unauthorized_port".into(),
        ..base_cmd(12, 1, 120, true)
    };
    assert_eq!(
        g.validate_and_accept(&bad_cap),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            12,
            1,
            RejectReason::CapabilityDenied
        ))
    );
    let bad_win = ExpiringCommand {
        issued_tick: 105,
        deadline_tick: 100,
        ..base_cmd(13, 1, 100, true)
    };
    assert_eq!(
        g.validate_and_accept(&bad_win),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            13,
            1,
            RejectReason::InvalidWindow
        ))
    );
    // Empty exclusive window `[100, 100)` is also InvalidWindow even if receiver is at tick 99.
    let empty_excl = ExpiringCommand {
        issued_tick: 100,
        deadline_tick: 100,
        inclusive: false,
        ..base_cmd(130, 1, 100, false)
    };
    assert!(!empty_excl.enqueue_valid(&base_clock(99)));
    assert_eq!(
        g.validate_and_accept(&empty_excl),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            130,
            1,
            RejectReason::InvalidWindow
        ))
    );

    // Exact skew boundary (105 - 100 == 5) accepted; 106 - 100 == 6 > 5 rejected!
    // Receiver max_skew_ticks defaults to 16; widening cmd.max_skew_ticks above 16 (including u64::MAX)
    // MUST be rejected with SkewExceeded even when issued_tick <= last_tick!
    assert_eq!(g.max_skew_ticks, 16);
    let skew_widened = ExpiringCommand {
        issued_tick: 100,
        deadline_tick: 120,
        max_skew_ticks: u64::MAX,
        ..base_cmd(139, 1, 120, true)
    };
    assert_eq!(
        g.validate_and_accept(&skew_widened),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            139,
            1,
            RejectReason::SkewExceeded
        ))
    );
    let skew_widened_17 = ExpiringCommand {
        issued_tick: 100,
        deadline_tick: 120,
        max_skew_ticks: 17,
        ..base_cmd(140, 1, 120, true)
    };
    assert_eq!(
        g.validate_and_accept(&skew_widened_17),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            140,
            1,
            RejectReason::SkewExceeded
        ))
    );
    let skew_bad = ExpiringCommand {
        issued_tick: 106,
        deadline_tick: 120,
        max_skew_ticks: 5,
        ..base_cmd(14, 1, 120, true)
    };
    assert_eq!(
        g.validate_and_accept(&skew_bad),
        CommandDecision::Rejected(SafeResponse::RejectStale(14, 1, RejectReason::SkewExceeded))
    );
    let skew_ok = ExpiringCommand {
        issued_tick: 105,
        deadline_tick: 120,
        max_skew_ticks: 5,
        ..base_cmd(15, 1, 120, true)
    };
    assert!(g.validate_and_accept(&skew_ok).is_accepted());

    // Immediate duplicate suppressed as DuplicateCommand.
    assert_eq!(
        g.validate_and_accept(&skew_ok),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            15,
            1,
            RejectReason::DuplicateCommand
        ))
    );

    // Bumped-sequence retry matching request_id in dedup ring MUST reject with DuplicateCommand,
    // while a distinct request_id at/below last_executed_seq rejects with StaleSequence!
    let mut g_bump = base_guard(100, 1, 16);
    assert!(
        g_bump
            .validate_and_accept(&base_cmd(1005, 5, 120, true))
            .is_accepted()
    );
    assert_eq!(
        g_bump.validate_and_accept(&base_cmd(1005, 6, 120, true)),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            1005,
            6,
            RejectReason::DuplicateCommand
        ))
    );
    assert_eq!(
        g_bump.validate_and_accept(&base_cmd(9999, 5, 120, true)),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            9999,
            5,
            RejectReason::StaleSequence
        ))
    );
    assert_eq!(g_bump.executed_count, 1);

    // Fill & wrap dedup ring (cap=2) with seq 2 and seq 3; replaying evicted seq 1 is STILL blocked!
    assert!(
        g.validate_and_accept(&base_cmd(16, 2, 120, true))
            .is_accepted()
    );
    assert!(
        g.validate_and_accept(&base_cmd(17, 3, 120, true))
            .is_accepted()
    );
    assert_eq!(g.dedup_ring.len(), 2);
    assert_eq!(
        g.validate_and_accept(&skew_ok),
        CommandDecision::Rejected(SafeResponse::RejectStale(
            15,
            1,
            RejectReason::StaleSequence
        ))
    );
    assert_eq!(g.executed_count, 3);

    // u64::MAX tick skew check never overflows.
    let mut g_max = base_guard(u64::MAX - 2, 1, 8);
    let cmd_max = ExpiringCommand {
        issued_tick: u64::MAX,
        deadline_tick: u64::MAX,
        max_skew_ticks: 2,
        ..base_cmd(99, 1, u64::MAX, true)
    };
    assert!(g_max.validate_and_accept(&cmd_max).is_accepted());
}

#[test]
fn device_enforcement_capability_gaps_never_pretend_fully_enforced() {
    let full = ReceiverEnforcementCaps::full();
    assert_eq!(
        full.evaluate_binding(BindingPolicy::StrictRefuseGaps),
        BindingDecision::FullyEnforced
    );
    assert_eq!(
        full.evaluate_binding(BindingPolicy::AllowDeclaredOpenAssumptions),
        BindingDecision::FullyEnforced
    );

    let limited = ReceiverEnforcementCaps {
        enforces_epoch: false,
        enforces_receipt_deadline: false,
        ..full
    };
    assert_eq!(
        limited.evaluate_binding(BindingPolicy::StrictRefuseGaps),
        BindingDecision::Refuse(vec![
            EnforcementCheck::EpochCheck,
            EnforcementCheck::ReceiptDeadlineCheck,
        ])
    );
    assert_eq!(
        limited.evaluate_binding(BindingPolicy::AllowDeclaredOpenAssumptions),
        BindingDecision::BoundWithOpenAssumptions(vec![
            OpenAssumption {
                missing_check: EnforcementCheck::EpochCheck,
                assumption_name: "external_receiver_monotonic_epoch_check",
            },
            OpenAssumption {
                missing_check: EnforcementCheck::ReceiptDeadlineCheck,
                assumption_name: "external_receiver_deadline_at_receipt",
            },
        ])
    );
}

#[test]
fn persisted_guard_invariant_validator_rejects_tampered_state() {
    let mut g = base_guard(100, 1, 4);
    assert!(g.validate_invariants().is_ok());

    let mut bad_cap = g.clone();
    bad_cap.dedup_capacity = 0;
    assert!(bad_cap.validate_invariants().is_err());

    let mut bad_auth = g.clone();
    bad_auth.discontinuity = DiscontinuityKind::StalledClock;
    bad_auth.authority_valid = true;
    assert!(bad_auth.validate_invariants().is_err());

    let mut bad_epoch = g.clone();
    bad_epoch.epoch = 3;
    bad_epoch.max_observed_epoch = 2;
    assert!(bad_epoch.validate_invariants().is_err());

    // authority_valid=true with stall_count > max_stall_ticks MUST fail!
    let mut bad_stall = g.clone();
    bad_stall.stall_count = 2;
    bad_stall.max_stall_ticks = 1;
    bad_stall.authority_valid = true;
    assert!(bad_stall.validate_invariants().is_err());

    // dedup_ring entry with seq == 0 or seq > last_executed_seq MUST fail!
    let mut bad_zero_seq = g.clone();
    bad_zero_seq.executed_count = 1;
    bad_zero_seq.last_executed_seq = 5;
    bad_zero_seq.dedup_ring.push_back((1001, 0));
    assert!(bad_zero_seq.validate_invariants().is_err());

    let mut bad_hi_seq = g.clone();
    bad_hi_seq.executed_count = 1;
    bad_hi_seq.last_executed_seq = 5;
    bad_hi_seq.dedup_ring.push_back((1001, 6));
    assert!(bad_hi_seq.validate_invariants().is_err());

    // executed_count < dedup_ring.len() MUST fail!
    let mut bad_count = g.clone();
    bad_count.executed_count = 0;
    bad_count.last_executed_seq = 5;
    bad_count.dedup_ring.push_back((1001, 5));
    assert!(bad_count.validate_invariants().is_err());

    // Duplicate request_id inside dedup_ring MUST fail!
    let mut bad_dup_id = g.clone();
    bad_dup_id.executed_count = 2;
    bad_dup_id.last_executed_seq = 6;
    bad_dup_id.dedup_ring.push_back((1001, 5));
    bad_dup_id.dedup_ring.push_back((1001, 6));
    assert!(bad_dup_id.validate_invariants().is_err());

    g.observe_clock(&ClockSample {
        clock_origin_id: "foreign".into(),
        epoch: 1,
        tick: 101,
    });
    assert!(g.validate_invariants().is_ok());
    assert!(!g.authority_valid);
}

#[test]
fn deterministic_i4_vectors_digest_and_boundary_parity() {
    let raw = std::fs::read_to_string(repo_root().join("cas_seed/interactions/i4/i4_vectors.json"))
        .expect("read i4_vectors.json");
    let doc = parse_json(&raw).expect("parse i4_vectors.json");
    assert_eq!(doc.req_str("package_id").unwrap(), "AU-I4");
    assert!(!doc.req_bool("physical_hardware_timing_claimed").unwrap());

    let cmds = doc.req_array("command_vectors").unwrap();
    assert_eq!(cmds.len(), 6);
    for cv in cmds {
        let comp = match cv.get("compensation_code") {
            None | Some(wrela_admit::json::JsonValue::Null) => None,
            Some(v) => Some(v.as_u64().unwrap()),
        };
        let cmd = ExpiringCommand {
            owner_id: cv.req_u64("owner_id").unwrap(),
            epoch: cv.req_u64("epoch").unwrap(),
            request_id: cv.req_u64("request_id").unwrap(),
            sequence: cv.req_u64("sequence").unwrap(),
            capability: cv.req_str("capability").unwrap().into(),
            clock_origin_id: cv.req_str("clock_origin_id").unwrap().into(),
            issued_tick: cv.req_u64("issued_tick").unwrap(),
            deadline_tick: cv.req_u64("deadline_tick").unwrap(),
            inclusive: cv.req_bool("inclusive").unwrap(),
            max_skew_ticks: cv.req_u64("max_skew_ticks").unwrap(),
            payload_digest: Digest::from_hex(cv.req_str("payload_digest").unwrap()).unwrap(),
            compensation_code: comp,
        };
        assert_eq!(
            cmd.command_digest().to_hex(),
            cv.req_str("expected_command_digest").unwrap(),
            "vector '{}' command_digest mismatch",
            cv.req_str("id").unwrap()
        );
    }
}
