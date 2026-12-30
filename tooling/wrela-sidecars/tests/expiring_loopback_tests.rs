//! AU-I4 Live Adversarial Loopback Endpoint Tests (`tooling/wrela-sidecars/`).
//!
//! Exercises ALL 7 required live adversarial scenarios across a REAL TCP loopback
//! (`127.0.0.1:0`) `LoopbackExpiringReceiver` and real `LoopbackCommandAdapter`
//! with ZERO mocks, persisted `0600` authoritative receiver state across restarts,
//! wire lost-ACK injection, call-log recording, latency overhead measurement,
//! capability manifest gating, and parity with `cas_seed/interactions/i4/i4_vectors.json`.
//!
//! Scope note: verifies the bounded loopback device protocol only — NOT physical
//! hardware timing claims.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::json::parse_json;
use wrela_serve_core::CapabilityManifest;
use wrela_serve_core::profiles::expiring::{
    BindingDecision, BindingPolicy, ClockSample, CommandDecision, DiscontinuityKind,
    EnforcementCheck, EpochEvidence, ExpiringCommand, OpenAssumption, ReceiverEnforcementCaps,
    RejectReason, SafeResponse,
};
use wrela_sidecars::profiles::loopback_receiver::{
    AdapterDispatchOutcome, LOOPBACK_PROTOCOL_SCOPE_NOTICE, LoopbackCommandAdapter,
    LoopbackExpiringReceiver, LoopbackReceiverConfig, ReceiverBindingError, command_from_json,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_state_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "wrela_au_i4_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf()
}

fn load_i4_commands() -> BTreeMap<String, ExpiringCommand> {
    let raw = fs::read_to_string(repo_root().join("cas_seed/interactions/i4/i4_vectors.json"))
        .expect("read i4_vectors.json");
    let doc = parse_json(&raw).expect("parse i4_vectors.json");
    assert_eq!(
        doc.req_str("timing_claim_scope").unwrap(),
        LOOPBACK_PROTOCOL_SCOPE_NOTICE
    );
    assert!(!doc.req_bool("physical_hardware_timing_claimed").unwrap());

    let mut map = BTreeMap::new();
    for cv in doc.req_array("command_vectors").unwrap() {
        let id = cv.req_str("id").unwrap().to_string();
        let cmd = command_from_json(cv).expect("parse command vector");
        assert_eq!(
            cmd.command_digest().to_hex(),
            cv.req_str("expected_command_digest").unwrap(),
            "vector '{id}' digest mismatch"
        );
        map.insert(id, cmd);
    }
    map
}

fn allow_caps() -> CapabilityManifest {
    CapabilityManifest {
        allowed_effects: vec!["leased_cmd".into()],
        allow_tcp_send: true,
        max_timer_delay_ms: None,
        tcp_bind: None,
    }
}

fn rx_clock(epoch: u64, tick: u64) -> ClockSample {
    ClockSample {
        clock_origin_id: "rx-mono-clock-a".into(),
        epoch,
        tick,
    }
}

#[test]
fn scenario_1_and_2_exact_deadline_and_delayed_after_enqueue_over_real_loopback_tcp() {
    let dir = temp_state_dir("s1_s2");
    let state_file = dir.join("rx_state.json");
    let cmds = load_i4_commands();

    let rx = LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
        7,
        ["leased_cmd".into()],
        rx_clock(1, 100),
        &state_file,
    ))
    .expect("start loopback receiver");
    assert!(rx.endpoint().ip().is_loopback());

    let mut adapter =
        LoopbackCommandAdapter::from_addr(rx.endpoint(), allow_caps()).expect("create adapter");

    // Scenario 1a: exact deadline (tick=100, deadline=100, inclusive=true) -> ACCEPTED!
    let c_inc = &cmds["cmd_exact_deadline_inclusive"];
    let out1 = adapter
        .send_command(c_inc, &rx_clock(1, 100))
        .expect("send inclusive");
    match out1 {
        AdapterDispatchOutcome::Responded {
            call_index,
            receipt_epoch,
            receipt_tick,
            decision,
            enqueue_valid,
            open_assumptions,
            timing_claim_scope,
            ..
        } => {
            assert_eq!(call_index, 1);
            assert_eq!((receipt_epoch, receipt_tick), (1, 100));
            assert!(enqueue_valid);
            assert!(open_assumptions.is_empty());
            assert_eq!(timing_claim_scope, LOOPBACK_PROTOCOL_SCOPE_NOTICE);
            assert_eq!(
                decision,
                CommandDecision::Accepted(1001, 1, 100, c_inc.command_digest())
            );
        }
        other => panic!("expected Responded, got {other:?}"),
    }

    // Scenario 1b: exact deadline (tick=100, deadline=100, inclusive=false) -> COMPENSATE(77, ExpiredAtReceipt)!
    let c_exc = &cmds["cmd_exact_deadline_exclusive"];
    let out2 = adapter
        .send_command(c_exc, &rx_clock(1, 99))
        .expect("send exclusive");
    match out2 {
        AdapterDispatchOutcome::Responded {
            decision,
            enqueue_valid,
            receipt_tick,
            ..
        } => {
            assert!(enqueue_valid, "was valid at enqueue tick=99");
            assert_eq!(receipt_tick, 100);
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::Compensate(
                    1002,
                    2,
                    77,
                    RejectReason::ExpiredAtReceipt
                ))
            );
        }
        other => panic!("expected Responded, got {other:?}"),
    }

    // Scenario 2: valid at enqueue (tick=98), transit delay advances receiver to tick=101 -> REJECTED at receipt!
    let c_delay = &cmds["cmd_delayed_past_deadline"];
    let out3 = adapter
        .send_command_with_transit_hook(c_delay, &rx_clock(1, 98), || {
            rx.observe_clock(&rx_clock(1, 101))
        })
        .expect("send delayed");
    match out3 {
        AdapterDispatchOutcome::Responded {
            decision,
            enqueue_valid,
            receipt_tick,
            ..
        } => {
            assert!(enqueue_valid, "command was valid at enqueue tick=98");
            assert_eq!(receipt_tick, 101);
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::Compensate(
                    1003,
                    3,
                    88,
                    RejectReason::ExpiredAtReceipt
                ))
            );
        }
        other => panic!("expected Responded, got {other:?}"),
    }

    let status = rx.status();
    assert_eq!(status.executed_count, 1);
    assert_eq!(status.total_calls, 3);
    assert_eq!(rx.call_log().len(), 3);
    assert!(rx.call_log()[2].enqueue_valid_hint == Some(true));
    assert_eq!(rx.call_log()[2].receipt_tick, 101);

    let metrics = adapter.metrics_summary();
    assert_eq!(metrics.total_attempts, 3);
    assert_eq!(metrics.accepted_count, 1);
    assert_eq!(metrics.rejected_count, 2);
    assert_eq!(metrics.lost_ack_count, 0);
    assert_eq!(
        metrics.rejection_reason_counts.get("expired_at_receipt"),
        Some(&2)
    );
    assert!(!metrics.physical_hardware_timing_claimed);
    assert_eq!(metrics.timing_claim_scope, LOOPBACK_PROTOCOL_SCOPE_NOTICE);
    println!(
        "AU_I4_LIVE_METRICS scenario=s1_s2 calls={} executed={} metrics={}",
        status.total_calls,
        status.executed_count,
        metrics.to_json().to_canonical_string()
    );

    rx.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn scenario_3_and_4_stalled_regressed_and_unrelated_origin_discontinuity_over_loopback() {
    let dir = temp_state_dir("s3_s4");
    let state_file = dir.join("rx_state.json");
    let cmds = load_i4_commands();

    let rx = LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
        7,
        ["leased_cmd".into()],
        rx_clock(1, 100),
        &state_file,
    ))
    .expect("start receiver");
    let mut adapter =
        LoopbackCommandAdapter::from_addr(rx.endpoint(), allow_caps()).expect("create adapter");

    // Scenario 4a: Unrelated clock origin command rejected at authoritative receiver boundary.
    let c_foreign = &cmds["cmd_unrelated_origin"];
    let out_foreign = adapter
        .send_command(
            c_foreign,
            &ClockSample {
                clock_origin_id: "foreign-wall-clock-z".into(),
                epoch: 1,
                tick: 100,
            },
        )
        .expect("send unrelated origin");
    match out_foreign {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::RejectStale(
                    1004,
                    4,
                    RejectReason::UnrelatedClockOrigin
                ))
            );
        }
        other => panic!("expected Responded, got {other:?}"),
    }

    // Scenario 3a: Stalled clock (2 consecutive identical ticks > max_stall_ticks=1) latches discontinuity.
    rx.observe_clock(&rx_clock(1, 100)).unwrap();
    assert!(rx.status().authority_valid);
    rx.observe_clock(&rx_clock(1, 100)).unwrap();
    assert!(!rx.status().authority_valid);
    assert_eq!(rx.status().discontinuity, DiscontinuityKind::StalledClock);

    let c_ok = &cmds["cmd_exact_deadline_inclusive"];
    let out_stalled = adapter
        .send_command(c_ok, &rx_clock(1, 100))
        .expect("send during stall");
    match out_stalled {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::HoldUntilFreshEpoch(
                    1001,
                    DiscontinuityKind::StalledClock
                ))
            );
        }
        other => panic!("expected HoldUntilFreshEpoch, got {other:?}"),
    }

    // Stale epoch-1 witness MUST fail; fresh monotonic epoch-2 witness clears discontinuity.
    assert!(
        rx.revalidate_epoch(&EpochEvidence {
            clock_origin_id: "rx-mono-clock-a".into(),
            new_epoch: 1,
            initial_tick: 10,
            quorum_attested: true,
            monotone_proof: true,
            drain_completed: true,
        })
        .is_err()
    );
    rx.revalidate_epoch(&EpochEvidence {
        clock_origin_id: "rx-mono-clock-a".into(),
        new_epoch: 2,
        initial_tick: 10,
        quorum_attested: true,
        monotone_proof: true,
        drain_completed: true,
    })
    .expect("fresh epoch 2 witness");

    let c_ep2 = &cmds["cmd_post_epoch2_fresh"];
    let out_ep2 = adapter
        .send_command(c_ep2, &rx_clock(2, 10))
        .expect("send epoch 2 cmd");
    match out_ep2 {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Accepted(2001, 6, 10, c_ep2.command_digest())
            );
        }
        other => panic!("expected Accepted, got {other:?}"),
    }

    // Scenario 3b: Regressing clock (epoch 2 tick 10 -> 9) latches RegressedClock;
    // advancing tick to 11 CANNOT silently clear it!
    rx.observe_clock(&rx_clock(2, 9)).unwrap();
    rx.observe_clock(&rx_clock(2, 11)).unwrap();
    assert!(!rx.status().authority_valid);
    assert_eq!(rx.status().discontinuity, DiscontinuityKind::RegressedClock);
    let c_ep2_next = ExpiringCommand {
        request_id: 2002,
        sequence: 7,
        ..c_ep2.clone()
    };
    let out_reg = adapter
        .send_command(&c_ep2_next, &rx_clock(2, 11))
        .expect("send during regression latch");
    match out_reg {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::HoldUntilFreshEpoch(
                    2002,
                    DiscontinuityKind::RegressedClock
                ))
            );
        }
        other => panic!("expected HoldUntilFreshEpoch(RegressedClock), got {other:?}"),
    }

    // Scenario 4b: Foreign clock sample latches UnrelatedOrigin discontinuity.
    rx.observe_clock(&ClockSample {
        clock_origin_id: "foreign-wall-clock-z".into(),
        epoch: 2,
        tick: 12,
    })
    .unwrap();
    assert_eq!(
        rx.status().discontinuity,
        DiscontinuityKind::UnrelatedOrigin("rx-mono-clock-a".into(), "foreign-wall-clock-z".into())
    );
    assert_eq!(rx.status().executed_count, 1);

    rx.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn scenario_5_and_6_lost_ack_duplicate_replay_and_persisted_restart_suppression() {
    let dir = temp_state_dir("s5_s6");
    let state_file = dir.join("rx_state.json");
    let cmds = load_i4_commands();

    let rx = LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
        7,
        ["leased_cmd".into()],
        rx_clock(1, 100),
        &state_file,
    ))
    .expect("start receiver");
    let mut adapter =
        LoopbackCommandAdapter::from_addr(rx.endpoint(), allow_caps()).expect("create adapter");

    // Scenario 5: Inject real wire lost-ACK -> receiver executes & persists dedup entry,
    // drops TCP ACK; adapter observes real LostAck on the wire!
    rx.inject_drop_next_ack().unwrap();
    let c_lost = &cmds["cmd_lost_ack_and_replay"];
    let first = adapter
        .send_command(c_lost, &rx_clock(1, 100))
        .expect("send with lost ACK");
    assert!(
        matches!(
            first,
            AdapterDispatchOutcome::LostAck {
                request_id: 1005,
                sequence: 5,
                enqueue_valid: true,
                ..
            }
        ),
        "expected LostAck on wire, got {first:?}"
    );
    assert_eq!(rx.status().executed_count, 1);
    assert_eq!(rx.call_log().len(), 1);
    assert!(rx.call_log()[0].persisted_before_ack);
    assert!(!rx.call_log()[0].ack_sent);

    // Immediate delayed duplicate replay over live TCP -> suppressed with DuplicateCommand!
    let replay_live = adapter
        .send_command(c_lost, &rx_clock(1, 100))
        .expect("send delayed duplicate");
    match replay_live {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::RejectStale(
                    1005,
                    5,
                    RejectReason::DuplicateCommand
                ))
            );
        }
        other => panic!("expected duplicate suppression, got {other:?}"),
    }
    assert_eq!(rx.status().executed_count, 1);

    // Verify 0600 permissions on persisted state file (Unix).
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&state_file).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "persisted receiver state must be 0600");
    }

    // Scenario 6: Shut down receiver completely and restart from persisted state file at tick=105!
    rx.shutdown();

    // Restart with wrong owner_id MUST fail closed!
    let wrong_owner_restart =
        LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
            999,
            ["leased_cmd".into()],
            rx_clock(1, 105),
            &state_file,
        ));
    assert!(matches!(
        wrong_owner_restart,
        Err(ReceiverBindingError::InvalidState(_))
    ));

    let rx_restarted = LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
        7,
        ["leased_cmd".into()],
        rx_clock(1, 105),
        &state_file,
    ))
    .expect("restart receiver from persisted state");
    assert_eq!(rx_restarted.status().executed_count, 1);
    assert_eq!(rx_restarted.status().last_executed_seq, 5);
    assert_eq!(rx_restarted.status().dedup_len, 1);
    assert_eq!(rx_restarted.status().last_tick, 105);

    adapter.set_endpoint(rx_restarted.endpoint()).unwrap();

    // Post-restart replay of executed cmd_lost_ack_and_replay -> STILL DuplicateCommand,
    // and call_index strictly continues at 3 (persisted across restart)!
    let replay_after_restart = adapter
        .send_command(c_lost, &rx_clock(1, 105))
        .expect("replay after restart");
    match replay_after_restart {
        AdapterDispatchOutcome::Responded {
            call_index,
            decision,
            ..
        } => {
            assert_eq!(call_index, 3);
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::RejectStale(
                    1005,
                    5,
                    RejectReason::DuplicateCommand
                ))
            );
        }
        other => panic!("expected DuplicateCommand after restart, got {other:?}"),
    }

    // Post-restart expired command (seq=6, deadline=100 < resume tick=105) -> ExpiredAtReceipt!
    let c_exp_post = ExpiringCommand {
        sequence: 6,
        ..cmds["cmd_delayed_past_deadline"].clone()
    };
    let exp_after_restart = adapter
        .send_command(&c_exp_post, &rx_clock(1, 98))
        .expect("send expired after restart");
    match exp_after_restart {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::Compensate(
                    1003,
                    6,
                    88,
                    RejectReason::ExpiredAtReceipt
                ))
            );
        }
        other => panic!("expected ExpiredAtReceipt after restart, got {other:?}"),
    }
    assert_eq!(rx_restarted.status().executed_count, 1);

    let metrics = adapter.metrics_summary();
    assert_eq!(metrics.total_attempts, 4);
    assert_eq!(metrics.lost_ack_count, 1);
    assert_eq!(metrics.rejected_count, 3);
    assert!(metrics.max_wire_rtt_ns > 0);
    assert_eq!(
        metrics.to_json().req_str("timing_claim_scope").unwrap(),
        LOOPBACK_PROTOCOL_SCOPE_NOTICE
    );
    println!(
        "AU_I4_LIVE_METRICS scenario=s5_s6 calls_after_restart={} executed={} metrics={}",
        rx_restarted.call_log().len(),
        rx_restarted.status().executed_count,
        metrics.to_json().to_canonical_string()
    );

    rx_restarted.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn scenario_7_limited_device_capability_refusal_open_assumptions_and_adapter_guards() {
    let dir = temp_state_dir("s7");
    let cmds = load_i4_commands();

    let limited_caps = ReceiverEnforcementCaps {
        enforces_epoch: false,
        enforces_receipt_deadline: false,
        ..ReceiverEnforcementCaps::full()
    };

    // 7a: Under StrictRefuseGaps, binding MUST be refused with exact missing checks.
    let strict_cfg = LoopbackReceiverConfig {
        owner_id: 7,
        allowed_capabilities: BTreeSet::from(["leased_cmd".into()]),
        initial_clock: rx_clock(1, 100),
        max_stall_ticks: 1,
        dedup_capacity: 16,
        enforcement_caps: limited_caps,
        binding_policy: BindingPolicy::StrictRefuseGaps,
        state_file: dir.join("strict_refused.json"),
    };
    let err = match LoopbackExpiringReceiver::start(strict_cfg) {
        Err(e) => e,
        Ok(_) => panic!("strict policy must refuse limited device"),
    };
    assert_eq!(
        err,
        ReceiverBindingError::RefusedMissingCapabilities {
            missing_checks: vec![
                EnforcementCheck::EpochCheck,
                EnforcementCheck::ReceiptDeadlineCheck,
            ],
            timing_claim_scope: LOOPBACK_PROTOCOL_SCOPE_NOTICE,
        }
    );

    // 7b: Under AllowDeclaredOpenAssumptions, binds ONLY with explicit named OpenAssumptions
    //     surfaced in receiver status, call log, AND every live wire response!
    let open_cfg = LoopbackReceiverConfig {
        owner_id: 7,
        allowed_capabilities: BTreeSet::from(["leased_cmd".into()]),
        initial_clock: rx_clock(1, 100),
        max_stall_ticks: 1,
        dedup_capacity: 16,
        enforcement_caps: limited_caps,
        binding_policy: BindingPolicy::AllowDeclaredOpenAssumptions,
        state_file: dir.join("open_assumptions.json"),
    };
    let rx =
        LoopbackExpiringReceiver::start(open_cfg).expect("bind with explicit open assumptions");
    let expected_assumptions = vec![
        OpenAssumption {
            missing_check: EnforcementCheck::EpochCheck,
            assumption_name: "external_receiver_monotonic_epoch_check",
        },
        OpenAssumption {
            missing_check: EnforcementCheck::ReceiptDeadlineCheck,
            assumption_name: "external_receiver_deadline_at_receipt",
        },
    ];
    assert_eq!(
        rx.status().binding_decision,
        BindingDecision::BoundWithOpenAssumptions(expected_assumptions.clone())
    );
    assert_eq!(rx.status().open_assumptions, expected_assumptions);

    let mut adapter =
        LoopbackCommandAdapter::from_addr(rx.endpoint(), allow_caps()).expect("create adapter");
    let out = adapter
        .send_command(&cmds["cmd_exact_deadline_inclusive"], &rx_clock(1, 100))
        .expect("send over open-assumption receiver");
    match out {
        AdapterDispatchOutcome::Responded {
            open_assumptions,
            decision,
            ..
        } => {
            assert!(decision.is_accepted());
            assert_eq!(open_assumptions, expected_assumptions);
        }
        other => panic!("expected Responded, got {other:?}"),
    }
    assert_eq!(rx.call_log()[0].open_assumptions, expected_assumptions);

    // 7c: Adapter fail-closed capability manifest & loopback-only enforcement.
    assert!(LoopbackCommandAdapter::new("192.0.2.1:9000", allow_caps()).is_err());
    let no_tcp = CapabilityManifest {
        allow_tcp_send: false,
        ..allow_caps()
    };
    assert!(LoopbackCommandAdapter::from_addr(rx.endpoint(), no_tcp).is_err());
    let wrong_effect_caps = CapabilityManifest {
        allowed_effects: vec!["other_port".into()],
        allow_tcp_send: true,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };
    let mut blocked_adapter =
        LoopbackCommandAdapter::from_addr(rx.endpoint(), wrong_effect_caps).unwrap();
    assert!(
        blocked_adapter
            .send_command(&cmds["cmd_exact_deadline_inclusive"], &rx_clock(1, 100))
            .is_err()
    );

    rx.shutdown();
    let _ = fs::remove_dir_all(&dir);
}
