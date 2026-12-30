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
use std::io::{Read, Write};
use std::net::TcpStream;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::Hasher;
use wrela_serve_core::CapabilityManifest;
use wrela_serve_core::profiles::expiring::{
    BindingDecision, BindingPolicy, ClockSample, CommandDecision, DEFAULT_MAX_SKEW_TICKS,
    DiscontinuityKind, EnforcementCheck, EpochEvidence, ExpiringCommand, OpenAssumption,
    ReceiverEnforcementCaps, RejectReason, SafeResponse,
};
use wrela_sidecars::profiles::loopback_receiver::{
    AdapterDispatchOutcome, LOOPBACK_PROTOCOL_SCOPE_NOTICE, LOOPBACK_WIRE_MAGIC,
    LoopbackCommandAdapter, LoopbackExpiringReceiver, LoopbackReceiverConfig,
    RECEIVER_STATE_DIGEST_DOMAIN, ReceiverBindingError, command_from_json, command_to_json,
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
        max_skew_ticks: DEFAULT_MAX_SKEW_TICKS,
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
        max_skew_ticks: DEFAULT_MAX_SKEW_TICKS,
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

fn send_raw_wex1_frame(
    addr: std::net::SocketAddr,
    payload: &[u8],
) -> Result<Vec<u8>, std::io::Error> {
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(2))?;
    s.set_read_timeout(Some(Duration::from_secs(2)))?;
    s.set_write_timeout(Some(Duration::from_secs(2)))?;
    let mut hdr = [0u8; 8];
    hdr[..4].copy_from_slice(&LOOPBACK_WIRE_MAGIC);
    hdr[4..].copy_from_slice(&(payload.len() as u32).to_be_bytes());
    s.write_all(&hdr)?;
    s.write_all(payload)?;
    s.flush()?;
    let mut out = Vec::new();
    s.read_to_end(&mut out)?;
    Ok(out)
}

fn resign_state_json(mut entries: Vec<(String, JsonValue)>) -> String {
    entries.retain(|(k, _)| k != "state_sha256");
    let body = JsonValue::Object(entries.clone());
    let mut h = Hasher::new();
    h.update_domain(RECEIVER_STATE_DIGEST_DOMAIN);
    h.update(body.to_canonical_string().as_bytes());
    let digest = h.finalize().to_hex();
    entries.push(("state_sha256".into(), JsonValue::Str(digest)));
    JsonValue::Object(entries).to_canonical_string()
}

fn replace_obj_key(entries: &mut Vec<(String, JsonValue)>, key: &str, val: JsonValue) {
    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| k == key) {
        *slot = val;
    } else {
        entries.push((key.into(), val));
    }
}

#[test]
fn audit_regressions_jumped_epoch_fault_skew_policy_bumped_seq_and_wire_schema() {
    let dir = temp_state_dir("audit_regressions");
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

    // 1. Authoritative receiver max_skew_ticks=16 rejects cmd.max_skew_ticks=u64::MAX over live TCP!
    let wide_skew_cmd = ExpiringCommand {
        request_id: 9001,
        sequence: 1,
        issued_tick: 100,
        deadline_tick: 120,
        max_skew_ticks: u64::MAX,
        ..cmds["cmd_lost_ack_and_replay"].clone()
    };
    match adapter
        .send_command(&wide_skew_cmd, &rx_clock(1, 100))
        .expect("send wide skew cmd")
    {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::RejectStale(
                    9001,
                    1,
                    RejectReason::SkewExceeded
                ))
            );
        }
        other => panic!("expected SkewExceeded, got {other:?}"),
    }
    assert_eq!(rx.status().executed_count, 0);

    // 2. Bumped-sequence retry: (1005, 5) accepted -> (1005, 6) rejected as DuplicateCommand
    //    while (9999, 5) rejected as StaleSequence!
    let c1005 = &cmds["cmd_lost_ack_and_replay"];
    match adapter
        .send_command(c1005, &rx_clock(1, 100))
        .expect("send (1005, 5)")
    {
        AdapterDispatchOutcome::Responded { decision, .. } => assert!(decision.is_accepted()),
        other => panic!("expected accepted, got {other:?}"),
    }
    let bumped = ExpiringCommand {
        sequence: 6,
        ..c1005.clone()
    };
    match adapter
        .send_command(&bumped, &rx_clock(1, 100))
        .expect("send bumped (1005, 6)")
    {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::RejectStale(
                    1005,
                    6,
                    RejectReason::DuplicateCommand
                ))
            );
        }
        other => panic!("expected DuplicateCommand, got {other:?}"),
    }
    let fresh_stale = ExpiringCommand {
        request_id: 9999,
        sequence: 5,
        ..c1005.clone()
    };
    match adapter
        .send_command(&fresh_stale, &rx_clock(1, 100))
        .expect("send stale (9999, 5)")
    {
        AdapterDispatchOutcome::Responded { decision, .. } => {
            assert_eq!(
                decision,
                CommandDecision::Rejected(SafeResponse::RejectStale(
                    9999,
                    5,
                    RejectReason::StaleSequence
                ))
            );
        }
        other => panic!("expected StaleSequence, got {other:?}"),
    }
    assert_eq!(rx.status().executed_count, 1);

    // 3. Wire request schema_version != 1 and unknown top-level / command keys MUST be rejected!
    let calls_before_wire = rx.status().total_calls;
    let bad_ver_req = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(2)),
        ("enqueue_valid_hint", JsonValue::Bool(true)),
        (
            "command",
            command_to_json(&cmds["cmd_exact_deadline_inclusive"]),
        ),
    ]);
    let resp_ver = send_raw_wex1_frame(rx.endpoint(), bad_ver_req.to_canonical_string().as_bytes())
        .expect("send bad schema_version");
    assert!(
        resp_ver.is_empty(),
        "schema_version=2 must close without response"
    );

    let bad_top_key = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("enqueue_valid_hint", JsonValue::Bool(true)),
        ("unknown_top", JsonValue::Uint(1)),
        (
            "command",
            command_to_json(&cmds["cmd_exact_deadline_inclusive"]),
        ),
    ]);
    let resp_top = send_raw_wex1_frame(rx.endpoint(), bad_top_key.to_canonical_string().as_bytes())
        .expect("send unknown top key");
    assert!(
        resp_top.is_empty(),
        "unknown top-level wire key must be rejected"
    );

    let mut bad_cmd_entries = command_to_json(&cmds["cmd_exact_deadline_inclusive"])
        .as_object()
        .unwrap()
        .to_vec();
    bad_cmd_entries.push(("injected_cmd_field".into(), JsonValue::Bool(true)));
    let bad_cmd_req = JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("enqueue_valid_hint", JsonValue::Bool(true)),
        ("command", JsonValue::Object(bad_cmd_entries)),
    ]);
    let resp_cmd = send_raw_wex1_frame(rx.endpoint(), bad_cmd_req.to_canonical_string().as_bytes())
        .expect("send unknown cmd key");
    assert!(
        resp_cmd.is_empty(),
        "unknown command wire key must be rejected"
    );
    assert_eq!(rx.status().total_calls, calls_before_wire);
    assert_eq!(rx.status().executed_count, 1);

    // 4. Faults inside an unvalidated jumped epoch (regression, stall, unrelated origin)
    //    MUST reject new_epoch == max_observed_epoch and accept ONLY strictly greater epochs!
    let ev = |ep: u64| EpochEvidence {
        clock_origin_id: "rx-mono-clock-a".into(),
        new_epoch: ep,
        initial_tick: 10,
        quorum_attested: true,
        monotone_proof: true,
        drain_completed: true,
    };
    // 4a: Regression inside jumped epoch 2 -> epoch 2 rejected, epoch 3 accepted.
    rx.observe_clock(&rx_clock(2, 10)).unwrap();
    assert_eq!(
        rx.status().discontinuity,
        DiscontinuityKind::EpochJumped(1, 2)
    );
    rx.observe_clock(&rx_clock(2, 9)).unwrap();
    assert_eq!(rx.status().discontinuity, DiscontinuityKind::RegressedClock);
    assert!(rx.revalidate_epoch(&ev(2)).is_err());
    rx.revalidate_epoch(&ev(3)).expect("epoch 3 succeeds");

    // 4b: Stall inside jumped epoch 4 -> epoch 4 rejected, epoch 5 accepted.
    rx.observe_clock(&rx_clock(4, 10)).unwrap();
    rx.observe_clock(&rx_clock(4, 10)).unwrap();
    rx.observe_clock(&rx_clock(4, 10)).unwrap();
    assert_eq!(rx.status().discontinuity, DiscontinuityKind::StalledClock);
    assert!(rx.revalidate_epoch(&ev(4)).is_err());
    rx.revalidate_epoch(&ev(5)).expect("epoch 5 succeeds");

    // 4c: Unrelated origin inside jumped epoch 6 -> epoch 6 rejected, epoch 7 accepted.
    rx.observe_clock(&rx_clock(6, 10)).unwrap();
    rx.observe_clock(&ClockSample {
        clock_origin_id: "foreign-origin".into(),
        epoch: 6,
        tick: 11,
    })
    .unwrap();
    assert!(matches!(
        rx.status().discontinuity,
        DiscontinuityKind::UnrelatedOrigin(..)
    ));
    assert!(rx.revalidate_epoch(&ev(6)).is_err());
    rx.revalidate_epoch(&ev(7)).expect("epoch 7 succeeds");
    assert_eq!(rx.status().epoch, 7);
    assert!(rx.status().authority_valid);

    rx.shutdown();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn slowloris_dribbling_peers_are_timed_out_without_starving_legitimate_requests_or_shutdown() {
    let dir = temp_state_dir("slowloris");
    let state_file = dir.join("rx_state.json");
    let cmds = load_i4_commands();

    let rx = LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
        7,
        ["leased_cmd".into()],
        rx_clock(1, 100),
        &state_file,
    ))
    .expect("start receiver");
    let endpoint = rx.endpoint();

    // Launch 4 Slowloris dribbling peers that send 1 byte every 150ms.
    let mut slow_threads = Vec::new();
    for _ in 0..4 {
        let ep = endpoint;
        slow_threads.push(thread::spawn(move || {
            let mut s =
                TcpStream::connect_timeout(&ep, Duration::from_secs(2)).expect("slow peer connect");
            let _ = s.set_read_timeout(Some(Duration::from_secs(5)));
            let _ = s.set_write_timeout(Some(Duration::from_secs(1)));
            let mut partial = Vec::with_capacity(40);
            partial.extend_from_slice(&LOOPBACK_WIRE_MAGIC);
            partial.extend_from_slice(&200u32.to_be_bytes());
            partial.extend_from_slice(b"{\"schema_version\":1,\"command\":{");
            let t0 = Instant::now();
            let mut disconnected = false;
            for b in partial {
                if s.write_all(&[b]).is_err() || s.flush().is_err() {
                    disconnected = true;
                    break;
                }
                thread::sleep(Duration::from_millis(150));
            }
            if !disconnected {
                let mut drain = [0u8; 16];
                disconnected = match s.read(&mut drain) {
                    Ok(0) => true,
                    Err(_) => true,
                    Ok(_) => false,
                };
            }
            (disconnected, t0.elapsed())
        }));
    }

    thread::sleep(Duration::from_millis(100));

    // Legitimate request MUST succeed promptly while Slowloris peers are actively dribbling!
    let mut adapter =
        LoopbackCommandAdapter::from_addr(endpoint, allow_caps()).expect("create adapter");
    let t_legit = Instant::now();
    let out = adapter
        .send_command(&cmds["cmd_exact_deadline_inclusive"], &rx_clock(1, 100))
        .expect("legitimate command succeeds despite slowloris peers");
    let legit_elapsed = t_legit.elapsed();
    assert!(
        legit_elapsed < Duration::from_secs(1),
        "legitimate request was starved by slowloris peers ({legit_elapsed:?})"
    );
    match out {
        AdapterDispatchOutcome::Responded { decision, .. } => assert!(decision.is_accepted()),
        other => panic!("expected accepted legitimate command, got {other:?}"),
    }

    // All 4 Slowloris peers MUST be timed out & closed without adding any call_log entry.
    for h in slow_threads {
        let (disconnected, elapsed) = h.join().expect("slow peer thread");
        assert!(
            disconnected,
            "slowloris peer must be disconnected after deadline"
        );
        assert!(
            elapsed < Duration::from_secs(5),
            "slowloris peer hung too long ({elapsed:?})"
        );
    }
    assert_eq!(rx.status().total_calls, 1);
    assert_eq!(rx.status().executed_count, 1);

    // An idle Slowloris peer opened right before shutdown MUST NOT hang `rx.shutdown()`!
    let mut idle_peer =
        TcpStream::connect_timeout(&endpoint, Duration::from_secs(2)).expect("idle peer connect");
    let _ = idle_peer.write_all(b"W");
    let _ = idle_peer.flush();
    thread::sleep(Duration::from_millis(30));

    let t_stop = Instant::now();
    rx.shutdown();
    let stop_elapsed = t_stop.elapsed();
    assert!(
        stop_elapsed < Duration::from_secs(1),
        "shutdown hung waiting for idle slowloris peer ({stop_elapsed:?})"
    );
    drop(idle_peer);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn persisted_state_tampering_and_dual_writer_lock_fail_closed() {
    let dir = temp_state_dir("state_hardening");
    let state_file = dir.join("rx_state.json");
    let cmds = load_i4_commands();

    let rx = LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
        7,
        ["leased_cmd".into()],
        rx_clock(1, 100),
        &state_file,
    ))
    .expect("start primary receiver");

    // 1. Dual-writer protection: second receiver on the same state_file MUST be refused!
    let dual_err = match LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
        7,
        ["leased_cmd".into()],
        rx_clock(1, 100),
        &state_file,
    )) {
        Err(e) => e,
        Ok(_) => panic!("dual-writer receiver on same state_file must be refused"),
    };
    let dual_msg = dual_err.to_string();
    assert!(
        dual_msg.contains("concurrent access refused") || dual_msg.contains("locked"),
        "expected lock contention message, got: {dual_msg}"
    );

    // Execute one command so dedup_ring / executed_count / last_executed_seq are populated.
    let mut adapter =
        LoopbackCommandAdapter::from_addr(rx.endpoint(), allow_caps()).expect("create adapter");
    assert!(matches!(
        adapter
            .send_command(&cmds["cmd_lost_ack_and_replay"], &rx_clock(1, 100))
            .expect("send command"),
        AdapterDispatchOutcome::Responded {
            decision: CommandDecision::Accepted(..),
            ..
        }
    ));
    rx.shutdown();

    let valid_text = fs::read_to_string(&state_file).expect("read valid rx_state.json");
    let valid_doc = parse_json(&valid_text).expect("parse valid rx_state.json");
    let base_entries = valid_doc.as_object().unwrap().to_vec();

    let expect_invalid = |label: &str, content: &str| {
        fs::write(&state_file, content).expect("write tampered state");
        let res = LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
            7,
            ["leased_cmd".into()],
            rx_clock(1, 100),
            &state_file,
        ));
        assert!(
            matches!(res, Err(ReceiverBindingError::InvalidState(_))),
            "tamper case '{label}' must fail with InvalidState, got {:?}",
            res.err()
        );
    };

    // 2. Raw tamper without updating state_sha256 -> digest mismatch!
    let mut raw_tampered = base_entries.clone();
    replace_obj_key(&mut raw_tampered, "next_call_index", JsonValue::Uint(99));
    expect_invalid(
        "raw_digest_mismatch",
        &JsonValue::Object(raw_tampered).to_canonical_string(),
    );

    // Helper to build a re-signed tampered guard state (testing defense-in-depth beyond digest).
    type JsonEntries = Vec<(String, JsonValue)>;
    let with_guard_edit = |edit_guard: &dyn Fn(&mut JsonEntries)| -> String {
        let mut top = base_entries.clone();
        let guard_slot = top
            .iter_mut()
            .find(|(k, _)| k == "guard")
            .expect("guard field");
        let mut g_entries = guard_slot.1.as_object().unwrap().to_vec();
        edit_guard(&mut g_entries);
        guard_slot.1 = JsonValue::Object(g_entries);
        resign_state_json(top)
    };

    // 3. Bad schema_version (even with re-signed digest!).
    let mut bad_schema = base_entries.clone();
    replace_obj_key(&mut bad_schema, "schema_version", JsonValue::Uint(2));
    expect_invalid("bad_schema_version", &resign_state_json(bad_schema));

    // 4. Unknown top-level key (even with re-signed digest!).
    let mut extra_top = base_entries.clone();
    extra_top.push(("unexpected_top_key".into(), JsonValue::Uint(1)));
    expect_invalid("unknown_top_key", &resign_state_json(extra_top));

    // 5. next_call_index == 0 (even with re-signed digest!).
    let mut zero_idx = base_entries.clone();
    replace_obj_key(&mut zero_idx, "next_call_index", JsonValue::Uint(0));
    expect_invalid("zero_next_call_index", &resign_state_json(zero_idx));

    // 6. Unknown guard key.
    expect_invalid(
        "unknown_guard_key",
        &with_guard_edit(&|g| g.push(("extra_guard_key".into(), JsonValue::Bool(true)))),
    );

    // 7. Inconsistent stall_count > max_stall_ticks while authority_valid=true (cleared latch!).
    expect_invalid(
        "cleared_stall_latch",
        &with_guard_edit(&|g| {
            replace_obj_key(g, "stall_count", JsonValue::Uint(5));
            replace_obj_key(g, "authority_valid", JsonValue::Bool(true));
        }),
    );

    // 8. Inconsistent dedup ring: duplicate request_id inside dedup_ring.
    expect_invalid(
        "duplicate_request_id_in_dedup_ring",
        &with_guard_edit(&|g| {
            replace_obj_key(g, "executed_count", JsonValue::Uint(2));
            replace_obj_key(g, "last_executed_seq", JsonValue::Uint(6));
            replace_obj_key(
                g,
                "dedup_ring",
                JsonValue::Array(vec![
                    JsonValue::Array(vec![JsonValue::Uint(1005), JsonValue::Uint(5)]),
                    JsonValue::Array(vec![JsonValue::Uint(1005), JsonValue::Uint(6)]),
                ]),
            );
        }),
    );

    // 9. Inconsistent dedup ring: seq > last_executed_seq.
    expect_invalid(
        "dedup_seq_exceeds_last_executed_seq",
        &with_guard_edit(&|g| {
            replace_obj_key(g, "last_executed_seq", JsonValue::Uint(4));
        }),
    );

    // 10. Capability escalation in persisted state vs receiver config.
    expect_invalid(
        "capability_escalation",
        &with_guard_edit(&|g| {
            replace_obj_key(
                g,
                "allowed_capabilities",
                JsonValue::Array(vec![
                    JsonValue::from("leased_cmd"),
                    JsonValue::from("admin_escalated"),
                ]),
            );
        }),
    );

    // 11. Tampered max_stall_ticks vs receiver config.
    expect_invalid(
        "tampered_max_stall_ticks",
        &with_guard_edit(&|g| {
            replace_obj_key(g, "max_stall_ticks", JsonValue::Uint(99));
        }),
    );

    // 12. Tampered max_skew_ticks vs receiver config.
    expect_invalid(
        "tampered_max_skew_ticks",
        &with_guard_edit(&|g| {
            replace_obj_key(g, "max_skew_ticks", JsonValue::Uint(999));
        }),
    );

    // 13. Restoring valid state file reloads cleanly with exact persisted counters!
    fs::write(&state_file, &valid_text).expect("restore valid state");
    let rx_ok = LoopbackExpiringReceiver::start(LoopbackReceiverConfig::full_enforced(
        7,
        ["leased_cmd".into()],
        rx_clock(1, 100),
        &state_file,
    ))
    .expect("valid persisted state reloads cleanly");
    assert_eq!(rx_ok.status().executed_count, 1);
    assert_eq!(rx_ok.status().last_executed_seq, 5);
    rx_ok.shutdown();
    let _ = fs::remove_dir_all(&dir);
}
