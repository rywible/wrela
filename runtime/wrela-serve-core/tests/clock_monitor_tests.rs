#![forbid(unsafe_code)]

//! Tier 1 clock/epoch policy, restart-persistent bounded temporal monitor,
//! canonical checkpoint migration, crash-safe swap rollback, and zero secret-leakage tests.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    atomic_write, classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_serve_core::PendingObligation;
use wrela_serve_core::{
    BuiltinReprCodec, CanonicalCheckpoint, CapabilityManifest, CheckpointImportRequest,
    ClockMonitorEvent, ClockMonitorSnapshot, ClockPolicy, ClockPolicyMode, ClockSample,
    ClockStepError, DurableClockState, EffectDesc, EpochRevalidationEvidence, HandlerDesc,
    MachineRuntimeMeta, SecretMask, ServeCoreConfig, ServeCoreRuntime, SwapCrashPoint,
    TemporalMonitor, TemporalOutcome, clock_monitor_path, contains_forbidden_u64_canary,
    import_checkpoint_atomic, inspect_resident_clock_monitor, recover_interrupted_replacement,
    secret_handoff_path,
};

const RET: u32 = 0x0000_8067;
static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_clock_monitor_tests_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn enc_addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}
fn enc_ld(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | (0x3 << 12) | ((rd & 0x1f) << 7) | 0x03
}
fn enc_sd(rs1: u32, rs2: u32, imm: i32) -> u32 {
    let u = (imm as u32) & 0x0fff;
    let hi = (u >> 5) & 0x7f;
    let lo = u & 0x1f;
    (hi << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x3 << 12) | (lo << 7) | 0x23
}
fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}

/// Minimal 2-word RV64IM counter machine: word[0] += arg0, word[1] preserved (can be secret!).
fn counter_rv64_words() -> Vec<u32> {
    vec![
        enc_ld(5, 10, 0),
        enc_ld(6, 10, 8),
        enc_add(5, 5, 13),
        enc_sd(16, 5, 0),
        enc_sd(16, 6, 8),
        enc_addi(10, 0, 0),
        enc_addi(11, 5, 0),
        enc_addi(12, 0, 0),
        RET,
    ]
}

fn admit_rv64_counter(cas: &CasStore, bid: BehaviorId, did: DeployId, kid: CoreKernelId) -> Digest {
    let words = counter_rv64_words();
    let bin = encode_program_bytes(&words);
    let bin_d = sha256(&bin);
    atomic_write(&cas.object_path(bin_d), &bin).unwrap();
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::rv64im_default(),
            bin_d,
            bin.len() as u64,
            2,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            None,
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 16, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(&words, false, CompositionStyle::Standalone),
            6,
            6,
            vec![
                "Lean default".into(),
                "Lean paranoid".into(),
                "lean4lean".into(),
                "nanoda".into(),
                "con-leche".into(),
                "con-ron".into(),
            ],
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    let body_bytes = receipt.body.canonical_json_bytes();
    atomic_write(&cas.object_path(sha256(&body_bytes)), &body_bytes).unwrap();
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let lock = cas.lock_exclusive().unwrap();
    let mut arch = cas
        .read_archive_with_lock(&lock, bid)
        .unwrap()
        .map(|(_, a)| a)
        .unwrap_or_default();
    drop(lock);
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = arch.to_json().to_canonical_string().into_bytes();
    let ab_d = sha256(&ab);
    atomic_write(&cas.object_path(ab_d), &ab).unwrap();
    let arch_slot = HeadSlot::Archive(bid);
    let arec = InstallRecord {
        schema_version: 1,
        kind: arch_slot.kind(),
        slot: arch_slot.canonical_slot_key(),
        target_digest: ab_d,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "clock monitor test archive".into(),
    };
    let arec_bytes = arec.to_json().to_canonical_string().into_bytes();
    let arec_d = sha256(&arec_bytes);
    atomic_write(&cas.object_path(arec_d), &arec_bytes).unwrap();
    atomic_write(
        &cas.head_path(&arch_slot),
        ChecksummedHead::new(&arch_slot.canonical_slot_key(), arec_d)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();

    let mut idx = CandidateIndex::new(bid);
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let idx_bytes = idx.to_json().to_canonical_string().into_bytes();
    let idx_d = sha256(&idx_bytes);
    atomic_write(&cas.object_path(idx_d), &idx_bytes).unwrap();
    let cand_slot = HeadSlot::Candidates(bid);
    let rec = InstallRecord {
        schema_version: 1,
        kind: cand_slot.kind(),
        slot: cand_slot.canonical_slot_key(),
        target_digest: idx_d,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "clock monitor test install".into(),
    };
    let rec_bytes = rec.to_json().to_canonical_string().into_bytes();
    let rec_d = sha256(&rec_bytes);
    atomic_write(&cas.object_path(rec_d), &rec_bytes).unwrap();
    atomic_write(
        &cas.head_path(&cand_slot),
        ChecksummedHead::new(&cand_slot.canonical_slot_key(), rec_d)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    receipt.receipt_id
}

fn counter_meta(bid: BehaviorId, did: DeployId, with_secret_word1: bool) -> MachineRuntimeMeta {
    let mut secret_mask = SecretMask::default();
    if with_secret_word1 {
        secret_mask.word_indices.insert(1);
    }
    MachineRuntimeMeta {
        spec_name: "clock_counter".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 2,
        durable_word_indices: vec![0, 1],
        default_init_words: vec![0, 0],
        abi_secret_indices: Vec::new(),
        secret_mask,
        handlers: vec![HandlerDesc {
            cmd_id: 0,
            name: "add".into(),
            arg_count: 1,
        }],
        effects: Vec::<EffectDesc>::new(),
        max_effects: 0,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: None,
    }
}

fn empty_manifest() -> CapabilityManifest {
    CapabilityManifest {
        allowed_effects: Vec::new(),
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    }
}

#[test]
fn clock_policy_separates_all_five_verdicts_and_satisfied() {
    let bid = BehaviorId::new(sha256(b"verdict_separation"));
    let policy = ClockPolicy {
        mode: ClockPolicyMode::AuthoritativeEpochClock,
        max_step_delta: 20,
        max_stall_ticks: 2,
        max_skew_ticks: 4,
        max_pending_deadlines: 8,
        default_deadline_ticks: 5,
        reject_active_reuse: true,
        require_clock: true,
    };

    // 1. MissingClock
    let mut m_missing =
        TemporalMonitor::new(bid, policy.clone(), DurableClockState::missing("host-a")).unwrap();
    m_missing.step(ClockMonitorEvent::Trigger {
        correlation_id: 1,
        deadline_ticks: Some(5),
        obligation_tag: "req".into(),
        sample: None,
    });
    assert!(matches!(
        m_missing.outcome(),
        TemporalOutcome::MissingClock { .. }
    ));
    assert_eq!(m_missing.outcome().kind_str(), "missing_clock");

    // 2. FailedEnvironmentAssumption (regression, skew, stall, peer skew)
    let mut m_reg = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    m_reg.step(ClockMonitorEvent::ClockTick {
        sample: ClockSample::new(1, 9),
        env_ok: true,
    });
    assert!(matches!(
        m_reg.outcome(),
        TemporalOutcome::FailedEnvironmentAssumption { ref fault } if fault.kind == "clock_regression"
    ));

    let mut m_skew = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    m_skew.step(ClockMonitorEvent::ClockTick {
        sample: ClockSample::new(1, 50),
        env_ok: true,
    });
    assert!(matches!(
        m_skew.outcome(),
        TemporalOutcome::FailedEnvironmentAssumption { ref fault } if fault.kind == "clock_skew"
    ));

    let mut m_peer_skew = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    m_peer_skew.step(ClockMonitorEvent::PeerSkewCheck {
        peer_sample: ClockSample::new(1, 20),
    });
    assert!(matches!(
        m_peer_skew.outcome(),
        TemporalOutcome::FailedEnvironmentAssumption { ref fault } if fault.kind == "clock_skew"
    ));

    let mut m_stall = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    for _ in 0..=policy.max_stall_ticks {
        m_stall.step(ClockMonitorEvent::ClockTick {
            sample: ClockSample::new(1, 10),
            env_ok: true,
        });
    }
    assert!(matches!(
        m_stall.outcome(),
        TemporalOutcome::FailedEnvironmentAssumption { ref fault } if fault.kind == "stalled_time"
    ));

    // 3. PendingResponse (open obligation within deadline is NEVER reported Satisfied!)
    let mut m_pend = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    m_pend.step(ClockMonitorEvent::Trigger {
        correlation_id: 42,
        deadline_ticks: Some(10),
        obligation_tag: "commit".into(),
        sample: Some(ClockSample::new(1, 11)),
    });
    m_pend.step(ClockMonitorEvent::ClockTick {
        sample: ClockSample::new(1, 15),
        env_ok: true,
    });
    assert!(matches!(
        m_pend.outcome(),
        TemporalOutcome::PendingResponse {
            pending_count: 1,
            oldest_correlation_id: 42,
            next_deadline_tick: 21
        }
    ));
    assert!(!m_pend.outcome().is_satisfied());

    // 4. ViolatedGuarantee (exact boundary: tick == deadline ok, tick == deadline + 1 violated!)
    let mut m_hit = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    m_hit.step(ClockMonitorEvent::Trigger {
        correlation_id: 77,
        deadline_ticks: Some(5),
        obligation_tag: "boundary".into(),
        sample: Some(ClockSample::new(1, 10)),
    });
    m_hit.step(ClockMonitorEvent::Response {
        correlation_id: 77,
        sample: Some(ClockSample::new(1, 15)),
    });
    assert!(matches!(
        m_hit.outcome(),
        TemporalOutcome::Satisfied {
            resolved_count: 1,
            ..
        }
    ));

    let mut m_miss = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    m_miss.step(ClockMonitorEvent::Trigger {
        correlation_id: 78,
        deadline_ticks: Some(5),
        obligation_tag: "boundary_miss".into(),
        sample: Some(ClockSample::new(1, 10)),
    });
    m_miss.step(ClockMonitorEvent::ClockTick {
        sample: ClockSample::new(1, 16),
        env_ok: true,
    });
    assert!(matches!(
        m_miss.outcome(),
        TemporalOutcome::ViolatedGuarantee { ref witness }
            if witness.correlation_id == 78
                && witness.trigger_tick == 10
                && witness.deadline_tick == 15
                && witness.observed_tick == 16
    ));

    // 5. OperationalFault (active correlation reuse / capacity overflow / failed revalidation)
    let mut m_op = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    m_op.step(ClockMonitorEvent::OperationalError {
        reason: "corrupted clock WAL".into(),
    });
    assert!(matches!(
        m_op.outcome(),
        TemporalOutcome::OperationalFault { .. }
    ));
    assert_eq!(m_op.outcome().kind_str(), "operational_fault");

    // Verify all 6 JSON verdict tags are distinct and round-trip cleanly.
    let mut seen_kinds = BTreeMap::new();
    for mon in [&m_missing, &m_reg, &m_pend, &m_miss, &m_op, &m_hit] {
        let diag = mon.diagnostics();
        let json_str = diag.to_json().to_pretty_string();
        let parsed = parse_json(&json_str).unwrap();
        let v = parsed.req_str("verdict").unwrap().to_string();
        seen_kinds.insert(v, true);
    }
    assert_eq!(seen_kinds.len(), 6);
}

#[test]
fn epoch_rollback_blocked_and_reboot_suspends_authority_until_revalidation() {
    let clk0 = DurableClockState::init(1, 50, "host-a");
    assert!(clk0.authorize_lease_checked(1, 100));

    // Reboot to epoch 2 suspends authority immediately and resets boot-local counters.
    let clk1 = clk0
        .reboot_or_migrate_epoch(2, 0, Some("host-a-rebooted"), true)
        .unwrap();
    assert_eq!(clk1.clock_epoch, 2);
    assert_eq!(clk1.max_observed_epoch, 2);
    assert_eq!(clk1.last_authorized_epoch, 1);
    assert_eq!(clk1.reboot_count, 1);
    assert!(!clk1.authority_valid);
    assert!(!clk1.authorize_lease_checked(1, 100));
    assert!(!clk1.authorize_lease_checked(2, 100));

    // Epoch rollback (2 -> 1) MUST be strictly rejected to block expired-lease resurrection!
    let policy = ClockPolicy::authoritative_default();
    assert_eq!(
        clk1.step_sample(ClockSample::new(1, 51), &policy),
        Err(ClockStepError::EpochRollback)
    );
    assert_eq!(
        clk1.reboot_or_migrate_epoch(1, 0, None, true),
        Err(ClockStepError::EpochRollback)
    );
    // Same-epoch reboot/migrate returns RevalidationFailed matching ClockMonitor.lean 1-to-1.
    assert_eq!(
        clk1.reboot_or_migrate_epoch(2, 0, None, true),
        Err(ClockStepError::RevalidationFailed)
    );

    // Incomplete revalidation evidence fails closed.
    assert_eq!(
        clk1.revalidate_epoch(EpochRevalidationEvidence {
            expected_epoch: 2,
            quorum_attested: true,
            epoch_monotone_proof: false,
            drain_completed: true,
        }),
        Err(ClockStepError::RevalidationFailed)
    );

    // Valid monotonic revalidation restores authority on epoch 2 ONLY.
    let clk2 = clk1
        .revalidate_epoch(EpochRevalidationEvidence {
            expected_epoch: 2,
            quorum_attested: true,
            epoch_monotone_proof: true,
            drain_completed: true,
        })
        .unwrap();
    assert!(clk2.authority_valid);
    assert_eq!(clk2.last_authorized_epoch, 2);
    assert!(clk2.authorize_lease_checked(2, 100));
    assert!(!clk2.authorize_lease_checked(1, 100));
}

#[test]
fn runtime_restart_checkpoint_migration_rollback_and_zero_secret_leakage() {
    let dir = fresh_temp_dir("runtime_checkpoint");
    let cas = CasStore::new(dir.join(".cas"));
    let bid = BehaviorId::new(sha256(b"clock_counter_bid"));
    let did = DeployId::new(sha256(b"clock_counter_did"));
    let kid = CoreKernelId::new(sha256(b"clock_counter_kid"));
    let rcpt = admit_rv64_counter(&cas, bid, did, kid);

    let meta = counter_meta(bid, did, true);
    let manifest = empty_manifest();
    let state_file = dir.join("svc_state.json");
    let secret_canary: u64 = 0x5EC7_E7CA_CAFE_BABE;

    // 1. Start runtime with secret word[1] + persistent clock monitor, arm obligations, step guest.
    let mut rt = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file.clone()),
            init_state: Some(vec![10, secret_canary]),
            allow_budget_mismatch: true,
            receipt_id: Some(rcpt),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    rt.attach_clock_monitor(
        ClockPolicy::authoritative_default(),
        DurableClockState::init(1, 5, "host-1"),
    )
    .unwrap();

    let ev = parse_json(
        r#"{"handler":"add","args":[7],"clock":{"epoch":1,"tick":6},"clock_action":"trigger","correlation_id":555,"deadline_ticks":10}"#,
    )
    .unwrap();
    let _ = rt.process_event(&ev).unwrap();
    assert_eq!(rt.state()[0], 17);
    assert_eq!(rt.clock_monitor().unwrap().active_obligations().len(), 1);

    // Verify persisted clock monitor snapshot NEVER contains the secret canary!
    let cmp = clock_monitor_path(&state_file);
    let raw_cm = fs::read_to_string(&cmp).unwrap();
    assert!(
        !contains_forbidden_u64_canary(&raw_cm, secret_canary),
        "secret canary leaked into persisted clock monitor snapshot!"
    );
    let inspected = inspect_resident_clock_monitor(&state_file)
        .unwrap()
        .expect("companion clock monitor must exist");
    assert_eq!(inspected.active_obligations.len(), 1);
    assert_eq!(inspected.active_obligations[0].correlation_id, 555);

    // 2. Kill/restart runtime: outstanding deadline 555 must survive automatically!
    drop(rt);
    let rt2 = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file.clone()),
            allow_budget_mismatch: true,
            receipt_id: Some(rcpt),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    assert_eq!(rt2.state()[0], 17);
    assert_eq!(rt2.clock_monitor().unwrap().active_obligations().len(), 1);
    assert_eq!(
        rt2.clock_monitor().unwrap().active_obligations()[0].correlation_id,
        555
    );

    // 3. Export CanonicalCheckpoint with authenticated ClockMonitorSnapshot & isolated secret handoff.
    let cp_path = dir.join("cp.json");
    let handoff = secret_handoff_path(&cp_path);
    let schema = meta.checkpoint_schema_fields();
    let codec = BuiltinReprCodec::Direct;
    let cp = rt2
        .export_checkpoint(&codec, schema.clone(), 1, Some(&handoff))
        .unwrap();
    assert!(cp.clock_monitor.is_some());
    cp.save_atomic(&cp_path, cas.root()).unwrap();
    let raw_cp = fs::read_to_string(&cp_path).unwrap();
    assert!(!contains_forbidden_u64_canary(&raw_cp, secret_canary));
    drop(rt2);

    // 4. Simulate interrupted checkpoint swap crash -> recover_interrupted_replacement must roll back
    //    both state_file AND clock_monitor.json cleanly!
    let loaded_cp = CanonicalCheckpoint::load_and_verify(&cp_path).unwrap();
    let crash_req = CheckpointImportRequest {
        state_file: &state_file,
        target_meta: &meta,
        expected_schema: &schema,
        target_codec: &codec,
        cas: &cas,
        kernel_id: kid,
        repo_root: None,
        target_name: Some("rv64im"),
        target_id: None,
        pinned_receipt_id: Some(rcpt),
        memory_mode: None,
        execution_plan_id: None,
        host_capabilities: None,
        allow_budget_mismatch: true,
        secret_handoff_file: Some(&handoff),
        crash_point: SwapCrashPoint::AfterStateBeforeOutbox,
    };
    assert!(import_checkpoint_atomic(&loaded_cp, &crash_req, |_| Ok(())).is_err());
    let _ = recover_interrupted_replacement(&state_file, cas.root()).unwrap();
    let rolled_back_cm = ClockMonitorSnapshot::load_and_verify(&cmp).unwrap();
    assert_eq!(rolled_back_cm.active_obligations.len(), 1);
    assert_eq!(rolled_back_cm.active_obligations[0].correlation_id, 555);

    // 5. Clean checkpoint import onto a fresh destination state file carries clock monitor intact!
    let dst_state = dir.join("migrated_state.json");
    let clean_req = CheckpointImportRequest {
        state_file: &dst_state,
        crash_point: SwapCrashPoint::None,
        ..crash_req
    };
    let _ = import_checkpoint_atomic(&loaded_cp, &clean_req, |_| Ok(())).unwrap();
    let mut rt3 = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(dst_state),
            allow_budget_mismatch: true,
            receipt_id: Some(rcpt),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    assert_eq!(rt3.clock_monitor().unwrap().active_obligations().len(), 1);
    let res = rt3
        .step_clock_monitor(ClockMonitorEvent::Response {
            correlation_id: 555,
            sample: Some(ClockSample::new(1, 16)),
        })
        .unwrap();
    assert!(matches!(
        res,
        TemporalOutcome::Satisfied {
            resolved_count: 1,
            ..
        }
    ));

    // 6. Reject clock snapshot overlapping `.cas/` (fail-closed!).
    let bad_path = cas.root().join("leak.clock_monitor.json");
    assert!(
        rt3.clock_monitor()
            .unwrap()
            .save_atomic(&bad_path, cas.root())
            .is_err()
    );
    assert!(!Path::new(&bad_path).exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn u64_max_overflow_in_trigger_partition_and_migrate_fails_closed() {
    let bid = BehaviorId::new(sha256(b"overflow_fail_closed"));
    let policy = ClockPolicy {
        mode: ClockPolicyMode::AuthoritativeEpochClock,
        max_step_delta: 0,
        max_stall_ticks: 4,
        max_skew_ticks: 4,
        max_pending_deadlines: 8,
        default_deadline_ticks: 10,
        reject_active_reuse: true,
        require_clock: true,
    };

    // 1. Trigger overflow: last_tick + deadline_ticks > u64::MAX must record OperationalFault
    //    and MUST NOT push the obligation.
    let mut m_trig = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, u64::MAX - 5, "host-a"),
    )
    .unwrap();
    m_trig.step(ClockMonitorEvent::Trigger {
        correlation_id: 100,
        deadline_ticks: Some(10),
        obligation_tag: "overflow_trigger".into(),
        sample: None,
    });
    assert!(matches!(
        m_trig.outcome(),
        TemporalOutcome::OperationalFault { .. }
    ));
    assert!(
        m_trig.active_obligations().is_empty(),
        "overflowed trigger must not push an obligation"
    );
    m_trig.to_snapshot().verify_integrity().unwrap();

    // 2. NetworkPartition overflow (sample == None): last_tick + duration_ticks > u64::MAX
    //    must record OperationalFault without invoking apply_clock_sample.
    let mut m_part = TemporalMonitor::new(
        bid,
        policy.clone(),
        DurableClockState::init(1, u64::MAX - 5, "host-a"),
    )
    .unwrap();
    m_part.step(ClockMonitorEvent::NetworkPartition {
        duration_ticks: 10,
        sample: None,
    });
    assert!(matches!(
        m_part.outcome(),
        TemporalOutcome::OperationalFault { .. }
    ));
    assert_eq!(m_part.clock().last_tick, u64::MAX - 5);
    assert_eq!(m_part.ticks_observed(), 0);
    m_part.to_snapshot().verify_integrity().unwrap();

    // 3. HostMigrate (preserve_deadlines: true) overflow: pre-validate ALL active entries before
    //    mutating self.clock or any obligation; second entry overflows so first must stay intact!
    let mut m_mig =
        TemporalMonitor::new(bid, policy, DurableClockState::init(1, 100, "host-a")).unwrap();
    m_mig.step(ClockMonitorEvent::Trigger {
        correlation_id: 1,
        deadline_ticks: Some(1),
        obligation_tag: "fits".into(),
        sample: None,
    });
    m_mig.step(ClockMonitorEvent::Trigger {
        correlation_id: 2,
        deadline_ticks: Some(10),
        obligation_tag: "overflows".into(),
        sample: None,
    });
    m_mig.step(ClockMonitorEvent::HostMigrate {
        new_epoch: Some(2),
        new_tick: Some(u64::MAX - 2),
        new_host_id: "host-b".into(),
        preserve_deadlines: true,
    });
    assert!(matches!(
        m_mig.outcome(),
        TemporalOutcome::OperationalFault { .. }
    ));
    assert_eq!(
        m_mig.clock().clock_epoch,
        1,
        "clock must not mutate on overflow"
    );
    assert_eq!(m_mig.clock().last_tick, 100);
    assert_eq!(m_mig.clock().host_id, "host-a");
    assert_eq!(m_mig.active_obligations().len(), 2);
    assert_eq!(m_mig.active_obligations()[0].clock_epoch, 1);
    assert_eq!(m_mig.active_obligations()[0].deadline_tick, 101);
    assert_eq!(m_mig.active_obligations()[1].clock_epoch, 1);
    assert_eq!(m_mig.active_obligations()[1].deadline_tick, 110);
    m_mig.to_snapshot().verify_integrity().unwrap();
}

#[cfg(unix)]
#[test]
fn clock_monitor_snapshot_load_rejects_symlink_and_non_regular_file() {
    use std::os::unix::fs::symlink;

    let dir = fresh_temp_dir("symlink_reject");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let bid = BehaviorId::new(sha256(b"symlink_reject"));
    let mon = TemporalMonitor::new(
        bid,
        ClockPolicy::authoritative_default(),
        DurableClockState::init(1, 10, "host-a"),
    )
    .unwrap();
    let real_path = dir.join("real.clock_monitor.json");
    mon.save_atomic(&real_path, &cas_root).unwrap();

    // Regular file loads cleanly.
    ClockMonitorSnapshot::load_and_verify(&real_path).unwrap();

    // Symlink to valid snapshot must be rejected (O_NOFOLLOW closes TOCTOU).
    let sym_path = dir.join("link.clock_monitor.json");
    symlink(&real_path, &sym_path).unwrap();
    assert!(
        ClockMonitorSnapshot::load_and_verify(&sym_path).is_err(),
        "symlink clock monitor snapshot must be rejected"
    );
    assert!(
        TemporalMonitor::load_and_verify(&sym_path, bid).is_err(),
        "TemporalMonitor::load_and_verify must reject symlink"
    );

    // Non-regular file (directory) must also be rejected.
    let sub_dir = dir.join("dir_as_snapshot");
    fs::create_dir_all(&sub_dir).unwrap();
    assert!(
        ClockMonitorSnapshot::load_and_verify(&sub_dir).is_err(),
        "directory must be rejected as clock monitor snapshot"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn snapshot_verify_integrity_rejects_forged_valid_digest_invariant_violations() {
    let bid = BehaviorId::new(sha256(b"snapshot_invariants"));
    let resign = |mut snap: ClockMonitorSnapshot| -> ClockMonitorSnapshot {
        snap.snapshot_sha256 = snap.compute_digest();
        snap
    };

    // Baseline valid snapshot with require_clock = true and clock_epoch = 2.
    let mut base_mon = TemporalMonitor::new(
        bid,
        ClockPolicy::authoritative_default(),
        DurableClockState::init(2, 50, "host-a"),
    )
    .unwrap();
    base_mon.step(ClockMonitorEvent::Trigger {
        correlation_id: 10,
        deadline_ticks: Some(20),
        obligation_tag: "op".into(),
        sample: None,
    });
    let valid_snap = base_mon.to_snapshot();
    valid_snap.verify_integrity().unwrap();

    // 1. clock_epoch == 0 && policy.require_clock && missing_clock_reason.is_none()
    {
        let mut s = valid_snap.clone();
        s.clock = DurableClockState::missing("host-a");
        s.active_obligations.clear();
        s.policy.require_clock = true;
        s.missing_clock_reason = None;
        let s = resign(s);
        assert!(s.verify_integrity().is_err());
        assert!(ClockMonitorSnapshot::from_json(&s.to_json()).is_err());
        assert!(TemporalMonitor::from_snapshot(&s).is_err());
    }

    // 2. clock_epoch == 0 && !active_obligations.is_empty() (even with require_clock == false)
    {
        let mut s = valid_snap.clone();
        s.clock = DurableClockState::missing("host-a");
        s.policy.require_clock = false;
        s.missing_clock_reason = None;
        s.active_obligations = vec![PendingObligation {
            correlation_id: 1,
            trigger_tick: 0,
            deadline_tick: 10,
            clock_epoch: 0,
            obligation_tag: "ghost".into(),
            trigger_step: 0,
        }];
        let s = resign(s);
        assert!(s.verify_integrity().is_err());
        assert!(ClockMonitorSnapshot::from_json(&s.to_json()).is_err());
    }

    // 3a. entry.clock_epoch == 0 while clock.clock_epoch > 0
    {
        let mut s = valid_snap.clone();
        s.active_obligations[0].clock_epoch = 0;
        let s = resign(s);
        assert!(s.verify_integrity().is_err());
        assert!(ClockMonitorSnapshot::from_json(&s.to_json()).is_err());
    }

    // 3b. entry.clock_epoch != clock.clock_epoch
    {
        let mut s = valid_snap.clone();
        s.active_obligations[0].clock_epoch = 1;
        let s = resign(s);
        assert!(s.verify_integrity().is_err());
        assert!(ClockMonitorSnapshot::from_json(&s.to_json()).is_err());
    }

    // 4. entry.deadline_tick < entry.trigger_tick
    {
        let mut s = valid_snap.clone();
        s.active_obligations[0].trigger_tick = 50;
        s.active_obligations[0].deadline_tick = 49;
        let s = resign(s);
        assert!(s.verify_integrity().is_err());
        assert!(ClockMonitorSnapshot::from_json(&s.to_json()).is_err());
    }

    // 5. duplicate correlation_id when policy.reject_active_reuse == true
    {
        let mut s = valid_snap.clone();
        s.policy.reject_active_reuse = true;
        let dup = s.active_obligations[0].clone();
        s.active_obligations.push(dup);
        let s = resign(s);
        assert!(s.verify_integrity().is_err());
        assert!(ClockMonitorSnapshot::from_json(&s.to_json()).is_err());
    }
}

#[test]
fn importing_no_clock_checkpoint_over_existing_clock_monitor_deletes_stale_file() {
    let dir = fresh_temp_dir("no_clock_import_cleans_stale");
    let cas = CasStore::new(dir.join(".cas"));
    let bid = BehaviorId::new(sha256(b"no_clock_cleanup_bid"));
    let did = DeployId::new(sha256(b"no_clock_cleanup_did"));
    let kid = CoreKernelId::new(sha256(b"no_clock_cleanup_kid"));
    let rcpt = admit_rv64_counter(&cas, bid, did, kid);

    let meta = counter_meta(bid, did, false);
    let manifest = empty_manifest();
    let schema = meta.checkpoint_schema_fields();
    let codec = BuiltinReprCodec::Direct;

    // 1. Target state_file starts WITH an active persisted <state_file>.clock_monitor.json.
    let target_state = dir.join("target_state.json");
    let mut rt_with_clock = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(target_state.clone()),
            init_state: Some(vec![10, 0]),
            allow_budget_mismatch: true,
            receipt_id: Some(rcpt),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    rt_with_clock
        .attach_clock_monitor(
            ClockPolicy::authoritative_default(),
            DurableClockState::init(1, 5, "host-old"),
        )
        .unwrap();
    let _ = rt_with_clock
        .step_clock_monitor(ClockMonitorEvent::Trigger {
            correlation_id: 909,
            deadline_ticks: Some(15),
            obligation_tag: "stale".into(),
            sample: Some(ClockSample::new(1, 6)),
        })
        .unwrap();
    drop(rt_with_clock);

    let stale_cmp = clock_monitor_path(&target_state);
    assert!(
        stale_cmp.exists(),
        "precondition: stale clock monitor file must exist before import"
    );

    // 2. Source runtime has NO clock monitor; export a no-clock CanonicalCheckpoint.
    let src_state = dir.join("src_no_clock_state.json");
    let rt_no_clock = ServeCoreRuntime::load(
        meta.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(src_state),
            init_state: Some(vec![99, 0]),
            allow_budget_mismatch: true,
            receipt_id: Some(rcpt),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    assert!(rt_no_clock.clock_monitor().is_none());
    let no_clock_cp = rt_no_clock
        .export_checkpoint(&codec, schema.clone(), 2, None)
        .unwrap();
    assert!(no_clock_cp.clock_monitor.is_none());
    drop(rt_no_clock);

    // 3. Import the no-clock checkpoint over target_state -> stale clock_monitor.json must be removed!
    let req = CheckpointImportRequest {
        state_file: &target_state,
        target_meta: &meta,
        expected_schema: &schema,
        target_codec: &codec,
        cas: &cas,
        kernel_id: kid,
        repo_root: None,
        target_name: Some("rv64im"),
        target_id: None,
        pinned_receipt_id: Some(rcpt),
        memory_mode: None,
        execution_plan_id: None,
        host_capabilities: None,
        allow_budget_mismatch: true,
        secret_handoff_file: None,
        crash_point: SwapCrashPoint::None,
    };
    let _ = import_checkpoint_atomic(&no_clock_cp, &req, |_| Ok(())).unwrap();

    assert!(
        !stale_cmp.exists(),
        "stale <state_file>.clock_monitor.json must be deleted when importing a no-clock checkpoint"
    );
    assert!(
        inspect_resident_clock_monitor(&target_state)
            .unwrap()
            .is_none()
    );

    // 4. Reloading runtime from target_state reflects new state [99, 0] and no clock monitor.
    let reloaded = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(target_state),
            allow_budget_mismatch: true,
            receipt_id: Some(rcpt),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    assert_eq!(reloaded.state()[0], 99);
    assert!(reloaded.clock_monitor().is_none());

    let _ = fs::remove_dir_all(&dir);
}
