//! AU-I3 Tier 1 Integration Tests: Supersedable Public Frame Sink, Nonblocking Best-Effort
//! Sample Ring, Secret-Scrubbing/Canary Noninterference, Mid-Join Cancellation, Out-of-Order
//! Completions, Durable WAL + 0600 Secret Recovery, and Scenario Vector Parity.

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::elf::EffectRecord;
use wrela_admit::json::parse_json;
use wrela_admit::sha256::{BehaviorId, sha256};
use wrela_serve_core::profiles::best_effort::{
    BestEffortError, BestEffortSampleRing, BestEffortTelemetry, SampleEmitStatus, SampleInput,
};
use wrela_serve_core::profiles::supersedable::{
    ByteSliceRegion, SupersedableError, SupersedableFrameSink, WorkerSliceCompletion,
    scrub_public_words_le, split_balanced_regions, validate_disjoint_cover,
};
use wrela_serve_core::profiles::{
    BoundaryObs, DeploymentBinding, MixedDecisionOutcome, MixedTransitionRequest,
    ObservableProfileLaw, PortDescriptor, ProfileKind, ProfileRegistry, ProposedEffect,
    VisibilityClass, validate_mixed_transition,
};
use wrela_serve_core::{
    CapabilityManifest, DispatchedEffect, DurableStateFile, OpaqueSecretBlob, OutboxEntry,
    OutboxWal, SecretMask, outbox_wal_path, secret_state_path,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_au_i3_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn scan_bytes_for_canaries(buf: &[u8], canaries: &[u64]) -> bool {
    for &c in canaries {
        if c == 0 {
            continue;
        }
        let le = c.to_le_bytes();
        let be = c.to_be_bytes();
        let dec = c.to_string();
        let hex_lo = format!("{c:016x}");
        if buf.windows(8).any(|w| w == le || w == be)
            || buf.windows(dec.len()).any(|w| w == dec.as_bytes())
            || buf.windows(hex_lo.len()).any(|w| w == hex_lo.as_bytes())
        {
            return true;
        }
    }
    false
}

fn mk_slice(
    worker_idx: usize,
    generation: u64,
    region: ByteSliceRegion,
    bytes: Vec<u8>,
) -> WorkerSliceCompletion {
    WorkerSliceCompletion {
        worker_idx,
        generation,
        region,
        initialized: true,
        bytes,
        secret_present: false,
        cancelled: false,
    }
}

#[test]
fn supersedable_parallel_join_out_of_order_supersede_and_stale_filtering() {
    let law = ObservableProfileLaw::canonical(ProfileKind::Supersedable);
    let mut sink = SupersedableFrameSink::new("public_frame", law).unwrap();

    // Verify uneven and even balanced splits match G4 contiguous disjointness.
    for (total, workers) in [(64, 4), (10, 4), (1, 1), (3, 5)] {
        let regs = split_balanced_regions(total, workers).unwrap();
        assert_eq!(regs.len(), workers);
        validate_disjoint_cover(total, &regs).unwrap();
        for i in 0..regs.len() {
            for j in (i + 1)..regs.len() {
                assert!(regs[i].disjoint(regs[j]));
            }
        }
    }

    // Run 3 generations with out-of-order completion order [3, 1, 0, 2] without presenting in between.
    let regions = split_balanced_regions(64, 4).unwrap();
    for gen_id in 1..=3u64 {
        sink.begin_generation(gen_id, 64, regions.clone(), true, (1, Some(100)))
            .unwrap();
        // Inject a stale completion from gen_id - 1 (must be ignored, never corrupts current gen!).
        if gen_id > 1 {
            let stale_done = sink
                .submit_slice(mk_slice(0, gen_id - 1, regions[0], vec![0xEE; 16]))
                .unwrap();
            assert!(!stale_done);
        }
        let mut expected_payload = vec![0u8; 64];
        for (idx, r) in regions.iter().enumerate() {
            let fill = ((gen_id as u8) << 4) | (idx as u8);
            expected_payload[r.start..r.end].fill(fill);
        }
        for &w in &[3usize, 1, 0, 2] {
            let r = regions[w];
            let slice_bytes = expected_payload[r.start..r.end].to_vec();
            let ready = sink
                .submit_slice(mk_slice(w, gen_id, r, slice_bytes))
                .unwrap();
            assert_eq!(ready, w == 2);
        }
        let published = sink.try_commit_generation(1, 50, &[]).unwrap();
        assert_eq!(published.generation, gen_id);
        assert_eq!(published.payload, expected_payload);
        assert_eq!(published.payload_sha256, sha256(&expected_payload));
    }

    let tel = sink.telemetry();
    assert_eq!(tel.published_count, 3);
    assert_eq!(tel.superseded_count, 2);
    assert_eq!(tel.stale_slices_ignored, 2);
    assert!(tel.out_of_order_slices >= 6);
    assert_eq!(tel.last_published_gen, 3);
    assert!(tel.has_pending_unpresented);
    assert_eq!(tel.copy_bytes_total, 3 * 64 * 2);

    // Presenter takes ONLY generation 3 (generations 1 & 2 cleanly superseded).
    let shown = sink.take_pending_for_present().unwrap();
    assert_eq!(shown.generation, 3);
    assert!(sink.take_pending_for_present().is_none());
    assert_eq!(sink.telemetry().presented_count, 1);
}

#[test]
fn supersedable_rejects_partial_cancelled_uninit_overlap_secret_expired_and_regression() {
    let law = ObservableProfileLaw::canonical(ProfileKind::Supersedable);
    assert_eq!(
        SupersedableFrameSink::new("", law).unwrap_err(),
        SupersedableError::InvalidLaw
    );
    assert_eq!(
        SupersedableFrameSink::new(
            "bad_kind",
            ObservableProfileLaw::canonical(ProfileKind::BestEffort)
        )
        .unwrap_err(),
        SupersedableError::InvalidLaw
    );
    let secret_sup = ObservableProfileLaw {
        visibility: VisibilityClass::ScopedSecretIsolated,
        ..law
    };
    assert_eq!(
        SupersedableFrameSink::new("secret_frame", secret_sup).unwrap_err(),
        SupersedableError::InvalidLaw
    );

    let mut sink = SupersedableFrameSink::new("public_frame", law).unwrap();
    let regions = split_balanced_regions(32, 2).unwrap();

    // 1. Overlapping and gap partitions fail closed.
    let overlap = vec![
        ByteSliceRegion { start: 0, end: 20 },
        ByteSliceRegion { start: 16, end: 32 },
    ];
    assert_eq!(
        sink.begin_generation(1, 32, overlap, true, (1, None)),
        Err(SupersedableError::InvalidPartition)
    );
    let gap = vec![
        ByteSliceRegion { start: 0, end: 12 },
        ByteSliceRegion { start: 16, end: 32 },
    ];
    assert_eq!(
        sink.begin_generation(1, 32, gap, true, (1, None)),
        Err(SupersedableError::InvalidPartition)
    );
    assert_eq!(
        sink.begin_generation(1, 32, regions.clone(), false, (1, None)),
        Err(SupersedableError::CapabilityDenied)
    );
    assert_eq!(
        sink.begin_generation(
            1,
            (law.max_payload_bytes as usize) + 1,
            regions.clone(),
            true,
            (1, None)
        ),
        Err(SupersedableError::PayloadExceedsBound)
    );

    // 2. Commit valid gen 1 so we can verify failures retain last_published gen 1 intact.
    sink.begin_generation(1, 32, regions.clone(), true, (1, Some(10)))
        .unwrap();
    sink.submit_slice(mk_slice(0, 1, regions[0], vec![1; 16]))
        .unwrap();
    // Missing slice 1 -> cannot commit partial frame!
    assert_eq!(
        sink.try_commit_generation(1, 5, &[]),
        Err(SupersedableError::MissingSlice)
    );
    assert!(sink.last_published().is_none());
    sink.submit_slice(mk_slice(1, 1, regions[1], vec![2; 16]))
        .unwrap();
    let f1 = sink.try_commit_generation(1, 10, &[]).unwrap();
    assert_eq!(f1.generation, 1);

    // 3. Non-monotonic generation regression rejected.
    assert_eq!(
        sink.begin_generation(1, 32, regions.clone(), true, (1, None)),
        Err(SupersedableError::NonMonotonicGeneration)
    );
    assert_eq!(
        sink.begin_generation(0, 32, regions.clone(), true, (1, None)),
        Err(SupersedableError::NonMonotonicGeneration)
    );

    // 4. Uninitialized slice, short padding, duplicate slice, region mismatch, worker out of range.
    sink.begin_generation(2, 32, regions.clone(), true, (1, Some(20)))
        .unwrap();
    let mut uninit = mk_slice(0, 2, regions[0], vec![9; 16]);
    uninit.initialized = false;
    assert_eq!(
        sink.submit_slice(uninit),
        Err(SupersedableError::UninitializedOrPadding)
    );
    assert_eq!(
        sink.submit_slice(mk_slice(0, 2, regions[0], vec![9; 12])),
        Err(SupersedableError::UninitializedOrPadding)
    );
    assert_eq!(
        sink.submit_slice(mk_slice(
            0,
            2,
            ByteSliceRegion { start: 0, end: 8 },
            vec![9; 8]
        )),
        Err(SupersedableError::RegionMismatch)
    );
    assert_eq!(
        sink.submit_slice(mk_slice(5, 2, regions[0], vec![9; 16])),
        Err(SupersedableError::WorkerOutOfRange)
    );
    sink.submit_slice(mk_slice(0, 2, regions[0], vec![3; 16]))
        .unwrap();
    assert_eq!(
        sink.submit_slice(mk_slice(0, 2, regions[0], vec![3; 16])),
        Err(SupersedableError::DuplicateSlice)
    );

    // 5. Mid-generation explicit cancel discards partial slices and retains gen 1.
    assert!(sink.cancel_active_generation());
    assert!(sink.active_generation().is_none());
    assert_eq!(
        sink.try_commit_generation(1, 15, &[]),
        Err(SupersedableError::NoActiveGeneration)
    );
    assert_eq!(sink.last_published().unwrap().generation, 1);

    // 6. Worker-initiated cancellation aborts entire join cleanly.
    sink.begin_generation(3, 32, regions.clone(), true, (1, Some(20)))
        .unwrap();
    sink.submit_slice(mk_slice(0, 3, regions[0], vec![4; 16]))
        .unwrap();
    let mut canc = mk_slice(1, 3, regions[1], vec![5; 16]);
    canc.cancelled = true;
    assert_eq!(
        sink.submit_slice(canc),
        Err(SupersedableError::JoinCancelled)
    );
    assert!(sink.active_generation().is_none());

    // 7. Secret-flagged slice AND raw secret canary byte injection rejected!
    let secret_canary: u64 = 0xDEAD_BEEF_CAFE_BABE;
    sink.begin_generation(4, 32, regions.clone(), true, (1, Some(20)))
        .unwrap();
    let mut sec_slice = mk_slice(0, 4, regions[0], vec![6; 16]);
    sec_slice.secret_present = true;
    assert_eq!(
        sink.submit_slice(sec_slice),
        Err(SupersedableError::SecretBytesForbidden)
    );
    assert!(sink.active_generation().is_none());

    sink.begin_generation(5, 32, regions.clone(), true, (1, Some(20)))
        .unwrap();
    let mut leaked_bytes = vec![0u8; 16];
    leaked_bytes[4..12].copy_from_slice(&secret_canary.to_le_bytes());
    sink.submit_slice(mk_slice(0, 5, regions[0], leaked_bytes))
        .unwrap();
    sink.submit_slice(mk_slice(1, 5, regions[1], vec![7; 16]))
        .unwrap();
    assert_eq!(
        sink.try_commit_generation(1, 15, &[secret_canary]),
        Err(SupersedableError::SecretBytesForbidden)
    );
    assert_eq!(sink.last_published().unwrap().generation, 1);

    // 8. Lifetime expiry (past deadline tick OR wrong epoch) rejected before publish!
    sink.begin_generation(6, 32, regions.clone(), true, (1, Some(20)))
        .unwrap();
    sink.submit_slice(mk_slice(0, 6, regions[0], vec![8; 16]))
        .unwrap();
    sink.submit_slice(mk_slice(1, 6, regions[1], vec![9; 16]))
        .unwrap();
    assert_eq!(
        sink.try_commit_generation(1, 21, &[]),
        Err(SupersedableError::LifetimeExpired)
    );
    sink.begin_generation(7, 32, regions.clone(), true, (1, Some(20)))
        .unwrap();
    sink.submit_slice(mk_slice(0, 7, regions[0], vec![8; 16]))
        .unwrap();
    sink.submit_slice(mk_slice(1, 7, regions[1], vec![9; 16]))
        .unwrap();
    assert_eq!(
        sink.try_commit_generation(2, 10, &[]),
        Err(SupersedableError::LifetimeExpired)
    );
    assert_eq!(sink.last_published().unwrap().generation, 1);
    assert!(sink.telemetry().rejected_count >= 12);
    assert!(sink.telemetry().cancelled_joins >= 2);
}

#[test]
fn best_effort_sample_ring_bounds_drops_and_secret_redaction() {
    let law = ObservableProfileLaw::canonical(ProfileKind::BestEffort);
    assert_eq!(
        BestEffortSampleRing::new("s", law, 0).unwrap_err(),
        BestEffortError::ZeroCapacity
    );
    assert_eq!(
        BestEffortSampleRing::new("", law, 4).unwrap_err(),
        BestEffortError::InvalidLaw
    );
    assert_eq!(
        BestEffortSampleRing::new(
            "s",
            ObservableProfileLaw::canonical(ProfileKind::Durable),
            4
        )
        .unwrap_err(),
        BestEffortError::InvalidLaw
    );

    let mut ring = BestEffortSampleRing::new("public_sample", law, 8).unwrap();
    let mut mask = SecretMask::new();
    mask.word_indices.insert(1);
    mask.word_indices.insert(3);
    let canaries = [0xDEAD_BEEF_CAFE_BABEu64, 0x0123_4567_89AB_CDEFu64];

    // Push 40 attempts with pause window [20..30); ring capacity is strictly 8.
    for seq in 1..=40u64 {
        ring.set_paused((20..30).contains(&seq));
        let state = [seq * 10, canaries[0], seq + 7, canaries[1]];
        let st = ring.try_push_public(
            SampleInput {
                event_seq: seq,
                handler_cmd: 1,
                state_words: &state,
                capability_granted: true,
                raw_secret_present: false,
                latency_us: 12,
            },
            &mask,
            &canaries,
        );
        if seq <= 8 {
            assert!(matches!(st, SampleEmitStatus::Enqueued(_, _)));
        } else if (20..30).contains(&seq) {
            assert!(matches!(st, SampleEmitStatus::DroppedPaused(_)));
        } else {
            assert!(matches!(st, SampleEmitStatus::DroppedOverflow(_)));
        }
    }
    ring.set_paused(false);

    // Explicit secret flag and unmasked canary word MUST fail closed and increment dropped_secret.
    let unmasked_secret_state = [111, canaries[0], 0xFEED_FACE_C0FF_EE99, canaries[1]];
    assert!(matches!(
        ring.try_push_public(
            SampleInput {
                event_seq: 41,
                handler_cmd: 1,
                state_words: &[1, 2, 3, 4],
                capability_granted: true,
                raw_secret_present: true,
                latency_us: 5,
            },
            &mask,
            &canaries,
        ),
        SampleEmitStatus::DroppedSecretViolation(1)
    ));
    assert!(matches!(
        ring.try_push_public(
            SampleInput {
                event_seq: 42,
                handler_cmd: 1,
                state_words: &unmasked_secret_state,
                capability_granted: true,
                raw_secret_present: false,
                latency_us: 5,
            },
            &mask,
            &[0xFEED_FACE_C0FF_EE99],
        ),
        SampleEmitStatus::DroppedSecretViolation(2)
    ));
    assert!(matches!(
        ring.try_push_public(
            SampleInput {
                event_seq: 43,
                handler_cmd: 1,
                state_words: &[1, 2],
                capability_granted: false,
                raw_secret_present: false,
                latency_us: 5,
            },
            &mask,
            &canaries,
        ),
        SampleEmitStatus::DroppedInvalid(1)
    ));

    let tel = ring.telemetry();
    assert_eq!(tel.enqueued_count, 8);
    assert_eq!(tel.max_queue_len, 8);
    assert_eq!(tel.queue_len, 8);
    assert_eq!(tel.dropped_paused, 10);
    assert_eq!(tel.dropped_overflow, 22);
    assert_eq!(tel.dropped_secret, 2);
    assert_eq!(tel.dropped_invalid, 1);
    assert_eq!(tel.enqueued_count + tel.total_dropped(), 43);

    // Drain and verify ZERO secret words entered any PublicSample.
    let drained = ring.drain_up_to(16);
    assert_eq!(drained.len(), 8);
    for s in &drained {
        assert_eq!(s.redacted_indices, vec![1, 3]);
        assert_eq!(s.public_words.len(), 2);
        for &w in &s.public_words {
            assert!(!canaries.contains(&w));
        }
    }
    assert_eq!(ring.telemetry().drained_count, 8);
    assert_eq!(ring.telemetry().queue_len, 0);
}

#[test]
fn durable_secret_recovery_with_saturated_streams_and_i3_scenario_vectors() {
    // 1. Validate cas_seed/interactions/i3/stream_scenarios.json schema & invariants.
    let vec_path = repo_root().join("cas_seed/interactions/i3/stream_scenarios.json");
    let raw = fs::read_to_string(&vec_path).expect("read stream_scenarios.json");
    let doc = parse_json(&raw).expect("parse stream_scenarios.json");
    assert_eq!(
        doc.req_str("schema_version").unwrap(),
        "wrela.au.interactions.i3_stream_scenarios.v1"
    );
    assert_eq!(doc.req_str("package_id").unwrap(), "AU-I3");
    assert_eq!(
        doc.req_array("supersedable_frame_scenarios").unwrap().len(),
        3
    );
    assert_eq!(
        doc.req_array("best_effort_sample_scenarios").unwrap().len(),
        2
    );

    // 2. Run mixed durable + supersedable + best-effort transitions with 0600 secret persistence
    //    and crash/restart recovery while both streams are saturated / cancelled.
    let dir = temp_dir("durable_recovery");
    let state_path = dir.join("booking_state.json");
    let wal_path = outbox_wal_path(&state_path);
    let sec_path = secret_state_path(&state_path);
    let bid = BehaviorId::new(sha256(b"au-i3-secret-booking-stream-test"));

    let mut reg = ProfileRegistry::default();
    for (name, kind) in [
        ("booking_receipt", ProfileKind::Durable),
        ("public_frame", ProfileKind::Supersedable),
        ("public_sample", ProfileKind::BestEffort),
    ] {
        reg.register(PortDescriptor {
            port_name: name.into(),
            law: ObservableProfileLaw::canonical(kind),
            deployment: DeploymentBinding {
                label: name.into(),
                endpoint: "127.0.0.1:0".into(),
                buffer_capacity: 16,
                physical_sla_ticks: 100,
            },
        })
        .unwrap();
    }
    let caps = CapabilityManifest {
        allowed_effects: vec![
            "booking_receipt".into(),
            "public_frame".into(),
            "public_sample".into(),
        ],
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };

    let mut mask = SecretMask::new();
    mask.word_indices.insert(2);
    mask.word_indices.insert(3);
    let secret_canaries = [0x9A8B_7C6D_5E4F_3A2Bu64, 0xCAFE_0123_BABE_4567u64];

    let mut frame_sink = SupersedableFrameSink::new(
        "public_frame",
        ObservableProfileLaw::canonical(ProfileKind::Supersedable),
    )
    .unwrap();
    let mut sample_ring = BestEffortSampleRing::new(
        "public_sample",
        ObservableProfileLaw::canonical(ProfileKind::BestEffort),
        4,
    )
    .unwrap();
    let mut wal = OutboxWal::empty(bid);
    let mut cur_state = vec![1000u64, 0u64, secret_canaries[0], secret_canaries[1]];
    let mut durable_seq = 0u64;

    // Run 12 secret-bearing durable transactions while pausing sample_ring and cancelling gen 7 mid-join.
    let regions = split_balanced_regions(32, 4).unwrap();
    for step in 1..=12u64 {
        sample_ring.set_paused(step >= 6);
        let next_state = vec![
            cur_state[0] - 10,
            cur_state[1] + 10,
            secret_canaries[0],
            secret_canaries[1],
        ];
        let req = MixedTransitionRequest {
            pre_state: cur_state.clone(),
            prev_seq: durable_seq,
            obs: BoundaryObs {
                owner_epoch: 1,
                clock_epoch: 1,
                clock_tick: step,
                authority_valid: true,
            },
            business_accepted: true,
            candidate_post_state: next_state.clone(),
            proposed_effects: vec![
                ProposedEffect {
                    effect_id: 1000 + step,
                    port_name: "booking_receipt".into(),
                    record: EffectRecord {
                        tag: 1,
                        arg0: step,
                        arg1: 10,
                        arg2: 0,
                    },
                    payload_bytes: 32,
                    initialized: true,
                    epoch_deadline: None,
                    secret_present: false,
                    expected_law: None,
                },
                ProposedEffect {
                    effect_id: 2000 + step,
                    port_name: "public_sample".into(),
                    record: EffectRecord {
                        tag: 2,
                        arg0: step,
                        arg1: 0,
                        arg2: 0,
                    },
                    payload_bytes: 16,
                    initialized: true,
                    epoch_deadline: None,
                    secret_present: false,
                    expected_law: None,
                },
            ],
            optional_sink_ready: step < 6,
        };
        let outcome = validate_mixed_transition(&reg, &caps, &req);
        let MixedDecisionOutcome::Committed {
            post_state,
            commit_seq,
            emitted_effects,
            ..
        } = outcome
        else {
            panic!("durable transaction {step} unexpectedly failed");
        };
        assert_eq!(commit_seq, step);
        assert!(
            emitted_effects
                .iter()
                .any(|e| e.port_name == "booking_receipt")
        );

        // Persist durable state + outbox WAL + 0600 secret blob atomically BEFORE emitting streams.
        cur_state = post_state;
        durable_seq = commit_seq;
        let pub_words = vec![cur_state[0], cur_state[1]];
        DurableStateFile {
            schema_version: 1,
            behavior_id: bid,
            seq: durable_seq,
            durable_words: pub_words,
        }
        .save_atomic(&state_path)
        .unwrap();
        OpaqueSecretBlob::from_secret_words(&[cur_state[2], cur_state[3]])
            .save_private_0600(&sec_path)
            .unwrap();
        wal.upsert_entry(OutboxEntry {
            seq: durable_seq,
            effects: vec![DispatchedEffect {
                seq: durable_seq,
                index: 0,
                tag: 1,
                port: "booking_receipt".into(),
                args: vec![step, 10],
                secret_arg_mask: 0,
            }],
            out_log_acked: false,
            adapter_acked_count: 0,
            adapters_required: false,
        });
        wal.save_atomic(&wal_path).unwrap();

        // Emit scrubbed public supersedable frame (with mid-join cancel on step 7).
        let pub_frame_bytes = scrub_public_words_le(&cur_state, &mask);
        assert!(!scan_bytes_for_canaries(&pub_frame_bytes, &secret_canaries));
        frame_sink
            .begin_generation(step, 32, regions.clone(), true, (1, Some(100)))
            .unwrap();
        if step == 7 {
            frame_sink
                .submit_slice(mk_slice(
                    2,
                    step,
                    regions[2],
                    pub_frame_bytes[regions[2].start..regions[2].end].to_vec(),
                ))
                .unwrap();
            assert!(frame_sink.cancel_active_generation());
        } else {
            for &w in &[3usize, 0, 2, 1] {
                let r = regions[w];
                frame_sink
                    .submit_slice(mk_slice(
                        w,
                        step,
                        r,
                        pub_frame_bytes[r.start..r.end].to_vec(),
                    ))
                    .unwrap();
            }
            let published = frame_sink
                .try_commit_generation(1, step, &secret_canaries)
                .unwrap();
            assert!(!scan_bytes_for_canaries(
                &published.payload,
                &secret_canaries
            ));
        }

        // Emit nonblocking best-effort sample (dropped explicitly when paused/full).
        let _ = sample_ring.try_push_public(
            SampleInput {
                event_seq: step,
                handler_cmd: 1,
                state_words: &cur_state,
                capability_granted: true,
                raw_secret_present: false,
                latency_us: 15,
            },
            &mask,
            &secret_canaries,
        );
    }

    // Simulate process restart & recovery: reload durable state, outbox WAL, and 0600 secret blob.
    let recovered_state = DurableStateFile::load_and_verify(&state_path, bid).unwrap();
    let recovered_wal = OutboxWal::load_or_empty(&wal_path, bid).unwrap();
    let recovered_secret = OpaqueSecretBlob::load_private_0600(&sec_path, 2).unwrap();
    assert_eq!(recovered_state.seq, 12);
    assert_eq!(recovered_state.durable_words, vec![880, 120]);
    assert_eq!(recovered_wal.entries.len(), 12);
    let mut reassembled = vec![880, 120, 0, 0];
    recovered_secret
        .copy_into_in_base(&mut reassembled, &[2, 3])
        .unwrap();
    assert_eq!(reassembled[2..4], secret_canaries);

    #[cfg(unix)]
    {
        let mode = fs::metadata(&sec_path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
    }

    // Verify zero secret leakage in durable JSON, outbox WAL, frame sink, and sample ring!
    let state_raw = fs::read(&state_path).unwrap();
    let wal_raw = fs::read(&wal_path).unwrap();
    assert!(!scan_bytes_for_canaries(&state_raw, &secret_canaries));
    assert!(!scan_bytes_for_canaries(&wal_raw, &secret_canaries));
    assert!(!scan_bytes_for_canaries(
        &frame_sink.last_published().unwrap().payload,
        &secret_canaries
    ));
    assert_eq!(frame_sink.telemetry().published_count, 11);
    assert_eq!(frame_sink.telemetry().superseded_count, 10);
    assert_eq!(frame_sink.telemetry().cancelled_joins, 1);
    assert_eq!(frame_sink.last_published().unwrap().generation, 12);
    assert!(sample_ring.telemetry().dropped_paused >= 7);
    assert!(sample_ring.telemetry().dropped_overflow >= 1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn supersedable_rejects_cancelled_gen_reuse_and_active_gen_regression() {
    let law = ObservableProfileLaw::canonical(ProfileKind::Supersedable);
    let mut sink = SupersedableFrameSink::new("public_frame", law).unwrap();
    let regions = split_balanced_regions(32, 2).unwrap();

    // Start gen 2, submit partial slice 0, then cancel gen 2.
    sink.begin_generation(2, 32, regions.clone(), true, (1, Some(100)))
        .unwrap();
    sink.submit_slice(mk_slice(0, 2, regions[0], vec![0xAA; 16]))
        .unwrap();
    assert!(sink.cancel_active_generation());
    assert!(sink.active_generation().is_none());

    // Reusing cancelled gen 2 (or lower gen 1) MUST be rejected so stale slices cannot contaminate!
    assert_eq!(
        sink.begin_generation(2, 32, regions.clone(), true, (1, Some(100))),
        Err(SupersedableError::NonMonotonicGeneration)
    );
    assert_eq!(
        sink.begin_generation(1, 32, regions.clone(), true, (1, Some(100))),
        Err(SupersedableError::NonMonotonicGeneration)
    );

    // Start gen 5, submit slice 0, then attempt active-generation regression to gen 3 (or 5).
    sink.begin_generation(5, 32, regions.clone(), true, (1, Some(100)))
        .unwrap();
    sink.submit_slice(mk_slice(0, 5, regions[0], vec![0x50; 16]))
        .unwrap();
    assert_eq!(
        sink.begin_generation(3, 32, regions.clone(), true, (1, Some(100))),
        Err(SupersedableError::NonMonotonicGeneration)
    );
    assert_eq!(
        sink.begin_generation(5, 32, regions.clone(), true, (1, Some(100))),
        Err(SupersedableError::NonMonotonicGeneration)
    );
    // Active gen 5 remains intact; stale slice from cancelled gen 2 is ignored and cannot contaminate.
    assert_eq!(sink.active_generation(), Some(5));
    assert!(
        !sink
            .submit_slice(mk_slice(1, 2, regions[1], vec![0xEE; 16]))
            .unwrap()
    );
    assert_eq!(sink.telemetry().stale_slices_ignored, 1);

    // Completing gen 5 commits cleanly with exact gen-5 payload.
    assert!(
        sink.submit_slice(mk_slice(1, 5, regions[1], vec![0x51; 16]))
            .unwrap()
    );
    let f5 = sink.try_commit_generation(1, 10, &[]).unwrap();
    assert_eq!(f5.generation, 5);
    assert_eq!(&f5.payload[..16], &[0x50; 16]);
    assert_eq!(&f5.payload[16..], &[0x51; 16]);
}

#[test]
fn best_effort_enforces_total_word_bound_before_redaction_and_saturates_total_dropped() {
    let mut law = ObservableProfileLaw::canonical(ProfileKind::BestEffort);
    law.max_payload_bytes = 1024;
    let mut ring = BestEffortSampleRing::new("bounded_sample", law, 8).unwrap();

    // Mask ALL 100_000 words so public_words would be 0 bytes if only post-redaction bytes were checked.
    let mut mask = SecretMask::new();
    for idx in 0..100_000usize {
        mask.word_indices.insert(idx);
    }
    let huge_masked_words = vec![42u64; 100_000];
    assert_eq!(
        ring.try_push_public(
            SampleInput {
                event_seq: 1,
                handler_cmd: 1,
                state_words: &huge_masked_words,
                capability_granted: true,
                raw_secret_present: false,
                latency_us: 7,
            },
            &mask,
            &[],
        ),
        SampleEmitStatus::DroppedInvalid(1)
    );
    assert_eq!(ring.telemetry().queue_len, 0);
    assert_eq!(ring.telemetry().enqueued_count, 0);
    assert_eq!(ring.telemetry().dropped_invalid, 1);

    // Verify secret leak check still catches an unmasked canary before oversized DropInvalid!
    let mut unmasked_huge = vec![1u64; 200];
    let canary = 0xDEAD_BEEF_CAFE_BABEu64;
    unmasked_huge[150] = canary;
    assert_eq!(
        ring.try_push_public(
            SampleInput {
                event_seq: 2,
                handler_cmd: 1,
                state_words: &unmasked_huge,
                capability_granted: true,
                raw_secret_present: false,
                latency_us: 7,
            },
            &SecretMask::new(),
            &[canary],
        ),
        SampleEmitStatus::DroppedSecretViolation(1)
    );

    // Verify saturating total_dropped() at u64::MAX without overflow panic.
    let sat_tel = BestEffortTelemetry {
        dropped_overflow: u64::MAX,
        dropped_paused: u64::MAX,
        dropped_invalid: 10,
        dropped_secret: 5,
        ..Default::default()
    };
    assert_eq!(sat_tel.total_dropped(), u64::MAX);
}
