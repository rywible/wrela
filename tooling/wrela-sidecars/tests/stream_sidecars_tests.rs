//! AU-I3 Live Adversarial Stress Tests (Tier 2A OS-Isolated Sidecars — ZERO Mocks).
//!
//! Spawns REAL OS-isolated `IsolatedFramePresenter` and `IsolatedSampleConsumer` sidecars
//! over real kernel sockets (loopback TCP AND Unix domain sockets), runs secret-bearing
//! durable transactions (`DurableStateFile` + `OutboxWal` + `0600` `OpaqueSecretBlob` +
//! `validate_mixed_transition`), and exercises:
//!   1. Normal end-to-end streaming & SHA-256 frame verification.
//!   2. Saturating & freezing BOTH OS consumers (`pause()`) to trigger real kernel `WouldBlock`
//!      backpressure while measuring primary latency, copy bytes, and queue bounds.
//!   3. Mid-generation parallel join cancellation, out-of-order worker completions, stale-gen
//!      late completions, uninitialized padding, and secret-canary injection.
//!   4. Abrupt termination (`terminate_abruptly()`) of BOTH OS consumers mid-stream,
//!      continued uninterrupted durable transactions, and full recovery of durable + 0600
//!      secret state with zero lost durable work and zero leaked private bytes.

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::elf::EffectRecord;
use wrela_admit::json::parse_json;
use wrela_admit::sha256::{BehaviorId, sha256};
use wrela_serve_core::profiles::best_effort::{BestEffortSampleRing, SampleInput};
use wrela_serve_core::profiles::supersedable::{
    SupersedableError, SupersedableFrameSink, WorkerSliceCompletion, scrub_public_words_le,
    split_balanced_regions,
};
use wrela_serve_core::profiles::{
    BoundaryObs, DeploymentBinding, MixedDecisionOutcome, MixedTransitionRequest,
    ObservableProfileLaw, PortDescriptor, ProfileKind, ProfileRegistry, ProposedEffect,
    validate_mixed_transition,
};
use wrela_serve_core::{
    CapabilityManifest, DispatchedEffect, DurableStateFile, OpaqueSecretBlob, OutboxEntry,
    OutboxWal, SecretMask, outbox_wal_path, secret_state_path,
};
use wrela_sidecars::profiles::streams::{
    FramePublishOutcome, IsolatedFramePresenter, IsolatedSampleConsumer,
    NonBlockingSamplePublisher, NonBlockingSupersedablePublisher, SamplePublishOutcome,
    decode_and_verify_supersedable_wire_line, encode_best_effort_wire_line,
    encode_supersedable_wire_line, find_secret_canary_leak,
};
use wrela_sidecars::telemetry::nearest_rank_percentile;

static SIDECAR_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SIDECAR_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_au_i3_sidecar_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn build_public_frame_payload(
    state_words: &[u64],
    mask: &SecretMask,
    gen_id: u64,
    total_bytes: usize,
) -> Vec<u8> {
    let base = scrub_public_words_le(state_words, mask);
    let mut out = vec![0u8; total_bytes];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = base[i % base.len()] ^ ((gen_id as u8).wrapping_add((i & 0xFF) as u8));
    }
    out
}

#[test]
fn wire_codec_rejects_corrupt_partial_and_tampered_frames_and_catches_leaks() {
    let law = ObservableProfileLaw::canonical(ProfileKind::Supersedable);
    let mut sink = SupersedableFrameSink::new("public_frame", law).unwrap();
    let regions = split_balanced_regions(32, 2).unwrap();
    sink.begin_generation(1, 32, regions.clone(), true, (1, Some(50)))
        .unwrap();
    sink.submit_slice(WorkerSliceCompletion {
        worker_idx: 0,
        generation: 1,
        region: regions[0],
        initialized: true,
        bytes: vec![0xAA; 16],
        secret_present: false,
        cancelled: false,
    })
    .unwrap();
    sink.submit_slice(WorkerSliceCompletion {
        worker_idx: 1,
        generation: 1,
        region: regions[1],
        initialized: true,
        bytes: vec![0xBB; 16],
        secret_present: false,
        cancelled: false,
    })
    .unwrap();
    let frame = sink.try_commit_generation(1, 10, &[]).unwrap();

    // Valid wire round-trip passes SHA-256 + frame_digest verification.
    let line = encode_supersedable_wire_line(&frame);
    let decoded = decode_and_verify_supersedable_wire_line(&line).unwrap();
    assert_eq!(decoded.generation, 1);
    assert_eq!(decoded.payload, frame.payload);
    assert_eq!(decoded.payload_sha256, frame.payload_sha256);

    // Truncated / partial JSON line MUST fail closed.
    let truncated = &line[..line.len() / 2];
    assert!(decode_and_verify_supersedable_wire_line(truncated).is_err());

    // Tampered payload byte MUST fail SHA-256 verification.
    let tampered = line.replacen("aaaa", "aaab", 1);
    assert!(decode_and_verify_supersedable_wire_line(&tampered).is_err());

    // Secret canary scanner catches LE bytes, BE bytes, LE hex, BE hex, and decimal!
    let canary: u64 = 0x9A8B_7C6D_5E4F_3A2B;
    assert!(find_secret_canary_leak(&canary.to_le_bytes(), &[canary]).is_some());
    assert!(find_secret_canary_leak(&canary.to_be_bytes(), &[canary]).is_some());
    assert!(find_secret_canary_leak(canary.to_string().as_bytes(), &[canary]).is_some());
    assert!(find_secret_canary_leak(b"2b3a4f5e6d7c8b9a", &[canary]).is_some());
    assert!(find_secret_canary_leak(b"9a8b7c6d5e4f3a2b", &[canary]).is_some());
    assert!(find_secret_canary_leak(line.as_bytes(), &[canary]).is_none());
}

#[test]
fn live_adversarial_stress_saturated_frozen_stopped_consumers_and_secret_durable_recovery() {
    // Load AU-I3 scenario spec to verify exact parity with cas_seed/interactions/i3/.
    let scenario_path = repo_root().join("cas_seed/interactions/i3/stream_scenarios.json");
    let scenario_doc =
        parse_json(&fs::read_to_string(&scenario_path).expect("read stream_scenarios.json"))
            .expect("parse stream_scenarios.json");
    let adv = scenario_doc
        .get("adversarial_live_stress_scenario")
        .expect("adversarial_live_stress_scenario");
    let durable_tx_count = adv.req_u64("durable_tx_count").unwrap();
    let frame_payload_bytes = usize::try_from(adv.req_u64("frame_payload_bytes").unwrap()).unwrap();
    let frame_workers = usize::try_from(adv.req_u64("frame_workers").unwrap()).unwrap();
    let sample_ring_cap = usize::try_from(adv.req_u64("sample_ring_capacity").unwrap()).unwrap();

    let dir = temp_dir("live_adversarial_tcp");
    let state_path = dir.join("durable_booking.json");
    let wal_path = outbox_wal_path(&state_path);
    let sec_path = secret_state_path(&state_path);
    let bid = BehaviorId::new(sha256(b"au-i3-live-adversarial-stress"));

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
                buffer_capacity: 64,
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
        allow_tcp_send: true,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };

    let mut mask = SecretMask::new();
    mask.word_indices.insert(2);
    mask.word_indices.insert(3);
    let secret_canaries = [0x9A8B_7C6D_5E4F_3A2Bu64, 0xCAFE_0123_BABE_4567u64];

    // Spawn REAL OS-isolated sidecar consumers over real kernel sockets!
    // Use Unix sockets on Unix (deterministic bounded kernel buffers ~212 KiB for fast, guaranteed
    // real kernel WouldBlock saturation!) AND also verify real loopback TCP in the companion test!
    #[cfg(unix)]
    let (presenter, sample_consumer, mut frame_pub, mut sample_pub) = {
        let frame_sock = dir.join("presenter.sock");
        let sample_sock = dir.join("samples.sock");
        let p = IsolatedFramePresenter::spawn_unix(&frame_sock).unwrap();
        let sc = IsolatedSampleConsumer::spawn_unix(&sample_sock).unwrap();
        let fp = NonBlockingSupersedablePublisher::connect_unix(&frame_sock).unwrap();
        let sp = NonBlockingSamplePublisher::connect_unix(&sample_sock).unwrap();
        (p, sc, fp, sp)
    };
    #[cfg(not(unix))]
    let (presenter, sample_consumer, mut frame_pub, mut sample_pub) = {
        let p = IsolatedFramePresenter::spawn_tcp().unwrap();
        let sc = IsolatedSampleConsumer::spawn_tcp().unwrap();
        let fp = NonBlockingSupersedablePublisher::connect_loopback(p.tcp_addr().unwrap()).unwrap();
        let sp = NonBlockingSamplePublisher::connect_loopback(sc.tcp_addr().unwrap()).unwrap();
        (p, sc, fp, sp)
    };

    let mut frame_sink = SupersedableFrameSink::new(
        "public_frame",
        ObservableProfileLaw::canonical(ProfileKind::Supersedable),
    )
    .unwrap();
    let mut sample_ring = BestEffortSampleRing::new(
        "public_sample",
        ObservableProfileLaw::canonical(ProfileKind::BestEffort),
        sample_ring_cap,
    )
    .unwrap();
    let mut wal = OutboxWal::empty(bid);
    let mut state = vec![100_000u64, 0u64, secret_canaries[0], secret_canaries[1]];
    let mut durable_seq = 0u64;
    let mut next_frame_gen = 1u64;
    let regions = split_balanced_regions(frame_payload_bytes, frame_workers).unwrap();

    let mut baseline_latencies_us: Vec<u64> = Vec::new();
    let mut pressure_latencies_us: Vec<u64> = Vec::new();
    let mut all_published_frame_buffers: Vec<u8> = Vec::new();
    let mut all_sample_wire_lines: Vec<u8> = Vec::new();
    let mut emitted_drop_logs: Vec<String> = Vec::new();

    // Helper closure executing one real secret-bearing durable transaction.
    let mut run_durable_tx =
        |state: &mut Vec<u64>, durable_seq: &mut u64, step: u64, optional_ready: bool| -> u64 {
            let t0 = Instant::now();
            let next_state = vec![
                state[0] - 5,
                state[1] + 5,
                secret_canaries[0],
                secret_canaries[1],
            ];
            let req = MixedTransitionRequest {
                pre_state: state.clone(),
                prev_seq: *durable_seq,
                obs: BoundaryObs {
                    owner_epoch: 1,
                    clock_epoch: 1,
                    clock_tick: step,
                    authority_valid: true,
                },
                business_accepted: true,
                candidate_post_state: next_state,
                proposed_effects: vec![
                    ProposedEffect {
                        effect_id: 10_000 + step,
                        port_name: "booking_receipt".into(),
                        record: EffectRecord {
                            tag: 1,
                            arg0: step,
                            arg1: 5,
                            arg2: 0,
                        },
                        payload_bytes: 32,
                        initialized: true,
                        epoch_deadline: None,
                        secret_present: false,
                        expected_law: None,
                    },
                    ProposedEffect {
                        effect_id: 20_000 + step,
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
                optional_sink_ready: optional_ready,
            };
            let MixedDecisionOutcome::Committed {
                post_state,
                commit_seq,
                emitted_effects,
                ..
            } = validate_mixed_transition(&reg, &caps, &req)
            else {
                panic!("durable tx {step} unexpectedly rejected");
            };
            assert!(
                emitted_effects
                    .iter()
                    .any(|e| e.port_name == "booking_receipt")
            );
            *state = post_state;
            *durable_seq = commit_seq;
            DurableStateFile {
                schema_version: 1,
                behavior_id: bid,
                seq: *durable_seq,
                durable_words: vec![state[0], state[1]],
            }
            .save_atomic(&state_path)
            .unwrap();
            OpaqueSecretBlob::from_secret_words(&[state[2], state[3]])
                .save_private_0600(&sec_path)
                .unwrap();
            wal.upsert_entry(OutboxEntry {
                seq: *durable_seq,
                effects: vec![DispatchedEffect {
                    seq: *durable_seq,
                    index: 0,
                    tag: 1,
                    port: "booking_receipt".into(),
                    args: vec![step, 5],
                    secret_arg_mask: 0,
                }],
                out_log_acked: false,
                adapter_acked_count: 0,
                adapters_required: false,
            });
            wal.save_atomic(&wal_path).unwrap();
            t0.elapsed().as_micros() as u64
        };

    // -----------------------------------------------------------------------
    // Phase 1: Baseline normal streaming (tx 1..=8)
    // -----------------------------------------------------------------------
    for step in 1..=8u64 {
        let lat_us = run_durable_tx(&mut state, &mut durable_seq, step, true);
        baseline_latencies_us.push(lat_us);

        let gen_id = next_frame_gen;
        next_frame_gen += 1;
        let payload = build_public_frame_payload(&state, &mask, gen_id, frame_payload_bytes);
        frame_sink
            .begin_generation(
                gen_id,
                frame_payload_bytes,
                regions.clone(),
                true,
                (1, Some(1000)),
            )
            .unwrap();
        for &w in &[3usize, 1, 0, 2] {
            let r = regions[w];
            frame_sink
                .submit_slice(WorkerSliceCompletion {
                    worker_idx: w,
                    generation: gen_id,
                    region: r,
                    initialized: true,
                    bytes: payload[r.start..r.end].to_vec(),
                    secret_present: false,
                    cancelled: false,
                })
                .unwrap();
        }
        let published = frame_sink
            .try_commit_generation(1, step, &secret_canaries)
            .unwrap();
        all_published_frame_buffers.extend_from_slice(&published.payload);
        if let Some(pending) = frame_sink.take_pending_for_present() {
            let _ = frame_pub.try_publish_frame(&pending);
        }

        let _ = sample_ring.try_push_public(
            SampleInput {
                event_seq: step,
                handler_cmd: 1,
                state_words: &state,
                capability_granted: true,
                raw_secret_present: false,
                latency_us: lat_us,
            },
            &mask,
            &secret_canaries,
        );
        for s in sample_ring.drain_up_to(8) {
            all_sample_wire_lines.extend_from_slice(encode_best_effort_wire_line(&s).as_bytes());
            let _ = sample_pub.try_publish_sample(&s);
        }
    }
    // Allow baseline frames & samples to be read by both real OS consumers.
    let wait_t0 = Instant::now();
    while wait_t0.elapsed() < Duration::from_secs(2) {
        let _ = frame_pub.try_flush();
        let _ = sample_pub.try_flush();
        if !presenter.snapshot_report().presented_frames.is_empty()
            && !sample_consumer
                .snapshot_report()
                .received_samples
                .is_empty()
        {
            break;
        }
        thread::sleep(Duration::from_millis(5));
    }
    assert!(
        !presenter.snapshot_report().presented_frames.is_empty(),
        "baseline presenter received 0 frames"
    );
    assert!(
        !sample_consumer
            .snapshot_report()
            .received_samples
            .is_empty(),
        "baseline sample consumer received 0 samples"
    );

    // -----------------------------------------------------------------------
    // Phase 2: Saturate & FREEZE BOTH OS consumers + mid-gen cancel + OOO + secret probes
    // -----------------------------------------------------------------------
    presenter.pause();
    sample_consumer.pause();
    thread::sleep(Duration::from_millis(15));

    // Flood real OS socket buffers while both consumers are paused until REAL kernel WouldBlock
    // backpressure triggers on BOTH sockets, interleaved with secret-bearing durable transactions!
    let mut tx_step = 9u64;
    for burst in 0..160u64 {
        let t_tx = Instant::now();
        if tx_step <= 48 {
            let lat = run_durable_tx(&mut state, &mut durable_seq, tx_step, false);
            pressure_latencies_us.push(lat);
            tx_step += 1;
        }

        // Inject mid-generation join cancellation on burst == 5 & 25.
        if burst == 5 || burst == 25 {
            let cancel_gen = next_frame_gen;
            next_frame_gen += 1;
            frame_sink
                .begin_generation(
                    cancel_gen,
                    frame_payload_bytes,
                    regions.clone(),
                    true,
                    (1, Some(1000)),
                )
                .unwrap();
            let partial =
                build_public_frame_payload(&state, &mask, cancel_gen, frame_payload_bytes);
            frame_sink
                .submit_slice(WorkerSliceCompletion {
                    worker_idx: 2,
                    generation: cancel_gen,
                    region: regions[2],
                    initialized: true,
                    bytes: partial[regions[2].start..regions[2].end].to_vec(),
                    secret_present: false,
                    cancelled: false,
                })
                .unwrap();
            assert!(frame_sink.cancel_active_generation());
            assert_eq!(
                frame_sink.try_commit_generation(1, tx_step, &secret_canaries),
                Err(SupersedableError::NoActiveGeneration)
            );
            emitted_drop_logs.push(format!("cancelled_join gen={cancel_gen}"));
            continue;
        }

        // Inject adversarial uninitialized padding + secret canary slice on burst == 15.
        if burst == 15 {
            let bad_gen = next_frame_gen;
            next_frame_gen += 1;
            frame_sink
                .begin_generation(
                    bad_gen,
                    frame_payload_bytes,
                    regions.clone(),
                    true,
                    (1, Some(1000)),
                )
                .unwrap();
            assert_eq!(
                frame_sink.submit_slice(WorkerSliceCompletion {
                    worker_idx: 0,
                    generation: bad_gen,
                    region: regions[0],
                    initialized: false,
                    bytes: vec![0; regions[0].len()],
                    secret_present: false,
                    cancelled: false,
                }),
                Err(SupersedableError::UninitializedOrPadding)
            );
            let mut secret_bytes = vec![0u8; regions[1].len()];
            secret_bytes[0..8].copy_from_slice(&secret_canaries[0].to_le_bytes());
            assert_eq!(
                frame_sink.submit_slice(WorkerSliceCompletion {
                    worker_idx: 1,
                    generation: bad_gen,
                    region: regions[1],
                    initialized: true,
                    bytes: secret_bytes,
                    secret_present: true,
                    cancelled: false,
                }),
                Err(SupersedableError::SecretBytesForbidden)
            );
            emitted_drop_logs.push(format!("rejected_secret_frame gen={bad_gen}"));
            continue;
        }

        // Normal complete generation with out-of-order workers + stale-gen injection.
        let gen_id = next_frame_gen;
        next_frame_gen += 1;
        let payload = build_public_frame_payload(&state, &mask, gen_id, frame_payload_bytes);
        frame_sink
            .begin_generation(
                gen_id,
                frame_payload_bytes,
                regions.clone(),
                true,
                (1, Some(1000)),
            )
            .unwrap();
        // Inject stale completion from old gen_id - 1.
        let _ = frame_sink
            .submit_slice(WorkerSliceCompletion {
                worker_idx: 0,
                generation: gen_id - 1,
                region: regions[0],
                initialized: true,
                bytes: vec![0x55; regions[0].len()],
                secret_present: false,
                cancelled: false,
            })
            .unwrap();
        for &w in &[3usize, 2, 0, 1] {
            let r = regions[w];
            frame_sink
                .submit_slice(WorkerSliceCompletion {
                    worker_idx: w,
                    generation: gen_id,
                    region: r,
                    initialized: true,
                    bytes: payload[r.start..r.end].to_vec(),
                    secret_present: false,
                    cancelled: false,
                })
                .unwrap();
        }
        let published = frame_sink
            .try_commit_generation(1, tx_step, &secret_canaries)
            .unwrap();
        all_published_frame_buffers.extend_from_slice(&published.payload);
        // Only drain from frame_sink every 2nd burst so sink-level supersede ALSO exercises alongside wire supersede!
        if burst % 2 == 0
            && let Some(pending) = frame_sink.take_pending_for_present()
        {
            let outcome = frame_pub.try_publish_frame(&pending);
            if matches!(outcome, FramePublishOutcome::SupersededQueued) {
                emitted_drop_logs.push(format!("wire_superseded gen={}", pending.generation));
            }
        }

        // Burst best-effort samples into both Tier 1 ring (overflow + pause) and Tier 2A OS socket!
        for k in 0..40u64 {
            let st = sample_ring.try_push_public(
                SampleInput {
                    event_seq: tx_step,
                    handler_cmd: 1 + (k % 3),
                    state_words: &state,
                    capability_granted: true,
                    raw_secret_present: false,
                    latency_us: t_tx.elapsed().as_micros() as u64,
                },
                &mask,
                &secret_canaries,
            );
            if !matches!(
                st,
                wrela_serve_core::profiles::best_effort::SampleEmitStatus::Enqueued(_, _)
            ) && emitted_drop_logs.len() < 128
            {
                emitted_drop_logs.push(format!("ring_drop step={tx_step} k={k} status={st:?}"));
            }
        }
        // Drain a small batch to push onto the frozen OS sample socket so real kernel WouldBlock triggers!
        for s in sample_ring.drain_up_to(8) {
            all_sample_wire_lines.extend_from_slice(encode_best_effort_wire_line(&s).as_bytes());
            let out = sample_pub.try_publish_sample(&s);
            if matches!(out, SamplePublishOutcome::DroppedBackpressure)
                && emitted_drop_logs.len() < 256
            {
                emitted_drop_logs.push(format!("wire_sample_drop seq={}", s.sample_seq));
            }
        }
    }

    // Verify REAL kernel backpressure occurred on BOTH paused consumers!
    let fp_stats_paused = frame_pub.stats();
    let sp_stats_paused = sample_pub.stats();
    assert!(
        fp_stats_paused.would_block_events > 0 && fp_stats_paused.frames_superseded_on_wire > 0,
        "expected real kernel WouldBlock + wire supersede on frozen presenter, got {fp_stats_paused:?}"
    );
    assert!(
        sp_stats_paused.would_block_events > 0 && sp_stats_paused.samples_dropped_backpressure > 0,
        "expected real kernel WouldBlock + backpressure drops on frozen sample consumer, got {sp_stats_paused:?}"
    );

    // -----------------------------------------------------------------------
    // Phase 3: Abruptly STOP/TERMINATE BOTH OS consumers mid-stream, keep running durable txs!
    // -----------------------------------------------------------------------
    let presenter_report = presenter.terminate_abruptly();
    let sample_report = sample_consumer.terminate_abruptly();

    while tx_step <= durable_tx_count {
        let lat = run_durable_tx(&mut state, &mut durable_seq, tx_step, false);
        pressure_latencies_us.push(lat);

        let gen_id = next_frame_gen;
        next_frame_gen += 1;
        let payload = build_public_frame_payload(&state, &mask, gen_id, frame_payload_bytes);
        frame_sink
            .begin_generation(
                gen_id,
                frame_payload_bytes,
                regions.clone(),
                true,
                (1, Some(1000)),
            )
            .unwrap();
        for &w in &[1usize, 3, 2, 0] {
            let r = regions[w];
            frame_sink
                .submit_slice(WorkerSliceCompletion {
                    worker_idx: w,
                    generation: gen_id,
                    region: r,
                    initialized: true,
                    bytes: payload[r.start..r.end].to_vec(),
                    secret_present: false,
                    cancelled: false,
                })
                .unwrap();
        }
        let published = frame_sink
            .try_commit_generation(1, tx_step, &secret_canaries)
            .unwrap();
        all_published_frame_buffers.extend_from_slice(&published.payload);
        if let Some(pending) = frame_sink.take_pending_for_present() {
            let _ = frame_pub.try_publish_frame(&pending);
        }

        let _ = sample_ring.try_push_public(
            SampleInput {
                event_seq: tx_step,
                handler_cmd: 1,
                state_words: &state,
                capability_granted: true,
                raw_secret_present: false,
                latency_us: lat,
            },
            &mask,
            &secret_canaries,
        );
        for s in sample_ring.drain_up_to(4) {
            let _ = sample_pub.try_publish_sample(&s);
        }
        tx_step += 1;
    }

    let fp_final = frame_pub.stats();
    let sp_final = sample_pub.stats();
    assert!(
        fp_final.disconnected && fp_final.frames_dropped_disconnected > 0,
        "expected frame publisher to detect abrupt consumer termination without blocking: {fp_final:?}"
    );
    assert!(
        sp_final.disconnected && sp_final.samples_dropped_disconnected > 0,
        "expected sample publisher to detect abrupt consumer termination without blocking: {sp_final:?}"
    );

    // -----------------------------------------------------------------------
    // Phase 4: Restart & recover durable state + OutboxWal + 0600 secret state!
    // -----------------------------------------------------------------------
    let recovered_state = DurableStateFile::load_and_verify(&state_path, bid).unwrap();
    let recovered_wal = OutboxWal::load_or_empty(&wal_path, bid).unwrap();
    let recovered_secret = OpaqueSecretBlob::load_private_0600(&sec_path, 2).unwrap();

    assert_eq!(recovered_state.seq, durable_tx_count);
    assert_eq!(
        recovered_state.durable_words,
        vec![100_000 - 5 * durable_tx_count, 5 * durable_tx_count]
    );
    assert_eq!(recovered_wal.entries.len(), durable_tx_count as usize);
    let mut restored_full = vec![
        recovered_state.durable_words[0],
        recovered_state.durable_words[1],
        0,
        0,
    ];
    recovered_secret
        .copy_into_in_base(&mut restored_full, &[2, 3])
        .unwrap();
    assert_eq!(restored_full[2..4], secret_canaries);

    #[cfg(unix)]
    {
        let mode = fs::metadata(&sec_path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
    }

    // -----------------------------------------------------------------------
    // Exhaustive Assertions:
    //   - ZERO partial frames published or presented
    //   - ZERO leaked private/secret bytes across ALL buffers, wire transcripts, samples, & drop logs
    //   - Non-zero drop, supersede, cancel, and out-of-order counters
    //   - Queue bounds & latency telemetry
    // -----------------------------------------------------------------------
    assert_eq!(presenter_report.rejected_corrupt_lines, 0);
    for w in presenter_report.presented_generations.windows(2) {
        assert!(
            w[0] < w[1],
            "presenter generations must be strictly monotonic"
        );
    }
    for f in &presenter_report.presented_frames {
        assert_eq!(f.payload.len(), frame_payload_bytes);
        assert_eq!(sha256(&f.payload), f.payload_sha256);
    }

    // Byte-level secret canary scan across EVERY public surface!
    let drop_log_bytes = emitted_drop_logs.join("\n").into_bytes();
    for (surface_name, bytes) in [
        (
            "published_frame_buffers",
            all_published_frame_buffers.as_slice(),
        ),
        (
            "presenter_raw_wire_transcript",
            presenter_report.raw_wire_transcript.as_slice(),
        ),
        ("sample_wire_lines", all_sample_wire_lines.as_slice()),
        (
            "sample_consumer_raw_wire_transcript",
            sample_report.raw_wire_transcript.as_slice(),
        ),
        ("drop_logs", drop_log_bytes.as_slice()),
        (
            "durable_public_state_file",
            fs::read(&state_path).unwrap().as_slice(),
        ),
        ("outbox_wal_file", fs::read(&wal_path).unwrap().as_slice()),
    ] {
        assert_eq!(
            find_secret_canary_leak(bytes, &secret_canaries),
            None,
            "SECRET CANARY LEAK DETECTED in {surface_name}!"
        );
    }

    let sink_tel = frame_sink.telemetry();
    let ring_tel = sample_ring.telemetry();
    assert!(sink_tel.superseded_count > 0);
    assert!(sink_tel.cancelled_joins >= 2);
    assert!(sink_tel.out_of_order_slices > 0);
    assert!(sink_tel.rejected_count > 0);
    assert!(sink_tel.stale_slices_ignored > 0);
    assert!(ring_tel.max_queue_len <= sample_ring_cap);
    assert!(ring_tel.dropped_overflow > 0);
    assert!(ring_tel.total_dropped() > 0);

    let base_p50 = nearest_rank_percentile(&baseline_latencies_us, 50);
    let base_p99 = nearest_rank_percentile(&baseline_latencies_us, 99);
    let press_p50 = nearest_rank_percentile(&pressure_latencies_us, 50);
    let press_p99 = nearest_rank_percentile(&pressure_latencies_us, 99);
    let press_max = pressure_latencies_us.iter().copied().max().unwrap_or(0);

    println!(
        "AU-I3 LIVE STRESS METRICS: durable_txs={} base_p50_us={} base_p99_us={} press_p50_us={} press_p99_us={} press_max_us={} frame_published={} frame_sink_superseded={} frame_wire_superseded={} frame_cancelled={} frame_ooo_slices={} frame_copy_bytes={} sample_enqueued={} sample_ring_dropped={} sample_wire_dropped={} sample_max_q={}/{} sample_copy_bytes={} leaked_secret_bytes=0",
        durable_tx_count,
        base_p50,
        base_p99,
        press_p50,
        press_p99,
        press_max,
        sink_tel.published_count,
        sink_tel.superseded_count,
        fp_final.frames_superseded_on_wire,
        sink_tel.cancelled_joins,
        sink_tel.out_of_order_slices,
        sink_tel.copy_bytes_total,
        ring_tel.enqueued_count,
        ring_tel.total_dropped(),
        sp_final.total_dropped(),
        ring_tel.max_queue_len,
        ring_tel.capacity,
        ring_tel.copied_bytes,
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn live_loopback_tcp_sidecar_consumers_separate_presentation_from_command_generation() {
    // Also verify the real loopback TCP transport path with resume after pause!
    let presenter = IsolatedFramePresenter::spawn_tcp().unwrap();
    let sample_consumer = IsolatedSampleConsumer::spawn_tcp().unwrap();
    let mut frame_pub =
        NonBlockingSupersedablePublisher::connect_loopback(presenter.tcp_addr().unwrap()).unwrap();
    let mut sample_pub =
        NonBlockingSamplePublisher::connect_loopback(sample_consumer.tcp_addr().unwrap()).unwrap();

    let mut frame_sink = SupersedableFrameSink::new(
        "tcp_frame",
        ObservableProfileLaw::canonical(ProfileKind::Supersedable),
    )
    .unwrap();
    let mut sample_ring = BestEffortSampleRing::new(
        "tcp_sample",
        ObservableProfileLaw::canonical(ProfileKind::BestEffort),
        8,
    )
    .unwrap();

    let mask = SecretMask::new();
    let regions = split_balanced_regions(256, 2).unwrap();

    // Pause presenter, emit 3 generations locally, verify latest-wins presentation after resume.
    presenter.pause();
    thread::sleep(Duration::from_millis(10));
    for gen_id in 1..=3u64 {
        frame_sink
            .begin_generation(gen_id, 256, regions.clone(), true, (1, Some(100)))
            .unwrap();
        for (w, &region) in regions.iter().enumerate() {
            frame_sink
                .submit_slice(WorkerSliceCompletion {
                    worker_idx: w,
                    generation: gen_id,
                    region,
                    initialized: true,
                    bytes: vec![gen_id as u8; region.len()],
                    secret_present: false,
                    cancelled: false,
                })
                .unwrap();
        }
        let _ = frame_sink.try_commit_generation(1, gen_id, &[]).unwrap();
    }
    // Only gen 3 is taken from pending_unpresented (1 and 2 were superseded before wire send!).
    let latest = frame_sink.take_pending_for_present().unwrap();
    assert_eq!(latest.generation, 3);
    assert_eq!(frame_sink.telemetry().superseded_count, 2);

    presenter.resume();
    assert!(matches!(
        frame_pub.try_publish_frame(&latest),
        FramePublishOutcome::SentImmediate | FramePublishOutcome::QueuedLatest
    ));

    for seq in 1..=5u64 {
        let _ = sample_ring.try_push_public(
            SampleInput {
                event_seq: seq,
                handler_cmd: 7,
                state_words: &[seq, seq * 2],
                capability_granted: true,
                raw_secret_present: false,
                latency_us: 9,
            },
            &mask,
            &[],
        );
    }
    for s in sample_ring.drain_up_to(8) {
        let _ = sample_pub.try_publish_sample(&s);
    }

    let wait_t0 = Instant::now();
    while wait_t0.elapsed() < Duration::from_secs(2) {
        let _ = frame_pub.try_flush();
        let _ = sample_pub.try_flush();
        if presenter.snapshot_report().presented_generations == vec![3]
            && sample_consumer.snapshot_report().received_samples.len() == 5
        {
            break;
        }
        thread::sleep(Duration::from_millis(5));
    }

    let p_rep = presenter.stop_graceful();
    let s_rep = sample_consumer.stop_graceful();
    assert_eq!(p_rep.presented_generations, vec![3]);
    assert_eq!(p_rep.presented_frames[0].payload, vec![3u8; 256]);
    assert_eq!(p_rep.rejected_corrupt_lines, 0);
    assert_eq!(s_rep.received_samples.len(), 5);
    assert_eq!(s_rep.rejected_malformed_lines, 0);
}
