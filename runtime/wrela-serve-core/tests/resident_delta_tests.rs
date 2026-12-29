//! End-to-end live integration tests for Tier 1 private resident state, validated delta WAL,
//! crash-safe atomic compaction, warm `rv64im` + `wasm_int` execution, full-copy baseline
//! comparison, cross-target canonical reconstruction, and `0600` secret isolation.
//!
//! Zero mocks: exercises real `bwrap + seccomp-bpf + qemu-riscv64` and real
//! `bwrap + seccomp-bpf + wasmtime` against `cas_seed/scale/resident_kv_65k_rv64.bin`,
//! `cas_seed/scale/resident_kv_65k.wasm`, and `cas_seed/scale/scale_frame_adapter.wasm`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::TargetId;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{BehaviorId, sha256};
use wrela_serve_core::*;

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_resident_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn scale_fixture(name: &str) -> Vec<u8> {
    let p = repo_root().join("cas_seed").join("scale").join(name);
    fs::read(&p).unwrap_or_else(|e| panic!("missing scale fixture {}: {e}", p.display()))
}

fn make_binding(
    behavior_tag: &str,
    target_tag: &str,
    receipt_tag: &str,
    repr_id: &str,
    epoch: u64,
) -> ResumeBinding {
    ResumeBinding {
        behavior_id: BehaviorId(sha256(behavior_tag.as_bytes())),
        target_id: TargetId(sha256(target_tag.as_bytes())),
        receipt_id: sha256(receipt_tag.as_bytes()),
        repr_id: repr_id.into(),
        core_kernel_id: CoreKernelId(sha256(b"resident-test-kernel")),
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch,
    }
}

fn sample_effect(seq: u64, index: usize, key: u64, val: u64) -> DispatchedEffect {
    DispatchedEffect {
        seq,
        index,
        tag: 1,
        port: "kv_audit".into(),
        args: vec![key, val],
        secret_arg_mask: 0,
    }
}

fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty() && haystack.windows(needle.len()).any(|w| w == needle)
}

fn assert_no_canary_in_bytes(label: &str, bytes: &[u8], canary: u64) {
    let le = canary.to_le_bytes();
    let be = canary.to_be_bytes();
    let dec = canary.to_string();
    let hex_lower = format!("{canary:016x}");
    let hex_upper = format!("{canary:016X}");
    assert!(
        !contains_bytes(bytes, &le),
        "secret canary LE bytes leaked into {label}!"
    );
    assert!(
        !contains_bytes(bytes, &be),
        "secret canary BE bytes leaked into {label}!"
    );
    assert!(
        !contains_bytes(bytes, dec.as_bytes()),
        "secret canary decimal string leaked into {label}!"
    );
    assert!(
        !contains_bytes(bytes, hex_lower.as_bytes()),
        "secret canary lower-hex leaked into {label}!"
    );
    assert!(
        !contains_bytes(bytes, hex_upper.as_bytes()),
        "secret canary upper-hex leaked into {label}!"
    );
}

fn assert_no_canary_in_file(label: &str, path: &Path, canary: u64) {
    if let Some(bytes) = read_file_bytes_if_exists(path).unwrap() {
        assert_no_canary_in_bytes(label, &bytes, canary);
    }
}

fn spawn_runner_for_target(target: ResidentTarget) -> WarmResidentRunner {
    let cfg = ResidentRunnerConfig::default();
    match target {
        ResidentTarget::Rv64Im => {
            let rv64 = scale_fixture("resident_kv_65k_rv64.bin");
            WarmResidentRunner::spawn_rv64(&rv64, cfg).expect("spawn warm rv64im runner")
        }
        ResidentTarget::WasmInt => {
            let app = scale_fixture("resident_kv_65k.wasm");
            let adapter = scale_fixture("scale_frame_adapter.wasm");
            WarmResidentRunner::spawn_wasm(&app, &adapter, cfg).expect("spawn warm wasm_int runner")
        }
    }
}

/// Seeds a store with `initial_keys` entries via canonical checkpoint import so both
/// full-copy and incremental modes start from identical nontrivial occupied state.
fn create_seeded_store(
    dir: &Path,
    cas_root: &Path,
    binding: ResumeBinding,
    initial_keys: u64,
) -> ResidentDeltaStore {
    let store_path = dir.join("resident.snap");
    let mut initial = BTreeMap::new();
    for k in 0..initial_keys {
        initial.insert(k, 10_000 + k * 7);
    }
    let snap = ResidentSnapshot::build(binding.clone(), 0, Vec::new(), initial).unwrap();
    atomic_write_private(&store_path, &snap.encode_bytes().unwrap()).unwrap();
    atomic_write_private(&delta_wal_path(&store_path), &[]).unwrap();
    ResidentDeltaStore::open_existing(
        &store_path,
        cas_root,
        binding,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap()
}

// ===========================================================================
// 1. Live Full-Copy Baseline vs Resident Incremental Parity & Metrics (BOTH targets)
// ===========================================================================

#[test]
fn live_full_copy_vs_resident_incremental_parity_and_metrics_both_targets() {
    let cfg = ResidentRunnerConfig::default();
    assert!(
        local_rv64_resident_engine_available(&cfg),
        "bwrap + qemu-riscv64 must be available for live RV64 resident tests"
    );
    assert!(
        local_wasm_resident_engine_available(&cfg),
        "bwrap + wasmtime must be available for live Wasm resident tests"
    );

    let root = temp_dir("parity_metrics");
    let cas_root = root.join("cas");
    fs::create_dir_all(&cas_root).unwrap();

    const INITIAL_KEYS: u64 = 1024;
    const MEASURED_UPDATES: usize = 32;
    let workload: Vec<(u64, u64)> = (0..MEASURED_UPDATES)
        .map(|i| {
            let key = ((i as u64) * 37 + 13) % INITIAL_KEYS;
            let val = 0x1000_0000 + (i as u64) * 997;
            (key, val)
        })
        .collect();

    let mut expected_final = BTreeMap::new();
    for k in 0..INITIAL_KEYS {
        expected_final.insert(k, 10_000 + k * 7);
    }
    for &(k, v) in &workload {
        expected_final.insert(k, v);
    }

    for target in [ResidentTarget::Rv64Im, ResidentTarget::WasmInt] {
        // --- Run A: Honest Full-Copy Baseline ---
        let fc_dir = root.join(format!("{}_full_copy", target.as_str()));
        fs::create_dir_all(&fc_dir).unwrap();
        let fc_binding = make_binding(
            "kv_service_65k",
            target.as_str(),
            &format!("receipt_{}", target.as_str()),
            "direct_kv_65k",
            1,
        );
        let fc_store = create_seeded_store(&fc_dir, &cas_root, fc_binding, INITIAL_KEYS);
        let mut fc_session = ResidentServiceSession::attach(
            spawn_runner_for_target(target),
            fc_store,
            ResidentExecutionMode::FullCopyBaseline,
            cas_root.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();
        fc_session.reset_measurement_metrics();

        for &(k, v) in &workload {
            let out = fc_session.put_key(k, v, Vec::new()).unwrap();
            assert_eq!(out.touched_slots, 1);
        }
        assert_eq!(
            fc_session.verify_guest_store_parity().unwrap(),
            INITIAL_KEYS as usize
        );
        assert_eq!(fc_session.store().entries(), &expected_final);
        let fc_metrics = fc_session.metrics().clone();
        drop(fc_session);

        // --- Run B: Warm Resident Incremental Path ---
        let inc_dir = root.join(format!("{}_incremental", target.as_str()));
        fs::create_dir_all(&inc_dir).unwrap();
        let inc_binding = make_binding(
            "kv_service_65k",
            target.as_str(),
            &format!("receipt_{}", target.as_str()),
            "direct_kv_65k",
            1,
        );
        let inc_store = create_seeded_store(&inc_dir, &cas_root, inc_binding, INITIAL_KEYS);
        let mut inc_session = ResidentServiceSession::attach(
            spawn_runner_for_target(target),
            inc_store,
            ResidentExecutionMode::ResidentIncremental,
            cas_root.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();
        inc_session.reset_measurement_metrics();

        for &(k, v) in &workload {
            let out = inc_session.put_key(k, v, Vec::new()).unwrap();
            assert_eq!(out.touched_slots, 1);
            assert_eq!(out.delta_bytes_encoded, CANONICAL_MAP_DELTA_BYTES);
            // Request (32 B) + Reply (16 hdr + 16 out + 29 delta = 61 B) = 93 B exact!
            assert_eq!(out.bytes_transmitted, 93);
        }
        assert_eq!(
            inc_session.verify_guest_store_parity().unwrap(),
            INITIAL_KEYS as usize
        );
        assert_eq!(inc_session.store().entries(), &expected_final);

        // Exercise compaction & restart recovery timing too!
        let compact_rep = inc_session
            .compact_with_crash_point(CompactionCrashPoint::None)
            .unwrap();
        assert_eq!(compact_rep.compacted_deltas, MEASURED_UPDATES);
        assert_eq!(compact_rep.new_base_seq, MEASURED_UPDATES as u64);

        let rec_rep = inc_session.restart_and_recover().unwrap();
        assert_eq!(rec_rep.active_seq, MEASURED_UPDATES as u64);
        assert_eq!(
            inc_session.verify_guest_store_parity().unwrap(),
            INITIAL_KEYS as usize
        );
        let inc_metrics = inc_session.metrics().clone();

        // Print structured metrics for audit evidence.
        println!(
            "METRICS target={} full_copy={}",
            target.as_str(),
            fc_metrics.to_json().to_canonical_string()
        );
        println!(
            "METRICS target={} resident_incremental={}",
            target.as_str(),
            inc_metrics.to_json().to_canonical_string()
        );

        // Strict assertions proving dramatic full-copy vs incremental savings:
        assert_eq!(fc_metrics.updates_completed, MEASURED_UPDATES as u64);
        assert_eq!(inc_metrics.updates_completed, MEASURED_UPDATES as u64);
        // Full copy spawns a fresh guest per call; incremental stays warm on 1 process (+1 on explicit restart test).
        assert!(fc_metrics.guest_spawns >= MEASURED_UPDATES as u64);
        assert_eq!(inc_metrics.guest_spawns, 2); // 1 initial warm + 1 explicit restart_and_recover
        // Per-update wire transmission during the 32 updates: 93 B vs > 32,000 B (> 300x smaller)!
        let inc_update_wire_total = 93 * (MEASURED_UPDATES as u64);
        assert!(
            fc_metrics.bytes_transmitted > inc_update_wire_total * 100,
            "expected >100x wire reduction on {} (full_copy={}, inc_updates={})",
            target.as_str(),
            fc_metrics.bytes_transmitted,
            inc_update_wire_total
        );
        // Total disk persisted bytes (even INCLUDING final compaction!) dramatically smaller than full-copy!
        assert!(
            fc_metrics.bytes_persisted > inc_metrics.bytes_persisted * 10,
            "expected >10x disk persistence reduction on {} (full_copy={}, inc_with_compaction={})",
            target.as_str(),
            fc_metrics.bytes_persisted,
            inc_metrics.bytes_persisted
        );
    }

    let _ = fs::remove_dir_all(&root);
}

// ===========================================================================
// 2. Restart Before/After Durable Cuts & Repeated-Effects Idempotency (BOTH targets)
// ===========================================================================

#[test]
fn live_restart_before_after_durable_cuts_and_outbox_idempotency_both_targets() {
    let root = temp_dir("restart_outbox");
    let cas_root = root.join("cas");
    fs::create_dir_all(&cas_root).unwrap();

    for target in [ResidentTarget::Rv64Im, ResidentTarget::WasmInt] {
        let dir = root.join(target.as_str());
        fs::create_dir_all(&dir).unwrap();
        let store_path = dir.join("resident.snap");
        let binding = make_binding(
            "kv_outbox_service",
            target.as_str(),
            &format!("rcpt_outbox_{}", target.as_str()),
            "direct_kv_65k",
            1,
        );
        let store = ResidentDeltaStore::create_or_open(
            &store_path,
            &cas_root,
            binding,
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();
        let mut session = ResidentServiceSession::attach(
            spawn_runner_for_target(target),
            store,
            ResidentExecutionMode::ResidentIncremental,
            cas_root.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();

        // Commit seq 1..=5 with durable effects attached.
        for i in 1..=5u64 {
            let eff = sample_effect(i, 0, i * 10, i * 100);
            let out = session.put_key(i * 10, i * 100, vec![eff]).unwrap();
            assert_eq!(out.durable_seq, i);
        }
        assert_eq!(session.store().pending_outbox().len(), 5);

        // Ack effects for seq 1..=3 (simulate external dispatch succeeding for 1..=3).
        assert!(session.store_mut().ack_outbox_seq(1).unwrap());
        assert!(session.store_mut().ack_outbox_seq(2).unwrap());
        assert!(session.store_mut().ack_outbox_seq(3).unwrap());
        assert_eq!(session.store().pending_outbox().len(), 2);

        // Stage an UNCOMMITTED outbox entry for seq 6 (simulates crash BEFORE WAL commit!).
        let staged_seq = session
            .store_mut()
            .stage_uncommitted_outbox_for_test(vec![sample_effect(6, 0, 999, 888)])
            .unwrap();
        assert_eq!(staged_seq, 6);
        assert_eq!(session.store().pending_outbox().len(), 3);

        // Crash & restart -> uncommitted seq 6 outbox MUST be discarded; committed seq 4..=5 preserved!
        let rec1 = session.restart_and_recover().unwrap();
        assert_eq!(rec1.active_seq, 5);
        assert_eq!(rec1.replayed_deltas, 5);
        assert_eq!(session.verify_guest_store_parity().unwrap(), 5);
        let pending_seqs: Vec<u64> = session
            .store()
            .pending_outbox()
            .iter()
            .map(|e| e.seq)
            .collect();
        assert_eq!(
            pending_seqs,
            vec![4, 5],
            "ack'd seqs 1..=3 must NEVER repeat and uncommitted seq 6 must be rolled back"
        );

        // Compact while seq 4..=5 are still pending, then restart again -> still exactly [4, 5]!
        let comp = session
            .compact_with_crash_point(CompactionCrashPoint::None)
            .unwrap();
        assert_eq!(comp.new_base_seq, 5);
        let rec2 = session.restart_and_recover().unwrap();
        assert_eq!(rec2.base_seq, 5);
        assert_eq!(rec2.active_seq, 5);
        assert_eq!(rec2.replayed_deltas, 0);
        let pending_after_compact: Vec<u64> = session
            .store()
            .pending_outbox()
            .iter()
            .map(|e| e.seq)
            .collect();
        assert_eq!(pending_after_compact, vec![4, 5]);

        // Ack remaining effects 4..=5, append post-compaction seq 6..=8, restart -> verify!
        assert!(session.store_mut().ack_outbox_seq(4).unwrap());
        assert!(session.store_mut().ack_outbox_seq(5).unwrap());
        for i in 6..=8u64 {
            let out = session.put_key(i * 10, i * 1000, Vec::new()).unwrap();
            assert_eq!(out.durable_seq, i);
        }
        let rec3 = session.restart_and_recover().unwrap();
        assert_eq!(rec3.base_seq, 5);
        assert_eq!(rec3.active_seq, 8);
        assert_eq!(rec3.replayed_deltas, 3);
        assert!(session.store().pending_outbox().is_empty());
        assert_eq!(session.verify_guest_store_parity().unwrap(), 8);
        for i in 1..=5u64 {
            let (present, val, _) = session.runner_mut().get_key(i * 10).unwrap();
            assert!(present && val == i * 100);
        }
        for i in 6..=8u64 {
            let (present, val, _) = session.runner_mut().get_key(i * 10).unwrap();
            assert!(present && val == i * 1000);
        }
    }

    let _ = fs::remove_dir_all(&root);
}

// ===========================================================================
// 3. Adversarial WAL Corruption, Ordering, Epoch, Binding & Interrupted Compaction
// ===========================================================================

#[test]
fn adversarial_wal_truncation_corruption_reordering_epochs_and_bindings() {
    let root = temp_dir("adversarial_wal");
    let cas_root = root.join("cas");
    fs::create_dir_all(&cas_root).unwrap();

    let binding = make_binding("adv_kv", "rv64im", "receipt_a", "direct_kv_65k", 3);
    let mut secret_keys = BTreeSet::new();
    secret_keys.insert(65_000);

    // 3a. Truncated trailing record cleanly recovered; mid-log & tail checksum corruption REJECTED.
    {
        let dir = root.join("truncation");
        fs::create_dir_all(&dir).unwrap();
        let store_path = dir.join("resident.snap");
        let mut store = ResidentDeltaStore::create_or_open(
            &store_path,
            &cas_root,
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            secret_keys.clone(),
        )
        .unwrap();

        // Reject secret key mutation in public WAL fail-closed!
        let sec_err = store
            .append_delta(65_000, Some(0xDEAD), None, vec![1, 2, 3], Vec::new())
            .unwrap_err();
        assert!(matches!(
            sec_err,
            DeltaValidationError::SecretMutationForbiddenInPublicWal { key: 65_000 }
        ));

        for seq in 1..=5u64 {
            let d = encode_canonical_map_delta(1, 3, seq as u32, seq, seq * 11).to_vec();
            store
                .append_delta(seq, Some(seq * 11), None, d, Vec::new())
                .unwrap();
        }
        let wal_file = store.wal_path().to_path_buf();
        let valid_wal_len = fs::metadata(&wal_file).unwrap().len() as usize;
        drop(store);

        // Append a truncated 6th frame (first 30 bytes of a real valid frame).
        let rec6 = ResidentDeltaRecord::build(
            &binding,
            6,
            6,
            None,
            Some(66),
            encode_canonical_map_delta(1, 3, 6, 6, 66).to_vec(),
            Vec::new(),
        )
        .unwrap();
        let frame6 = rec6.encode_wal_frame().unwrap();
        {
            let mut f = OpenOptions::new().append(true).open(&wal_file).unwrap();
            f.write_all(&frame6[..30]).unwrap();
            f.sync_all().unwrap();
        }

        // Reopen: cleanly trims trailing 30 bytes and recovers seq 1..=5!
        let mut recovered = ResidentDeltaStore::open_existing(
            &store_path,
            &cas_root,
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            secret_keys.clone(),
        )
        .unwrap();
        assert_eq!(recovered.active_seq(), 5);
        assert_eq!(recovered.recovery_report().truncated_tail_bytes, 30);
        assert_eq!(
            fs::metadata(&wal_file).unwrap().len() as usize,
            valid_wal_len
        );
        // Appending seq 6 now succeeds!
        recovered
            .append_delta(
                6,
                Some(66),
                None,
                encode_canonical_map_delta(1, 3, 6, 6, 66).to_vec(),
                Vec::new(),
            )
            .unwrap();
        assert_eq!(recovered.active_seq(), 6);
        drop(recovered);

        // Corrupt a payload byte mid-log -> MUST fail closed with CorruptChecksum!
        let mut corrupted = fs::read(&wal_file).unwrap();
        corrupted[40] ^= 0xFF;
        fs::write(&wal_file, &corrupted).unwrap();
        let err = ResidentDeltaStore::open_existing(
            &store_path,
            &cas_root,
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            secret_keys.clone(),
        )
        .err()
        .expect("mid-log bitflip must be rejected");
        assert!(matches!(err, DeltaValidationError::CorruptChecksum { .. }));
    }

    // 3b. Reordered, duplicate, gap, stale-epoch, future-epoch, and wrong-receipt WAL records.
    let write_wal_and_open = |tag: &str, recs: Vec<ResidentDeltaRecord>| -> DeltaValidationError {
        let dir = root.join(tag);
        fs::create_dir_all(&dir).unwrap();
        let store_path = dir.join("resident.snap");
        let store = ResidentDeltaStore::create_or_open(
            &store_path,
            &cas_root,
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();
        let wal_file = store.wal_path().to_path_buf();
        drop(store);
        let mut raw = Vec::new();
        for r in recs {
            raw.extend_from_slice(&r.encode_wal_frame().unwrap());
        }
        fs::write(&wal_file, &raw).unwrap();
        ResidentDeltaStore::open_existing(
            &store_path,
            &cas_root,
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .err()
        .expect("adversarial WAL must fail closed")
    };

    let mk_rec = |b: &ResumeBinding, seq: u64, key: u64, val: u64| {
        ResidentDeltaRecord::build(
            b,
            seq,
            key,
            None,
            Some(val),
            encode_canonical_map_delta(b.schema_version, b.epoch as u32, seq as u32, key, val)
                .to_vec(),
            Vec::new(),
        )
        .unwrap()
    };

    // Reordered: [1, 3, 2]
    assert!(matches!(
        write_wal_and_open(
            "reordered",
            vec![
                mk_rec(&binding, 1, 1, 10),
                mk_rec(&binding, 3, 3, 30),
                mk_rec(&binding, 2, 2, 20),
            ]
        ),
        DeltaValidationError::BadSequence {
            expected: 2,
            actual: 3
        }
    ));

    // Duplicate: [1, 2, 2]
    assert!(matches!(
        write_wal_and_open(
            "duplicate",
            vec![
                mk_rec(&binding, 1, 1, 10),
                mk_rec(&binding, 2, 2, 20),
                mk_rec(&binding, 2, 2, 20),
            ]
        ),
        DeltaValidationError::BadSequence {
            expected: 3,
            actual: 2
        }
    ));

    // Gap: [1, 4]
    assert!(matches!(
        write_wal_and_open(
            "gap",
            vec![mk_rec(&binding, 1, 1, 10), mk_rec(&binding, 4, 4, 40)]
        ),
        DeltaValidationError::BadSequence {
            expected: 2,
            actual: 4
        }
    ));

    // Stale epoch record (epoch 2 when active is 3; keep binding_digest matching active to test epoch check directly!)
    let mut stale_rec = mk_rec(&binding, 1, 1, 10);
    stale_rec.epoch = 2;
    stale_rec.record_sha256 = stale_rec.compute_digest();
    assert!(matches!(
        write_wal_and_open("stale_epoch", vec![stale_rec]),
        DeltaValidationError::StaleOrFutureEpoch {
            expected: 3,
            actual: 2
        }
    ));

    // Future epoch record (epoch 4 when active is 3)
    let mut future_rec = mk_rec(&binding, 1, 1, 10);
    future_rec.epoch = 4;
    future_rec.record_sha256 = future_rec.compute_digest();
    assert!(matches!(
        write_wal_and_open("future_epoch", vec![future_rec]),
        DeltaValidationError::StaleOrFutureEpoch {
            expected: 3,
            actual: 4
        }
    ));

    // Wrong receipt binding inside WAL record
    let wrong_rcpt_binding = make_binding("adv_kv", "rv64im", "receipt_OTHER", "direct_kv_65k", 3);
    assert!(matches!(
        write_wal_and_open(
            "wrong_receipt_wal",
            vec![mk_rec(&wrong_rcpt_binding, 1, 1, 10)]
        ),
        DeltaValidationError::ReceiptBindingMismatch { .. }
    ));

    // 3c. Private memory / snapshot resume rejection when receipt_id, target_id, repr_id, kernel_id, or epoch changes.
    {
        let dir = root.join("binding_mismatch");
        fs::create_dir_all(&dir).unwrap();
        let store_path = dir.join("resident.snap");
        let _store = ResidentDeltaStore::create_or_open(
            &store_path,
            &cas_root,
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();
        drop(_store);

        let mut b_receipt = binding.clone();
        b_receipt.receipt_id = sha256(b"receipt_new");
        assert!(matches!(
            ResidentDeltaStore::open_existing(
                &store_path,
                &cas_root,
                b_receipt,
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new()
            ),
            Err(DeltaValidationError::ReceiptBindingMismatch { .. })
        ));

        let mut b_target = binding.clone();
        b_target.target_id = TargetId(sha256(b"wasm_int"));
        assert!(matches!(
            ResidentDeltaStore::open_existing(
                &store_path,
                &cas_root,
                b_target,
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new()
            ),
            Err(DeltaValidationError::TargetBindingMismatch { .. })
        ));

        let mut b_repr = binding.clone();
        b_repr.repr_id = "sorted_btree_alt".into();
        assert!(matches!(
            ResidentDeltaStore::open_existing(
                &store_path,
                &cas_root,
                b_repr,
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new()
            ),
            Err(DeltaValidationError::ReprBindingMismatch { .. })
        ));

        let mut b_epoch = binding.clone();
        b_epoch.epoch = 4;
        assert!(matches!(
            ResidentDeltaStore::open_existing(
                &store_path,
                &cas_root,
                b_epoch,
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new()
            ),
            Err(DeltaValidationError::StaleOrFutureEpoch { .. })
        ));
    }

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn interrupted_compaction_crash_recovery_every_boundary_idempotent() {
    let root = temp_dir("compaction_crash");
    let cas_root = root.join("cas");
    fs::create_dir_all(&cas_root).unwrap();

    for (tag, crash_point) in [
        ("after_tmp_snap", CompactionCrashPoint::AfterTempSnapshot),
        (
            "after_journal_before_swap",
            CompactionCrashPoint::AfterJournalBeforeSwap,
        ),
        (
            "after_swap_before_wal_reset",
            CompactionCrashPoint::AfterSnapshotSwapBeforeWalReset,
        ),
    ] {
        let dir = root.join(tag);
        fs::create_dir_all(&dir).unwrap();
        let store_path = dir.join("resident.snap");
        let binding = make_binding("compact_kv", "rv64im", "rcpt_compact", "direct_kv_65k", 1);

        let mut store = ResidentDeltaStore::create_or_open(
            &store_path,
            &cas_root,
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();

        // Plant a secret blob to prove compaction crash & recovery NEVER touches or exposes secrets.
        let secret_canary: u64 = 0xDEAD_BEEF_1337_C0DE;
        store
            .update_secret_blob(&OpaqueSecretBlob::from_secret_words(&[secret_canary]))
            .unwrap();

        // Commit 15 updates (with pending effect on seq 15).
        let mut expected = BTreeMap::new();
        for seq in 1..=15u64 {
            let k = seq * 5;
            let v = seq * 101;
            expected.insert(k, v);
            let effs = if seq == 15 {
                vec![sample_effect(seq, 0, k, v)]
            } else {
                Vec::new()
            };
            store
                .append_delta(
                    k,
                    Some(v),
                    None,
                    encode_canonical_map_delta(1, 1, seq as u32, k, v).to_vec(),
                    effs,
                )
                .unwrap();
        }

        // Trigger injected compaction crash!
        let err = store.compact_with_crash_point(crash_point).unwrap_err();
        assert_eq!(
            err,
            DeltaValidationError::CompactionAbortedAtCrashPoint(crash_point)
        );
        drop(store);

        // First recovery: must recover EVERY committed delta (1..=15) and pending effect 15!
        let mut recovered = ResidentDeltaStore::open_existing(
            &store_path,
            &cas_root,
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();
        assert_eq!(recovered.active_seq(), 15);
        assert_eq!(recovered.entries(), &expected);
        assert_eq!(recovered.pending_outbox().len(), 1);
        assert_eq!(recovered.pending_outbox()[0].seq, 15);
        match crash_point {
            CompactionCrashPoint::AfterTempSnapshot => assert_eq!(
                recovered.recovery_report().compaction_action,
                CompactionRecoveryAction::RemovedOrphanTempSnapshot
            ),
            CompactionCrashPoint::AfterJournalBeforeSwap => assert!(matches!(
                recovered.recovery_report().compaction_action,
                CompactionRecoveryAction::RolledBackPreparedCompaction {
                    restored_base_seq: 0,
                    aborted_new_seq: 15
                }
            )),
            CompactionCrashPoint::AfterSnapshotSwapBeforeWalReset => assert!(matches!(
                recovered.recovery_report().compaction_action,
                CompactionRecoveryAction::RolledForwardSwappedCompaction {
                    compacted_base_seq: 15
                }
            )),
            CompactionCrashPoint::None => unreachable!(),
        }

        // Continue appending post-recovery deltas 16..=20 and finish clean compaction!
        for seq in 16..=20u64 {
            let k = seq * 5;
            let v = seq * 202;
            expected.insert(k, v);
            recovered
                .append_delta(
                    k,
                    Some(v),
                    None,
                    encode_canonical_map_delta(1, 1, seq as u32, k, v).to_vec(),
                    Vec::new(),
                )
                .unwrap();
        }
        let final_comp = recovered.compact().unwrap();
        assert_eq!(final_comp.new_base_seq, 20);
        drop(recovered);

        // Second recovery (idempotence check): clean!
        let final_open = ResidentDeltaStore::open_existing(
            &store_path,
            &cas_root,
            binding,
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .unwrap();
        assert_eq!(
            final_open.recovery_report().compaction_action,
            CompactionRecoveryAction::Clean
        );
        assert_eq!(final_open.base_seq(), 20);
        assert_eq!(final_open.active_seq(), 20);
        assert_eq!(final_open.entries(), &expected);
        assert_eq!(final_open.pending_outbox().len(), 1);
        assert_eq!(final_open.pending_outbox()[0].seq, 15);
        // Secret state survived untouched and ZERO canary bytes leaked into snapshot/WAL/outbox!
        let sec_after = final_open.load_secret_blob().unwrap().unwrap();
        assert!(sec_after.ct_eq(&OpaqueSecretBlob::from_secret_words(&[secret_canary])));
        assert_no_canary_in_file("compacted snapshot", &store_path, secret_canary);
        assert_no_canary_in_file("delta.wal", &delta_wal_path(&store_path), secret_canary);
        assert_no_canary_in_file("outbox.wal", &outbox_wal_path(&store_path), secret_canary);
    }

    let _ = fs::remove_dir_all(&root);
}

// ===========================================================================
// 4. Cross-Target Canonical Transfer (rv64im <-> wasm_int) + Secret Isolation
// ===========================================================================

#[test]
fn live_cross_target_canonical_reconstruction_and_secret_isolation() {
    let root = temp_dir("cross_target_secret");
    let cas_root = root.join("cas");
    fs::create_dir_all(&cas_root).unwrap();

    let canary_a: u64 = 0xCAFE_BABE_DEED_F00D;
    let canary_b: u64 = 0x91A2_B3C4_D5E6_F708;

    // 1. Start on warm RV64IM runner with isolated 0600 secret canary.
    let rv_dir = root.join("rv64");
    fs::create_dir_all(&rv_dir).unwrap();
    let rv_store_path = rv_dir.join("resident.snap");
    let rv_binding = make_binding(
        "portable_kv",
        "rv64im",
        "receipt_rv64_impl",
        "direct_kv_65k",
        1,
    );
    let rv_store = ResidentDeltaStore::create_or_open(
        &rv_store_path,
        &cas_root,
        rv_binding.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    let mut rv_session = ResidentServiceSession::attach(
        spawn_runner_for_target(ResidentTarget::Rv64Im),
        rv_store,
        ResidentExecutionMode::ResidentIncremental,
        cas_root.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();

    rv_session.set_secret_canary(canary_a).unwrap();
    for k in 0..20u64 {
        rv_session.put_key(k * 3, 500 + k * 17, Vec::new()).unwrap();
    }
    // Compact on RV64, then add 5 more uncompacted deltas!
    rv_session
        .compact_with_crash_point(CompactionCrashPoint::None)
        .unwrap();
    for k in 20..25u64 {
        rv_session.put_key(k * 3, 500 + k * 17, Vec::new()).unwrap();
    }
    assert_eq!(rv_session.verify_guest_store_parity().unwrap(), 25);

    // Export CanonicalCheckpoint + isolated 0600 secret handoff from RV64 store.
    let cp_rv_to_wasm_path = root.join("rv64_to_wasm.checkpoint.json");
    let handoff_rv_to_wasm_path = secret_handoff_path(&cp_rv_to_wasm_path);
    let cp_rv = rv_session
        .store()
        .export_canonical_checkpoint(
            "rv64im",
            Some(&cp_rv_to_wasm_path),
            Some(&handoff_rv_to_wasm_path),
        )
        .unwrap();
    assert!(cp_rv.secret_handoff.has_secret_fields);

    // Verify 0600 permissions on secret state & handoff files!
    #[cfg(unix)]
    {
        let mode_sec = fs::metadata(rv_session.store().secret_path())
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode_sec, 0o600);
        let mode_ho = fs::metadata(&handoff_rv_to_wasm_path)
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode_ho, 0o600);
    }

    // Verify ZERO canary bytes in RV64 snapshot, delta.wal, outbox.wal, checkpoint JSON, or metrics!
    assert_no_canary_in_file("rv64 snapshot", &rv_store_path, canary_a);
    assert_no_canary_in_file("rv64 delta.wal", &delta_wal_path(&rv_store_path), canary_a);
    assert_no_canary_in_file(
        "rv64 outbox.wal",
        &outbox_wal_path(&rv_store_path),
        canary_a,
    );
    assert_no_canary_in_file("rv64->wasm checkpoint JSON", &cp_rv_to_wasm_path, canary_a);
    assert_no_canary_in_bytes(
        "rv64 metrics JSON",
        rv_session
            .metrics()
            .to_json()
            .to_canonical_string()
            .as_bytes(),
        canary_a,
    );

    let expected_mid_state = rv_session.store().entries().clone();
    drop(rv_session);

    // 2. Prove raw private memory / store resume under Wasm binding is REFUSED!
    let wasm_binding = make_binding(
        "portable_kv",
        "wasm_int",
        "receipt_wasm_impl",
        "direct_kv_65k",
        2,
    );
    let raw_reuse_err = ResidentDeltaStore::open_existing(
        &rv_store_path,
        &cas_root,
        wasm_binding.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .err()
    .expect("raw private resume across targets/receipts must be refused");
    assert!(matches!(
        raw_reuse_err,
        DeltaValidationError::ReceiptBindingMismatch { .. }
            | DeltaValidationError::TargetBindingMismatch { .. }
    ));

    // Also prove secret handoff fails closed when missing or tampered or symlinked!
    let bad_wasm_dir = root.join("wasm_bad_handoff");
    fs::create_dir_all(&bad_wasm_dir).unwrap();
    assert!(
        ResidentDeltaStore::import_canonical_checkpoint(
            &bad_wasm_dir.join("resident.snap"),
            &cas_root,
            wasm_binding.clone(),
            &cp_rv,
            None,
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .is_err(),
        "missing secret handoff must fail closed"
    );
    #[cfg(unix)]
    {
        let sym_handoff = bad_wasm_dir.join("sym.secret_handoff");
        symlink(&handoff_rv_to_wasm_path, &sym_handoff).unwrap();
        assert!(
            ResidentDeltaStore::import_canonical_checkpoint(
                &bad_wasm_dir.join("resident.snap"),
                &cas_root,
                wasm_binding.clone(),
                &cp_rv,
                Some(&sym_handoff),
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new(),
            )
            .is_err(),
            "symlinked secret handoff must fail closed via O_NOFOLLOW"
        );
    }

    // 3. Reconstruct cleanly on warm WasmInt runner via CanonicalCheckpoint!
    let wasm_dir = root.join("wasm");
    fs::create_dir_all(&wasm_dir).unwrap();
    let wasm_store_path = wasm_dir.join("resident.snap");
    let wasm_store = ResidentDeltaStore::import_canonical_checkpoint(
        &wasm_store_path,
        &cas_root,
        wasm_binding,
        &cp_rv,
        Some(&handoff_rv_to_wasm_path),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    assert_eq!(wasm_store.entries(), &expected_mid_state);
    assert!(
        wasm_store
            .load_secret_blob()
            .unwrap()
            .unwrap()
            .ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary_a]))
    );

    let mut wasm_session = ResidentServiceSession::attach(
        spawn_runner_for_target(ResidentTarget::WasmInt),
        wasm_store,
        ResidentExecutionMode::ResidentIncremental,
        cas_root.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    assert_eq!(wasm_session.verify_guest_store_parity().unwrap(), 25);

    // Rotate secret canary to canary_b, execute 10 more incremental updates on Wasm, compact & restart!
    wasm_session.set_secret_canary(canary_b).unwrap();
    for k in 25..35u64 {
        wasm_session
            .put_key(k * 3, 900 + k * 23, Vec::new())
            .unwrap();
    }
    wasm_session
        .compact_with_crash_point(CompactionCrashPoint::None)
        .unwrap();
    let wasm_rec = wasm_session.restart_and_recover().unwrap();
    assert_eq!(wasm_rec.active_seq, 35);
    assert_eq!(wasm_session.verify_guest_store_parity().unwrap(), 35);

    // Export CanonicalCheckpoint back from Wasm -> fresh RV64IM runner!
    let cp_wasm_to_rv_path = root.join("wasm_to_rv64.checkpoint.json");
    let handoff_wasm_to_rv_path = secret_handoff_path(&cp_wasm_to_rv_path);
    let cp_wasm = wasm_session
        .store()
        .export_canonical_checkpoint(
            "wasm_int",
            Some(&cp_wasm_to_rv_path),
            Some(&handoff_wasm_to_rv_path),
        )
        .unwrap();
    let expected_final_state = wasm_session.store().entries().clone();

    for canary in [canary_a, canary_b] {
        assert_no_canary_in_file("wasm snapshot", &wasm_store_path, canary);
        assert_no_canary_in_file("wasm delta.wal", &delta_wal_path(&wasm_store_path), canary);
        assert_no_canary_in_file("wasm->rv64 checkpoint JSON", &cp_wasm_to_rv_path, canary);
    }
    drop(wasm_session);

    let rv2_dir = root.join("rv64_roundtrip");
    fs::create_dir_all(&rv2_dir).unwrap();
    let rv2_store_path = rv2_dir.join("resident.snap");
    let rv2_binding = make_binding(
        "portable_kv",
        "rv64im",
        "receipt_rv64_impl_next",
        "direct_kv_65k",
        3,
    );
    let rv2_store = ResidentDeltaStore::import_canonical_checkpoint(
        &rv2_store_path,
        &cas_root,
        rv2_binding,
        &cp_wasm,
        Some(&handoff_wasm_to_rv_path),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    assert!(
        rv2_store
            .load_secret_blob()
            .unwrap()
            .unwrap()
            .ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary_b]))
    );
    let mut rv2_session = ResidentServiceSession::attach(
        spawn_runner_for_target(ResidentTarget::Rv64Im),
        rv2_store,
        ResidentExecutionMode::ResidentIncremental,
        cas_root,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    assert_eq!(rv2_session.verify_guest_store_parity().unwrap(), 35);
    assert_eq!(rv2_session.store().entries(), &expected_final_state);

    for canary in [canary_a, canary_b] {
        assert_no_canary_in_file("rv64_roundtrip snapshot", &rv2_store_path, canary);
        assert_no_canary_in_file(
            "rv64_roundtrip delta.wal",
            &delta_wal_path(&rv2_store_path),
            canary,
        );
    }

    let _ = fs::remove_dir_all(&root);
}
