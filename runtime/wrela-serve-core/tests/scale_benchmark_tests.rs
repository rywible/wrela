#![forbid(unsafe_code)]

//! Live Tier 1 large-value profile, 65,536-key asymptotic scaling gate, cross-target
//! canonical migration, secret isolation, and boundary/over-capacity integration tests.
//!
//! Zero mocks and zero third-party crates: exercises the real Tier 1 `ResidentDeltaStore`,
//! `WarmResidentRunner`, and `ResidentServiceSession` (`bwrap + seccomp-bpf + qemu-riscv64`
//! and `bwrap + seccomp-bpf + wasmtime`) loaded through fail-closed `.cas/` verification.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    atomic_write, classify_rv64_niche, classify_wasm_adapter_niche, classify_wasm_niche,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_serve_core::*;

static SCALE_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

const MAX_BULK_PAYLOAD_BYTES: usize = 1_048_576;
const SCALING_SIZES: [u64; 3] = [256, 4_096, 65_536];
const WARMUP_UPDATES: usize = 100;
const MEASURED_UPDATES: usize = 1_000;
const SCALING_GATE_CEILING_X10000: u64 = 40_000; // 4.0000x exact integer threshold
const FS_BLOCK_BYTES: u64 = 4_096;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SCALE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_scale_bench_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn scale_fixture(name: &str) -> Vec<u8> {
    let p = repo_root().join("cas_seed").join("scale").join(name);
    fs::read(&p).unwrap_or_else(|e| panic!("missing scale fixture {}: {e}", p.display()))
}

fn kernel_names_6() -> Vec<String> {
    vec![
        "lean4".into(),
        "nanoda_lib".into(),
        "lean4checker".into(),
        "lean4lean".into(),
        "comparator".into(),
        "sceptic".into(),
    ]
}

fn wasm_target_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
    ]
}

fn write_cas_obj(cas: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&cas.object_path(d), bytes).unwrap();
    d
}

fn write_cas_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target_digest: Digest,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) {
    let prev = cas.read_head(slot).unwrap().map(|h| h.record_digest);
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: reason.into(),
    };
    let rd = write_cas_obj(cas, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
}

fn install_verified_scale_adapter(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    adapter_bytes: &[u8],
) -> Digest {
    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();
    let ch_d = write_cas_obj(cas, b"scale_adapter_challenge_export");
    let pr_d = write_cas_obj(cas, b"scale_adapter_proof_export");
    let bin_d = write_cas_obj(cas, adapter_bytes);
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AdapterAdmission,
            None,
            None,
            TargetDescriptor::wasm_frame_adapter(),
            bin_d,
            adapter_bytes.len() as u64,
            0,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            None,
            Some(ch_d),
            Some(pr_d),
            None,
            Vec::new(),
            CostBound::from_linear(0, 1, 0, 0, 0, 0, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_adapter_niche(adapter_bytes),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, &receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    write_cas_head(
        cas,
        &HeadSlot::Adapter(bin_d),
        receipt.receipt_id,
        kid,
        cone,
        "install verified scale frame adapter",
    );
    bin_d
}

fn install_verified_resident_candidate(
    cas: &CasStore,
    bid: BehaviorId,
    kid: CoreKernelId,
    cone: TargetConeId,
    receipt: &AdmissionReceipt,
    bin_bytes: &[u8],
) -> Digest {
    write_cas_obj(cas, bin_bytes);
    write_cas_obj(cas, b"resident_kv_scale_fixture_spec");
    write_cas_obj(cas, &receipt.body.canonical_json_bytes());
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
    let ab = write_cas_obj(cas, &arch.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Archive(bid),
        ab,
        kid,
        cone,
        "update resident scale archive",
    );

    let mut idx = cas
        .read_candidate_index(bid)
        .unwrap()
        .map(|(_, _, i)| i)
        .unwrap_or_else(|| CandidateIndex::new(bid));
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_cas_obj(cas, &idx.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Candidates(bid),
        ib,
        kid,
        cone,
        "install resident scale candidate",
    );
    receipt.receipt_id
}

struct VerifiedScaleCas {
    cas: CasStore,
    adapter_sha: Digest,
    rv64_binding: ResumeBinding,
    wasm_binding: ResumeBinding,
}

fn setup_verified_scale_cas(cas_dir: &Path, repo: &Path, epoch: u64) -> VerifiedScaleCas {
    let cas = CasStore::new(cas_dir);
    let kid = core_kernel_identity_digest(repo).unwrap();
    let bid = BehaviorId(sha256(b"wrela.scale.resident_kv_65k.behavior"));
    let did_rv64 = DeployId(sha256(
        b"wrela.scale.resident_kv_65k.deploy.rv64im_bulk_64m",
    ));
    let did_wasm = DeployId(sha256(b"wrela.scale.resident_kv_65k.deploy.wasm_int"));

    let rv64_bytes = scale_fixture("resident_kv_65k_rv64.bin");
    let rv64_words: Vec<u32> = rv64_bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&c| u32::from_le_bytes(c))
        .collect();
    let rv64_target = TargetDescriptor::for_registered_target("rv64im_bulk_64m").unwrap();
    let rv64_receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did_rv64),
            rv64_target.clone(),
            sha256(&rv64_bytes),
            rv64_bytes.len() as u64,
            0,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(sha256(b"resident_kv_scale_fixture_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 1, 0, 0, 128, 0, 0, 0),
            1,
            64,
            CompositionStyle::Standalone,
            classify_rv64_niche(&rv64_words, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    let rv64_rcpt_id = install_verified_resident_candidate(
        &cas,
        bid,
        kid,
        TargetConeId::empty(),
        &rv64_receipt,
        &rv64_bytes,
    );

    let wasm_bytes = scale_fixture("resident_kv_65k.wasm");
    let adapter_bytes = scale_fixture("scale_frame_adapter.wasm");
    let adapter_sha = install_verified_scale_adapter(&cas, repo, kid, &adapter_bytes);
    let wasm_mods = wasm_target_modules();
    let wasm_cone = target_cone_identity_digest(repo, &wasm_mods).unwrap();
    let wasm_target = TargetDescriptor::wasm_int_default();
    let wasm_receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did_wasm),
            wasm_target.clone(),
            sha256(&wasm_bytes),
            wasm_bytes.len() as u64,
            0,
            kid,
            wasm_cone,
            wasm_mods,
            "root".into(),
            true,
            Some(sha256(b"resident_kv_scale_fixture_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 1, 0, 0, 128, 0, 0, 0),
            1,
            64,
            CompositionStyle::Standalone,
            classify_wasm_niche(&wasm_bytes, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    let wasm_rcpt_id =
        install_verified_resident_candidate(&cas, bid, kid, wasm_cone, &wasm_receipt, &wasm_bytes);

    VerifiedScaleCas {
        cas,
        adapter_sha,
        rv64_binding: ResumeBinding {
            behavior_id: bid,
            target_id: rv64_target.target_id(),
            receipt_id: rv64_rcpt_id,
            repr_id: "direct_kv_65k".into(),
            core_kernel_id: kid,
            schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
            epoch,
        },
        wasm_binding: ResumeBinding {
            behavior_id: bid,
            target_id: wasm_target.target_id(),
            receipt_id: wasm_rcpt_id,
            repr_id: "direct_kv_65k".into(),
            core_kernel_id: kid,
            schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
            epoch,
        },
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

/// Deterministic xorshift64* PRNG for reproducible key/value workloads.
struct DetRng(u64);

impl DetRng {
    fn new(seed: u64) -> Self {
        Self(seed | 1)
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

fn percentile_u64(samples: &[u64], pct: u64) -> u64 {
    assert!(!samples.is_empty());
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    let idx =
        (((sorted.len() as u128) * (pct as u128)) / 100).min((sorted.len() - 1) as u128) as usize;
    sorted[idx]
}

fn ratio_x10000(num: u64, den: u64) -> u64 {
    assert!(den > 0, "ratio denominator must be non-zero");
    (((num as u128) * 10_000) / (den as u128)) as u64
}

fn format_x10000(scaled: u64) -> String {
    format!("{}.{:04}", scaled / 10_000, scaled % 10_000)
}

fn evaluate_scaling_gate(
    p95_boundary_256: u64,
    p95_boundary_65k: u64,
    p95_wal_256: u64,
    p95_wal_65k: u64,
    max_touched_slots_65k: u64,
) -> (bool, u64, u64) {
    let b_ratio = ratio_x10000(p95_boundary_65k, p95_boundary_256);
    let w_ratio = ratio_x10000(p95_wal_65k, p95_wal_256);
    let passed = b_ratio <= SCALING_GATE_CEILING_X10000
        && w_ratio <= SCALING_GATE_CEILING_X10000
        && max_touched_slots_65k <= 1;
    (passed, b_ratio, w_ratio)
}

fn golden_bulk_1mib(payload: &[u8]) -> (Vec<u8>, u64) {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    const PRIME: u64 = 0x0000_0100_0000_01B3;
    let mut out = Vec::with_capacity(payload.len());
    for (i, &b) in payload.iter().enumerate() {
        h = (h ^ u64::from(b)).wrapping_mul(PRIME);
        let mask = ((i & 0xFF) as u8) ^ 0xA5;
        out.push(b ^ mask);
    }
    (out, h)
}

fn seed_initial_snapshot(
    store_path: &Path,
    binding: &ResumeBinding,
    n_keys: u64,
) -> BTreeMap<u64, u64> {
    let mut initial = BTreeMap::new();
    for k in 0..n_keys {
        let v = k.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x101);
        initial.insert(k, v);
    }
    let snap = ResidentSnapshot::build(binding.clone(), 0, Vec::new(), initial.clone()).unwrap();
    atomic_write_private(store_path, &snap.encode_bytes().unwrap()).unwrap();
    atomic_write_private(&delta_wal_path(store_path), &[]).unwrap();
    initial
}

#[derive(Debug, Clone)]
struct SizeRunMetrics {
    target: ResidentTarget,
    occupied_keys: u64,
    warmup_updates: usize,
    measured_updates: usize,
    p95_boundary_bytes: u64,
    p95_delta_payload_bytes: u64,
    p95_wal_delta_bytes: u64,
    max_touched_slots: u64,
    max_host_io_bytes: u64,
    steady_wal_total_bytes: u64,
    unbatched_write_amp_x10000: u64,
    batched_write_amp_x10000: u64,
    latency_p50_us: u64,
    latency_p95_us: u64,
    latency_p99_us: u64,
    wal_replay_recovery_us: u64,
    wal_replay_deltas: usize,
    compaction_time_us: u64,
    compacted_deltas: usize,
    compacted_snapshot_bytes: usize,
    checkpoint_interval_updates: usize,
    amortized_total_bytes_per_update_x10000: u64,
    post_compact_recovery_us: u64,
    canonical_kv_sha256: Digest,
}

impl SizeRunMetrics {
    fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("target", JsonValue::from(self.target.as_str())),
            ("occupied_keys", JsonValue::Uint(self.occupied_keys)),
            ("warmup_updates", JsonValue::from(self.warmup_updates)),
            ("measured_updates", JsonValue::from(self.measured_updates)),
            (
                "p95_boundary_bytes",
                JsonValue::Uint(self.p95_boundary_bytes),
            ),
            (
                "p95_delta_payload_bytes",
                JsonValue::Uint(self.p95_delta_payload_bytes),
            ),
            (
                "p95_wal_delta_bytes",
                JsonValue::Uint(self.p95_wal_delta_bytes),
            ),
            ("max_touched_slots", JsonValue::Uint(self.max_touched_slots)),
            ("max_host_io_bytes", JsonValue::Uint(self.max_host_io_bytes)),
            (
                "steady_wal_total_bytes",
                JsonValue::Uint(self.steady_wal_total_bytes),
            ),
            (
                "physical_write_amp_unbatched_4k",
                JsonValue::Str(format_x10000(self.unbatched_write_amp_x10000)),
            ),
            (
                "physical_write_amp_batched_4k",
                JsonValue::Str(format_x10000(self.batched_write_amp_x10000)),
            ),
            ("latency_p50_us", JsonValue::Uint(self.latency_p50_us)),
            ("latency_p95_us", JsonValue::Uint(self.latency_p95_us)),
            ("latency_p99_us", JsonValue::Uint(self.latency_p99_us)),
            (
                "wal_replay_recovery_us",
                JsonValue::Uint(self.wal_replay_recovery_us),
            ),
            ("wal_replay_deltas", JsonValue::from(self.wal_replay_deltas)),
            (
                "compaction_time_us",
                JsonValue::Uint(self.compaction_time_us),
            ),
            ("compacted_deltas", JsonValue::from(self.compacted_deltas)),
            (
                "compacted_snapshot_bytes",
                JsonValue::from(self.compacted_snapshot_bytes),
            ),
            (
                "checkpoint_interval_updates",
                JsonValue::from(self.checkpoint_interval_updates),
            ),
            (
                "amortized_bytes_per_update",
                JsonValue::Str(format_x10000(self.amortized_total_bytes_per_update_x10000)),
            ),
            (
                "post_compact_recovery_us",
                JsonValue::Uint(self.post_compact_recovery_us),
            ),
            (
                "canonical_kv_sha256",
                JsonValue::Str(self.canonical_kv_sha256.to_hex()),
            ),
            ("golden_full_state_verified", JsonValue::Bool(true)),
            ("secret_canary_absent", JsonValue::Bool(true)),
        ])
    }
}

fn run_tier1_size_benchmark(
    verified_cas: &VerifiedScaleCas,
    repo: &Path,
    run_dir: &Path,
    target: ResidentTarget,
    n_keys: u64,
) -> SizeRunMetrics {
    fs::create_dir_all(run_dir).unwrap();
    let store_path = run_dir.join("resident.snap");
    let binding = match target {
        ResidentTarget::Rv64Im => &verified_cas.rv64_binding,
        ResidentTarget::WasmInt => &verified_cas.wasm_binding,
    };
    let expected_adapter = match target {
        ResidentTarget::Rv64Im => None,
        ResidentTarget::WasmInt => Some(verified_cas.adapter_sha),
    };

    let mut golden = seed_initial_snapshot(&store_path, binding, n_keys);
    let mut session = ResidentServiceSession::open_verified(
        &verified_cas.cas,
        &store_path,
        binding,
        expected_adapter,
        Some(repo),
        ResidentRunnerConfig::default(),
        ResidentExecutionMode::ResidentIncremental,
    )
    .expect("open verified Tier 1 resident session");
    assert_eq!(session.runner().target(), target);
    assert_eq!(session.runner().spawn_count(), 1);

    // Plant isolated 0600 secret canary before warmup.
    let secret_canary: u64 = 0xDEAD_BEEF_CAFE_BABE;
    session.set_secret_canary(secret_canary).unwrap();

    // Deterministic matched workload shared byte-for-byte between rv64im and wasm_int.
    let mut rng = DetRng::new(0x5CA1_E000u64.wrapping_add(n_keys));
    for step in 0..WARMUP_UPDATES {
        let key = rng.next_u64() % n_keys;
        let val = ((step as u64 + 1).wrapping_mul(0x517C_C1B7_2722_0A95)) ^ key;
        let out = session.put_key(key, val, Vec::new()).unwrap();
        assert_eq!(out.touched_slots, 1);
        golden.insert(key, val);
    }

    // Reset measurement counters after warm-up; record steady-state WAL starting offset.
    session.reset_measurement_metrics();
    let wal_path = session.store().wal_path().to_path_buf();
    let wal_before = fs::metadata(&wal_path).unwrap().len();

    let mut boundary_samples = Vec::with_capacity(MEASURED_UPDATES);
    let mut payload_samples = Vec::with_capacity(MEASURED_UPDATES);
    let mut wal_delta_samples = Vec::with_capacity(MEASURED_UPDATES);
    let mut latency_samples = Vec::with_capacity(MEASURED_UPDATES);
    let mut max_touched_slots: u64 = 0;
    let mut max_host_io_bytes: u64 = 0;

    let mut prev_wal_len = wal_before;
    for step in 0..MEASURED_UPDATES {
        let key = rng.next_u64() % n_keys;
        let val = ((step as u64 + 10_001).wrapping_mul(0x2545_F491_4F6C_DD1D)) ^ (key << 17);
        let out = session.put_key(key, val, Vec::new()).unwrap();
        let cur_wal_len = fs::metadata(&wal_path).unwrap().len();
        let wal_delta_actual = cur_wal_len - prev_wal_len;
        prev_wal_len = cur_wal_len;

        assert_eq!(
            out.touched_slots,
            1,
            "{} N={n_keys}: ordinary update must touch strictly 1 slot",
            target.as_str()
        );
        assert_eq!(
            out.delta_bytes_encoded,
            CANONICAL_MAP_DELTA_BYTES,
            "{} N={n_keys}: canonical delta must be {CANONICAL_MAP_DELTA_BYTES} B",
            target.as_str()
        );
        assert_eq!(
            out.bytes_persisted as u64,
            wal_delta_actual,
            "{} N={n_keys}: reported WAL bytes must equal actual on-disk append",
            target.as_str()
        );

        golden.insert(key, val);

        let boundary_b = out.bytes_transmitted as u64;
        let host_io_b = boundary_b + wal_delta_actual;
        boundary_samples.push(boundary_b);
        payload_samples.push(out.delta_bytes_encoded as u64);
        wal_delta_samples.push(wal_delta_actual);
        latency_samples.push(out.latency_us);
        max_touched_slots = max_touched_slots.max(out.touched_slots);
        max_host_io_bytes = max_host_io_bytes.max(host_io_b);
    }

    let steady_wal_total_bytes = prev_wal_len - wal_before;
    assert_eq!(
        session.runner().spawn_count(),
        1,
        "{} N={n_keys}: resident guest must stay warm on 1 process across all 1,100 updates",
        target.as_str()
    );

    // 1. Validate FULL state against independent golden BTreeMap after the batch!
    assert_eq!(
        session.store().entries(),
        &golden,
        "{} N={n_keys}: store entries mismatch vs golden reference model",
        target.as_str()
    );
    let verified_count = session.verify_guest_store_parity().unwrap();
    assert_eq!(
        verified_count as u64,
        n_keys,
        "{} N={n_keys}: guest/store parity count mismatch",
        target.as_str()
    );
    let canonical_kv_bytes = session.store().canonical_kv_bytes().unwrap();
    let canonical_kv_sha256 = sha256(&canonical_kv_bytes);

    // 2. Verify ZERO secret canary bytes in public snapshot, delta.wal, and canonical export!
    assert_no_canary_in_bytes("canonical_kv_bytes", &canonical_kv_bytes, secret_canary);
    assert_no_canary_in_file("resident.snap", &store_path, secret_canary);
    assert_no_canary_in_file("delta.wal", &wal_path, secret_canary);
    assert_no_canary_in_file("outbox.wal", &outbox_wal_path(&store_path), secret_canary);

    // 3. Separate full WAL replay recovery timing (BEFORE compaction).
    let replay_rep = session.restart_and_recover().unwrap();
    let expected_total_deltas = WARMUP_UPDATES + MEASURED_UPDATES;
    assert_eq!(replay_rep.replayed_deltas, expected_total_deltas);
    assert_eq!(replay_rep.active_seq, expected_total_deltas as u64);
    assert_eq!(session.verify_guest_store_parity().unwrap() as u64, n_keys);
    assert_eq!(session.store().entries(), &golden);

    // 4. Separate compaction timing & snapshot size.
    let compact_rep = session
        .compact_with_crash_point(CompactionCrashPoint::None)
        .unwrap();
    assert_eq!(compact_rep.compacted_deltas, expected_total_deltas);
    assert_eq!(compact_rep.new_base_seq, expected_total_deltas as u64);
    assert_no_canary_in_file("compacted resident.snap", &store_path, secret_canary);

    // 5. Post-compaction clean recovery timing.
    let post_compact_rep = session.restart_and_recover().unwrap();
    assert_eq!(post_compact_rep.replayed_deltas, 0);
    assert_eq!(post_compact_rep.base_seq, expected_total_deltas as u64);
    assert_eq!(session.verify_guest_store_parity().unwrap() as u64, n_keys);
    assert_eq!(session.store().entries(), &golden);

    let p95_boundary_bytes = percentile_u64(&boundary_samples, 95);
    let p95_delta_payload_bytes = percentile_u64(&payload_samples, 95);
    let p95_wal_delta_bytes = percentile_u64(&wal_delta_samples, 95);
    let unbatched_write_amp_x10000 = ratio_x10000(FS_BLOCK_BYTES, p95_wal_delta_bytes);
    let rounded_wal_blocks = steady_wal_total_bytes.div_ceil(FS_BLOCK_BYTES) * FS_BLOCK_BYTES;
    let batched_write_amp_x10000 = ratio_x10000(rounded_wal_blocks, steady_wal_total_bytes);
    let total_bytes_for_interval =
        steady_wal_total_bytes + (compact_rep.snapshot_bytes_written as u64);
    let amortized_total_bytes_per_update_x10000 =
        ratio_x10000(total_bytes_for_interval, MEASURED_UPDATES as u64);

    SizeRunMetrics {
        target,
        occupied_keys: n_keys,
        warmup_updates: WARMUP_UPDATES,
        measured_updates: MEASURED_UPDATES,
        p95_boundary_bytes,
        p95_delta_payload_bytes,
        p95_wal_delta_bytes,
        max_touched_slots,
        max_host_io_bytes,
        steady_wal_total_bytes,
        unbatched_write_amp_x10000,
        batched_write_amp_x10000,
        latency_p50_us: percentile_u64(&latency_samples, 50),
        latency_p95_us: percentile_u64(&latency_samples, 95),
        latency_p99_us: percentile_u64(&latency_samples, 99),
        wal_replay_recovery_us: replay_rep.recovery_time_us,
        wal_replay_deltas: replay_rep.replayed_deltas,
        compaction_time_us: compact_rep.compaction_time_us,
        compacted_deltas: compact_rep.compacted_deltas,
        compacted_snapshot_bytes: compact_rep.snapshot_bytes_written,
        checkpoint_interval_updates: MEASURED_UPDATES,
        amortized_total_bytes_per_update_x10000,
        post_compact_recovery_us: post_compact_rep.recovery_time_us,
        canonical_kv_sha256,
    }
}

// ===========================================================================
// 1. Live Tier 1 256 / 4,096 / 65,536 Scaling Gate on BOTH rv64im & wasm_int
// ===========================================================================

#[test]
fn live_tier1_65k_scaling_gate_both_targets() {
    let cfg = ResidentRunnerConfig::default();
    assert!(
        local_rv64_resident_engine_available(&cfg),
        "bwrap + qemu-riscv64 must be available for live Tier 1 RV64 scaling gate"
    );
    assert!(
        local_wasm_resident_engine_available(&cfg),
        "bwrap + wasmtime must be available for live Tier 1 Wasm scaling gate"
    );

    let root = temp_dir("scaling_gate_65k");
    let repo = repo_root();
    let verified_cas = setup_verified_scale_cas(&root.join("cas"), &repo, 1);

    let mut by_target: BTreeMap<&'static str, BTreeMap<u64, SizeRunMetrics>> = BTreeMap::new();
    let mut gate_entries = Vec::new();

    for target in [ResidentTarget::Rv64Im, ResidentTarget::WasmInt] {
        let mut per_size = BTreeMap::new();
        for n in SCALING_SIZES {
            let run_dir = root.join(format!("{}_n{n}", target.as_str()));
            let m = run_tier1_size_benchmark(&verified_cas, &repo, &run_dir, target, n);
            println!(
                "TIER1_SCALE target={} N={n:5} p95_boundary={}B p95_wal={}B (payload={}B) \
                 max_touched_slots={} max_host_io={}B lat_us(p50/p95/p99)={}/{}/{} \
                 compact_us={} compact_snap={}B replay_us={} write_amp(unbatched/batched)={}/{}",
                target.as_str(),
                m.p95_boundary_bytes,
                m.p95_wal_delta_bytes,
                m.p95_delta_payload_bytes,
                m.max_touched_slots,
                m.max_host_io_bytes,
                m.latency_p50_us,
                m.latency_p95_us,
                m.latency_p99_us,
                m.compaction_time_us,
                m.compacted_snapshot_bytes,
                m.wal_replay_recovery_us,
                format_x10000(m.unbatched_write_amp_x10000),
                format_x10000(m.batched_write_amp_x10000),
            );
            per_size.insert(n, m);
        }

        let m256 = &per_size[&256];
        let m65k = &per_size[&65_536];
        let (passed, b_ratio, w_ratio) = evaluate_scaling_gate(
            m256.p95_boundary_bytes,
            m65k.p95_boundary_bytes,
            m256.p95_wal_delta_bytes,
            m65k.p95_wal_delta_bytes,
            m65k.max_touched_slots,
        );
        assert!(
            passed,
            "Tier 1 scaling gate FAILED on {}: boundary_ratio={}x, wal_ratio={}x (ceiling <= 4.0000x)",
            target.as_str(),
            format_x10000(b_ratio),
            format_x10000(w_ratio),
        );
        assert_eq!(m256.p95_boundary_bytes, 93);
        assert_eq!(m65k.p95_boundary_bytes, 93);
        assert_eq!(m256.p95_wal_delta_bytes, m65k.p95_wal_delta_bytes);
        assert_eq!(m65k.max_touched_slots, 1);

        gate_entries.push((
            target.as_str(),
            JsonValue::object(vec![
                ("passed", JsonValue::Bool(passed)),
                (
                    "boundary_ratio_65k_vs_256",
                    JsonValue::Str(format_x10000(b_ratio)),
                ),
                (
                    "wal_delta_ratio_65k_vs_256",
                    JsonValue::Str(format_x10000(w_ratio)),
                ),
                ("ceiling_ratio", JsonValue::Str("4.0000".into())),
                (
                    "max_touched_slots_65k",
                    JsonValue::Uint(m65k.max_touched_slots),
                ),
                (
                    "max_host_io_bytes_256",
                    JsonValue::Uint(m256.max_host_io_bytes),
                ),
                (
                    "max_host_io_bytes_65k",
                    JsonValue::Uint(m65k.max_host_io_bytes),
                ),
                ("no_full_copy_or_scan_on_update_path", JsonValue::Bool(true)),
            ]),
        ));
        by_target.insert(target.as_str(), per_size);
    }

    // Assert bit-exact cross-target canonical KV state parity at ALL 3 sizes (256, 4096, 65536)!
    for n in SCALING_SIZES {
        let rv_sha = by_target["rv64im"][&n].canonical_kv_sha256;
        let wm_sha = by_target["wasm_int"][&n].canonical_kv_sha256;
        assert_eq!(
            rv_sha, wm_sha,
            "cross-target canonical state SHA-256 mismatch at N={n}"
        );
    }

    let metrics_json = JsonValue::object(vec![
        (
            "rv64im",
            JsonValue::object(
                SCALING_SIZES
                    .iter()
                    .map(|n| (n.to_string(), by_target["rv64im"][n].to_json()))
                    .collect(),
            ),
        ),
        (
            "wasm_int",
            JsonValue::object(
                SCALING_SIZES
                    .iter()
                    .map(|n| (n.to_string(), by_target["wasm_int"][n].to_json()))
                    .collect(),
            ),
        ),
    ]);

    let report = JsonValue::object(vec![
        ("runner", JsonValue::from("tier1_wrela_serve_core")),
        ("cas_verified_open", JsonValue::Bool(true)),
        (
            "receipt_provenance",
            JsonValue::from("unit_test_synthetic_cas_fixture"),
        ),
        ("rv64_profile", JsonValue::from("rv64im_bulk_64m")),
        ("wasm_profile", JsonValue::from("wasm_int")),
        ("map_growth_factor", JsonValue::Uint(256)),
        (
            "io_path_comparison",
            JsonValue::object(vec![
                (
                    "active_tier1_path",
                    JsonValue::from("framed_copy_pipe_wsc1"),
                ),
                ("zero_copy_required_for_correctness", JsonValue::Bool(false)),
                ("framed_copy_bytes_per_update", JsonValue::Uint(93)),
                (
                    "note",
                    JsonValue::from(
                        "Standard framed WSC1 pipe copy transfers exactly 93 B per update across \
                         256 -> 65,536 keys (1.0000x growth, <= 4.0000x ceiling); mapped/direct \
                         memory I/O is optional and never required for soundness.",
                    ),
                ),
            ]),
        ),
        ("scaling_gate", JsonValue::object(gate_entries)),
        (
            "cross_target_canonical_parity_all_sizes",
            JsonValue::Bool(true),
        ),
        ("metrics_by_target", metrics_json),
    ]);

    let report_str = report.to_pretty_string();
    println!("TIER1_SCALE_GATE_JSON={}", report.to_canonical_string());
    if let Ok(out_path) = std::env::var("WRELA_SCALE_BENCH_JSON_OUT")
        && !out_path.trim().is_empty()
    {
        fs::write(&out_path, format!("{report_str}\n")).unwrap();
    }

    let _ = fs::remove_dir_all(&root);
}

// ===========================================================================
// 2. Negative Full-Copy Baseline Rejection on Real Tier 1 ResidentServiceSession
// ===========================================================================

#[test]
fn live_tier1_negative_full_copy_baseline_rejected_by_scaling_gate() {
    let root = temp_dir("negative_full_copy");
    let repo = repo_root();
    let verified_cas = setup_verified_scale_cas(&root.join("cas"), &repo, 1);

    const FC_UPDATES: usize = 3;

    for target in [ResidentTarget::Rv64Im, ResidentTarget::WasmInt] {
        let binding = match target {
            ResidentTarget::Rv64Im => &verified_cas.rv64_binding,
            ResidentTarget::WasmInt => &verified_cas.wasm_binding,
        };
        let expected_adapter = match target {
            ResidentTarget::Rv64Im => None,
            ResidentTarget::WasmInt => Some(verified_cas.adapter_sha),
        };

        let mut boundary_by_n = BTreeMap::new();
        let mut persisted_by_n = BTreeMap::new();

        for n in [256u64, 65_536u64] {
            let dir = root.join(format!("{}_fc_n{n}", target.as_str()));
            fs::create_dir_all(&dir).unwrap();
            let store_path = dir.join("resident.snap");
            let mut golden = seed_initial_snapshot(&store_path, binding, n);

            let mut session = ResidentServiceSession::open_verified(
                &verified_cas.cas,
                &store_path,
                binding,
                expected_adapter,
                Some(&repo),
                ResidentRunnerConfig::default(),
                ResidentExecutionMode::FullCopyBaseline,
            )
            .unwrap();
            session.reset_measurement_metrics();

            let mut b_samples = Vec::with_capacity(FC_UPDATES);
            let mut p_samples = Vec::with_capacity(FC_UPDATES);
            for i in 0..FC_UPDATES {
                let k = (i as u64 * 17) % n;
                let v = 0xCAFE_0000 + i as u64;
                let out = session.put_key(k, v, Vec::new()).unwrap();
                golden.insert(k, v);
                b_samples.push(out.bytes_transmitted as u64);
                p_samples.push(out.bytes_persisted as u64);
            }
            assert_eq!(session.store().entries(), &golden);
            boundary_by_n.insert(n, percentile_u64(&b_samples, 95));
            persisted_by_n.insert(n, percentile_u64(&p_samples, 95));
        }

        let (passed, b_ratio, p_ratio) = evaluate_scaling_gate(
            boundary_by_n[&256],
            boundary_by_n[&65_536],
            persisted_by_n[&256],
            persisted_by_n[&65_536],
            65_536,
        );
        assert!(
            !passed
                && b_ratio > SCALING_GATE_CEILING_X10000
                && p_ratio > SCALING_GATE_CEILING_X10000,
            "FullCopyBaseline on {} MUST fail <= 4.0x scaling gate! got passed={passed} \
             boundary_ratio={}x persisted_ratio={}x",
            target.as_str(),
            format_x10000(b_ratio),
            format_x10000(p_ratio),
        );
        println!(
            "TIER1_NEGATIVE_FULL_COPY target={} N=256->65536 boundary={}B->{}B ({}x) \
             persisted={}B->{}B ({}x) -> REJECTED_AS_EXPECTED",
            target.as_str(),
            boundary_by_n[&256],
            boundary_by_n[&65_536],
            format_x10000(b_ratio),
            persisted_by_n[&256],
            persisted_by_n[&65_536],
            format_x10000(p_ratio),
        );
    }

    let _ = fs::remove_dir_all(&root);
}

// ===========================================================================
// 3. Cross-Target rv64im <-> wasm_int 65,536-Key Canonical Migration & Secrecy
// ===========================================================================

#[test]
fn live_tier1_cross_target_65536_canonical_migration_and_secret_isolation() {
    let root = temp_dir("cross_target_65k");
    let repo = repo_root();
    let verified_cas = setup_verified_scale_cas(&root.join("cas"), &repo, 1);

    let secret_canary: u64 = 0xDEAD_BEEF_1337_C0DE;
    let rv_dir = root.join("rv64_src");
    let wm_dir = root.join("wasm_dst");
    let rv2_dir = root.join("rv64_return");
    fs::create_dir_all(&rv_dir).unwrap();
    fs::create_dir_all(&wm_dir).unwrap();
    fs::create_dir_all(&rv2_dir).unwrap();

    // 1. Seed all 65,536 keys on rv64im_bulk_64m + secret canary + boundary updates + pending effect.
    let rv_store_path = rv_dir.join("resident.snap");
    let mut golden = seed_initial_snapshot(&rv_store_path, &verified_cas.rv64_binding, 65_536);
    let mut rv_sess = ResidentServiceSession::open_verified(
        &verified_cas.cas,
        &rv_store_path,
        &verified_cas.rv64_binding,
        None,
        Some(&repo),
        ResidentRunnerConfig::default(),
        ResidentExecutionMode::ResidentIncremental,
    )
    .unwrap();
    rv_sess.set_secret_canary(secret_canary).unwrap();

    let rv_updates = [
        (0u64, 0xAAAA_0000_0000_0001u64),
        (32_767u64, 0xBBBB_0000_0000_0002u64),
        (65_535u64, 0xCCCC_0000_0000_0003u64),
    ];
    for (idx, &(k, v)) in rv_updates.iter().enumerate() {
        let seq = (idx + 1) as u64;
        let effs = if idx == rv_updates.len() - 1 {
            vec![DispatchedEffect {
                seq,
                index: 0,
                tag: 1,
                port: "scale_audit".into(),
                args: vec![k, v],
                secret_arg_mask: 0,
            }]
        } else {
            Vec::new()
        };
        rv_sess.put_key(k, v, effs).unwrap();
        golden.insert(k, v);
    }
    assert_eq!(rv_sess.verify_guest_store_parity().unwrap(), 65_536);
    assert_eq!(rv_sess.store().entries(), &golden);

    // 2. Export CanonicalCheckpoint + isolated 0600 secret handoff from rv64im.
    let cp_rv_to_wm = root.join("cp_rv64_to_wasm.json");
    let sec_rv_to_wm = root.join("cp_rv64_to_wasm.secret");
    let t_exp0 = Instant::now();
    let cp1 = rv_sess
        .store()
        .export_canonical_checkpoint("rv64im_bulk_64m", Some(&cp_rv_to_wm), Some(&sec_rv_to_wm))
        .unwrap();
    let export_us = t_exp0.elapsed().as_micros() as u64;
    assert_no_canary_in_file("cp_rv64_to_wasm.json", &cp_rv_to_wm, secret_canary);
    assert_no_canary_in_file("rv64 resident.snap", &rv_store_path, secret_canary);
    assert_no_canary_in_file(
        "rv64 delta.wal",
        &delta_wal_path(&rv_store_path),
        secret_canary,
    );
    assert_no_canary_in_file(
        "rv64 outbox.wal",
        &outbox_wal_path(&rv_store_path),
        secret_canary,
    );

    // Verify raw private snapshot reuse across target mismatch is REJECTED fail-closed!
    drop(rv_sess);
    let raw_reuse_err = ResidentDeltaStore::open_existing(
        &rv_store_path,
        verified_cas.cas.root(),
        verified_cas.wasm_binding.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .err()
    .expect("raw private snapshot reuse on wrong target must fail closed");
    assert!(matches!(
        raw_reuse_err,
        DeltaValidationError::TargetBindingMismatch { .. }
            | DeltaValidationError::ReceiptBindingMismatch { .. }
    ));

    // 3. Import CanonicalCheckpoint into fresh wasm_int store & execute boundary updates!
    let wm_store_path = wm_dir.join("resident.snap");
    let t_imp0 = Instant::now();
    let imported_wm_store = ResidentDeltaStore::import_canonical_checkpoint(
        &wm_store_path,
        verified_cas.cas.root(),
        verified_cas.wasm_binding.clone(),
        &cp1,
        Some(&sec_rv_to_wm),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    let import_us = t_imp0.elapsed().as_micros() as u64;
    assert_eq!(imported_wm_store.entries(), &golden);
    assert_eq!(imported_wm_store.pending_outbox().len(), 1);
    let loaded_sec = imported_wm_store
        .load_secret_blob()
        .unwrap()
        .expect("secret handoff blob must be restored");
    let expected_sec_sha = OpaqueSecretBlob::from_secret_words(&[secret_canary]).sha256();
    assert_eq!(loaded_sec.byte_len(), 8);
    assert_eq!(loaded_sec.sha256(), expected_sec_sha);
    drop(imported_wm_store);

    let mut wm_sess = ResidentServiceSession::open_verified(
        &verified_cas.cas,
        &wm_store_path,
        &verified_cas.wasm_binding,
        Some(verified_cas.adapter_sha),
        Some(&repo),
        ResidentRunnerConfig::default(),
        ResidentExecutionMode::ResidentIncremental,
    )
    .unwrap();
    assert_eq!(wm_sess.verify_guest_store_parity().unwrap(), 65_536);

    for &(k, v) in &[
        (0u64, 0x1111_2222_3333_4444u64),
        (65_535u64, 0x5555_6666_7777_8888u64),
    ] {
        wm_sess.put_key(k, v, Vec::new()).unwrap();
        golden.insert(k, v);
    }
    assert_eq!(wm_sess.verify_guest_store_parity().unwrap(), 65_536);

    // 4. Migrate BACK from wasm_int -> rv64im_bulk_64m and verify all 65,536 keys!
    let cp_wm_to_rv = root.join("cp_wasm_to_rv64.json");
    let sec_wm_to_rv = root.join("cp_wasm_to_rv64.secret");
    let cp2 = wm_sess
        .store()
        .export_canonical_checkpoint("wasm_int", Some(&cp_wm_to_rv), Some(&sec_wm_to_rv))
        .unwrap();
    assert_no_canary_in_file("cp_wasm_to_rv64.json", &cp_wm_to_rv, secret_canary);
    drop(wm_sess);

    let rv2_store_path = rv2_dir.join("resident.snap");
    let imported_rv2 = ResidentDeltaStore::import_canonical_checkpoint(
        &rv2_store_path,
        verified_cas.cas.root(),
        verified_cas.rv64_binding.clone(),
        &cp2,
        Some(&sec_wm_to_rv),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    assert_eq!(imported_rv2.entries(), &golden);
    assert_eq!(imported_rv2.pending_outbox().len(), 1);
    drop(imported_rv2);

    let mut rv2_sess = ResidentServiceSession::open_verified(
        &verified_cas.cas,
        &rv2_store_path,
        &verified_cas.rv64_binding,
        None,
        Some(&repo),
        ResidentRunnerConfig::default(),
        ResidentExecutionMode::ResidentIncremental,
    )
    .unwrap();
    assert_eq!(rv2_sess.verify_guest_store_parity().unwrap(), 65_536);
    assert_eq!(rv2_sess.store().entries(), &golden);
    println!(
        "TIER1_CROSS_TARGET_65K rv64im<->wasm_int OK (65536 keys, export_us={export_us}, \
         import_us={import_us}, secret_isolated=true, pending_outbox_preserved=1)"
    );

    let _ = fs::remove_dir_all(&root);
}

// ===========================================================================
// 4. Max-Size (1 MiB & 65,535), Over-Capacity, Malformed & Boundary Cases
// ===========================================================================

#[test]
fn live_tier1_bulk_1mib_and_65k_boundary_overcapacity_malformed_cases() {
    let cfg = ResidentRunnerConfig::default();

    // Part A: 1 MiB exact payload, 1 MiB + 1 rejection, frame overflow, secret isolation on BOTH targets.
    let bulk_rv64 = scale_fixture("bulk_1mib_rv64.bin");
    let bulk_wasm = scale_fixture("bulk_1mib.wasm");
    let adapter_wasm = scale_fixture("scale_frame_adapter.wasm");

    let mut rv_bulk = WarmResidentRunner::spawn_rv64_unverified_harness(&bulk_rv64, cfg.clone())
        .expect("spawn rv64 bulk runner");
    let mut wm_bulk =
        WarmResidentRunner::spawn_wasm_unverified_harness(&bulk_wasm, &adapter_wasm, cfg.clone())
            .expect("spawn wasm bulk runner");

    let secret_canary: u64 = 0xDEAD_BEEF_CAFE_BABE;
    rv_bulk.set_secret_canary(secret_canary).unwrap();
    wm_bulk.set_secret_canary(secret_canary).unwrap();

    let mut rng = DetRng::new(0x0104_8576);
    let mut payload_1mib = vec![0u8; MAX_BULK_PAYLOAD_BYTES];
    for chunk in payload_1mib.chunks_mut(8) {
        let w = rng.next_u64().to_le_bytes();
        chunk.copy_from_slice(&w[..chunk.len()]);
    }
    let payload_odd: Vec<u8> = (0..257usize)
        .map(|i| ((i * 37 + 11) & 0xFF) as u8)
        .collect();

    for (label, payload) in [
        ("empty_0B", &[][..]),
        ("odd_257B", payload_odd.as_slice()),
        ("exact_1MiB", payload_1mib.as_slice()),
    ] {
        let (exp_out, exp_hash) = golden_bulk_1mib(payload);
        let exp_hash_bytes = exp_hash.to_le_bytes();

        let (rv_rep, _) = rv_bulk.call_raw(0, payload).unwrap();
        let (wm_rep, _) = wm_bulk.call_raw(0, payload).unwrap();

        assert_eq!(rv_rep.status, 0, "{label}: rv64 status");
        assert_eq!(wm_rep.status, 0, "{label}: wasm status");
        assert_eq!(rv_rep.out_bytes, exp_out, "{label}: rv64 output mismatch");
        assert_eq!(wm_rep.out_bytes, exp_out, "{label}: wasm output mismatch");
        assert_eq!(rv_rep.delta_bytes, exp_hash_bytes, "{label}: rv64 checksum");
        assert_eq!(wm_rep.delta_bytes, exp_hash_bytes, "{label}: wasm checksum");
        assert_no_canary_in_bytes(
            &format!("{label} rv64 out"),
            &rv_rep.out_bytes,
            secret_canary,
        );
        assert_no_canary_in_bytes(
            &format!("{label} wasm out"),
            &wm_rep.out_bytes,
            secret_canary,
        );
    }

    // Over-capacity 1 MiB + 1 rejection (status == -1, empty out & delta) on BOTH targets.
    let over_cap = vec![0xABu8; MAX_BULK_PAYLOAD_BYTES + 1];
    let (rv_oc, _) = rv_bulk.call_raw(0, &over_cap).unwrap();
    let (wm_oc, _) = wm_bulk.call_raw(0, &over_cap).unwrap();
    assert_eq!(rv_oc.status, -1);
    assert_eq!(wm_oc.status, -1);
    assert!(rv_oc.out_bytes.is_empty() && rv_oc.delta_bytes.is_empty());
    assert!(wm_oc.out_bytes.is_empty() && wm_oc.delta_bytes.is_empty());

    // Frame limit overflow (> RESIDENT_WIRE_MAX_IN_BYTES) rejected fail-closed before touching guest!
    let huge = vec![0u8; RESIDENT_WIRE_MAX_IN_BYTES + 1];
    assert!(matches!(
        rv_bulk.call_raw(0, &huge),
        Err(ResidentRunnerError::FrameBoundsExceeded(_))
    ));
    assert!(matches!(
        wm_bulk.call_raw(0, &huge),
        Err(ResidentRunnerError::FrameBoundsExceeded(_))
    ));
    drop(rv_bulk);
    drop(wm_bulk);

    // Part B: 65K KV boundary, over-capacity, and malformed payload/checkpoint rejections.
    let kv_rv64 = scale_fixture("resident_kv_65k_rv64.bin");
    let kv_wasm = scale_fixture("resident_kv_65k.wasm");
    let mut rv_kv = WarmResidentRunner::spawn_rv64_unverified_harness(&kv_rv64, cfg.clone())
        .expect("spawn rv64 kv runner");
    let mut wm_kv = WarmResidentRunner::spawn_wasm_unverified_harness(&kv_wasm, &adapter_wasm, cfg)
        .expect("spawn wasm kv runner");

    for (label, runner) in [("rv64im", &mut rv_kv), ("wasm_int", &mut wm_kv)] {
        // Valid exact boundary keys: 0 and 65,535.
        runner.replace_key(0, 1001).unwrap();
        runner.replace_key(65_535, 65_535_001).unwrap();
        let (present0, val0, _) = runner.get_key(0).unwrap();
        assert!(present0, "{label}: key 0 must be present");
        assert_eq!(val0, 1001);
        let (present_max, val_max, _) = runner.get_key(65_535).unwrap();
        assert!(present_max, "{label}: key 65535 must be present");
        assert_eq!(val_max, 65_535_001);

        // Exact over-capacity key = 65,536 rejected on BOTH replace_key and get_key!
        assert!(matches!(
            runner.replace_key(65_536, 42),
            Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_REPLACE_KEY,
                status: -1
            })
        ));
        assert!(matches!(
            runner.get_key(65_536),
            Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_GET_KEY,
                status: -1
            })
        ));

        // Malformed truncated op=1 payload (8 bytes instead of 16 bytes) rejected with status -2.
        let (trunc_rep, _) = runner.call_raw(RESIDENT_OP_REPLACE_KEY, &[0u8; 8]).unwrap();
        assert_eq!(
            trunc_rep.status, -2,
            "{label}: truncated op=1 payload must reject"
        );

        // Malformed / over-capacity canonical checkpoint imports rejected fail-closed!
        let mut bad_cnt = Vec::new();
        bad_cnt.extend_from_slice(&65_537u32.to_le_bytes());
        bad_cnt.extend_from_slice(&[0u8; 16]);
        assert!(matches!(
            runner.import_canonical_bytes(&bad_cnt),
            Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_IMPORT_CHECKPOINT,
                status: -1
            })
        ));
        assert!(decode_canonical_kv_bytes(&bad_cnt, MAX_RESIDENT_KV_KEYS).is_err());

        let mut trunc_cp = Vec::new();
        trunc_cp.extend_from_slice(&10u32.to_le_bytes());
        trunc_cp.extend_from_slice(&[0u8; 16]);
        assert!(matches!(
            runner.import_canonical_bytes(&trunc_cp),
            Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_IMPORT_CHECKPOINT,
                status: -2
            })
        ));
        assert!(decode_canonical_kv_bytes(&trunc_cp, MAX_RESIDENT_KV_KEYS).is_err());

        let mut dup_cp = Vec::new();
        dup_cp.extend_from_slice(&2u32.to_le_bytes());
        dup_cp.extend_from_slice(&5u64.to_le_bytes());
        dup_cp.extend_from_slice(&100u64.to_le_bytes());
        dup_cp.extend_from_slice(&5u64.to_le_bytes());
        dup_cp.extend_from_slice(&200u64.to_le_bytes());
        assert!(matches!(
            runner.import_canonical_bytes(&dup_cp),
            Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_IMPORT_CHECKPOINT,
                status: -2
            })
        ));
        assert!(decode_canonical_kv_bytes(&dup_cp, MAX_RESIDENT_KV_KEYS).is_err());

        let mut unsorted_cp = Vec::new();
        unsorted_cp.extend_from_slice(&2u32.to_le_bytes());
        unsorted_cp.extend_from_slice(&10u64.to_le_bytes());
        unsorted_cp.extend_from_slice(&100u64.to_le_bytes());
        unsorted_cp.extend_from_slice(&5u64.to_le_bytes());
        unsorted_cp.extend_from_slice(&200u64.to_le_bytes());
        assert!(matches!(
            runner.import_canonical_bytes(&unsorted_cp),
            Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_IMPORT_CHECKPOINT,
                status: -2
            })
        ));
        assert!(decode_canonical_kv_bytes(&unsorted_cp, MAX_RESIDENT_KV_KEYS).is_err());
    }

    // Store-level over-capacity key = 65,536 rejection.
    let root = temp_dir("store_bounds");
    let repo = repo_root();
    let verified_cas = setup_verified_scale_cas(&root.join("cas"), &repo, 1);
    let mut store = ResidentDeltaStore::create_or_open(
        &root.join("bounds.snap"),
        verified_cas.cas.root(),
        verified_cas.rv64_binding,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    let oob_err = store
        .append_delta(
            65_536,
            Some(1),
            None,
            encode_canonical_map_delta(1, 1, 1, 65_536, 1).to_vec(),
            Vec::new(),
        )
        .unwrap_err();
    assert!(matches!(
        oob_err,
        DeltaValidationError::KeyOutOfBounds {
            key: 65_536,
            max_keys: 65_536
        }
    ));
    let _ = fs::remove_dir_all(&root);
}
