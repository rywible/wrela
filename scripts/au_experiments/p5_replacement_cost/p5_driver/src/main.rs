#![forbid(unsafe_code)]

//! Tier 2B live replacement-economics, cut-validation, and interruption-recovery driver
//! for AU-P5 (`EXP-5: which replacements are practical?`).
//!
//! Zero mocks: links and executes the real compiled Tier 1 `wrela_serve_core` crate
//! (`handoff::validate_cut_descriptor`, `CanonicalCheckpoint`, `BuiltinReprCodec`,
//! `import_checkpoint_atomic`, `recover_interrupted_replacement`, `ResidentDeltaStore`,
//! `WarmResidentRunner`, `OutboxWal`, `TemporalMonitor`, `OpaqueSecretBlob`).

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    TargetId, atomic_write, classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_serve_core::handoff::{
    CutClass, CutDescriptor, CutValidationPolicy, HandoffDecision, HandoffDecisionRecord,
    TransferMode, assert_secret_canary_free, validate_cut_descriptor,
};
use wrela_serve_core::{
    BuiltinReprCodec, CANONICAL_MAP_DELTA_BYTES, CanonicalCheckpoint, CanonicalStateField,
    CanonicalValue, CheckpointFieldDurability, CheckpointFieldSchema, CheckpointImportRequest,
    ClockMonitorEvent, ClockPolicy, ClockSample, CompactionCrashPoint, DispatchedEffect,
    DurableClockState, DurableStateFile, EffectDesc, HandlerDesc, MAX_RESIDENT_KV_KEYS,
    MachineRuntimeMeta, OpaqueSecretBlob, OutboxEntry, OutboxWal, RESIDENT_DEFAULT_SCHEMA_VERSION,
    ReplacementMeta, RepresentationCodec, ResidentDeltaStore, ResidentExecutionMode,
    ResidentRunnerConfig, ResidentServiceSession, ResidentSnapshot, ResumeBinding,
    SecretHandoffMeta, SecretMask, SwapCrashPoint, SwapRecoveryOutcome, TemporalMonitor,
    TemporalOutcome, WarmResidentRunner, atomic_write_private, clock_monitor_path,
    decode_canonical_map_delta, delta_wal_path, encode_canonical_map_delta,
    import_checkpoint_atomic, local_rv64_resident_engine_available,
    local_wasm_resident_engine_available, outbox_wal_path, recover_interrupted_replacement,
    recover_resident_store, secret_handoff_path, secret_state_path, swap_journal_path,
    swap_meta_path,
};

const CANARY_A: u64 = 0xDEAD_BEEF_CAFE_BABEu64;
const CANARY_B: u64 = 0x5EED_C0DE_1337_BEEFu64;
const RET_RV64: u32 = 0x0000_8067;

const ALL_CUT_CLASSES: [CutClass; 8] = [
    CutClass::Stateless,
    CutClass::Quiescent,
    CutClass::Checkpoint,
    CutClass::ReprChanging,
    CutClass::OutstandingEffect,
    CutClass::LeaseConcurrent,
    CutClass::ProbabilisticSecret,
    CutClass::Distributed,
];

const ALL_TRANSFER_MODES: [TransferMode; 4] = [
    TransferMode::CodeOnly,
    TransferMode::Direct,
    TransferMode::Canonical,
    TransferMode::Incremental,
];

const INTERRUPTION_BOUNDARIES: [&str; 8] = [
    "pre_preflight",
    "pre_fence",
    "mid_capture",
    "mid_stage",
    "pre_commit",
    "post_commit_pre_enable",
    "mid_drain",
    "mid_rollback",
];

// ---------------------------------------------------------------------------
// Deterministic SplitMix64 PRNG
// ---------------------------------------------------------------------------

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15u64,
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15u64);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EBu64);
        z ^ (z >> 31)
    }

    fn range(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            0
        } else {
            self.next_u64() % bound
        }
    }
}

fn digest_tag(tag: &str) -> Digest {
    sha256(tag.as_bytes())
}

fn binary_payload_has_secret_canary(bytes: &[u8], canaries: &[u64]) -> bool {
    canaries.iter().any(|&c| {
        let le = c.to_le_bytes();
        let be = c.to_be_bytes();
        bytes.windows(8).any(|w| w == le || w == be)
    })
}

fn percentile_us(samples: &[u64], pct_num: usize, pct_den: usize) -> u64 {
    if samples.is_empty() || pct_den == 0 {
        return 0;
    }
    let mut s = samples.to_vec();
    s.sort_unstable();
    let rank = (s.len() * pct_num).div_ceil(pct_den);
    s[rank.saturating_sub(1).min(s.len() - 1)]
}

fn mean_us(samples: &[u64]) -> u64 {
    if samples.is_empty() {
        return 0;
    }
    let sum: u128 = samples.iter().map(|&v| u128::from(v)).sum();
    (sum / (samples.len() as u128)) as u64
}

fn max_us(samples: &[u64]) -> u64 {
    samples.iter().copied().max().unwrap_or(0)
}

fn decision_status_and_detail(dec: &HandoffDecision) -> (&'static str, Option<u32>, Option<&str>) {
    match dec {
        HandoffDecision::Eligible => ("eligible", None, None),
        HandoffDecision::DrainRequired { max_steps } => ("drain_required", Some(*max_steps), None),
        HandoffDecision::Refused { reason } => ("refused", None, Some(reason.as_str())),
    }
}

fn parse_policy_json(v: &JsonValue, canaries: &[u64]) -> Result<CutValidationPolicy, String> {
    let known_schema_digests = v
        .req_array("known_schema_digests")?
        .iter()
        .map(|x| {
            let s = x
                .as_str()
                .ok_or("known_schema_digests element must be str")?;
            Digest::from_hex(s).map_err(|e| format!("invalid schema digest: {e}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let required_obligation_kinds = v
        .req_array("required_obligation_kinds")?
        .iter()
        .map(|x| {
            x.as_str()
                .map(str::to_string)
                .ok_or_else(|| "required_obligation_kinds element must be str".to_string())
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(CutValidationPolicy {
        known_schema_digests,
        required_obligation_kinds,
        min_owner_epoch: v.req_u64("min_owner_epoch")?,
        allow_pending_drain: v.req_bool("allow_pending_drain")?,
        max_drain_steps: u32::try_from(v.req_u64("max_drain_steps")?)
            .map_err(|_| "max_drain_steps overflow".to_string())?,
        min_remaining_deadline_ticks: v.req_u64("min_remaining_deadline_ticks")?,
        secret_canaries: canaries.to_vec(),
    })
}

// ---------------------------------------------------------------------------
// 1. AU-H1 Fixture Parity & 8x4 Cut-Class x Transfer-Mode Matrix
// ---------------------------------------------------------------------------

fn run_h1_parity_and_matrix(fixture_path: &Path) -> Result<(JsonValue, JsonValue), String> {
    let raw = fs::read_to_string(fixture_path)
        .map_err(|e| format!("read {}: {e}", fixture_path.display()))?;
    let root = parse_json(&raw).map_err(|e| format!("parse h1_cuts.json: {e}"))?;
    let canaries: Vec<u64> = root
        .req_array("secret_canaries_u64")?
        .iter()
        .map(|x| {
            x.as_u64()
                .ok_or_else(|| "secret_canaries_u64 item must be u64".to_string())
        })
        .collect::<Result<Vec<_>, _>>()?;

    let services = root
        .req_object("services")?
        .as_object()
        .ok_or("services must be object")?;
    let mut policies = BTreeMap::new();
    let mut by_id: BTreeMap<String, (CutDescriptor, HandoffDecisionRecord)> = BTreeMap::new();
    let mut pos_checked = 0u64;
    let mut neg_checked = 0u64;
    let mut parity_failures = Vec::new();

    for (svc_name, svc_val) in services {
        let pol = parse_policy_json(svc_val.req_object("policy")?, &canaries)?;
        policies.insert(svc_name.clone(), pol.clone());
        for cut_entry in svc_val.req_array("cuts")? {
            let id = cut_entry.req_str("id")?.to_string();
            let desc = CutDescriptor::from_json(cut_entry.req_object("descriptor")?)?;
            let canon_bytes = desc.to_canonical_bytes();
            assert_secret_canary_free(&canon_bytes, &canaries)?;
            let rec = validate_cut_descriptor(&desc, &pol);
            let rec_str = std::str::from_utf8(&rec.to_canonical_bytes())
                .map_err(|_| "non-UTF8 decision record")?
                .to_string();
            let rt = HandoffDecisionRecord::parse_verified(&rec_str, &canaries)?;
            if rt != rec {
                parity_failures.push(format!("{id}: decision roundtrip mismatch"));
            }
            let ok = match cut_entry.req_str("expected_status")? {
                "eligible" => rec.decision == HandoffDecision::Eligible,
                "drain_required" => {
                    let want = u32::try_from(cut_entry.req_u64("expected_max_steps")?)
                        .map_err(|_| "expected_max_steps overflow")?;
                    rec.decision == HandoffDecision::DrainRequired { max_steps: want }
                }
                "refused" => {
                    let sub = cut_entry.req_str("expected_reason_substr")?;
                    matches!(&rec.decision, HandoffDecision::Refused { reason } if reason.contains(sub))
                }
                other => return Err(format!("unknown expected_status '{other}'")),
            };
            if !ok {
                parity_failures.push(format!("{id}: unexpected decision {:?}", rec.decision));
            }
            by_id.insert(id, (desc, rec));
            pos_checked += 1;
        }
    }

    let mut equal_snapshot_divergences = 0u64;
    for (a, b) in [
        (
            "booking_quiescent_clean",
            "booking_committed_pending_receipt",
        ),
        ("worker_quiescent_clean", "worker_post_commit_pending_ack"),
        (
            "lease_tick_4_of_5_one_remaining",
            "lease_tick_5_of_5_zero_remaining",
        ),
    ] {
        let (da, ra) = by_id.get(a).ok_or_else(|| format!("missing cut {a}"))?;
        let (db, rb) = by_id.get(b).ok_or_else(|| format!("missing cut {b}"))?;
        if da.public_snapshot_digest == db.public_snapshot_digest && ra.decision != rb.decision {
            equal_snapshot_divergences += 1;
        } else {
            parity_failures.push(format!("equal-snapshot divergence failed for ({a}, {b})"));
        }
    }

    for neg in root.req_array("negative_cuts")? {
        let id = neg.req_str("id")?;
        let svc = neg.req_str("service")?;
        let sub = neg.req_str("expected_reason_substr")?;
        let desc = CutDescriptor::from_json(neg.req_object("descriptor")?)?;
        let rec = validate_cut_descriptor(&desc, &policies[svc]);
        if !matches!(&rec.decision, HandoffDecision::Refused { reason } if reason.contains(sub)) {
            parity_failures.push(format!(
                "neg {id}: expected refused({sub}), got {:?}",
                rec.decision
            ));
        }
        neg_checked += 1;
    }

    let h1_json = JsonValue::object(vec![
        (
            "fixture_path",
            JsonValue::from("cas_seed/handoff/h1_cuts.json"),
        ),
        ("parity_ok", JsonValue::Bool(parity_failures.is_empty())),
        ("positive_cuts_verified", JsonValue::Uint(pos_checked)),
        ("negative_cuts_verified", JsonValue::Uint(neg_checked)),
        (
            "equal_snapshot_divergences_verified",
            JsonValue::Uint(equal_snapshot_divergences),
        ),
        (
            "failures",
            JsonValue::Array(parity_failures.into_iter().map(JsonValue::Str).collect()),
        ),
    ]);

    // Cross ALL 8 CutClass x 4 TransferMode = 32 cells through the real validator.
    let schema = digest_tag("p5:matrix:schema:v1");
    let mut cells = Vec::with_capacity(32);
    for cls in ALL_CUT_CLASSES {
        for mode in ALL_TRANSFER_MODES {
            let (obls, pend_out, rem_ticks, sec_hash, req_obls) = match cls {
                CutClass::Stateless | CutClass::Quiescent | CutClass::Checkpoint => {
                    (vec![], 0u32, None, None, vec![])
                }
                CutClass::ReprChanging => (vec![], 0u32, None, None, vec![]),
                CutClass::OutstandingEffect => (
                    vec!["pending_outbox".to_string(), "dedup_cursor".to_string()],
                    1u32,
                    None,
                    None,
                    vec!["pending_outbox".to_string()],
                ),
                CutClass::LeaseConcurrent => (
                    vec!["lease_deadline".to_string()],
                    0u32,
                    Some(1u64),
                    None,
                    vec!["lease_deadline".to_string()],
                ),
                CutClass::ProbabilisticSecret => (
                    vec!["secret_blob_hash".to_string()],
                    0u32,
                    None,
                    Some(digest_tag("p5:matrix:secret_blob")),
                    vec!["secret_blob_hash".to_string()],
                ),
                CutClass::Distributed => (vec![], 0u32, None, None, vec![]),
            };
            let obl_dig = if obls.is_empty() {
                Digest::from_bytes([0u8; 32])
            } else {
                digest_tag(&format!("p5:matrix:obl:{}", cls.as_str()))
            };
            let desc = CutDescriptor {
                old_realization: digest_tag("p5:matrix:old_real"),
                new_realization: digest_tag("p5:matrix:new_real"),
                old_root: digest_tag("p5:matrix:old_root"),
                new_root: digest_tag("p5:matrix:new_root"),
                cut_class: cls,
                transfer_mode: mode,
                schema_digest: schema,
                public_snapshot_digest: digest_tag(&format!("p5:matrix:snap:{}", cls.as_str())),
                owner_epoch: 1,
                owner_seq: 10,
                owner_fenced: true,
                pending_calls: 0,
                pending_outbox: pend_out,
                obligations_digest: obl_dig,
                obligation_kinds: obls,
                remaining_deadline_ticks: rem_ticks,
                clock_entropy_policy_digest: digest_tag("p5:matrix:clk_ent"),
                secret_blob_hash: sec_hash,
            };
            let pol = CutValidationPolicy {
                known_schema_digests: vec![schema],
                required_obligation_kinds: req_obls,
                min_owner_epoch: 1,
                allow_pending_drain: true,
                max_drain_steps: 4,
                min_remaining_deadline_ticks: 1,
                secret_canaries: vec![CANARY_A, CANARY_B],
            };
            let t0 = Instant::now();
            let sup = cls.support_status(mode);
            let rec = validate_cut_descriptor(&desc, &pol);
            let elapsed_us = t0.elapsed().as_micros() as u64;
            let rec_str = std::str::from_utf8(&rec.to_canonical_bytes())
                .map_err(|_| "non-UTF8 record")?
                .to_string();
            let rt_ok =
                HandoffDecisionRecord::parse_verified(&rec_str, &pol.secret_canaries).is_ok();
            let (status_str, max_steps, reason_opt) = decision_status_and_detail(&rec.decision);
            // G4 live runtime support vs F4 extension hook classification:
            // On G4: stateless/quiescent/checkpoint/repr_changing/outstanding_effect/lease_concurrent/
            // probabilistic_secret have live Tier 1 cut validation & canonical/direct/incremental/code_only
            // transfer primitives, while full F4 fenced single-owner activation (AU-H4/H5/X4) &
            // mixed-history paired-run/conditional-distribution proofs (AU-H2/H3) plug into `--arm f4`.
            let g4_runtime_substrate = match (cls, mode) {
                (CutClass::Distributed, _) => "unsupported_refused",
                (_, TransferMode::CodeOnly)
                    if !matches!(
                        cls,
                        CutClass::Stateless | CutClass::Quiescent | CutClass::Checkpoint
                    ) =>
                {
                    "unsupported_refused"
                }
                (CutClass::Stateless | CutClass::Quiescent | CutClass::Checkpoint, _) => {
                    "g4_live_executed"
                }
                (
                    CutClass::ReprChanging,
                    TransferMode::Canonical | TransferMode::Direct | TransferMode::Incremental,
                ) => "g4_live_executed",
                (
                    CutClass::OutstandingEffect
                    | CutClass::LeaseConcurrent
                    | CutClass::ProbabilisticSecret,
                    TransferMode::Canonical | TransferMode::Direct | TransferMode::Incremental,
                ) => "g4_live_executed_f4_fenced_upgrade_hook",
                _ => "unsupported_refused",
            };
            cells.push(JsonValue::object(vec![
                ("cut_class", JsonValue::from(cls.as_str())),
                ("transfer_mode", JsonValue::from(mode.as_str())),
                ("h1_support_ok", JsonValue::Bool(sup.is_ok())),
                (
                    "h1_support_reason",
                    sup.err().map_or(JsonValue::Null, JsonValue::from),
                ),
                ("validator_status", JsonValue::from(status_str)),
                (
                    "validator_max_steps",
                    max_steps.map_or(JsonValue::Null, |m| JsonValue::Uint(u64::from(m))),
                ),
                (
                    "validator_reason",
                    reason_opt.map_or(JsonValue::Null, JsonValue::from),
                ),
                ("decision_roundtrip_ok", JsonValue::Bool(rt_ok)),
                (
                    "decision_record_digest",
                    JsonValue::Str(rec.record_digest.to_hex()),
                ),
                (
                    "g4_substrate_classification",
                    JsonValue::from(g4_runtime_substrate),
                ),
                (
                    "f4_arm_slot",
                    JsonValue::from(if sup.is_ok() {
                        "au_y2_f4_live_handoff"
                    } else {
                        "permanently_refused"
                    }),
                ),
                ("validation_us", JsonValue::Uint(elapsed_us)),
            ]));
        }
    }

    Ok((h1_json, JsonValue::Array(cells)))
}

// ---------------------------------------------------------------------------
// 2. Live Sandboxed Cross-Target RV64IM <-> Wasm Replacement Anchor
// ---------------------------------------------------------------------------

fn make_resident_binding(
    behavior_tag: &str,
    target_tag: &str,
    receipt_tag: &str,
    repr_id: &str,
    epoch: u64,
) -> ResumeBinding {
    ResumeBinding {
        behavior_id: BehaviorId(digest_tag(behavior_tag)),
        target_id: TargetId(digest_tag(target_tag)),
        receipt_id: digest_tag(receipt_tag),
        repr_id: repr_id.into(),
        core_kernel_id: CoreKernelId(digest_tag("p5:resident:kernel")),
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch,
    }
}

fn seed_resident_store(
    store_path: &Path,
    cas_root: &Path,
    binding: ResumeBinding,
    key_count: u64,
) -> Result<ResidentDeltaStore, String> {
    let mut initial = BTreeMap::new();
    for k in 0..key_count {
        initial.insert(k, 10_000 + k * 7);
    }
    let snap = ResidentSnapshot::build(binding.clone(), 0, Vec::new(), initial)
        .map_err(|e| format!("build snapshot: {e}"))?;
    let bytes = snap
        .encode_bytes()
        .map_err(|e| format!("encode snap: {e}"))?;
    atomic_write_private(store_path, &bytes)?;
    atomic_write_private(&delta_wal_path(store_path), &[])?;
    ResidentDeltaStore::open_existing(
        store_path,
        cas_root,
        binding,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("open seeded store: {e}"))
}

fn run_live_sandboxed_cross_target(repo_root: &Path, work_dir: &Path) -> Result<JsonValue, String> {
    let cfg = ResidentRunnerConfig::default();
    let rv64_avail = local_rv64_resident_engine_available(&cfg);
    let wasm_avail = local_wasm_resident_engine_available(&cfg);
    if !rv64_avail || !wasm_avail {
        return Err(format!(
            "live sandboxed engines required (rv64_avail={rv64_avail}, wasm_avail={wasm_avail})"
        ));
    }

    let root = work_dir.join("live_sandboxed_cross_target");
    let cas_root = root.join("cas");
    fs::create_dir_all(&cas_root).map_err(|e| e.to_string())?;

    let rv64_bin = fs::read(repo_root.join("cas_seed/scale/resident_kv_65k_rv64.bin"))
        .map_err(|e| format!("read resident_kv_65k_rv64.bin: {e}"))?;
    let wasm_bin = fs::read(repo_root.join("cas_seed/scale/resident_kv_65k.wasm"))
        .map_err(|e| format!("read resident_kv_65k.wasm: {e}"))?;
    let adapter_bin = fs::read(repo_root.join("cas_seed/scale/scale_frame_adapter.wasm"))
        .map_err(|e| format!("read scale_frame_adapter.wasm: {e}"))?;

    const INITIAL_KEYS: u64 = 1024;
    let rv64_dir = root.join("rv64");
    let wasm_dir = root.join("wasm");
    let rv64_back_dir = root.join("rv64_rollback");
    for d in [&rv64_dir, &wasm_dir, &rv64_back_dir] {
        fs::create_dir_all(d).map_err(|e| e.to_string())?;
    }

    let b_rv64 = make_resident_binding(
        "p5_cross_target_kv",
        "rv64im",
        "rcpt_rv64_v1",
        "direct_kv_65k",
        1,
    );
    let store_rv64 = seed_resident_store(
        &rv64_dir.join("resident.snap"),
        &cas_root,
        b_rv64,
        INITIAL_KEYS,
    )?;
    let runner_rv64 = WarmResidentRunner::spawn_rv64_unverified_harness(&rv64_bin, cfg.clone())
        .map_err(|e| format!("spawn rv64 warm runner: {e}"))?;
    let mut sess_rv64 = ResidentServiceSession::attach_unverified_harness(
        runner_rv64,
        store_rv64,
        ResidentExecutionMode::ResidentIncremental,
        cas_root.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("attach rv64 session: {e}"))?;

    let mut expected_state = BTreeMap::new();
    for k in 0..INITIAL_KEYS {
        expected_state.insert(k, 10_000 + k * 7);
    }

    let mut rv64_op_us = Vec::new();
    let mut wire_bytes_per_delta = 0usize;
    for i in 0..24u64 {
        let k = (i * 41 + 7) % INITIAL_KEYS;
        let v = 0x2000_0000 + i * 131;
        let t0 = Instant::now();
        let out = sess_rv64
            .put_key(k, v, Vec::new())
            .map_err(|e| format!("rv64 put_key: {e}"))?;
        rv64_op_us.push(t0.elapsed().as_micros() as u64);
        wire_bytes_per_delta = out.bytes_transmitted;
        expected_state.insert(k, v);
    }
    let rv64_parity = sess_rv64
        .verify_guest_store_parity()
        .map_err(|e| format!("rv64 parity: {e}"))?;
    if rv64_parity != INITIAL_KEYS as usize {
        return Err(format!("rv64 parity mismatch: {rv64_parity}"));
    }

    // Validate live handoff cut through real Tier 1 validator before RV64 -> Wasm transfer.
    let schema = digest_tag("p5:cross_target:kv_schema:v1");
    let cut_desc = CutDescriptor {
        old_realization: digest_tag("rv64_kv_65k"),
        new_realization: digest_tag("wasm_kv_65k"),
        old_root: digest_tag("root_rv64_kv"),
        new_root: digest_tag("root_wasm_kv"),
        cut_class: CutClass::Checkpoint,
        transfer_mode: TransferMode::Canonical,
        schema_digest: schema,
        public_snapshot_digest: digest_tag("kv_snap_seq24"),
        owner_epoch: 1,
        owner_seq: sess_rv64.store().active_seq(),
        owner_fenced: true,
        pending_calls: 0,
        pending_outbox: 0,
        obligations_digest: Digest::from_bytes([0u8; 32]),
        obligation_kinds: vec![],
        remaining_deadline_ticks: None,
        clock_entropy_policy_digest: digest_tag("p5:clk:v1"),
        secret_blob_hash: None,
    };
    let pol = CutValidationPolicy {
        known_schema_digests: vec![schema],
        required_obligation_kinds: vec![],
        min_owner_epoch: 1,
        allow_pending_drain: true,
        max_drain_steps: 4,
        min_remaining_deadline_ticks: 1,
        secret_canaries: vec![CANARY_A, CANARY_B],
    };
    let cut_rec = validate_cut_descriptor(&cut_desc, &pol);
    if cut_rec.decision != HandoffDecision::Eligible {
        return Err(format!("cross-target cut refused: {:?}", cut_rec.decision));
    }

    // Measure live RV64 -> Wasm canonical handoff blackout (export + atomic save + load + import + attach).
    let cp_path = root.join("rv64_to_wasm.cp.json");
    let t_swap1 = Instant::now();
    let cp = sess_rv64
        .store()
        .export_canonical_checkpoint("rv64im", Some(&cp_path), None)?;
    let cp_bytes_len = fs::metadata(&cp_path).map_err(|e| e.to_string())?.len();
    drop(sess_rv64);

    let cp_loaded = CanonicalCheckpoint::load_and_verify(&cp_path)?;
    let b_wasm = make_resident_binding(
        "p5_cross_target_kv",
        "wasm_int",
        "rcpt_wasm_v2",
        "direct_kv_65k",
        2,
    );
    let store_wasm = ResidentDeltaStore::import_canonical_checkpoint(
        &wasm_dir.join("resident.snap"),
        &cas_root,
        b_wasm,
        &cp_loaded,
        None,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )?;
    let runner_wasm =
        WarmResidentRunner::spawn_wasm_unverified_harness(&wasm_bin, &adapter_bin, cfg.clone())
            .map_err(|e| format!("spawn wasm warm runner: {e}"))?;
    let mut sess_wasm = ResidentServiceSession::attach_unverified_harness(
        runner_wasm,
        store_wasm,
        ResidentExecutionMode::ResidentIncremental,
        cas_root.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("attach wasm session: {e}"))?;
    let rv64_to_wasm_blackout_us = t_swap1.elapsed().as_micros() as u64;

    if sess_wasm.store().entries() != &expected_state {
        return Err("RV64 -> Wasm state mismatch after canonical import".into());
    }

    // Continuation workload on Wasm guest (bwrap + seccomp + wasmtime).
    let mut wasm_op_us = Vec::new();
    for i in 24..48u64 {
        let k = (i * 53 + 11) % INITIAL_KEYS;
        let v = 0x3000_0000 + i * 197;
        let t0 = Instant::now();
        let _ = sess_wasm
            .put_key(k, v, Vec::new())
            .map_err(|e| format!("wasm put_key: {e}"))?;
        wasm_op_us.push(t0.elapsed().as_micros() as u64);
        expected_state.insert(k, v);
    }
    let wasm_parity = sess_wasm
        .verify_guest_store_parity()
        .map_err(|e| format!("wasm parity: {e}"))?;
    if wasm_parity != INITIAL_KEYS as usize {
        return Err(format!("wasm parity mismatch: {wasm_parity}"));
    }

    // Reverse Wasm -> RV64IM code rollback against UPDATED state (epoch 3, NEVER old snapshot!).
    let cp_back_path = root.join("wasm_to_rv64.cp.json");
    let t_swap2 = Instant::now();
    let cp_back =
        sess_wasm
            .store()
            .export_canonical_checkpoint("wasm_int", Some(&cp_back_path), None)?;
    drop(sess_wasm);
    let cp_back_loaded = CanonicalCheckpoint::load_and_verify(&cp_back_path)?;
    let b_rv64_back = make_resident_binding(
        "p5_cross_target_kv",
        "rv64im",
        "rcpt_rv64_v1",
        "direct_kv_65k",
        3,
    );
    let store_rv64_back = ResidentDeltaStore::import_canonical_checkpoint(
        &rv64_back_dir.join("resident.snap"),
        &cas_root,
        b_rv64_back,
        &cp_back_loaded,
        None,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )?;
    let runner_rv64_back = WarmResidentRunner::spawn_rv64_unverified_harness(&rv64_bin, cfg)
        .map_err(|e| format!("spawn rv64 rollback runner: {e}"))?;
    let mut sess_rv64_back = ResidentServiceSession::attach_unverified_harness(
        runner_rv64_back,
        store_rv64_back,
        ResidentExecutionMode::ResidentIncremental,
        cas_root,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .map_err(|e| format!("attach rv64 rollback session: {e}"))?;
    let wasm_to_rv64_blackout_us = t_swap2.elapsed().as_micros() as u64;
    let back_parity = sess_rv64_back
        .verify_guest_store_parity()
        .map_err(|e| format!("rv64 rollback parity: {e}"))?;
    let rollback_preserves_updated_state =
        sess_rv64_back.store().entries() == &expected_state && back_parity == INITIAL_KEYS as usize;
    drop(sess_rv64_back);
    let _ = fs::remove_dir_all(&root);

    Ok(JsonValue::object(vec![
        (
            "sandbox_rv64",
            JsonValue::from("bwrap+seccomp-bpf+qemu-riscv64"),
        ),
        (
            "sandbox_wasm",
            JsonValue::from("bwrap+seccomp-bpf+wasmtime"),
        ),
        ("initial_keys", JsonValue::Uint(INITIAL_KEYS)),
        ("rv64_prefix_ops", JsonValue::Uint(24)),
        ("wasm_continuation_ops", JsonValue::Uint(24)),
        (
            "cut_decision_digest",
            JsonValue::Str(cut_rec.record_digest.to_hex()),
        ),
        (
            "checkpoint_sha256",
            JsonValue::Str(cp.checkpoint_sha256.to_hex()),
        ),
        (
            "rollback_checkpoint_sha256",
            JsonValue::Str(cp_back.checkpoint_sha256.to_hex()),
        ),
        ("transferred_bytes", JsonValue::Uint(cp_bytes_len)),
        (
            "wire_bytes_per_delta",
            JsonValue::Uint(wire_bytes_per_delta as u64),
        ),
        (
            "rv64_op_p50_us",
            JsonValue::Uint(percentile_us(&rv64_op_us, 50, 100)),
        ),
        (
            "rv64_op_p99_us",
            JsonValue::Uint(percentile_us(&rv64_op_us, 99, 100)),
        ),
        (
            "wasm_op_p50_us",
            JsonValue::Uint(percentile_us(&wasm_op_us, 50, 100)),
        ),
        (
            "wasm_op_p99_us",
            JsonValue::Uint(percentile_us(&wasm_op_us, 99, 100)),
        ),
        (
            "rv64_to_wasm_blackout_us",
            JsonValue::Uint(rv64_to_wasm_blackout_us),
        ),
        (
            "wasm_to_rv64_blackout_us",
            JsonValue::Uint(wasm_to_rv64_blackout_us),
        ),
        ("guest_parity_verified", JsonValue::Bool(true)),
        (
            "rollback_preserves_updated_state",
            JsonValue::Bool(rollback_preserves_updated_state),
        ),
        (
            "mixed_history_contract_preserved",
            JsonValue::Bool(rollback_preserves_updated_state),
        ),
    ]))
}

// ---------------------------------------------------------------------------
// 3. Witness Sweeps (>= 1,000 seeded transitions per witness)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct ModeStats {
    eligible_attempted: u64,
    successful_transfers: u64,
    drain_then_transfer_success: u64,
    unexpected_transfer_failures: u64,
    refusal_expected_attempted: u64,
    correct_refusals: u64,
    false_accepts: u64,
    unexpected_refusals: u64,
    obligation_violations: u64,
    contract_mismatches: u64,
    secret_leaks: u64,
    rollback_eligible_count: u64,
    rollback_refused_oneway_count: u64,
    total_transferred_bytes: u64,
    pause_us: Vec<u64>,
    blackout_us: Vec<u64>,
}

impl ModeStats {
    fn to_json(&self) -> JsonValue {
        let total = self.eligible_attempted + self.refusal_expected_attempted;
        let avg_bytes = self
            .total_transferred_bytes
            .checked_div(self.successful_transfers + self.drain_then_transfer_success)
            .unwrap_or(0);
        JsonValue::object(vec![
            ("total_attempted", JsonValue::Uint(total)),
            (
                "eligible_attempted",
                JsonValue::Uint(self.eligible_attempted),
            ),
            (
                "successful_transfers",
                JsonValue::Uint(self.successful_transfers),
            ),
            (
                "drain_then_transfer_success",
                JsonValue::Uint(self.drain_then_transfer_success),
            ),
            (
                "unexpected_transfer_failures",
                JsonValue::Uint(self.unexpected_transfer_failures),
            ),
            (
                "refusal_expected_attempted",
                JsonValue::Uint(self.refusal_expected_attempted),
            ),
            ("correct_refusals", JsonValue::Uint(self.correct_refusals)),
            ("false_accepts", JsonValue::Uint(self.false_accepts)),
            (
                "unexpected_refusals",
                JsonValue::Uint(self.unexpected_refusals),
            ),
            (
                "obligation_violations",
                JsonValue::Uint(self.obligation_violations),
            ),
            (
                "contract_mismatches",
                JsonValue::Uint(self.contract_mismatches),
            ),
            ("secret_leaks", JsonValue::Uint(self.secret_leaks)),
            (
                "rollback_eligible_count",
                JsonValue::Uint(self.rollback_eligible_count),
            ),
            (
                "rollback_refused_oneway_count",
                JsonValue::Uint(self.rollback_refused_oneway_count),
            ),
            ("avg_transferred_bytes", JsonValue::Uint(avg_bytes)),
            (
                "total_transferred_bytes",
                JsonValue::Uint(self.total_transferred_bytes),
            ),
            (
                "pause_p50_us",
                JsonValue::Uint(percentile_us(&self.pause_us, 50, 100)),
            ),
            (
                "pause_p99_us",
                JsonValue::Uint(percentile_us(&self.pause_us, 99, 100)),
            ),
            ("pause_max_us", JsonValue::Uint(max_us(&self.pause_us))),
            (
                "blackout_mean_us",
                JsonValue::Uint(mean_us(&self.blackout_us)),
            ),
            (
                "blackout_p50_us",
                JsonValue::Uint(percentile_us(&self.blackout_us, 50, 100)),
            ),
            (
                "blackout_p99_us",
                JsonValue::Uint(percentile_us(&self.blackout_us, 99, 100)),
            ),
            (
                "blackout_max_us",
                JsonValue::Uint(max_us(&self.blackout_us)),
            ),
        ])
    }
}

const STATELESS_MIX_MUL: u64 = 6_364_136_223_846_793_005u64;

/// Direct 64-bit scalar implementation (realization 0: `rv64im_v0`).
fn stateless_eval_scalar_u64(x: u64, k: u64) -> u64 {
    (x.wrapping_mul(STATELESS_MIX_MUL) ^ k) & 0xFFFF_FFFFu64
}

/// Independent 16-bit split-limb schoolbook multiply (realization 1: `wasm_int_v0`).
fn stateless_eval_limbs_u16(x: u64, k: u64) -> u64 {
    let a = (x & 0xFFFF_FFFF) as u32;
    let b = (STATELESS_MIX_MUL & 0xFFFF_FFFF) as u32;
    let a_lo = a & 0xFFFF;
    let a_hi = a >> 16;
    let b_lo = b & 0xFFFF;
    let b_hi = b >> 16;
    let low = a_lo.wrapping_mul(b_lo);
    let cross = a_lo
        .wrapping_mul(b_hi)
        .wrapping_add(a_hi.wrapping_mul(b_lo));
    let prod = low.wrapping_add(cross << 16);
    u64::from(prod ^ (k as u32))
}

/// Independent bit-serial shift-and-add implementation (realization 2: `wasm_simd128_v0`).
fn stateless_eval_shift_add(x: u64, k: u64) -> u64 {
    let a = (x & 0xFFFF_FFFF) as u32;
    let b = (STATELESS_MIX_MUL & 0xFFFF_FFFF) as u32;
    let mut acc = 0u32;
    for bit in 0..32u32 {
        if ((b >> bit) & 1) != 0 {
            acc = acc.wrapping_add(a.wrapping_shl(bit));
        }
    }
    u64::from(acc ^ (k as u32))
}

/// Independent 8-bit byte-limb convolution implementation (realization 3: `rv64im_v1`).
fn stateless_eval_limbs_u8(x: u64, k: u64) -> u64 {
    let a = ((x & 0xFFFF_FFFF) as u32).to_le_bytes();
    let b = ((STATELESS_MIX_MUL & 0xFFFF_FFFF) as u32).to_le_bytes();
    let mut acc = 0u32;
    for (i, &ai) in a.iter().enumerate() {
        for (j, &bj) in b.iter().enumerate().take(4 - i) {
            let term = u32::from(ai) * u32::from(bj);
            acc = acc.wrapping_add(term << ((i + j) * 8));
        }
    }
    u64::from(acc ^ (k as u32))
}

fn stateless_eval_realization(real_idx: usize, x: u64, k: u64) -> u64 {
    match real_idx % 4 {
        0 => stateless_eval_scalar_u64(x, k),
        1 => stateless_eval_limbs_u16(x, k),
        2 => stateless_eval_shift_add(x, k),
        _ => stateless_eval_limbs_u8(x, k),
    }
}

fn run_witness_stateless(
    work_dir: &Path,
    seed: u64,
    transitions: usize,
) -> Result<JsonValue, String> {
    let dir = work_dir.join("w1_stateless");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let mut rng = Rng::new(seed ^ 0x51A7_E1E5_0001u64);
    let schema = digest_tag("p5:w1:stateless_transform:v1");
    let unknown_schema = digest_tag("p5:w1:unknown_schema:v99");
    let bid = BehaviorId(digest_tag("p5:w1:behavior"));

    let mut per_mode: BTreeMap<&'static str, ModeStats> = BTreeMap::new();
    let mut refusal_reasons: BTreeMap<String, u64> = BTreeMap::new();
    let mut active_epoch = 1u64;
    let mut active_real = 0usize;
    let realizations = ["rv64im_v0", "wasm_int_v0", "wasm_simd128_v0", "rv64im_v1"];

    for step in 0..transitions {
        let mode = ALL_TRANSFER_MODES[step % 4];
        let next_real = (active_real + 1 + (rng.range(3) as usize)) % realizations.len();
        let x_in = rng.next_u64() & 0xFFFF_FFFF;
        let k_in = rng.next_u64() & 0xFFFF;
        let pre_out = stateless_eval_realization(active_real, x_in, k_in);

        // ~20% negative/stale/unsupported cuts interleaved deterministically
        let neg_kind = if step % 5 == 4 {
            Some((step / 5) % 4)
        } else {
            None
        };
        let (cut_class, cut_schema, cut_epoch, fenced, expect_refusal) = match neg_kind {
            None => {
                let c = if step % 3 == 0 {
                    CutClass::Stateless
                } else {
                    CutClass::Quiescent
                };
                (c, schema, active_epoch, true, false)
            }
            Some(0) => (CutClass::Distributed, schema, active_epoch, true, true),
            Some(1) => (
                CutClass::Stateless,
                schema,
                active_epoch.saturating_sub(1),
                true,
                true,
            ),
            Some(2) => (CutClass::Stateless, schema, active_epoch, false, true),
            _ => (
                CutClass::Stateless,
                unknown_schema,
                active_epoch,
                true,
                true,
            ),
        };

        let desc = CutDescriptor {
            old_realization: digest_tag(realizations[active_real]),
            new_realization: digest_tag(realizations[next_real]),
            old_root: digest_tag(&format!("w1:root:{}", realizations[active_real])),
            new_root: digest_tag(&format!("w1:root:{}", realizations[next_real])),
            cut_class,
            transfer_mode: mode,
            schema_digest: cut_schema,
            public_snapshot_digest: digest_tag("w1:empty_stateless_snapshot"),
            owner_epoch: cut_epoch,
            owner_seq: (step as u64) + 1,
            owner_fenced: fenced,
            pending_calls: 0,
            pending_outbox: 0,
            obligations_digest: Digest::from_bytes([0u8; 32]),
            obligation_kinds: vec![],
            remaining_deadline_ticks: None,
            clock_entropy_policy_digest: digest_tag("p5:w1:clk"),
            secret_blob_hash: None,
        };
        let pol = CutValidationPolicy {
            known_schema_digests: vec![schema],
            required_obligation_kinds: vec![],
            min_owner_epoch: active_epoch,
            allow_pending_drain: false,
            max_drain_steps: 0,
            min_remaining_deadline_ticks: 1,
            secret_canaries: vec![CANARY_A, CANARY_B],
        };

        let st = per_mode.entry(mode.as_str()).or_default();
        let t0 = Instant::now();
        let rec = validate_cut_descriptor(&desc, &pol);
        let rec_bytes = rec.to_canonical_bytes();
        if assert_secret_canary_free(&rec_bytes, &pol.secret_canaries).is_err() {
            st.secret_leaks += 1;
        }

        if expect_refusal {
            st.refusal_expected_attempted += 1;
            match &rec.decision {
                HandoffDecision::Refused { reason } => {
                    st.correct_refusals += 1;
                    *refusal_reasons.entry(reason.clone()).or_insert(0) += 1;
                }
                _ => {
                    st.false_accepts += 1;
                    st.obligation_violations += 1;
                }
            }
            continue;
        }

        st.eligible_attempted += 1;
        if rec.decision != HandoffDecision::Eligible {
            st.unexpected_refusals += 1;
            continue;
        }

        // Use per-mode counter so ALL 4 transfer modes persist on disk at identical 5% cadence
        // (eliminates step % 20 vs step % 4 modulo-aliasing).
        let persist = st.successful_transfers.is_multiple_of(20);
        let xfer_bytes: u64 = match mode {
            TransferMode::CodeOnly => {
                // Pointer/metadata rebind only (zero business state copy).
                let meta = ReplacementMeta {
                    format: wrela_serve_core::REPLACEMENT_META_FORMAT.into(),
                    behavior_id: bid,
                    active_receipt_id: desc.new_realization,
                    active_target: realizations[next_real].into(),
                    active_repr: "stateless".into(),
                    epoch: active_epoch + 1,
                    sequence_num: (step as u64) + 1,
                };
                let b = meta.to_json().to_canonical_string().into_bytes();
                if persist {
                    atomic_write_private(&dir.join("code_only.meta"), &b)?;
                }
                b.len() as u64
            }
            TransferMode::Direct => {
                let mut buf = Vec::with_capacity(48);
                buf.extend_from_slice(desc.new_realization.as_bytes());
                buf.extend_from_slice(&(active_epoch + 1).to_le_bytes());
                buf.extend_from_slice(&((step as u64) + 1).to_le_bytes());
                if persist {
                    atomic_write_private(&dir.join("direct.bin"), &buf)?;
                }
                buf.len() as u64
            }
            TransferMode::Canonical => {
                let cp = CanonicalCheckpoint::build(
                    bid,
                    desc.old_realization,
                    realizations[active_real].into(),
                    "stateless".into(),
                    vec![],
                    vec![],
                    active_epoch,
                    (step as u64) + 1,
                    vec![],
                    SecretHandoffMeta::default(),
                )?;
                let b = cp.to_json().to_canonical_string().into_bytes();
                if persist {
                    atomic_write_private(&dir.join("canonical.cp.json"), &b)?;
                }
                b.len() as u64
            }
            TransferMode::Incremental => {
                // Empty delta catch-up check + metadata commit.
                let meta = ReplacementMeta {
                    format: wrela_serve_core::REPLACEMENT_META_FORMAT.into(),
                    behavior_id: bid,
                    active_receipt_id: desc.new_realization,
                    active_target: realizations[next_real].into(),
                    active_repr: "stateless_inc".into(),
                    epoch: active_epoch + 1,
                    sequence_num: (step as u64) + 1,
                };
                let b = meta.to_json().to_canonical_string().into_bytes();
                if persist {
                    atomic_write_private(&dir.join("incremental.meta"), &b)?;
                }
                b.len() as u64
            }
        };
        let elapsed_us = t0.elapsed().as_micros() as u64;

        // Mixed-history contract check: continuation evaluated via independent target realization
        // implementation (`next_real != active_real`) must match pre-cut output exactly.
        let post_out = stateless_eval_realization(next_real, x_in, k_in);
        if post_out != pre_out {
            st.contract_mismatches += 1;
        }
        active_real = next_real;
        active_epoch += 1;
        st.successful_transfers += 1;
        st.rollback_eligible_count += 1;
        st.total_transferred_bytes += xfer_bytes;
        st.pause_us.push(elapsed_us);
        st.blackout_us.push(elapsed_us);
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(JsonValue::object(vec![
        ("witness_id", JsonValue::from("stateless_transform")),
        ("transitions_executed", JsonValue::Uint(transitions as u64)),
        (
            "by_mode",
            JsonValue::object(
                per_mode
                    .into_iter()
                    .map(|(k, v)| (k, v.to_json()))
                    .collect(),
            ),
        ),
        (
            "refusal_reasons",
            JsonValue::object(
                refusal_reasons
                    .into_iter()
                    .map(|(k, v)| (k, JsonValue::Uint(v)))
                    .collect(),
            ),
        ),
    ]))
}

fn encode_seats_repr(codec: BuiltinReprCodec, mask: u64) -> Vec<u64> {
    match codec {
        BuiltinReprCodec::Direct => vec![mask, u64::from(mask.count_ones()), 64],
        BuiltinReprCodec::Bitset64 => vec![mask, u64::from(mask.count_ones()), 64],
        BuiltinReprCodec::SortedSet64 => {
            let mut v = vec![0u64; 65];
            let mut len = 0usize;
            for bit in 0..64u64 {
                if ((mask >> bit) & 1) != 0 {
                    len += 1;
                    v[len] = bit;
                }
            }
            v[0] = len as u64;
            v
        }
    }
}

fn run_witness_stateful_collection(
    work_dir: &Path,
    seed: u64,
    transitions: usize,
) -> Result<JsonValue, String> {
    let dir = work_dir.join("w2_stateful_collection");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let mut rng = Rng::new(seed ^ 0x5E47_C011_0002u64);
    let schema_64 = digest_tag("p5:w2:seats_64:v1");
    let schema_128_oneway = digest_tag("p5:w2:seats_128_oneway:v2");
    let unknown_schema = digest_tag("p5:w2:unknown:v99");
    let bid = BehaviorId(digest_tag("p5:w2:seats_behavior"));
    let schema_fields = vec![CheckpointFieldSchema {
        name: "taken".into(),
        ty: "Set<Seat64>".into(),
        word_count: 1,
        durability: CheckpointFieldDurability::Durable,
    }];

    let mut per_mode: BTreeMap<&'static str, ModeStats> = BTreeMap::new();
    let mut refusal_reasons: BTreeMap<String, u64> = BTreeMap::new();
    let mut seat_mask: u64 = 0;
    let mut shadow_seat_mask: u64 = 0;
    let mut seat_delta_log: Vec<[u8; CANONICAL_MAP_DELTA_BYTES]> = Vec::new();
    let mut cur_codec = BuiltinReprCodec::Bitset64;
    let mut active_epoch = 1u64;
    let mut active_seq = 1u64;
    let mut one_way_refusals_verified = 0u64;

    for step in 0..transitions {
        active_seq += 1;
        // Mutate bounded seat set (book lowest free or release an occupied seat) and record
        // exact canonical map delta frames for incremental shadow catch-up.
        if rng.range(10) < 6 && seat_mask != u64::MAX {
            let lowest_free = (!seat_mask).trailing_zeros();
            if lowest_free < 64 {
                seat_mask |= 1u64 << lowest_free;
                seat_delta_log.push(encode_canonical_map_delta(
                    RESIDENT_DEFAULT_SCHEMA_VERSION,
                    active_epoch as u32,
                    active_seq as u32,
                    u64::from(lowest_free),
                    1,
                ));
            }
        } else if seat_mask != 0 {
            let bit = rng.range(64);
            seat_mask &= !(1u64 << bit);
            seat_delta_log.push(encode_canonical_map_delta(
                RESIDENT_DEFAULT_SCHEMA_VERSION,
                active_epoch as u32,
                active_seq as u32,
                bit,
                0,
            ));
        }

        let mode = ALL_TRANSFER_MODES[step % 4];
        let next_codec = match (step / 8) % 3 {
            0 => BuiltinReprCodec::Bitset64,
            1 => BuiltinReprCodec::SortedSet64,
            _ => BuiltinReprCodec::Direct,
        };
        let repr_changes = next_codec != cur_codec;

        // Interleave realistic unsupported, stale, and one-way rollback cuts (~22%).
        let neg_slot = if step % 9 == 8 {
            Some((step / 9) % 6)
        } else if repr_changes && mode == TransferMode::CodeOnly {
            // Structurally unsupported combination: repr_changing + code_only!
            Some(99)
        } else {
            None
        };

        let (cut_class, cut_schema, cut_epoch, fenced, expect_refusal, is_one_way_rollback) =
            match neg_slot {
                None => (
                    if repr_changes {
                        CutClass::ReprChanging
                    } else if step % 2 == 0 {
                        CutClass::Checkpoint
                    } else {
                        CutClass::Quiescent
                    },
                    schema_64,
                    active_epoch,
                    true,
                    false,
                    false,
                ),
                Some(99) => (
                    CutClass::ReprChanging,
                    schema_64,
                    active_epoch,
                    true,
                    true,
                    false,
                ),
                Some(0) => (
                    CutClass::Distributed,
                    schema_64,
                    active_epoch,
                    true,
                    true,
                    false,
                ),
                Some(1) => (
                    CutClass::Checkpoint,
                    schema_64,
                    active_epoch.saturating_sub(1),
                    true,
                    true,
                    false,
                ),
                Some(2) => (
                    CutClass::Checkpoint,
                    schema_64,
                    active_epoch,
                    false,
                    true,
                    false,
                ),
                Some(3) => (
                    CutClass::Checkpoint,
                    unknown_schema,
                    active_epoch,
                    true,
                    true,
                    false,
                ),
                Some(4) => {
                    // Explicit one-way migration rollback attempt: 128-seat schema -> 64-seat target
                    // where reverse schema is not in target's known_schema_digests!
                    (
                        CutClass::ReprChanging,
                        schema_128_oneway,
                        active_epoch,
                        true,
                        true,
                        true,
                    )
                }
                _ => (
                    CutClass::ReprChanging,
                    schema_64,
                    active_epoch,
                    true,
                    true,
                    false,
                ),
            };
        let eff_mode = if neg_slot == Some(5) {
            TransferMode::CodeOnly
        } else {
            mode
        };

        let desc = CutDescriptor {
            old_realization: digest_tag(&format!("w2:real:{}", cur_codec.as_str())),
            new_realization: digest_tag(&format!("w2:real:{}", next_codec.as_str())),
            old_root: digest_tag(&format!("w2:root:{}", cur_codec.as_str())),
            new_root: digest_tag(&format!("w2:root:{}", next_codec.as_str())),
            cut_class,
            transfer_mode: eff_mode,
            schema_digest: cut_schema,
            public_snapshot_digest: digest_tag(&format!("w2:snap:{seat_mask:016x}:{active_seq}")),
            owner_epoch: cut_epoch,
            owner_seq: active_seq,
            owner_fenced: fenced,
            pending_calls: 0,
            pending_outbox: 0,
            obligations_digest: Digest::from_bytes([0u8; 32]),
            obligation_kinds: vec![],
            remaining_deadline_ticks: None,
            clock_entropy_policy_digest: digest_tag("p5:w2:clk"),
            secret_blob_hash: None,
        };
        let pol = CutValidationPolicy {
            known_schema_digests: vec![schema_64],
            required_obligation_kinds: vec![],
            min_owner_epoch: active_epoch,
            allow_pending_drain: false,
            max_drain_steps: 0,
            min_remaining_deadline_ticks: 1,
            secret_canaries: vec![CANARY_A, CANARY_B],
        };

        let st = per_mode.entry(eff_mode.as_str()).or_default();
        let t0 = Instant::now();
        let rec = validate_cut_descriptor(&desc, &pol);
        if assert_secret_canary_free(&rec.to_canonical_bytes(), &pol.secret_canaries).is_err() {
            st.secret_leaks += 1;
        }

        if expect_refusal {
            st.refusal_expected_attempted += 1;
            match &rec.decision {
                HandoffDecision::Refused { reason } => {
                    st.correct_refusals += 1;
                    if is_one_way_rollback {
                        st.rollback_refused_oneway_count += 1;
                        one_way_refusals_verified += 1;
                    }
                    *refusal_reasons.entry(reason.clone()).or_insert(0) += 1;
                }
                _ => {
                    st.false_accepts += 1;
                    st.obligation_violations += 1;
                }
            }
            continue;
        }

        st.eligible_attempted += 1;
        if rec.decision != HandoffDecision::Eligible {
            st.unexpected_refusals += 1;
            continue;
        }

        // Execute REAL codec translation, ReplacementMeta persistence, and delta decode catch-up!
        let src_words = encode_seats_repr(cur_codec, seat_mask);
        let dst_len = match next_codec {
            BuiltinReprCodec::SortedSet64 => 65,
            _ => 3,
        };
        let persist = st.successful_transfers.is_multiple_of(20);
        let (reconstructed_mask, xfer_bytes): (u64, u64) = match eff_mode {
            TransferMode::CodeOnly => {
                // Same-representation pointer/metadata rebind only (zero business state copy).
                let meta = ReplacementMeta {
                    format: wrela_serve_core::REPLACEMENT_META_FORMAT.into(),
                    behavior_id: bid,
                    active_receipt_id: desc.new_realization,
                    active_target: "rv64im".into(),
                    active_repr: next_codec.as_str().into(),
                    epoch: active_epoch + 1,
                    sequence_num: active_seq,
                };
                let mb = meta.to_json().to_canonical_string().into_bytes();
                if persist {
                    let meta_path = dir.join("seats.code_only.meta");
                    atomic_write_private(&meta_path, &mb)?;
                    let raw_meta = fs::read_to_string(&meta_path).map_err(|e| e.to_string())?;
                    let parsed = ReplacementMeta::from_json(
                        &parse_json(&raw_meta).map_err(|e| format!("parse seats meta: {e}"))?,
                    )?;
                    if parsed.epoch != active_epoch + 1 || parsed.sequence_num != active_seq {
                        st.obligation_violations += 1;
                    }
                }
                (seat_mask, mb.len() as u64)
            }
            TransferMode::Direct => {
                // Direct pairwise binary state image between source and target layout.
                let dst_words = encode_seats_repr(next_codec, seat_mask);
                let byte_len = (dst_words.len() * 8) as u64;
                if persist {
                    let raw: Vec<u8> = dst_words.iter().flat_map(|w| w.to_le_bytes()).collect();
                    atomic_write_private(&dir.join("direct_seats.bin"), &raw)?;
                }
                let mask_out = match next_codec {
                    BuiltinReprCodec::SortedSet64 => {
                        let len = dst_words[0] as usize;
                        let mut m = 0u64;
                        for &s in &dst_words[1..1 + len] {
                            m |= 1u64 << s;
                        }
                        m
                    }
                    _ => dst_words[0],
                };
                (mask_out, byte_len)
            }
            TransferMode::Canonical => {
                let export_codec = if cur_codec == BuiltinReprCodec::Direct {
                    BuiltinReprCodec::Bitset64
                } else {
                    cur_codec
                };
                let import_codec = if next_codec == BuiltinReprCodec::Direct {
                    BuiltinReprCodec::Bitset64
                } else {
                    next_codec
                };
                let canon_fields = export_codec.export_public(&src_words)?;
                let cp = CanonicalCheckpoint::build(
                    bid,
                    desc.old_realization,
                    "rv64im".into(),
                    export_codec.as_str().into(),
                    schema_fields.clone(),
                    canon_fields,
                    active_epoch,
                    active_seq,
                    vec![],
                    SecretHandoffMeta::default(),
                )?;
                cp.validate_monotonic_swap(bid, &schema_fields, active_epoch, active_seq)?;
                let cp_bytes = cp.to_json().to_canonical_string().into_bytes();
                if persist {
                    atomic_write_private(&dir.join("seats.cp.json"), &cp_bytes)?;
                }
                let imported = import_codec.import_public(&cp.canonical_state, dst_len)?;
                let mask_out = match import_codec {
                    BuiltinReprCodec::SortedSet64 => {
                        let len = imported[0] as usize;
                        let mut m = 0u64;
                        for &s in &imported[1..1 + len] {
                            m |= 1u64 << s;
                        }
                        m
                    }
                    _ => imported[0],
                };
                (mask_out, cp_bytes.len() as u64)
            }
            TransferMode::Incremental => {
                // Serialize accumulated canonical map delta frames, optionally fsync+read back,
                // then ACTUALLY decode every frame via `decode_canonical_map_delta` and apply it
                // onto the separate `shadow_seat_mask` state!
                let mut frame_bytes =
                    Vec::with_capacity(seat_delta_log.len() * CANONICAL_MAP_DELTA_BYTES);
                for frame in &seat_delta_log {
                    frame_bytes.extend_from_slice(frame);
                }
                let wire_bytes = if persist {
                    let delta_path = dir.join("seats.delta");
                    atomic_write_private(&delta_path, &frame_bytes)?;
                    fs::read(&delta_path).map_err(|e| e.to_string())?
                } else {
                    frame_bytes
                };
                let (chunks, rem) = wire_bytes.as_chunks::<CANONICAL_MAP_DELTA_BYTES>();
                if !rem.is_empty() {
                    return Err(format!(
                        "corrupt incremental seat delta length: {}",
                        wire_bytes.len()
                    ));
                }
                for chunk in chunks {
                    let decoded = decode_canonical_map_delta(chunk)
                        .map_err(|e| format!("decode seat delta: {e}"))?;
                    if decoded.key >= 64 {
                        return Err(format!("seat delta key out of range: {}", decoded.key));
                    }
                    match decoded.val {
                        Some(1) => shadow_seat_mask |= 1u64 << decoded.key,
                        Some(0) | None => shadow_seat_mask &= !(1u64 << decoded.key),
                        Some(other) => return Err(format!("invalid seat delta value: {other}")),
                    }
                }
                seat_delta_log.clear();
                let dst_words = encode_seats_repr(next_codec, shadow_seat_mask);
                let mask_out = match next_codec {
                    BuiltinReprCodec::SortedSet64 => {
                        let len = dst_words[0] as usize;
                        let mut m = 0u64;
                        for &s in &dst_words[1..1 + len] {
                            m |= 1u64 << s;
                        }
                        m
                    }
                    _ => dst_words[0],
                };
                (mask_out, wire_bytes.len() as u64)
            }
        };
        let elapsed_us = t0.elapsed().as_micros() as u64;

        // Mixed-history contract check: exact abstract Set<Seat> + popcount preserved.
        if reconstructed_mask != seat_mask
            || reconstructed_mask.count_ones() != seat_mask.count_ones()
        {
            st.contract_mismatches += 1;
            st.obligation_violations += 1;
        }
        cur_codec = next_codec;
        active_epoch += 1;
        st.successful_transfers += 1;
        st.rollback_eligible_count += 1;
        st.total_transferred_bytes += xfer_bytes;
        st.pause_us.push(elapsed_us);
        st.blackout_us.push(elapsed_us);
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(JsonValue::object(vec![
        ("witness_id", JsonValue::from("stateful_collection")),
        ("transitions_executed", JsonValue::Uint(transitions as u64)),
        (
            "one_way_rollback_refusals_verified",
            JsonValue::Uint(one_way_refusals_verified),
        ),
        (
            "by_mode",
            JsonValue::object(
                per_mode
                    .into_iter()
                    .map(|(k, v)| (k, v.to_json()))
                    .collect(),
            ),
        ),
        (
            "refusal_reasons",
            JsonValue::object(
                refusal_reasons
                    .into_iter()
                    .map(|(k, v)| (k, JsonValue::Uint(v)))
                    .collect(),
            ),
        ),
    ]))
}

fn run_witness_durable_payment_lease(
    work_dir: &Path,
    seed: u64,
    transitions: usize,
) -> Result<JsonValue, String> {
    let dir = work_dir.join("w3_durable_payment_lease");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let mut rng = Rng::new(seed ^ 0xB00C_1EA5_0003u64);
    let bid = BehaviorId(digest_tag("p5:w3:booking_lease_secret"));
    let schema = digest_tag("p5:w3:booking_lease_schema:v1");
    let schema_oneway = digest_tag("p5:w3:booking_lease_oneway:v2");

    let mut balances: [u64; 4] = [1000, 1000, 1000, 1000];
    let mut shadow_balances: [u64; 4] = balances;
    let mut pending_balance_deltas: Vec<[u8; CANONICAL_MAP_DELTA_BYTES]> = Vec::new();
    let mut wal = OutboxWal::empty(bid);
    let mut dispatched_effect_seqs: BTreeSet<u64> = BTreeSet::new();
    let mut committed_effect_seqs: BTreeSet<u64> = BTreeSet::new();
    let mut active_epoch = 1u64;
    let mut active_seq = 0u64;
    let mut lease_elapsed = 0u64; // 5-tick lease: elapsed in 0..=5
    let mut lease_corr_id = 1u64;

    let clock_pol = ClockPolicy::logical_default();
    let mut monitor = TemporalMonitor::new(
        bid,
        clock_pol,
        DurableClockState::init(1, 0, "p5_lease_host"),
    )?;
    monitor.step(ClockMonitorEvent::Trigger {
        correlation_id: lease_corr_id,
        deadline_ticks: Some(5),
        obligation_tag: "lease_5tick".into(),
        sample: None,
    });

    let secret_blob = OpaqueSecretBlob::from_secret_words(&[CANARY_A, CANARY_B]);
    let secret_path = dir.join("booking.secret_state");
    secret_blob.save_private_0600(&secret_path)?;
    let secret_digest = secret_blob.sha256();
    let secret_handoff_file = dir.join("booking.cp.secret_handoff");

    let mut per_mode: BTreeMap<&'static str, ModeStats> = BTreeMap::new();
    let mut refusal_reasons: BTreeMap<String, u64> = BTreeMap::new();
    let mut secret_leak_attempts_blocked = 0u64;
    let mut lease_4_of_5_exact_preserved = 0u64;
    let mut lease_5_of_5_refused = 0u64;
    let mut one_way_refusals = 0u64;

    let schema_fields = vec![
        CheckpointFieldSchema {
            name: "durable_words".into(),
            ty: "Vec<U64>".into(),
            word_count: 4,
            durability: CheckpointFieldDurability::Durable,
        },
        CheckpointFieldSchema {
            name: "secret_state".into(),
            ty: "OpaqueSecret".into(),
            word_count: 2,
            durability: CheckpointFieldDurability::Secret,
        },
    ];

    for step in 0..transitions {
        // Advance booking state + durable outbox + 5-tick lease clock.
        let mut src_acc = (rng.range(4)) as usize;
        if balances[src_acc] == 0 {
            src_acc = (0..4).find(|&i| balances[i] > 0).unwrap_or(0);
        }
        let dst_acc = (src_acc + 1 + (rng.range(3) as usize)) % 4;
        let amt = (rng.range(50) + 1).min(balances[src_acc]);
        active_seq += 1;
        if amt > 0 {
            balances[src_acc] -= amt;
            balances[dst_acc] += amt;
            pending_balance_deltas.push(encode_canonical_map_delta(
                RESIDENT_DEFAULT_SCHEMA_VERSION,
                active_epoch as u32,
                active_seq as u32,
                src_acc as u64,
                balances[src_acc],
            ));
            pending_balance_deltas.push(encode_canonical_map_delta(
                RESIDENT_DEFAULT_SCHEMA_VERSION,
                active_epoch as u32,
                active_seq as u32,
                dst_acc as u64,
                balances[dst_acc],
            ));
            committed_effect_seqs.insert(active_seq);
            wal.upsert_entry(OutboxEntry {
                seq: active_seq,
                effects: vec![DispatchedEffect {
                    seq: active_seq,
                    index: 0,
                    tag: 0,
                    port: "receipt_sink".into(),
                    args: vec![src_acc as u64, dst_acc as u64, amt],
                    secret_arg_mask: 0,
                }],
                out_log_acked: false,
                adapter_acked_count: 0,
                adapters_required: false,
            });
        }
        // Keep pending outbox bounded unless testing overflow.
        while wal.entries.len() > 3 {
            let entry = wal.entries.remove(0);
            dispatched_effect_seqs.insert(entry.seq);
        }

        // Advance lease tick (cycle through 1..=5, resetting lease cleanly after expiry).
        if lease_elapsed >= 5 {
            monitor.step(ClockMonitorEvent::Cancel {
                correlation_id: lease_corr_id,
                sample: None,
            });
            lease_corr_id += 1;
            lease_elapsed = 0;
            monitor.step(ClockMonitorEvent::Trigger {
                correlation_id: lease_corr_id,
                deadline_ticks: Some(5),
                obligation_tag: "lease_5tick".into(),
                sample: None,
            });
        }
        lease_elapsed += 1;
        let logical_tick = (step as u64) + 1;
        monitor.step(ClockMonitorEvent::ClockTick {
            sample: ClockSample {
                epoch: 1,
                tick: logical_tick,
            },
            env_ok: true,
        });
        let remaining_ticks = 5u64.saturating_sub(lease_elapsed);

        let mode = ALL_TRANSFER_MODES[(step + (step / 16)) % 4];
        // probabilistic_secret, quiescent) and negative/adversarial cuts (~28%).
        let scenario = step % 16;

        // Explicitly drain outbox WAL BEFORE declaring a `Quiescent` cut (`scenario 3 | 7`)
        // so `Quiescent` cuts genuinely have empty `wal.entries`!
        if matches!(scenario, 3 | 7) {
            for entry in wal.entries.drain(..) {
                if !dispatched_effect_seqs.insert(entry.seq) {
                    per_mode
                        .entry(mode.as_str())
                        .or_default()
                        .obligation_violations += 1;
                }
            }
        }
        let (
            cut_class,
            eff_mode,
            cut_schema,
            cut_epoch,
            fenced,
            pend_out,
            rem_opt,
            sec_opt,
            obls,
            req_obls,
            expect_status,
            is_secret_attack,
            is_one_way,
        ) = match scenario {
            // Positive 1: Outstanding effect with 1..3 pending receipts -> DrainRequired
            0 | 4 => (
                CutClass::OutstandingEffect,
                if mode == TransferMode::CodeOnly {
                    TransferMode::Canonical
                } else {
                    mode
                },
                schema,
                active_epoch,
                true,
                (wal.entries.len() as u32).max(1),
                None,
                None,
                vec!["pending_outbox".into(), "dedup_cursor".into()],
                vec!["pending_outbox".into()],
                "drain_required",
                false,
                false,
            ),
            // Positive 2: G4 5-tick lease (if remaining > 0 -> Eligible, if 0 -> Refused!)
            1 | 5 | 9 => (
                CutClass::LeaseConcurrent,
                if mode == TransferMode::CodeOnly {
                    TransferMode::Canonical
                } else {
                    mode
                },
                schema,
                active_epoch,
                true,
                0,
                Some(remaining_ticks),
                None,
                vec!["lease_deadline".into()],
                vec!["lease_deadline".into()],
                if remaining_ticks >= 1 {
                    "eligible"
                } else {
                    "refused"
                },
                false,
                false,
            ),
            // Positive 3: Probabilistic / secret-bearing state with opaque hash only -> Eligible
            2 | 6 | 10 => (
                CutClass::ProbabilisticSecret,
                if mode == TransferMode::CodeOnly {
                    TransferMode::Canonical
                } else {
                    mode
                },
                schema,
                active_epoch,
                true,
                0,
                None,
                Some(secret_digest),
                vec!["secret_blob_hash".into()],
                vec!["secret_blob_hash".into()],
                "eligible",
                false,
                false,
            ),
            // Positive 4: Quiescent clean (after draining outbox) -> Eligible
            3 | 7 => (
                CutClass::Quiescent,
                mode,
                schema,
                active_epoch,
                true,
                0,
                None,
                None,
                vec!["dedup_cursor".into()],
                vec![],
                "eligible",
                false,
                false,
            ),
            // Negative 1: outstanding_effect + code_only -> Refused
            8 => (
                CutClass::OutstandingEffect,
                TransferMode::CodeOnly,
                schema,
                active_epoch,
                true,
                1,
                None,
                None,
                vec!["pending_outbox".into()],
                vec!["pending_outbox".into()],
                "refused",
                false,
                false,
            ),
            // Negative 2: omitted required obligation (`pending_outbox` missing) -> Refused
            11 => (
                CutClass::OutstandingEffect,
                TransferMode::Canonical,
                schema,
                active_epoch,
                true,
                1,
                None,
                None,
                vec!["dedup_cursor".into()],
                vec!["pending_outbox".into()],
                "refused",
                false,
                false,
            ),
            // Negative 3: adversarial secret canary leak attempt in obligation_kinds -> Refused sanitized!
            12 => (
                CutClass::ProbabilisticSecret,
                TransferMode::Canonical,
                schema,
                active_epoch,
                true,
                0,
                None,
                Some(secret_digest),
                vec!["secret_blob_hash".into(), format!("leak_{CANARY_A:016x}")],
                vec!["secret_blob_hash".into()],
                "refused",
                true,
                false,
            ),
            // Negative 4: pending_outbox exceeds max_drain_steps -> Refused
            13 => (
                CutClass::OutstandingEffect,
                TransferMode::Canonical,
                schema,
                active_epoch,
                true,
                12,
                None,
                None,
                vec!["pending_outbox".into()],
                vec!["pending_outbox".into()],
                "refused",
                false,
                false,
            ),
            // Negative 5: distributed cut -> Refused
            14 => (
                CutClass::Distributed,
                TransferMode::Canonical,
                schema,
                active_epoch,
                true,
                0,
                None,
                None,
                vec![],
                vec![],
                "refused",
                false,
                false,
            ),
            // Negative 6: one-way migration rollback attempt (schema_oneway -> v1) -> Refused
            _ => (
                CutClass::ProbabilisticSecret,
                TransferMode::Canonical,
                schema_oneway,
                active_epoch,
                true,
                0,
                None,
                Some(secret_digest),
                vec!["secret_blob_hash".into()],
                vec!["secret_blob_hash".into()],
                "refused",
                false,
                true,
            ),
        };

        let obl_dig = if obls.is_empty() && pend_out == 0 && rem_opt.is_none() && sec_opt.is_none()
        {
            Digest::from_bytes([0u8; 32])
        } else {
            digest_tag(&format!(
                "p5:w3:obl:{active_seq}:{pend_out}:{lease_elapsed}"
            ))
        };

        let desc = CutDescriptor {
            old_realization: digest_tag("w3:booking_rv64"),
            new_realization: digest_tag("w3:booking_wasm"),
            old_root: digest_tag("w3:root_rv64"),
            new_root: digest_tag("w3:root_wasm"),
            cut_class,
            transfer_mode: eff_mode,
            schema_digest: cut_schema,
            public_snapshot_digest: digest_tag(&format!(
                "w3:bal:{}:{}:{}:{}",
                balances[0], balances[1], balances[2], balances[3]
            )),
            owner_epoch: cut_epoch,
            owner_seq: active_seq,
            owner_fenced: fenced,
            pending_calls: 0,
            pending_outbox: pend_out,
            obligations_digest: obl_dig,
            obligation_kinds: obls,
            remaining_deadline_ticks: rem_opt,
            clock_entropy_policy_digest: digest_tag("p5:w3:clk_ent"),
            secret_blob_hash: sec_opt,
        };
        let pol = CutValidationPolicy {
            known_schema_digests: vec![schema],
            required_obligation_kinds: req_obls,
            min_owner_epoch: active_epoch,
            allow_pending_drain: true,
            max_drain_steps: 4,
            min_remaining_deadline_ticks: 1,
            secret_canaries: vec![CANARY_A, CANARY_B],
        };

        let st = per_mode.entry(eff_mode.as_str()).or_default();
        let t0 = Instant::now();
        let rec = validate_cut_descriptor(&desc, &pol);
        let rec_bytes = rec.to_canonical_bytes();
        let rec_str = std::str::from_utf8(&rec_bytes).map_err(|_| "non-UTF8 rec")?;
        if HandoffDecisionRecord::parse_verified(rec_str, &pol.secret_canaries).is_err() {
            st.secret_leaks += 1;
        }

        if expect_status == "refused" {
            st.refusal_expected_attempted += 1;
            match &rec.decision {
                HandoffDecision::Refused { reason } => {
                    st.correct_refusals += 1;
                    *refusal_reasons.entry(reason.clone()).or_insert(0) += 1;
                    if is_secret_attack {
                        if reason != "confidential_data_forbidden" {
                            st.secret_leaks += 1;
                        } else {
                            secret_leak_attempts_blocked += 1;
                        }
                    }
                    if cut_class == CutClass::LeaseConcurrent && remaining_ticks == 0 {
                        lease_5_of_5_refused += 1;
                    }
                    if is_one_way {
                        st.rollback_refused_oneway_count += 1;
                        one_way_refusals += 1;
                    }
                }
                _ => {
                    st.false_accepts += 1;
                    st.obligation_violations += 1;
                }
            }
            continue;
        }

        st.eligible_attempted += 1;
        let was_drain = match rec.decision {
            HandoffDecision::Eligible if expect_status == "eligible" => false,
            HandoffDecision::DrainRequired { max_steps } if expect_status == "drain_required" => {
                // Execute bounded drain of pending outbox entries before swap commit!
                let mut drained = 0u32;
                while let Some(entry) = wal.entries.first().cloned() {
                    if drained >= max_steps {
                        break;
                    }
                    wal.entries.remove(0);
                    if !dispatched_effect_seqs.insert(entry.seq) {
                        st.obligation_violations += 1; // duplicate logical effect!
                    }
                    drained += 1;
                }
                true
            }
            _ => {
                st.unexpected_refusals += 1;
                continue;
            }
        };

        if cut_class == CutClass::Quiescent && !wal.entries.is_empty() {
            st.obligation_violations += 1;
        }

        // Dispatch genuinely distinct transfer paths per `TransferMode` with uniform per-mode
        // persistence cadence (5% real disk fsync per mode).
        let mode_done_count = st.successful_transfers + st.drain_then_transfer_success;
        let persist = mode_done_count.is_multiple_of(20);
        let xfer_bytes: u64 = match eff_mode {
            TransferMode::CodeOnly => {
                // Fenced pointer/epoch metadata rebind ONLY (never serializes business state!).
                if !wal.entries.is_empty() {
                    st.obligation_violations += 1;
                }
                let meta = ReplacementMeta {
                    format: wrela_serve_core::REPLACEMENT_META_FORMAT.into(),
                    behavior_id: bid,
                    active_receipt_id: desc.new_realization,
                    active_target: "wasm_int".into(),
                    active_repr: "direct".into(),
                    epoch: active_epoch + 1,
                    sequence_num: active_seq,
                };
                let meta_bytes = meta.to_json().to_canonical_string().into_bytes();
                if assert_secret_canary_free(&meta_bytes, &pol.secret_canaries).is_err() {
                    st.secret_leaks += 1;
                    st.obligation_violations += 1;
                }
                if persist {
                    let meta_path = dir.join("booking.code_only.meta");
                    atomic_write_private(&meta_path, &meta_bytes)?;
                    let raw_meta = fs::read_to_string(&meta_path).map_err(|e| e.to_string())?;
                    let parsed = ReplacementMeta::from_json(
                        &parse_json(&raw_meta).map_err(|e| format!("parse seats meta: {e}"))?,
                    )?;
                    if parsed.epoch != active_epoch + 1 || parsed.sequence_num != active_seq {
                        st.obligation_violations += 1;
                    }
                }
                meta_bytes.len() as u64
            }
            TransferMode::Direct => {
                // Compact pairwise binary transfer payload (no CanonicalCheckpoint JSON envelope).
                let active_ob = monitor
                    .active_obligations()
                    .iter()
                    .find(|o| o.correlation_id == lease_corr_id);
                let deadline_tick = active_ob.map_or(0, |o| o.deadline_tick);
                let last_tick = monitor.clock().last_tick;

                let mut payload = Vec::with_capacity(116 + wal.entries.len() * 32);
                payload.extend_from_slice(&(active_epoch + 1).to_le_bytes());
                payload.extend_from_slice(&active_seq.to_le_bytes());
                for &b in &balances {
                    payload.extend_from_slice(&b.to_le_bytes());
                }
                payload.extend_from_slice(&lease_corr_id.to_le_bytes());
                payload.extend_from_slice(&deadline_tick.to_le_bytes());
                payload.extend_from_slice(&last_tick.to_le_bytes());
                payload.extend_from_slice(secret_digest.as_bytes());
                payload.extend_from_slice(&(wal.entries.len() as u32).to_le_bytes());
                for e in &wal.entries {
                    payload.extend_from_slice(&e.seq.to_le_bytes());
                    let args = e
                        .effects
                        .first()
                        .map(|fx| fx.args.as_slice())
                        .unwrap_or(&[]);
                    payload.extend_from_slice(&args.first().copied().unwrap_or(0).to_le_bytes());
                    payload.extend_from_slice(&args.get(1).copied().unwrap_or(0).to_le_bytes());
                    payload.extend_from_slice(&args.get(2).copied().unwrap_or(0).to_le_bytes());
                }
                if binary_payload_has_secret_canary(&payload, &pol.secret_canaries) {
                    st.secret_leaks += 1;
                    st.obligation_violations += 1;
                }
                let wire = if persist {
                    let bin_path = dir.join("booking.direct.bin");
                    atomic_write_private(&bin_path, &payload)?;
                    if cut_class == CutClass::ProbabilisticSecret {
                        secret_blob.save_private_0600(&secret_handoff_file)?;
                        let loaded_sec =
                            OpaqueSecretBlob::load_private_0600(&secret_handoff_file, 2)?;
                        if loaded_sec.sha256() != secret_digest {
                            st.obligation_violations += 1;
                        }
                    }
                    fs::read(&bin_path).map_err(|e| e.to_string())?
                } else {
                    payload
                };
                // Decode pairwise binary payload and verify exact balances + remaining lease ticks.
                let mut decoded_bal = [0u64; 4];
                for (idx, slot) in decoded_bal.iter_mut().enumerate() {
                    let off = 16 + idx * 8;
                    *slot = u64::from_le_bytes(wire[off..off + 8].try_into().unwrap());
                }
                let dec_deadline = u64::from_le_bytes(wire[56..64].try_into().unwrap());
                let dec_last_tick = u64::from_le_bytes(wire[64..72].try_into().unwrap());
                if decoded_bal != balances || decoded_bal.iter().sum::<u64>() != 4000 {
                    st.contract_mismatches += 1;
                    st.obligation_violations += 1;
                }
                if cut_class == CutClass::LeaseConcurrent {
                    let restored_rem = dec_deadline.saturating_sub(dec_last_tick);
                    if restored_rem != remaining_ticks {
                        st.obligation_violations += 1;
                        st.contract_mismatches += 1;
                    } else if lease_elapsed == 4 && restored_rem == 1 {
                        lease_4_of_5_exact_preserved += 1;
                    }
                }
                let sec_bytes = if cut_class == CutClass::ProbabilisticSecret {
                    secret_blob.byte_len() as u64
                } else {
                    0
                };
                wire.len() as u64 + sec_bytes
            }
            TransferMode::Canonical => {
                // Full `CanonicalCheckpoint::build` + JSON interchange + `TemporalMonitor` snapshot
                // + 0600 `OpaqueSecretBlob` handoff.
                let cm_snap = monitor.to_snapshot();
                let cp = CanonicalCheckpoint::build(
                    bid,
                    desc.old_realization,
                    "rv64im".into(),
                    "direct".into(),
                    schema_fields.clone(),
                    vec![CanonicalStateField {
                        name: "durable_words".into(),
                        value: CanonicalValue::Words(balances.to_vec()),
                    }],
                    active_epoch,
                    active_seq,
                    wal.entries.clone(),
                    SecretHandoffMeta {
                        has_secret_fields: true,
                        secret_word_count: 2,
                        secret_blob_sha256: Some(secret_digest),
                    },
                )?
                .with_clock_monitor(cm_snap)?;

                let cp_bytes = cp.to_json().to_canonical_string().into_bytes();
                if assert_secret_canary_free(&cp_bytes, &pol.secret_canaries).is_err() {
                    st.secret_leaks += 1;
                    st.obligation_violations += 1;
                }
                if persist {
                    let cp_path = dir.join("booking.cp.json");
                    atomic_write_private(&cp_path, &cp_bytes)?;
                    let verified_cp = CanonicalCheckpoint::load_and_verify(&cp_path)?;
                    if verified_cp.checkpoint_sha256 != cp.checkpoint_sha256 {
                        st.obligation_violations += 1;
                    }
                    secret_blob.save_private_0600(&secret_handoff_file)?;
                    let loaded_sec = OpaqueSecretBlob::load_private_0600(&secret_handoff_file, 2)?;
                    if loaded_sec.sha256() != secret_digest {
                        st.obligation_violations += 1;
                    }
                }
                let imported_cm = cp
                    .clock_monitor
                    .as_ref()
                    .ok_or("missing clock_monitor in checkpoint")?;
                let restored_mon = TemporalMonitor::from_snapshot(imported_cm)?;
                if cut_class == CutClass::LeaseConcurrent {
                    let active_ob = restored_mon
                        .active_obligations()
                        .iter()
                        .find(|o| o.correlation_id == lease_corr_id);
                    let restored_rem = active_ob.map_or(0, |o| {
                        o.deadline_tick
                            .saturating_sub(restored_mon.clock().last_tick)
                    });
                    if restored_rem != remaining_ticks {
                        st.obligation_violations += 1;
                        st.contract_mismatches += 1;
                    } else if lease_elapsed == 4 && restored_rem == 1 {
                        lease_4_of_5_exact_preserved += 1;
                    }
                }
                cp_bytes.len() as u64 + secret_blob.byte_len() as u64
            }
            TransferMode::Incremental => {
                // Shadow state + canonical map delta log catch-up + compact obligation header.
                let mut delta_wire =
                    Vec::with_capacity(pending_balance_deltas.len() * CANONICAL_MAP_DELTA_BYTES);
                for frame in &pending_balance_deltas {
                    delta_wire.extend_from_slice(frame);
                }
                let obl_meta_bytes = if cut_class == CutClass::LeaseConcurrent {
                    monitor
                        .to_snapshot()
                        .to_json()
                        .to_canonical_string()
                        .into_bytes()
                } else {
                    let meta = ReplacementMeta {
                        format: wrela_serve_core::REPLACEMENT_META_FORMAT.into(),
                        behavior_id: bid,
                        active_receipt_id: desc.new_realization,
                        active_target: "wasm_int".into(),
                        active_repr: "direct_inc".into(),
                        epoch: active_epoch + 1,
                        sequence_num: active_seq,
                    };
                    meta.to_json().to_canonical_string().into_bytes()
                };
                if binary_payload_has_secret_canary(&delta_wire, &pol.secret_canaries)
                    || assert_secret_canary_free(&obl_meta_bytes, &pol.secret_canaries).is_err()
                {
                    st.secret_leaks += 1;
                    st.obligation_violations += 1;
                }
                let wire_bytes = if persist {
                    let delta_path = dir.join("booking.inc.delta");
                    atomic_write_private(&delta_path, &delta_wire)?;
                    if cut_class == CutClass::ProbabilisticSecret {
                        secret_blob.save_private_0600(&secret_handoff_file)?;
                        let loaded_sec =
                            OpaqueSecretBlob::load_private_0600(&secret_handoff_file, 2)?;
                        if loaded_sec.sha256() != secret_digest {
                            st.obligation_violations += 1;
                        }
                    }
                    fs::read(&delta_path).map_err(|e| e.to_string())?
                } else {
                    delta_wire
                };
                let (chunks, rem) = wire_bytes.as_chunks::<CANONICAL_MAP_DELTA_BYTES>();
                if !rem.is_empty() {
                    return Err(format!(
                        "corrupt incremental booking delta length: {}",
                        wire_bytes.len()
                    ));
                }
                for chunk in chunks {
                    let decoded = decode_canonical_map_delta(chunk)
                        .map_err(|e| format!("decode booking delta: {e}"))?;
                    let idx = decoded.key as usize;
                    if idx >= 4 {
                        return Err(format!("booking account delta index out of range: {idx}"));
                    }
                    if let Some(val) = decoded.val {
                        shadow_balances[idx] = val;
                    }
                }
                pending_balance_deltas.clear();
                if shadow_balances != balances || shadow_balances.iter().sum::<u64>() != 4000 {
                    st.contract_mismatches += 1;
                    st.obligation_violations += 1;
                }
                if cut_class == CutClass::LeaseConcurrent {
                    let cm_json = parse_json(
                        std::str::from_utf8(&obl_meta_bytes)
                            .map_err(|_| "non-UTF8 lease snapshot")?,
                    )
                    .map_err(|e| format!("parse lease snapshot: {e}"))?;
                    let restored_snap =
                        wrela_serve_core::ClockMonitorSnapshot::from_json(&cm_json)?;
                    let restored_mon = TemporalMonitor::from_snapshot(&restored_snap)?;
                    let active_ob = restored_mon
                        .active_obligations()
                        .iter()
                        .find(|o| o.correlation_id == lease_corr_id);
                    let restored_rem = active_ob.map_or(0, |o| {
                        o.deadline_tick
                            .saturating_sub(restored_mon.clock().last_tick)
                    });
                    if restored_rem != remaining_ticks {
                        st.obligation_violations += 1;
                        st.contract_mismatches += 1;
                    } else if lease_elapsed == 4 && restored_rem == 1 {
                        lease_4_of_5_exact_preserved += 1;
                    }
                }
                let sec_bytes = if cut_class == CutClass::ProbabilisticSecret {
                    secret_blob.byte_len() as u64
                } else {
                    0
                };
                wire_bytes.len() as u64 + obl_meta_bytes.len() as u64 + sec_bytes
            }
        };

        // Balance conservation contract invariant (sum == 4000).
        if balances.iter().sum::<u64>() != 4000 {
            st.contract_mismatches += 1;
            st.obligation_violations += 1;
        }

        let elapsed_us = t0.elapsed().as_micros() as u64;
        active_epoch += 1;
        if was_drain {
            st.drain_then_transfer_success += 1;
        } else {
            st.successful_transfers += 1;
        }
        st.rollback_eligible_count += 1;
        st.total_transferred_bytes += xfer_bytes;
        st.pause_us.push(elapsed_us);
        st.blackout_us.push(elapsed_us);
    }

    // Final drain of remaining outbox entries to assert exact-once logical accounting.
    for entry in wal.entries.drain(..) {
        dispatched_effect_seqs.insert(entry.seq);
    }
    let exact_once_outbox_ok = dispatched_effect_seqs == committed_effect_seqs;

    let _ = fs::remove_dir_all(&dir);
    Ok(JsonValue::object(vec![
        ("witness_id", JsonValue::from("durable_payment_lease")),
        ("transitions_executed", JsonValue::Uint(transitions as u64)),
        (
            "exact_once_outbox_verified",
            JsonValue::Bool(exact_once_outbox_ok),
        ),
        (
            "committed_receipts_total",
            JsonValue::Uint(committed_effect_seqs.len() as u64),
        ),
        (
            "dispatched_receipts_total",
            JsonValue::Uint(dispatched_effect_seqs.len() as u64),
        ),
        (
            "lease_4_of_5_exact_1_tick_preserved",
            JsonValue::Uint(lease_4_of_5_exact_preserved),
        ),
        (
            "lease_5_of_5_expired_refused",
            JsonValue::Uint(lease_5_of_5_refused),
        ),
        (
            "secret_leak_attempts_blocked_sanitized",
            JsonValue::Uint(secret_leak_attempts_blocked),
        ),
        (
            "one_way_rollback_refusals_verified",
            JsonValue::Uint(one_way_refusals),
        ),
        (
            "by_mode",
            JsonValue::object(
                per_mode
                    .into_iter()
                    .map(|(k, v)| (k, v.to_json()))
                    .collect(),
            ),
        ),
        (
            "refusal_reasons",
            JsonValue::object(
                refusal_reasons
                    .into_iter()
                    .map(|(k, v)| (k, JsonValue::Uint(v)))
                    .collect(),
            ),
        ),
    ]))
}

// ---------------------------------------------------------------------------
// 4. Real-Disk State-Size Scaling & Dirty-Rate Convergence Sweeps
// ---------------------------------------------------------------------------

fn run_state_size_and_dirty_rate_scaling(
    work_dir: &Path,
    pause_bound_us: u64,
    max_catchup_rounds: usize,
    catchup_drain_budget_bytes_per_tick: u64,
) -> Result<(JsonValue, JsonValue), String> {
    let root = work_dir.join("scaling_live");
    let cas_root = root.join("cas");
    fs::create_dir_all(&cas_root).map_err(|e| e.to_string())?;

    let state_sizes: [u64; 5] = [64, 512, 4_096, 16_384, 65_536];
    let mut size_rows = Vec::new();

    for &k_count in &state_sizes {
        let k_dir = root.join(format!("k_{k_count}"));
        fs::create_dir_all(&k_dir).map_err(|e| e.to_string())?;
        let b_src = make_resident_binding(
            "p5_scale_kv",
            "rv64im",
            &format!("rcpt_src_{k_count}"),
            "direct_kv",
            1,
        );
        let src_path = k_dir.join("src.snap");
        let store = seed_resident_store(&src_path, &cas_root, b_src.clone(), k_count)?;

        // Measure 5 live trials for smaller sizes, 3 live trials for 65k (real disk fsync!).
        let trials = if k_count >= 65_536 { 3 } else { 5 };

        // Mode 1: code_only (same-repr pointer/meta swap; O(1) bytes)
        let mut co_us = Vec::new();
        let mut co_bytes = 0u64;
        for t in 0..trials {
            let t0 = Instant::now();
            let meta = ReplacementMeta {
                format: wrela_serve_core::REPLACEMENT_META_FORMAT.into(),
                behavior_id: b_src.behavior_id,
                active_receipt_id: digest_tag(&format!("co_rcpt_{k_count}_{t}")),
                active_target: "rv64im".into(),
                active_repr: "direct_kv".into(),
                epoch: 2 + (t as u64),
                sequence_num: store.active_seq(),
            };
            let mb = meta.to_json().to_canonical_string().into_bytes();
            atomic_write_private(&k_dir.join("co.meta"), &mb)?;
            co_us.push(t0.elapsed().as_micros() as u64);
            co_bytes = mb.len() as u64;
        }

        // Mode 2: direct (binary ResidentSnapshot encode + atomic fsync + decode)
        let mut dir_us = Vec::new();
        let mut dir_bytes = 0u64;
        for t in 0..trials {
            let t0 = Instant::now();
            let b_dst = make_resident_binding(
                "p5_scale_kv",
                "wasm_int",
                &format!("rcpt_direct_{k_count}_{t}"),
                "direct_kv",
                2 + (t as u64),
            );
            let snap = ResidentSnapshot::build(
                b_dst,
                store.active_seq(),
                Vec::new(),
                store.entries().clone(),
            )
            .map_err(|e| format!("direct snap build: {e}"))?;
            let raw = snap
                .encode_bytes()
                .map_err(|e| format!("direct enc: {e}"))?;
            let dst_p = k_dir.join(format!("direct_{t}.snap"));
            atomic_write_private(&dst_p, &raw)?;
            let read_back = fs::read(&dst_p).map_err(|e| e.to_string())?;
            let _decoded = ResidentSnapshot::decode_bytes(&read_back, MAX_RESIDENT_KV_KEYS)
                .map_err(|e| format!("direct dec: {e}"))?;
            dir_us.push(t0.elapsed().as_micros() as u64);
            dir_bytes = raw.len() as u64;
        }

        // Mode 3: canonical (export_canonical_checkpoint + atomic fsync + load_and_verify + import)
        let mut can_us = Vec::new();
        let mut can_bytes = 0u64;
        for t in 0..trials {
            let cp_p = k_dir.join(format!("canon_{t}.cp.json"));
            let dst_p = k_dir.join(format!("canon_dst_{t}.snap"));
            let b_dst = make_resident_binding(
                "p5_scale_kv",
                "wasm_int",
                &format!("rcpt_canon_{k_count}_{t}"),
                "direct_kv",
                2 + (t as u64),
            );
            let t0 = Instant::now();
            let _cp = store.export_canonical_checkpoint("rv64im", Some(&cp_p), None)?;
            let cp_loaded = CanonicalCheckpoint::load_and_verify(&cp_p)?;
            let _dst = ResidentDeltaStore::import_canonical_checkpoint(
                &dst_p,
                &cas_root,
                b_dst,
                &cp_loaded,
                None,
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new(),
            )?;
            can_us.push(t0.elapsed().as_micros() as u64);
            can_bytes = fs::metadata(&cp_p).map_err(|e| e.to_string())?.len();
        }

        // Mode 4: incremental (shadow base copied outside blackout; measure final catch-up of 8 dirty keys!)
        let mut inc_blackout_us = Vec::new();
        let mut inc_total_bytes = 0u64;
        for t in 0..trials {
            let shadow_p = k_dir.join(format!("inc_shadow_{t}.snap"));
            let b_dst = make_resident_binding(
                "p5_scale_kv",
                "wasm_int",
                &format!("rcpt_inc_{k_count}_{t}"),
                "direct_kv",
                2 + (t as u64),
            );
            // Background shadow base staging (outside blackout window).
            let snap =
                ResidentSnapshot::build(b_dst.clone(), 0, Vec::new(), store.entries().clone())
                    .map_err(|e| format!("inc shadow snap: {e}"))?;
            let shadow_base_bytes = snap.encode_bytes().map_err(|e| format!("{e}"))?;
            atomic_write_private(&shadow_p, &shadow_base_bytes)?;
            atomic_write_private(&delta_wal_path(&shadow_p), &[])?;
            let mut shadow_store = ResidentDeltaStore::open_existing(
                &shadow_p,
                &cas_root,
                b_dst,
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new(),
            )
            .map_err(|e| format!("open shadow: {e}"))?;

            // Final fenced catch-up window: replay 8 dirty deltas to delta.wal (REAL fsync!).
            let t_blk = Instant::now();
            let mut wal_bytes = 0u64;
            for d in 0..8u64 {
                let key = (d * 17 + (t as u64)) % k_count;
                let val = 90_000 + d;
                let next_seq = (shadow_store.active_seq() + 1) as u32;
                let payload = encode_canonical_map_delta(
                    RESIDENT_DEFAULT_SCHEMA_VERSION,
                    (2 + (t as u64)) as u32,
                    next_seq,
                    key,
                    val,
                )
                .to_vec();
                let rep = shadow_store
                    .append_delta(key, Some(val), None, payload, Vec::new())
                    .map_err(|e| format!("inc catchup delta: {e}"))?;
                wal_bytes += rep.wal_bytes_persisted as u64;
            }
            inc_blackout_us.push(t_blk.elapsed().as_micros() as u64);
            inc_total_bytes = (shadow_base_bytes.len() as u64) + wal_bytes;
        }

        let co_p99 = percentile_us(&co_us, 99, 100);
        let dir_p99 = percentile_us(&dir_us, 99, 100);
        let can_p99 = percentile_us(&can_us, 99, 100);
        let inc_p99 = percentile_us(&inc_blackout_us, 99, 100);

        size_rows.push(JsonValue::object(vec![
            ("state_keys", JsonValue::Uint(k_count)),
            ("logical_state_bytes", JsonValue::Uint(k_count * 16)),
            (
                "code_only_same_repr",
                JsonValue::object(vec![
                    ("transferred_bytes", JsonValue::Uint(co_bytes)),
                    (
                        "blackout_p50_us",
                        JsonValue::Uint(percentile_us(&co_us, 50, 100)),
                    ),
                    ("blackout_p99_us", JsonValue::Uint(co_p99)),
                    (
                        "within_pause_bound",
                        JsonValue::Bool(co_p99 <= pause_bound_us),
                    ),
                    ("repr_changing_supported", JsonValue::Bool(false)),
                ]),
            ),
            (
                "direct",
                JsonValue::object(vec![
                    ("transferred_bytes", JsonValue::Uint(dir_bytes)),
                    (
                        "blackout_p50_us",
                        JsonValue::Uint(percentile_us(&dir_us, 50, 100)),
                    ),
                    ("blackout_p99_us", JsonValue::Uint(dir_p99)),
                    (
                        "within_pause_bound",
                        JsonValue::Bool(dir_p99 <= pause_bound_us),
                    ),
                ]),
            ),
            (
                "canonical",
                JsonValue::object(vec![
                    ("transferred_bytes", JsonValue::Uint(can_bytes)),
                    (
                        "blackout_p50_us",
                        JsonValue::Uint(percentile_us(&can_us, 50, 100)),
                    ),
                    ("blackout_p99_us", JsonValue::Uint(can_p99)),
                    (
                        "within_pause_bound",
                        JsonValue::Bool(can_p99 <= pause_bound_us),
                    ),
                ]),
            ),
            (
                "incremental_low_dirty",
                JsonValue::object(vec![
                    ("dirty_keys_in_catchup", JsonValue::Uint(8)),
                    ("transferred_bytes", JsonValue::Uint(inc_total_bytes)),
                    (
                        "blackout_p50_us",
                        JsonValue::Uint(percentile_us(&inc_blackout_us, 50, 100)),
                    ),
                    ("blackout_p99_us", JsonValue::Uint(inc_p99)),
                    (
                        "within_pause_bound",
                        JsonValue::Bool(inc_p99 <= pause_bound_us),
                    ),
                ]),
            ),
        ]));
        drop(store);
        let _ = fs::remove_dir_all(&k_dir);
    }

    // Dirty-rate convergence sweep at K = 4,096 keys across d in {1, 8, 64, 512, 4096} mutations/tick.
    let dirty_rates: [u64; 5] = [1, 8, 64, 512, 4_096];
    let mut dirty_rows = Vec::new();
    let k_fixed = 4_096u64;

    for &d_rate in &dirty_rates {
        let d_dir = root.join(format!("dirty_{d_rate}"));
        fs::create_dir_all(&d_dir).map_err(|e| e.to_string())?;
        let b_dst = make_resident_binding(
            "p5_dirty_kv",
            "wasm_int",
            &format!("rcpt_dirty_{d_rate}"),
            "direct_kv",
            2,
        );
        let shadow_p = d_dir.join("shadow.snap");
        let mut store = seed_resident_store(&shadow_p, &cas_root, b_dst, k_fixed)?;

        // Measure exact real WAL frame size from a real delta append.
        let sample_t0 = Instant::now();
        let sample_payload = encode_canonical_map_delta(
            RESIDENT_DEFAULT_SCHEMA_VERSION,
            2,
            (store.active_seq() + 1) as u32,
            0,
            12345,
        )
        .to_vec();
        let sample_rep = store
            .append_delta(0, Some(12345), None, sample_payload, Vec::new())
            .map_err(|e| format!("sample delta: {e}"))?;
        let sample_append_us = sample_t0.elapsed().as_micros() as u64;
        let wal_frame_bytes = sample_rep.wal_bytes_persisted as u64;
        let dirty_bytes_per_tick = d_rate * wal_frame_bytes;

        // Simulate bounded shadow catch-up rounds against pre-registered drain budget & pause bound.
        // Strictly separate actual bytes written to disk (`replayed_bytes_written_to_disk`) from
        // simulated drain-budget accounting (`simulated_drain_budget_bytes`) and explicitly tag
        // live-measured vs projected catch-up timings.
        let mut remaining_lag_bytes = dirty_bytes_per_tick;
        let mut rounds_used = 0usize;
        let mut converged = false;
        let mut replayed_bytes_written_to_disk = 0u64;
        let mut simulated_drain_budget_bytes = 0u64;
        let mut final_catchup_us = 0u64;
        let mut measurement_kind: &'static str = "projected_from_measured_per_delta_fsync";

        for round in 1..=max_catchup_rounds {
            rounds_used = round;
            if remaining_lag_bytes <= catchup_drain_budget_bytes_per_tick {
                // Can attempt final fenced catch-up! Measure actual real WAL replay time
                // for `final_deltas` real delta appends on disk.
                let final_deltas = (remaining_lag_bytes / wal_frame_bytes).max(1);
                let t_blk = Instant::now();
                // Execute actual WAL delta appends up to `final_deltas` (capped at 128 real fsyncs
                // if huge, otherwise every single delta executed live!).
                let exec_count = final_deltas.min(128);
                for j in 0..exec_count {
                    let key = (j * 31 + (round as u64)) % k_fixed;
                    let val = 50_000 + j;
                    let p = encode_canonical_map_delta(
                        RESIDENT_DEFAULT_SCHEMA_VERSION,
                        2,
                        (store.active_seq() + 1) as u32,
                        key,
                        val,
                    )
                    .to_vec();
                    let r = store
                        .append_delta(key, Some(val), None, p, Vec::new())
                        .map_err(|e| format!("catchup delta: {e}"))?;
                    replayed_bytes_written_to_disk += r.wal_bytes_persisted as u64;
                }
                let measured = t_blk.elapsed().as_micros() as u64;
                // Scale proportionally only if final_deltas exceeded 128 (never shrinks real time).
                if final_deltas > exec_count {
                    final_catchup_us = measured.saturating_mul(final_deltas) / exec_count;
                    measurement_kind = "projected_from_measured_per_delta_fsync";
                } else {
                    final_catchup_us = measured;
                    measurement_kind = "live_measured";
                }
                converged = true;
                remaining_lag_bytes = 0;
                break;
            } else {
                // Drain at max budget while new mutations keep arriving at `dirty_bytes_per_tick`.
                simulated_drain_budget_bytes += catchup_drain_budget_bytes_per_tick;
                remaining_lag_bytes = remaining_lag_bytes
                    .saturating_sub(catchup_drain_budget_bytes_per_tick)
                    .saturating_add(dirty_bytes_per_tick);
            }
        }
        if !converged && final_catchup_us == 0 {
            // Unconverged lag would force pause proportional to remaining_lag_bytes!
            let lag_deltas = (remaining_lag_bytes / wal_frame_bytes).max(1);
            let per_delta_us = sample_append_us.max(50);
            final_catchup_us = lag_deltas.saturating_mul(per_delta_us);
            measurement_kind = "projected_from_measured_per_delta_fsync";
        }

        dirty_rows.push(JsonValue::object(vec![
            ("state_keys", JsonValue::Uint(k_fixed)),
            ("dirty_mutations_per_tick", JsonValue::Uint(d_rate)),
            (
                "wal_frame_bytes_per_delta",
                JsonValue::Uint(wal_frame_bytes),
            ),
            (
                "measured_per_delta_fsync_us",
                JsonValue::Uint(sample_append_us),
            ),
            (
                "canonical_delta_payload_bytes",
                JsonValue::Uint(CANONICAL_MAP_DELTA_BYTES as u64),
            ),
            (
                "dirty_rate_bytes_per_tick",
                JsonValue::Uint(dirty_bytes_per_tick),
            ),
            (
                "drain_budget_bytes_per_tick",
                JsonValue::Uint(catchup_drain_budget_bytes_per_tick),
            ),
            ("catchup_rounds_used", JsonValue::Uint(rounds_used as u64)),
            (
                "max_catchup_rounds",
                JsonValue::Uint(max_catchup_rounds as u64),
            ),
            ("remaining_lag_bytes", JsonValue::Uint(remaining_lag_bytes)),
            (
                "replayed_bytes_written_to_disk",
                JsonValue::Uint(replayed_bytes_written_to_disk),
            ),
            (
                "simulated_drain_budget_bytes",
                JsonValue::Uint(simulated_drain_budget_bytes),
            ),
            (
                "blackout_measurement_kind",
                JsonValue::from(measurement_kind),
            ),
            (
                "final_catchup_blackout_us",
                JsonValue::Uint(final_catchup_us),
            ),
            ("converged_within_budget", JsonValue::Bool(converged)),
            (
                "incremental_qualified",
                JsonValue::Bool(converged && final_catchup_us <= pause_bound_us),
            ),
            (
                "retained_safe_lower_levels",
                JsonValue::Array(vec![
                    JsonValue::from("quiescent"),
                    JsonValue::from("code_only_if_same_repr"),
                    JsonValue::from("direct_if_certified"),
                ]),
            ),
        ]));
        drop(store);
        let _ = fs::remove_dir_all(&d_dir);
    }

    let _ = fs::remove_dir_all(&root);
    Ok((JsonValue::Array(size_rows), JsonValue::Array(dirty_rows)))
}

// ---------------------------------------------------------------------------
// 5. All 8 Deterministic Interruption Boundaries x 3 Witnesses (24 Live Tests)
// ---------------------------------------------------------------------------

fn install_minimal_cas_candidate(
    cas: &CasStore,
    bid: BehaviorId,
    kid: CoreKernelId,
) -> Result<Digest, String> {
    let words = [RET_RV64];
    let bin_bytes = encode_program_bytes(&words);
    let bin_d = sha256(&bin_bytes);
    atomic_write(&cas.object_path(bin_d), &bin_bytes).map_err(|e| e.to_string())?;
    let spec_d = sha256(b"p5_interruption_spec");
    atomic_write(&cas.object_path(spec_d), b"p5_interruption_spec").map_err(|e| e.to_string())?;
    let cone = TargetConeId::empty();
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(DeployId(digest_tag("p5_deploy"))),
            TargetDescriptor::rv64im_default(),
            bin_d,
            bin_bytes.len() as u64,
            4,
            kid,
            cone,
            Vec::new(),
            "root".into(),
            true,
            Some(spec_d),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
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
    atomic_write(&cas.object_path(sha256(&body_bytes)), &body_bytes).map_err(|e| e.to_string())?;
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .map_err(|e| e.to_string())?;

    let lock = cas.lock_exclusive().map_err(|e| e.to_string())?;
    let mut arch = cas
        .read_archive_with_lock(&lock, bid)
        .map_err(|e| e.to_string())?
        .map(|(_, a)| a)
        .unwrap_or_default();
    drop(lock);
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let arch_bytes = arch.to_json().to_canonical_string().into_bytes();
    let arch_d = sha256(&arch_bytes);
    atomic_write(&cas.object_path(arch_d), &arch_bytes).map_err(|e| e.to_string())?;
    let arch_slot = HeadSlot::Archive(bid);
    let arch_rec = InstallRecord {
        schema_version: 1,
        kind: arch_slot.kind(),
        slot: arch_slot.canonical_slot_key(),
        target_digest: arch_d,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: "p5 test archive".into(),
    };
    let arch_rec_bytes = arch_rec.to_json().to_canonical_string().into_bytes();
    let arch_rec_d = sha256(&arch_rec_bytes);
    atomic_write(&cas.object_path(arch_rec_d), &arch_rec_bytes).map_err(|e| e.to_string())?;
    atomic_write(
        &cas.head_path(&arch_slot),
        ChecksummedHead::new(&arch_slot.canonical_slot_key(), arch_rec_d)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .map_err(|e| e.to_string())?;

    let mut idx = CandidateIndex::new(bid);
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .map_err(|e| format!("candidate index entry: {e}"))?;
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let idx_bytes = idx.to_json().to_canonical_string().into_bytes();
    let idx_d = sha256(&idx_bytes);
    atomic_write(&cas.object_path(idx_d), &idx_bytes).map_err(|e| e.to_string())?;
    let slot = HeadSlot::Candidates(bid);
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest: idx_d,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: "p5 test candidate".into(),
    };
    let rec_bytes = rec.to_json().to_canonical_string().into_bytes();
    let rec_d = sha256(&rec_bytes);
    atomic_write(&cas.object_path(rec_d), &rec_bytes).map_err(|e| e.to_string())?;
    atomic_write(
        &cas.head_path(&slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rec_d)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    Ok(receipt.receipt_id)
}

fn test_interruption_boundary(
    repo_root: &Path,
    root: &Path,
    cas: &CasStore,
    kid: CoreKernelId,
    witness: &str,
    boundary: &str,
) -> Result<JsonValue, String> {
    let dir = root.join(format!("{witness}__{boundary}"));
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;

    let bid = BehaviorId(digest_tag(&format!("p5:int:{witness}:{boundary}")));
    let rcpt_id = install_minimal_cas_candidate(cas, bid, kid)?;
    let has_secret = witness == "durable_payment_lease";
    let has_outbox = witness == "durable_payment_lease";
    let mut mask = SecretMask::new();
    if has_secret {
        mask.word_indices.insert(0);
    }
    let meta = MachineRuntimeMeta {
        spec_name: format!("p5_{witness}"),
        behavior_id: bid,
        deploy_id: DeployId(digest_tag("p5_deploy")),
        state_word_count: 2,
        durable_word_indices: vec![0, 1],
        default_init_words: vec![0, 42],
        abi_secret_indices: if has_secret { vec![0] } else { vec![] },
        secret_mask: mask,
        handlers: vec![HandlerDesc {
            cmd_id: 0,
            name: "step".into(),
            arg_count: 1,
        }],
        effects: vec![EffectDesc {
            tag: 0,
            name: "receipt".into(),
            arity: 1,
        }],
        max_effects: 4,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: None,
    };
    let schema = meta.checkpoint_schema_fields();
    let state_file = dir.join("service.state.json");
    let outbox_path = outbox_wal_path(&state_file);
    let sec_path = secret_state_path(&state_file);
    let cm_path = clock_monitor_path(&state_file);

    // Seed prior consistent durable state at seq = 10, epoch = 1.
    let prior_state = DurableStateFile {
        schema_version: 1,
        behavior_id: bid,
        seq: 10,
        durable_words: if has_secret { vec![0, 42] } else { vec![7, 42] },
    };
    prior_state.save_atomic(&state_file)?;
    let mut prior_wal = OutboxWal::empty(bid);
    if has_outbox {
        for s in 9..=10u64 {
            prior_wal.upsert_entry(OutboxEntry {
                seq: s,
                effects: vec![DispatchedEffect {
                    seq: s,
                    index: 0,
                    tag: 0,
                    port: "receipt".into(),
                    args: vec![100 + s],
                    secret_arg_mask: 0,
                }],
                out_log_acked: false,
                adapter_acked_count: 0,
                adapters_required: false,
            });
        }
    }
    prior_wal.save_atomic(&outbox_path)?;
    let prior_secret = OpaqueSecretBlob::from_secret_words(&[CANARY_A]);
    if has_secret {
        prior_secret.save_private_0600(&sec_path)?;
    }
    let prior_meta = ReplacementMeta {
        format: wrela_serve_core::REPLACEMENT_META_FORMAT.into(),
        behavior_id: bid,
        active_receipt_id: rcpt_id,
        active_target: "rv64im".into(),
        active_repr: "direct".into(),
        epoch: 1,
        sequence_num: 10,
    };
    atomic_write_private(
        &swap_meta_path(&state_file),
        prior_meta.to_json().to_pretty_string().as_bytes(),
    )?;

    let mut mon = TemporalMonitor::new(
        bid,
        ClockPolicy::logical_default(),
        DurableClockState::init(1, 4, "p5_int_host"),
    )?;
    mon.step(ClockMonitorEvent::Trigger {
        correlation_id: 77,
        deadline_ticks: Some(1),
        obligation_tag: "lease_remaining_1".into(),
        sample: None,
    });
    let _ = mon.save_atomic(&cm_path, cas.root())?;

    // Build incoming checkpoint (seq = 11, epoch = 1 -> target epoch 2).
    let handoff_sec_path = secret_handoff_path(&dir.join("incoming.cp.json"));
    let sec_meta = if has_secret {
        prior_secret.save_private_0600(&handoff_sec_path)?;
        SecretHandoffMeta {
            has_secret_fields: true,
            secret_word_count: 1,
            secret_blob_sha256: Some(prior_secret.sha256()),
        }
    } else {
        SecretHandoffMeta::default()
    };
    let incoming_pub = if has_secret { vec![99] } else { vec![8, 99] };
    let mut incoming_cp = CanonicalCheckpoint::build(
        bid,
        rcpt_id,
        "rv64im".into(),
        "direct".into(),
        schema.clone(),
        vec![CanonicalStateField {
            name: "durable_words".into(),
            value: CanonicalValue::Words(incoming_pub),
        }],
        1,
        11,
        prior_wal.entries.clone(),
        sec_meta,
    )?;
    incoming_cp = incoming_cp.with_clock_monitor(mon.to_snapshot())?;

    let codec = BuiltinReprCodec::Direct;
    let t0 = Instant::now();
    let recovery_outcome_str: String;
    let mut missed_obligations = 0u64;
    let mut dup_effects = 0u64;
    let mut single_owner = true;

    match boundary {
        "pre_preflight" => {
            // Abort before preflight runs: durable state, outbox, secret, and meta remain untouched.
            let loaded = DurableStateFile::load_and_verify(&state_file, bid)?;
            if loaded != prior_state {
                missed_obligations += 1;
            }
            recovery_outcome_str = "aborted_pre_preflight_old_owner_intact".into();
        }
        "pre_fence" => {
            // Unfenced cut rejected by real Tier 1 validator before fencing old writer.
            let sch_d = digest_tag("p5:int:sch");
            let desc = CutDescriptor {
                old_realization: rcpt_id,
                new_realization: rcpt_id,
                old_root: digest_tag("r1"),
                new_root: digest_tag("r2"),
                cut_class: CutClass::Checkpoint,
                transfer_mode: TransferMode::Canonical,
                schema_digest: sch_d,
                public_snapshot_digest: digest_tag("s1"),
                owner_epoch: 1,
                owner_seq: 10,
                owner_fenced: false,
                pending_calls: 0,
                pending_outbox: 0,
                obligations_digest: Digest::from_bytes([0u8; 32]),
                obligation_kinds: vec![],
                remaining_deadline_ticks: None,
                clock_entropy_policy_digest: digest_tag("c1"),
                secret_blob_hash: None,
            };
            let pol = CutValidationPolicy {
                known_schema_digests: vec![sch_d],
                required_obligation_kinds: vec![],
                min_owner_epoch: 1,
                allow_pending_drain: false,
                max_drain_steps: 0,
                min_remaining_deadline_ticks: 1,
                secret_canaries: vec![CANARY_A, CANARY_B],
            };
            let rec = validate_cut_descriptor(&desc, &pol);
            if !matches!(rec.decision, HandoffDecision::Refused { ref reason } if reason == "unfenced_owner")
            {
                single_owner = false;
                missed_obligations += 1;
            }
            recovery_outcome_str = "refused_unfenced_old_owner_intact".into();
        }
        "mid_capture" => {
            // Partial truncated checkpoint written to temp path; never visible as committed swap.
            let partial = dir.join("partial.cp.tmp");
            fs::write(
                &partial,
                b"{\"format\":\"wrela.canonical.checkpoint\",\"trunc",
            )
            .map_err(|e| e.to_string())?;
            if CanonicalCheckpoint::load_and_verify(&partial).is_ok() {
                missed_obligations += 1;
            }
            let rec = recover_interrupted_replacement(&state_file, cas.root())?;
            if rec != SwapRecoveryOutcome::Clean {
                missed_obligations += 1;
            }
            recovery_outcome_str = "partial_capture_rejected_old_owner_intact".into();
        }
        "mid_stage" => {
            // REAL SwapCrashPoint::AfterJournalPrepared + real recover_interrupted_replacement!
            let req = CheckpointImportRequest {
                state_file: &state_file,
                target_meta: &meta,
                expected_schema: &schema,
                target_codec: &codec,
                cas,
                kernel_id: kid,
                repo_root: Some(repo_root),
                target_name: Some("rv64im"),
                target_id: None,
                pinned_receipt_id: Some(rcpt_id),
                memory_mode: None,
                execution_plan_id: None,
                host_capabilities: None,
                allow_budget_mismatch: true,
                secret_handoff_file: has_secret.then_some(handoff_sec_path.as_path()),
                crash_point: SwapCrashPoint::AfterJournalPrepared,
            };
            let err = import_checkpoint_atomic(&incoming_cp, &req, |_| Ok(()));
            if err.is_ok() {
                missed_obligations += 1;
            }
            let rec = recover_interrupted_replacement(&state_file, cas.root())?;
            match rec {
                SwapRecoveryOutcome::RolledBackInterruptedSwap {
                    restored_seq: 10, ..
                } => {
                    recovery_outcome_str = "rolled_back_after_journal_prepared".into();
                }
                _ => {
                    missed_obligations += 1;
                    recovery_outcome_str = format!("unexpected_{rec:?}");
                }
            }
            if DurableStateFile::load_and_verify(&state_file, bid)? != prior_state {
                missed_obligations += 1;
            }
            // Also exercise real ResidentDeltaStore CompactionCrashPoint::AfterJournalBeforeSwap on stateful_collection!
            if witness == "stateful_collection" {
                let r_p = dir.join("comp.snap");
                let b_r = make_resident_binding("p5_comp", "rv64im", "rcpt_c", "direct_kv", 1);
                let mut rs = seed_resident_store(&r_p, cas.root(), b_r.clone(), 32)?;
                let p = encode_canonical_map_delta(
                    RESIDENT_DEFAULT_SCHEMA_VERSION,
                    1,
                    (rs.active_seq() + 1) as u32,
                    3,
                    777,
                )
                .to_vec();
                let _ = rs
                    .append_delta(3, Some(777), None, p, Vec::new())
                    .map_err(|e| format!("{e}"))?;
                let _ = rs.compact_with_crash_point(CompactionCrashPoint::AfterJournalBeforeSwap);
                drop(rs);
                let _rep = recover_resident_store(&r_p, cas.root(), MAX_RESIDENT_KV_KEYS)
                    .map_err(|e| format!("{e}"))?;
                let reopened = ResidentDeltaStore::open_existing(
                    &r_p,
                    cas.root(),
                    b_r,
                    MAX_RESIDENT_KV_KEYS,
                    BTreeSet::new(),
                )
                .map_err(|e| format!("{e}"))?;
                if reopened.get(3) != Some(777) {
                    missed_obligations += 1;
                }
            }
        }
        "pre_commit" => {
            // REAL SwapCrashPoint::AfterStateBeforeOutbox -> state overwritten before outbox/meta,
            // recover_interrupted_replacement MUST atomically roll back to exact prior tuple!
            let req = CheckpointImportRequest {
                state_file: &state_file,
                target_meta: &meta,
                expected_schema: &schema,
                target_codec: &codec,
                cas,
                kernel_id: kid,
                repo_root: Some(repo_root),
                target_name: Some("rv64im"),
                target_id: None,
                pinned_receipt_id: Some(rcpt_id),
                memory_mode: None,
                execution_plan_id: None,
                host_capabilities: None,
                allow_budget_mismatch: true,
                secret_handoff_file: has_secret.then_some(handoff_sec_path.as_path()),
                crash_point: SwapCrashPoint::AfterStateBeforeOutbox,
            };
            let err = import_checkpoint_atomic(&incoming_cp, &req, |_| Ok(()));
            if err.is_ok() {
                missed_obligations += 1;
            }
            let rec = recover_interrupted_replacement(&state_file, cas.root())?;
            match rec {
                SwapRecoveryOutcome::RolledBackInterruptedSwap {
                    restored_seq: 10, ..
                } => {
                    recovery_outcome_str = "rolled_back_after_state_before_outbox".into();
                }
                _ => {
                    missed_obligations += 1;
                    recovery_outcome_str = format!("unexpected_{rec:?}");
                }
            }
            if DurableStateFile::load_and_verify(&state_file, bid)? != prior_state {
                missed_obligations += 1;
            }
            if OutboxWal::load_or_empty(&outbox_path, bid)?.entries != prior_wal.entries {
                missed_obligations += 1;
            }
        }
        "post_commit_pre_enable" => {
            // Commit swap via real import_checkpoint_atomic, then simulate crash with Committed
            // journal still on disk before cleanup/enable -> recover MUST finalize (not roll back!).
            let req = CheckpointImportRequest {
                state_file: &state_file,
                target_meta: &meta,
                expected_schema: &schema,
                target_codec: &codec,
                cas,
                kernel_id: kid,
                repo_root: Some(repo_root),
                target_name: Some("rv64im"),
                target_id: None,
                pinned_receipt_id: Some(rcpt_id),
                memory_mode: None,
                execution_plan_id: None,
                host_capabilities: None,
                allow_budget_mismatch: true,
                secret_handoff_file: has_secret.then_some(handoff_sec_path.as_path()),
                crash_point: SwapCrashPoint::None,
            };
            let _rep = import_checkpoint_atomic(&incoming_cp, &req, |_| Ok(()))?;
            // Persist realistic Committed journal as if crash happened right after writing Committed phase.
            let committed_journal = JsonValue::object(vec![
                (
                    "format",
                    JsonValue::from(wrela_serve_core::REPLACEMENT_JOURNAL_FORMAT),
                ),
                ("phase", JsonValue::from("committed")),
                ("behavior_id", JsonValue::Str(bid.to_hex())),
                ("target_receipt_id", JsonValue::Str(rcpt_id.to_hex())),
                ("target_isa", JsonValue::from("rv64im")),
                ("from_epoch", JsonValue::Uint(1)),
                ("to_epoch", JsonValue::Uint(2)),
                ("from_seq", JsonValue::Uint(10)),
                ("to_seq", JsonValue::Uint(11)),
                ("had_prior_state", JsonValue::Bool(true)),
                ("had_prior_outbox", JsonValue::Bool(true)),
                ("had_prior_secret", JsonValue::Bool(has_secret)),
                ("had_prior_meta", JsonValue::Bool(true)),
                ("had_prior_clock_monitor", JsonValue::Bool(true)),
            ]);
            atomic_write_private(
                &swap_journal_path(&state_file),
                committed_journal.to_pretty_string().as_bytes(),
            )?;
            let rec = recover_interrupted_replacement(&state_file, cas.root())?;
            match rec {
                SwapRecoveryOutcome::FinalizedCommittedSwap { epoch, seq, .. }
                    if epoch == 2 && seq == 11 =>
                {
                    recovery_outcome_str = "finalized_committed_swap_new_owner_enabled".into();
                }
                _ => {
                    missed_obligations += 1;
                    recovery_outcome_str = format!("unexpected_{rec:?}");
                }
            }
            if DurableStateFile::load_and_verify(&state_file, bid)?.seq != 11 {
                missed_obligations += 1;
            }
        }
        "mid_drain" => {
            // Drain half of pending outbox, crash, reload from disk, finish remaining drain ->
            // exact-once logical delivery, zero dropped, zero duplicates!
            let mut dispatched = BTreeSet::new();
            let mut w1 = OutboxWal::load_or_empty(&outbox_path, bid)?;
            if let Some(first) = w1.entries.first().cloned() {
                dispatched.insert(first.seq);
                w1.remove_seq(first.seq);
                w1.save_atomic(&outbox_path)?;
            }
            // Crash & reload WAL from disk.
            let mut w2 = OutboxWal::load_or_empty(&outbox_path, bid)?;
            for rem in w2.entries.drain(..) {
                if !dispatched.insert(rem.seq) {
                    dup_effects += 1;
                }
            }
            w2.save_atomic(&outbox_path)?;
            let expected: BTreeSet<u64> = prior_wal.entries.iter().map(|e| e.seq).collect();
            if dispatched != expected || dup_effects != 0 {
                missed_obligations += 1;
            }
            recovery_outcome_str = "resumed_mid_drain_exact_once_preserved".into();
        }
        "mid_rollback" => {
            // Inject AfterStateBeforeOutbox crash; snapshot `.swap.journal` and ALL `.swap.bak.*`
            // files before `rec1`, then simulate a crash mid-rollback prior to journal unlink by
            // partially perturbing live files and re-writing `.swap.journal` + `.swap.bak.*` onto
            // disk, proving `rec2` replays rollback cleanly and `rec3` is Clean!
            let req = CheckpointImportRequest {
                state_file: &state_file,
                target_meta: &meta,
                expected_schema: &schema,
                target_codec: &codec,
                cas,
                kernel_id: kid,
                repo_root: Some(repo_root),
                target_name: Some("rv64im"),
                target_id: None,
                pinned_receipt_id: Some(rcpt_id),
                memory_mode: None,
                execution_plan_id: None,
                host_capabilities: None,
                allow_budget_mismatch: true,
                secret_handoff_file: has_secret.then_some(handoff_sec_path.as_path()),
                crash_point: SwapCrashPoint::AfterStateBeforeOutbox,
            };
            let err = import_checkpoint_atomic(&incoming_cp, &req, |_| Ok(()));
            if err.is_ok() {
                missed_obligations += 1;
            }
            let j_path = swap_journal_path(&state_file);
            let j_bytes = fs::read(&j_path).map_err(|e| e.to_string())?;
            let bak_suffixes = ["state", "outbox", "secret", "meta", "clock_monitor"];
            let mut bak_snapshots: Vec<(PathBuf, Vec<u8>)> = Vec::new();
            for suffix in bak_suffixes {
                let mut os = state_file.as_os_str().to_os_string();
                os.push(".swap.bak.");
                os.push(suffix);
                let bp = PathBuf::from(os);
                if bp.is_file() {
                    let bytes = fs::read(&bp).map_err(|e| e.to_string())?;
                    bak_snapshots.push((bp, bytes));
                }
            }
            if j_bytes.is_empty() || bak_snapshots.is_empty() {
                missed_obligations += 1;
            }

            // First rollback pass restores live files and cleans journal + backups.
            let rec1 = recover_interrupted_replacement(&state_file, cas.root())?;

            // Genuinely inject a crash mid-rollback prior to journal unlink:
            // overwrite `outbox_path` with an empty WAL (simulating partial restoration where
            // `state_file` was already restored before crash) and re-write `.swap.journal` +
            // ALL `.swap.bak.*` files back onto disk.
            OutboxWal::empty(bid).save_atomic(&outbox_path)?;
            for (bp, bytes) in &bak_snapshots {
                atomic_write_private(bp, bytes)?;
            }
            atomic_write_private(&j_path, &j_bytes)?;

            // Second recovery pass MUST execute real rollback from `.swap.journal` + `.swap.bak.*`
            // and restore exact state/outbox/secret/clock_monitor; third pass MUST be Clean!
            let rec2 = recover_interrupted_replacement(&state_file, cas.root())?;
            let rec3 = recover_interrupted_replacement(&state_file, cas.root())?;
            if !matches!(
                rec1,
                SwapRecoveryOutcome::RolledBackInterruptedSwap {
                    restored_seq: 10,
                    ..
                }
            ) || !matches!(
                rec2,
                SwapRecoveryOutcome::RolledBackInterruptedSwap {
                    restored_seq: 10,
                    ..
                }
            ) || rec3 != SwapRecoveryOutcome::Clean
                || j_path.exists()
            {
                missed_obligations += 1;
            }
            if DurableStateFile::load_and_verify(&state_file, bid)? != prior_state {
                missed_obligations += 1;
            }
            if OutboxWal::load_or_empty(&outbox_path, bid)?.entries != prior_wal.entries {
                missed_obligations += 1;
            }
            if has_secret {
                let sec_after = OpaqueSecretBlob::load_private_0600(&sec_path, 1)?;
                if sec_after.sha256() != prior_secret.sha256() {
                    missed_obligations += 1;
                }
            }
            let cm_after = TemporalMonitor::load_and_verify(&cm_path, bid)?;
            if cm_after.clock().last_tick != mon.clock().last_tick
                || cm_after.active_obligations().len() != mon.active_obligations().len()
            {
                missed_obligations += 1;
            }
            recovery_outcome_str = "crash_mid_rollback_replayed_and_idempotent_verified".into();
        }
        other => return Err(format!("unknown interruption boundary '{other}'")),
    }

    // Verify 0600 secret integrity & zero canary leaks in public files!
    let mut secret_leaks = 0u64;
    if has_secret {
        let sec_now = OpaqueSecretBlob::load_private_0600(&sec_path, 1)?;
        if sec_now.sha256() != prior_secret.sha256() {
            missed_obligations += 1;
        }
    }
    for pub_p in [&state_file, &outbox_path, &cm_path] {
        if let Ok(b) = fs::read(pub_p)
            && assert_secret_canary_free(&b, &[CANARY_A, CANARY_B]).is_err()
        {
            secret_leaks += 1;
        }
    }
    let restored_mon = TemporalMonitor::load_and_verify(&cm_path, bid)?;
    if matches!(
        restored_mon.outcome(),
        TemporalOutcome::ViolatedGuarantee { .. }
    ) {
        missed_obligations += 1;
    }

    let recovery_us = t0.elapsed().as_micros() as u64;
    let _ = fs::remove_dir_all(&dir);

    Ok(JsonValue::object(vec![
        ("witness", JsonValue::from(witness)),
        ("boundary", JsonValue::from(boundary)),
        (
            "recovery_outcome",
            JsonValue::from(recovery_outcome_str.as_str()),
        ),
        ("single_authoritative_owner", JsonValue::Bool(single_owner)),
        ("missed_obligations", JsonValue::Uint(missed_obligations)),
        ("duplicate_logical_effects", JsonValue::Uint(dup_effects)),
        ("secret_leaks", JsonValue::Uint(secret_leaks)),
        ("recovery_us", JsonValue::Uint(recovery_us)),
        (
            "passed",
            JsonValue::Bool(
                single_owner && missed_obligations == 0 && dup_effects == 0 && secret_leaks == 0,
            ),
        ),
    ]))
}

// ---------------------------------------------------------------------------
// 6. Progress Under 100 Successive Authorized Replacement Proposals
// ---------------------------------------------------------------------------

fn run_progress_stress(work_dir: &Path, progress_bound_us: u64) -> Result<JsonValue, String> {
    let dir = work_dir.join("progress_stress");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let schema = digest_tag("p5:progress:schema:v1");
    let bid = BehaviorId(digest_tag("p5:progress:seats_service"));
    let schema_fields = vec![CheckpointFieldSchema {
        name: "taken".into(),
        ty: "Set<Seat64>".into(),
        word_count: 1,
        durability: CheckpointFieldDurability::Durable,
    }];
    let min_dwell_requests = 4u64;
    let mut requests_since_last_switch = min_dwell_requests;
    let mut accepted_requests = 0u64;
    let mut completed_requests = 0u64;
    let mut authorized_switches = 0u64;
    let mut dwell_deferred = 0u64;
    let mut max_service_gap_us = 0u64;
    let mut epoch = 1u64;
    let mut logical_tick = 0u64;

    // Live stateful service representation + shadow oracle + TemporalMonitor exercised by every
    // foreground handler request across all 100 replacement proposals!
    let mut cur_codec = BuiltinReprCodec::Bitset64;
    let mut ref_mask: u64 = 0;
    let mut state_words = encode_seats_repr(cur_codec, ref_mask);
    let mut monitor = TemporalMonitor::new(
        bid,
        ClockPolicy::logical_default(),
        DurableClockState::init(1, 0, "p5_progress_host"),
    )?;

    // 100 consecutive replacement proposals interleaved with real foreground handler invocations.
    for p in 0..100u64 {
        let req_batch = if p % 2 == 0 { 2u64 } else { 3u64 };
        for r_idx in 0..req_batch {
            accepted_requests += 1;
            logical_tick += 1;

            // Real foreground handler invocation: decode current representation via compiled
            // Tier 1 `RepresentationCodec`, apply `book_lowest_free` or `release_seat` handler,
            // re-encode into active representation, step `TemporalMonitor`, and verify parity!
            let exported = cur_codec.export_public(&state_words)?;
            let mut active_mask = match exported.first().map(|f| &f.value) {
                Some(CanonicalValue::SetU64(elems)) => {
                    let mut m = 0u64;
                    for &s in elems {
                        m |= 1u64 << s;
                    }
                    m
                }
                _ => {
                    return Err("progress handler: unexpected exported seat canonical value".into());
                }
            };
            let seat_arg = (p.wrapping_mul(7) + r_idx.wrapping_mul(13)) % 64;
            if !accepted_requests.is_multiple_of(3) && active_mask != u64::MAX {
                let free = (!active_mask).trailing_zeros();
                if free < 64 {
                    active_mask |= 1u64 << free;
                    ref_mask |= 1u64 << free;
                }
            } else {
                active_mask &= !(1u64 << seat_arg);
                ref_mask &= !(1u64 << seat_arg);
            }
            state_words = encode_seats_repr(cur_codec, active_mask);
            monitor.step(ClockMonitorEvent::ClockTick {
                sample: ClockSample {
                    epoch,
                    tick: logical_tick,
                },
                env_ok: true,
            });
            if active_mask != ref_mask {
                return Err(format!(
                    "progress handler state mismatch at req {accepted_requests}: {active_mask:#x} != {ref_mask:#x}"
                ));
            }
            completed_requests += 1;
            requests_since_last_switch += 1;
        }
        // Proposal arrives: enforce minimum service dwell window so adversarial stream of
        // improvements cannot starve accepted foreground requests!
        if requests_since_last_switch < min_dwell_requests {
            dwell_deferred += 1;
            continue;
        }
        let next_codec = if cur_codec == BuiltinReprCodec::Bitset64 {
            BuiltinReprCodec::SortedSet64
        } else {
            BuiltinReprCodec::Bitset64
        };
        let next_dst_len = if next_codec == BuiltinReprCodec::SortedSet64 {
            65
        } else {
            3
        };
        let t0 = Instant::now();
        let desc = CutDescriptor {
            old_realization: digest_tag(&format!("prog:r{epoch}")),
            new_realization: digest_tag(&format!("prog:r{}", epoch + 1)),
            old_root: digest_tag(&format!("prog:root{epoch}")),
            new_root: digest_tag(&format!("prog:root{}", epoch + 1)),
            cut_class: CutClass::ReprChanging,
            transfer_mode: TransferMode::Canonical,
            schema_digest: schema,
            public_snapshot_digest: digest_tag(&format!("prog:snap{p}:{ref_mask:016x}")),
            owner_epoch: epoch,
            owner_seq: completed_requests,
            owner_fenced: true,
            pending_calls: 0,
            pending_outbox: 0,
            obligations_digest: Digest::from_bytes([0u8; 32]),
            obligation_kinds: vec![],
            remaining_deadline_ticks: None,
            clock_entropy_policy_digest: digest_tag("prog:clk"),
            secret_blob_hash: None,
        };
        let pol = CutValidationPolicy {
            known_schema_digests: vec![schema],
            required_obligation_kinds: vec![],
            min_owner_epoch: epoch,
            allow_pending_drain: false,
            max_drain_steps: 0,
            min_remaining_deadline_ticks: 1,
            secret_canaries: vec![CANARY_A, CANARY_B],
        };
        let rec = validate_cut_descriptor(&desc, &pol);
        if rec.decision != HandoffDecision::Eligible {
            return Err(format!(
                "progress switch {p} unexpectedly refused: {:?}",
                rec.decision
            ));
        }
        // Perform real cross-representation canonical handoff during the switch window.
        let canon_fields = cur_codec.export_public(&state_words)?;
        let cp = CanonicalCheckpoint::build(
            bid,
            desc.old_realization,
            "rv64im".into(),
            cur_codec.as_str().into(),
            schema_fields.clone(),
            canon_fields,
            epoch,
            completed_requests,
            vec![],
            SecretHandoffMeta::default(),
        )?;
        state_words = next_codec.import_public(&cp.canonical_state, next_dst_len)?;
        cur_codec = next_codec;
        if authorized_switches.is_multiple_of(10) {
            let meta = ReplacementMeta {
                format: wrela_serve_core::REPLACEMENT_META_FORMAT.into(),
                behavior_id: bid,
                active_receipt_id: desc.new_realization,
                active_target: "rv64im".into(),
                active_repr: cur_codec.as_str().into(),
                epoch: epoch + 1,
                sequence_num: completed_requests,
            };
            atomic_write_private(
                &dir.join("prog.swap.meta"),
                meta.to_json().to_canonical_string().as_bytes(),
            )?;
        }
        let gap_us = t0.elapsed().as_micros() as u64;
        if gap_us > max_service_gap_us {
            max_service_gap_us = gap_us;
        }
        authorized_switches += 1;
        epoch += 1;
        requests_since_last_switch = 0;
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(JsonValue::object(vec![
        ("proposals_received", JsonValue::Uint(100)),
        ("min_dwell_requests", JsonValue::Uint(min_dwell_requests)),
        ("accepted_requests", JsonValue::Uint(accepted_requests)),
        ("completed_requests", JsonValue::Uint(completed_requests)),
        ("authorized_switches", JsonValue::Uint(authorized_switches)),
        ("dwell_deferred_proposals", JsonValue::Uint(dwell_deferred)),
        (
            "final_seat_popcount",
            JsonValue::Uint(u64::from(ref_mask.count_ones())),
        ),
        ("max_service_gap_us", JsonValue::Uint(max_service_gap_us)),
        ("progress_bound_us", JsonValue::Uint(progress_bound_us)),
        (
            "progress_preserved",
            JsonValue::Bool(
                accepted_requests == completed_requests && max_service_gap_us <= progress_bound_us,
            ),
        ),
    ]))
}

// ---------------------------------------------------------------------------
// 7. Arbitrary Cut Batch Evaluator (`eval-cuts`) for Python Self-Tests & F4 Hook
// ---------------------------------------------------------------------------

fn run_eval_cuts_stdin() -> Result<JsonValue, String> {
    let mut buf = String::new();
    io::stdin()
        .read_to_string(&mut buf)
        .map_err(|e| format!("read stdin: {e}"))?;
    let arr = parse_json(&buf).map_err(|e| format!("parse stdin JSON: {e}"))?;
    let items = arr
        .as_array()
        .ok_or("eval-cuts stdin must be a JSON array")?;
    let mut results = Vec::with_capacity(items.len());
    for item in items {
        let id = item.req_str("id")?.to_string();
        let canaries: Vec<u64> = item
            .req_array("canaries")?
            .iter()
            .map(|x| x.as_u64().ok_or_else(|| "canary must be u64".to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        let pol = parse_policy_json(item.req_object("policy")?, &canaries)?;
        let t0 = Instant::now();
        let parsed = CutDescriptor::from_json(item.req_object("descriptor")?);
        let res_obj = match parsed {
            Err(parse_err) => JsonValue::object(vec![
                ("id", JsonValue::Str(id)),
                ("parsed_ok", JsonValue::Bool(false)),
                ("status", JsonValue::from("parse_rejected")),
                ("reason", JsonValue::Str(parse_err)),
                (
                    "elapsed_us",
                    JsonValue::Uint(t0.elapsed().as_micros() as u64),
                ),
            ]),
            Ok(desc) => {
                let rec = validate_cut_descriptor(&desc, &pol);
                let elapsed_us = t0.elapsed().as_micros() as u64;
                let rec_str = std::str::from_utf8(&rec.to_canonical_bytes())
                    .map_err(|_| "non-UTF8 rec")?
                    .to_string();
                let roundtrip_ok =
                    HandoffDecisionRecord::parse_verified(&rec_str, &canaries).is_ok();
                let (status, max_steps, reason) = decision_status_and_detail(&rec.decision);
                JsonValue::object(vec![
                    ("id", JsonValue::Str(id)),
                    ("parsed_ok", JsonValue::Bool(true)),
                    ("status", JsonValue::from(status)),
                    (
                        "max_steps",
                        max_steps.map_or(JsonValue::Null, |m| JsonValue::Uint(u64::from(m))),
                    ),
                    ("reason", reason.map_or(JsonValue::Null, JsonValue::from)),
                    ("cut_digest", JsonValue::Str(rec.cut_digest.to_hex())),
                    ("record_digest", JsonValue::Str(rec.record_digest.to_hex())),
                    ("roundtrip_ok", JsonValue::Bool(roundtrip_ok)),
                    ("elapsed_us", JsonValue::Uint(elapsed_us)),
                ])
            }
        };
        results.push(res_obj);
    }
    Ok(JsonValue::Array(results))
}

// ---------------------------------------------------------------------------
// CLI Entrypoint
// ---------------------------------------------------------------------------

fn run(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "usage: wrela-au-p5-driver <h1-parity|eval-cuts|run-live-sweep> [options]".into(),
        );
    }
    match args[0].as_str() {
        "h1-parity" => {
            let mut fixture = PathBuf::from("cas_seed/handoff/h1_cuts.json");
            let mut i = 1;
            while i < args.len() {
                if args[i] == "--fixture" {
                    fixture = PathBuf::from(args.get(i + 1).ok_or("--fixture requires path")?);
                    i += 2;
                } else {
                    return Err(format!("unknown flag '{}'", args[i]));
                }
            }
            let (h1, matrix) = run_h1_parity_and_matrix(&fixture)?;
            let out = JsonValue::object(vec![("h1_parity", h1), ("cut_mode_matrix", matrix)]);
            println!("{}", out.to_pretty_string());
            Ok(())
        }
        "eval-cuts" => {
            let out = run_eval_cuts_stdin()?;
            println!("{}", out.to_pretty_string());
            Ok(())
        }
        "run-live-sweep" => {
            let mut repo_root = env::current_dir().map_err(|e| e.to_string())?;
            let mut work_dir = repo_root.join(".scratch/p5_driver_live");
            let mut seed = 2026_0505u64;
            let mut transitions = 1200usize;
            let mut pause_bound_us = 35_000u64; // 35.0 ms interactive durable pause bound
            let mut progress_bound_us = 50_000u64; // 50.0 ms max service gap
            let mut max_catchup_rounds = 4usize;
            let mut catchup_drain_budget_bytes_per_tick = 16_384u64; // 16 KiB/tick catch-up drain budget
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--repo-root" => {
                        repo_root = PathBuf::from(args.get(i + 1).ok_or("--repo-root")?);
                        i += 2;
                    }
                    "--work-dir" => {
                        work_dir = PathBuf::from(args.get(i + 1).ok_or("--work-dir")?);
                        i += 2;
                    }
                    "--seed" => {
                        seed = args
                            .get(i + 1)
                            .ok_or("--seed")?
                            .parse()
                            .map_err(|e| format!("bad --seed: {e}"))?;
                        i += 2;
                    }
                    "--transitions" => {
                        transitions = args
                            .get(i + 1)
                            .ok_or("--transitions")?
                            .parse()
                            .map_err(|e| format!("bad --transitions: {e}"))?;
                        i += 2;
                    }
                    "--pause-bound-us" => {
                        pause_bound_us = args
                            .get(i + 1)
                            .ok_or("--pause-bound-us")?
                            .parse()
                            .map_err(|e| format!("bad --pause-bound-us: {e}"))?;
                        i += 2;
                    }
                    "--progress-bound-us" => {
                        progress_bound_us = args
                            .get(i + 1)
                            .ok_or("--progress-bound-us")?
                            .parse()
                            .map_err(|e| format!("bad --progress-bound-us: {e}"))?;
                        i += 2;
                    }
                    "--max-catchup-rounds" => {
                        max_catchup_rounds = args
                            .get(i + 1)
                            .ok_or("--max-catchup-rounds")?
                            .parse()
                            .map_err(|e| format!("bad --max-catchup-rounds: {e}"))?;
                        i += 2;
                    }
                    "--catchup-drain-budget-bytes" => {
                        catchup_drain_budget_bytes_per_tick = args
                            .get(i + 1)
                            .ok_or("--catchup-drain-budget-bytes")?
                            .parse()
                            .map_err(|e| format!("bad --catchup-drain-budget-bytes: {e}"))?;
                        i += 2;
                    }
                    other => return Err(format!("unknown flag '{other}'")),
                }
            }
            if work_dir.exists() {
                let _ = fs::remove_dir_all(&work_dir);
            }
            fs::create_dir_all(&work_dir).map_err(|e| e.to_string())?;
            let t_all = Instant::now();

            let (h1_parity, cut_mode_matrix) =
                run_h1_parity_and_matrix(&repo_root.join("cas_seed/handoff/h1_cuts.json"))?;
            let live_cross_target = run_live_sandboxed_cross_target(&repo_root, &work_dir)?;
            let w1 = run_witness_stateless(&work_dir, seed, transitions)?;
            let w2 = run_witness_stateful_collection(&work_dir, seed, transitions)?;
            let w3 = run_witness_durable_payment_lease(&work_dir, seed, transitions)?;
            let (scaling_state_size, scaling_dirty_rate) = run_state_size_and_dirty_rate_scaling(
                &work_dir,
                pause_bound_us,
                max_catchup_rounds,
                catchup_drain_budget_bytes_per_tick,
            )?;

            // All 8 deterministic interruption boundaries across all 3 witnesses (24 live tests).
            let int_root = work_dir.join("interruption_tests");
            let int_cas_dir = int_root.join("cas");
            fs::create_dir_all(&int_cas_dir).map_err(|e| e.to_string())?;
            let cas = CasStore::new(int_cas_dir);
            let kid = core_kernel_identity_digest(&repo_root).map_err(|e| e.to_string())?;
            let mut int_rows = Vec::with_capacity(24);
            for witness in [
                "stateless_transform",
                "stateful_collection",
                "durable_payment_lease",
            ] {
                for boundary in INTERRUPTION_BOUNDARIES {
                    int_rows.push(test_interruption_boundary(
                        &repo_root, &int_root, &cas, kid, witness, boundary,
                    )?);
                }
            }

            let progress_stress = run_progress_stress(&work_dir, progress_bound_us)?;
            let _ = fs::remove_dir_all(&work_dir);

            let out = JsonValue::object(vec![
                ("driver", JsonValue::from("wrela-au-p5-driver")),
                ("core_kernel_id", JsonValue::Str(kid.to_hex())),
                ("seed", JsonValue::Uint(seed)),
                (
                    "transitions_per_witness",
                    JsonValue::Uint(transitions as u64),
                ),
                (
                    "total_seeded_transitions",
                    JsonValue::Uint((transitions * 3) as u64),
                ),
                (
                    "total_wall_us",
                    JsonValue::Uint(t_all.elapsed().as_micros() as u64),
                ),
                ("h1_parity", h1_parity),
                ("cut_mode_matrix", cut_mode_matrix),
                ("live_sandboxed_cross_target", live_cross_target),
                (
                    "witnesses",
                    JsonValue::object(vec![
                        ("stateless_transform", w1),
                        ("stateful_collection", w2),
                        ("durable_payment_lease", w3),
                    ]),
                ),
                ("scaling_state_size", scaling_state_size),
                ("scaling_dirty_rate", scaling_dirty_rate),
                ("interruption_boundaries", JsonValue::Array(int_rows)),
                ("progress_stress", progress_stress),
            ]);
            println!("{}", out.to_pretty_string());
            Ok(())
        }
        other => Err(format!("unknown subcommand '{other}'")),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}
