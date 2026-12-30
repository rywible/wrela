#![forbid(unsafe_code)]

//! Live 3-regime service tests, handoff window splitting, deterministic drift checks,
//! portable `ProfileSnapshot` parity, and adversarial privacy/canary tests for `AU-M2`
//! (`tooling/wrela-sidecars/src/mining/profile_observer.rs`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    ExecutionPlanDescriptor, ExecutionPlanId, HeadSlot, InstallRecord, MapElitesArchive,
    ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor, TargetId, atomic_write,
    classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{
    BehaviorId as AdmitBehaviorId, DeployId as AdmitDeployId, Digest as AdmitDigest, sha256,
};
use wrela_serve_core::{
    CapabilityManifest, CheckpointFieldDurability, CheckpointFieldSchema, EffectDesc, EventOutcome,
    HandlerDesc, MachineRuntimeMeta, PUBLIC_OUT_BASE, SECRET_STATE_BASE, SecretMask,
    ServeCoreConfig, ServeCoreRuntime, SidecarEventFrame, SidecarFrame, SidecarSink,
};
use wrela_sidecars::mining::profile_observer::{
    AllowedFeature, CapacitySource, DEFAULT_DRIFT_THRESHOLD_PPM, DerivedFeatureRequest,
    DriftReport, ExportSurface, FeatureAuthGate, FeatureReleaseRule, FreshnessAssessment,
    NonBlockingProfileRing, PPM_SCALE, PROFILE_SCHEMA_KIND, PROFILE_SCHEMA_VERSION,
    ProfileDestination, ProfileError, ProfileObserver, ProfileOptInPolicy, ProfilePin,
    ProfilePurpose, ProfileWindowRecord, PublicDecisionKind, PublicObservationSample,
    PublicOccupancyFieldSpec, PublicSizeFieldSpec, SecretCanaryScanner, WindowCloseReason,
    WorkerProfileSnapshot, WorkerProfileVisibility, bucket_family_name, compute_occupancy_ppm,
    cost_alu_bucket_key, delta_bucket_key, exact_integer_l1_tv_ppm, exact_integer_l1_tv_ppm_u128,
    latency_us_bucket_key, occupancy_bucket_key, size_bucket_key,
};
use wrela_spec::{canonical::check_canonical_bytes, check_bytes};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);
const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tooling/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_au_m2_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

// ---------------------------------------------------------------------------
// Minimal RV64I encoders for extended PUBLIC_OUT_BASE / SECRET_STATE_BASE fixture
// ---------------------------------------------------------------------------

const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((rd & 0x1f) << 7)
        | 0x03
}
const fn enc_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
    let u = (imm12 as u32) & 0x0fff;
    ((u >> 5) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((u & 0x1f) << 7)
        | 0x23
}
const fn enc_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}
const RET: u32 = 0x0000_8067;

// ---------------------------------------------------------------------------
// Real CAS Admission Helper for Live ServeCoreRuntime Fixtures
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn admit_rv64_bin_to_cas(
    cas: &CasStore,
    behavior_id: AdmitBehaviorId,
    deploy_id: AdmitDeployId,
    spec_bytes: &[u8],
    bin_bytes: &[u8],
    max_effects: u64,
    cost_bound: CostBound,
    kid: CoreKernelId,
) -> (AdmitDigest, TargetId, ExecutionPlanId) {
    assert_eq!(bin_bytes.len() % 4, 0, "RV64 bin must be 4-byte aligned");
    let words: Vec<u32> = bin_bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&c| u32::from_le_bytes(c))
        .collect();
    let target_desc = TargetDescriptor::rv64im_default();
    let target_id = target_desc.target_id();
    let artifact_digest = sha256(bin_bytes);
    let plan_id =
        ExecutionPlanDescriptor::serial_for_target(&target_desc, artifact_digest, max_effects)
            .execution_plan_id();
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(behavior_id),
            Some(deploy_id),
            target_desc,
            artifact_digest,
            bin_bytes.len() as u64,
            max_effects,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".to_string(),
            true,
            Some(sha256(spec_bytes)),
            None,
            None,
            None,
            Vec::new(),
            cost_bound,
            1,
            64,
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
    let write_obj = |b: &[u8]| {
        let d = sha256(b);
        atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let write_head = |slot: &HeadSlot, target: AdmitDigest, reason: &str| {
        let rec = InstallRecord {
            schema_version: 1,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest: target,
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: reason.into(),
        };
        let rd = write_obj(&rec.to_json().to_canonical_string().into_bytes());
        atomic_write(
            &cas.head_path(slot),
            ChecksummedHead::new(&slot.canonical_slot_key(), rd)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();
    };
    write_obj(bin_bytes);
    write_obj(spec_bytes);
    write_obj(&receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let mut arch = MapElitesArchive::new();
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    write_head(&HeadSlot::Archive(behavior_id), ab, "au-m2 fixture archive");

    let mut idx = wrela_admit::cas::CandidateIndex::new(behavior_id);
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_obj(&idx.to_json().to_canonical_string().into_bytes());
    write_head(
        &HeadSlot::Candidates(behavior_id),
        ib,
        "au-m2 fixture candidates",
    );
    (receipt.receipt_id, target_id, plan_id)
}

/// Build `MachineRuntimeMeta` for the real repository `specs/machines/seats_bitset.wrela`.
fn load_seats_bitset_fixture(
    cas: &CasStore,
    kid: CoreKernelId,
) -> (
    MachineRuntimeMeta,
    CapabilityManifest,
    AdmitDigest,
    TargetId,
    ExecutionPlanId,
    AdmitBehaviorId,
) {
    let root = repo_root();
    let spec_bytes = fs::read(root.join("specs/machines/seats_bitset.wrela")).unwrap();
    let checked = check_canonical_bytes(&spec_bytes, DEFAULTS, &[]).unwrap();
    let bid = AdmitBehaviorId::new(AdmitDigest::from_bytes(
        *checked.behavior_id.digest().as_bytes(),
    ));
    let did = AdmitDeployId::new(AdmitDigest::from_bytes(
        *checked.deploy_id.digest().as_bytes(),
    ));
    let bin_bytes = fs::read(root.join("cas_seed/corpus_core/bins/seats.bin")).unwrap();

    let (receipt_id, target_id, plan_id) = admit_rv64_bin_to_cas(
        cas,
        bid,
        did,
        &spec_bytes,
        &bin_bytes,
        1,
        CostBound::from_linear(0, 204, 0, 10, 0, 134, 0, 0),
        kid,
    );

    let meta = MachineRuntimeMeta {
        spec_name: "seats".to_string(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 3,
        durable_word_indices: vec![0, 1, 2],
        default_init_words: vec![0, 0, 64],
        abi_secret_indices: Vec::new(),
        secret_mask: SecretMask::new(),
        handlers: vec![
            HandlerDesc {
                cmd_id: 0,
                name: "reserve".to_string(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 1,
                name: "release".to_string(),
                arg_count: 1,
            },
        ],
        effects: vec![
            EffectDesc {
                tag: 0,
                name: "seat_reserved".to_string(),
                arity: 1,
            },
            EffectDesc {
                tag: 1,
                name: "seat_released".to_string(),
                arity: 1,
            },
        ],
        max_effects: 1,
        allow_zkr: false,
        canonical_handler_abi: true,
        schema_fields: Some(vec![
            CheckpointFieldSchema {
                name: "taken".into(),
                ty: "U64".into(),
                word_count: 1,
                durability: CheckpointFieldDurability::Durable,
            },
            CheckpointFieldSchema {
                name: "count".into(),
                ty: "U64".into(),
                word_count: 1,
                durability: CheckpointFieldDurability::Durable,
            },
            CheckpointFieldSchema {
                name: "cap".into(),
                ty: "U64".into(),
                word_count: 1,
                durability: CheckpointFieldDurability::Durable,
            },
        ]),
    };

    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["seat_reserved","seat_released"]}"#).unwrap(),
    )
    .unwrap();

    (meta, manifest, receipt_id, target_id, plan_id, bid)
}

/// Build `MachineRuntimeMeta` for the real repository `specs/machines/secret_auction.wrela`
/// backed by `cas_seed/corpus_streams_auction/bins/secret_auction.bin`.
fn load_secret_auction_fixture(
    cas: &CasStore,
    kid: CoreKernelId,
) -> (
    MachineRuntimeMeta,
    CapabilityManifest,
    AdmitDigest,
    TargetId,
    ExecutionPlanId,
) {
    let root = repo_root();
    let spec_bytes = fs::read(root.join("specs/machines/secret_auction.wrela")).unwrap();
    let checked = check_canonical_bytes(&spec_bytes, DEFAULTS, &[]).unwrap();
    let bid = AdmitBehaviorId::new(AdmitDigest::from_bytes(
        *checked.behavior_id.digest().as_bytes(),
    ));
    let did = AdmitDeployId::new(AdmitDigest::from_bytes(
        *checked.deploy_id.digest().as_bytes(),
    ));
    let bin_bytes =
        fs::read(root.join("cas_seed/corpus_streams_auction/bins/secret_auction.bin")).unwrap();

    let (receipt_id, target_id, plan_id) = admit_rv64_bin_to_cas(
        cas,
        bid,
        did,
        &spec_bytes,
        &bin_bytes,
        1,
        CostBound::from_linear(0, 40, 0, 20, 0, 6, 0, 0),
        kid,
    );

    // Mask bid0..bid3 (words 4..=7) AND submit_bid arg 1 (`secret_bid`) as strictly secret!
    let mut secret_mask = SecretMask::new();
    for idx in 4..8 {
        secret_mask.word_indices.insert(idx);
    }
    secret_mask.handler_args.insert((1, 1));
    secret_mask
        .handler_name_args
        .insert(("submit_bid".to_string(), 1));

    let meta = MachineRuntimeMeta {
        spec_name: "secret_auction".to_string(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 8,
        durable_word_indices: vec![0, 1, 2, 3, 4, 5, 6, 7],
        default_init_words: vec![0, 0, 0, 0, 0, 0, 0, 0],
        // `secret_auction.bin` uses standard OUT_BASE; ServeCoreRuntime still isolates
        // `secret_mask.word_indices` into 0600 `OpaqueSecretBlob` and redacts SidecarFrames!
        abi_secret_indices: Vec::new(),
        secret_mask,
        handlers: vec![
            HandlerDesc {
                cmd_id: 0,
                name: "open".to_string(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 1,
                name: "submit_bid".to_string(),
                arg_count: 2,
            },
            HandlerDesc {
                cmd_id: 2,
                name: "close".to_string(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 3,
                name: "reveal_winner".to_string(),
                arg_count: 0,
            },
        ],
        effects: vec![
            EffectDesc {
                tag: 0,
                name: "auction_opened".to_string(),
                arity: 1,
            },
            EffectDesc {
                tag: 1,
                name: "bid_recorded".to_string(),
                arity: 2,
            },
            EffectDesc {
                tag: 2,
                name: "auction_closed".to_string(),
                arity: 2,
            },
            EffectDesc {
                tag: 3,
                name: "winner_revealed".to_string(),
                arity: 2,
            },
        ],
        max_effects: 1,
        allow_zkr: false,
        canonical_handler_abi: true,
        schema_fields: None,
    };

    let manifest = CapabilityManifest::from_json(
        &parse_json(
            r#"{"allowed_effects":["auction_opened","bid_recorded","auction_closed","winner_revealed"]}"#,
        )
        .unwrap(),
    )
    .unwrap();

    (meta, manifest, receipt_id, target_id, plan_id)
}

/// Captures raw `SidecarEventFrame`s emitted by `ServeCoreRuntime` for independent reference checking.
struct RecordingSink {
    events: Arc<Mutex<Vec<SidecarEventFrame>>>,
    emitted: u64,
}

impl RecordingSink {
    fn new(events: Arc<Mutex<Vec<SidecarEventFrame>>>) -> Self {
        Self { events, emitted: 0 }
    }
}

impl SidecarSink for RecordingSink {
    fn try_emit(&mut self, frame: &SidecarFrame) -> bool {
        if let SidecarFrame::Event(ev) = frame {
            self.events.lock().unwrap().push((**ev).clone());
        }
        self.emitted += 1;
        true
    }
    fn emitted_count(&self) -> u64 {
        self.emitted
    }
    fn dropped_count(&self) -> u64 {
        0
    }
}

/// Independent reference bucket calculator (does NOT call `ProfileObserver` accumulation logic).
fn independent_reference_buckets(
    events: &[SidecarEventFrame],
    min_cohort_size: u64,
    static_cost_alu: u64,
    include_wall_latency: bool,
) -> (BTreeMap<String, u64>, u64) {
    let mut raw: BTreeMap<String, u64> = BTreeMap::new();
    let mut prev_handler: Option<String> = None;

    for ev in events {
        // 1. Public size bucket from public `count` word (index 1).
        let count_word = ev.public_post_state[1];
        *raw.entry(size_bucket_key(count_word).to_string())
            .or_insert(0) += 1;

        // 2. Handler & decision frequencies.
        *raw.entry(format!("handler:{}", ev.handler_name))
            .or_insert(0) += 1;
        let dec = match ev.decision.as_str() {
            "ok" | "accepted" => "ok",
            "capability_denied" => "capability_denied",
            _ => "reject",
        };
        *raw.entry(format!("decision:{dec}")).or_insert(0) += 1;

        // 3. Occupancy bucket from public `(count=word 1, cap=word 2)`.
        let cap_word = ev.public_post_state[2];
        if let Some(ppm) = compute_occupancy_ppm(count_word, cap_word) {
            *raw.entry(occupancy_bucket_key(ppm).to_string())
                .or_insert(0) += 1;
        }

        // 4. Public delta bucket (number of changed non-secret state words).
        let mut changed = 0u64;
        for i in 0..ev.public_post_state.len() {
            if !ev.redacted_word_indices.contains(&i)
                && ev.public_pre_state[i] != ev.public_post_state[i]
            {
                changed += 1;
            }
        }
        *raw.entry(delta_bucket_key(changed).to_string())
            .or_insert(0) += 1;

        // 5. Allowed op-sequence bigrams.
        if let Some(ref prev) = prev_handler {
            *raw.entry(format!("opseq:{prev}:{}", ev.handler_name))
                .or_insert(0) += 1;
        }
        prev_handler = Some(ev.handler_name.clone());

        // 6. Aggregate cost + latency.
        *raw.entry(cost_alu_bucket_key(static_cost_alu).to_string())
            .or_insert(0) += 1;
        if include_wall_latency {
            let lat = if ev.total_latency_us > 0 {
                ev.total_latency_us
            } else {
                ev.primary_exec_us
            };
            *raw.entry(latency_us_bucket_key(lat).to_string())
                .or_insert(0) += 1;
        }
    }

    let accepted = events.len() as u64;
    let total_transitions = accepted.saturating_sub(1);
    let mut by_fam: BTreeMap<&'static str, BTreeMap<String, u64>> = BTreeMap::new();
    for (k, v) in raw {
        let fam = bucket_family_name(&k).expect("known family");
        by_fam.entry(fam).or_default().insert(k, v);
    }

    let mut kept = BTreeMap::new();
    let mut suppressed = 0u64;

    let suppress_fam = |fam_map: &BTreeMap<String, u64>,
                        fam_total: u64,
                        keep_pred: &dyn Fn(&str) -> bool|
     -> (BTreeMap<String, u64>, u64) {
        let mut fam_kept = BTreeMap::new();
        let mut fam_sup = 0u64;
        for (k, &v) in fam_map {
            if v >= min_cohort_size && keep_pred(k) {
                fam_kept.insert(k.clone(), v);
            } else {
                fam_sup += 1;
            }
        }
        loop {
            let sum: u64 = fam_kept.values().copied().sum();
            let residual = fam_total.saturating_sub(sum);
            if residual == 0 || residual >= min_cohort_size || fam_kept.is_empty() {
                break;
            }
            let victim = fam_kept
                .iter()
                .min_by(|(k1, v1), (k2, v2)| v1.cmp(v2).then_with(|| k1.cmp(k2)))
                .map(|(k, _)| k.clone())
                .unwrap();
            fam_kept.remove(&victim);
            fam_sup += 1;
        }
        (fam_kept, fam_sup)
    };

    let mut kept_handlers = BTreeSet::new();
    if let Some(hm) = by_fam.get("handler") {
        let (kh, sh) = suppress_fam(hm, accepted, &|_| true);
        suppressed += sh;
        for (k, v) in kh {
            if let Some(h) = k.strip_prefix("handler:") {
                kept_handlers.insert(h.to_string());
            }
            kept.insert(k, v);
        }
    }
    if let Some(om) = by_fam.get("opseq") {
        let (ko, so) = suppress_fam(om, total_transitions, &|k| {
            k.strip_prefix("opseq:")
                .and_then(|r| r.split_once(':'))
                .is_some_and(|(h1, h2)| kept_handlers.contains(h1) && kept_handlers.contains(h2))
        });
        suppressed += so;
        kept.extend(ko);
    }
    for fam in ["size", "decision", "occ", "delta", "cost_alu", "lat_us"] {
        if let Some(fm) = by_fam.get(fam) {
            let (kf, sf) = suppress_fam(fm, accepted, &|_| true);
            suppressed += sf;
            kept.extend(kf);
        }
    }
    (kept, suppressed)
}

fn make_serve_core_config(
    state_file: Option<PathBuf>,
    receipt_id: AdmitDigest,
    target_id: TargetId,
    plan_id: ExecutionPlanId,
) -> ServeCoreConfig {
    ServeCoreConfig {
        state_file,
        init_state: None,
        out_log: None,
        secret_base_fallback: None,
        allow_budget_mismatch: false,
        receipt_id: Some(receipt_id),
        target_name: Some("rv64im".into()),
        target_id: Some(target_id),
        memory_mode: Some("private".into()),
        execution_plan_id: Some(plan_id),
        repo_root: None,
        host_capabilities: None,
        wasm_policy: Default::default(),
        workers: Default::default(),
    }
}

fn make_seats_policy(profile_dir: PathBuf, min_cohort_size: u64) -> ProfileOptInPolicy {
    let mut allowed_features = BTreeSet::new();
    let mut release_rules = BTreeMap::new();
    for feat in AllowedFeature::ALL {
        allowed_features.insert(feat);
        let rule = if feat == AllowedFeature::AggregateCostLatency {
            FeatureReleaseRule::public_cost_and_latency(
                format!("rule_{}", feat.as_str()),
                min_cohort_size,
            )
        } else {
            FeatureReleaseRule::public_coarse(format!("rule_{}", feat.as_str()), min_cohort_size)
        };
        release_rules.insert(feat, rule);
    }
    let mut allowed_handlers = BTreeSet::new();
    allowed_handlers.insert("reserve".to_string());
    allowed_handlers.insert("release".to_string());

    ProfileOptInPolicy {
        enabled: true,
        service_id: "seats-booking-svc".to_string(),
        owner_id: "platform-team".to_string(),
        purpose: ProfilePurpose::LocalSearchGuidance,
        allowed_features,
        release_rules,
        min_cohort_size,
        retention_secs: 3600,
        max_staleness_secs: 600,
        destination: ProfileDestination::LocalDirectory(profile_dir),
        ring_capacity: 256,
        drift_threshold_ppm: DEFAULT_DRIFT_THRESHOLD_PPM,
        min_samples_for_drift: 10,
        public_occupancy_spec: Some(PublicOccupancyFieldSpec {
            count_word_index: 1,
            capacity_source: CapacitySource::WordIndex(2),
        }),
        public_size_spec: PublicSizeFieldSpec::PublicStateWordIndex(1),
        allowed_handlers,
        clear_private_derivatives: false,
    }
}

// ===========================================================================
// TEST 1: Live 3-Regime `seats_bitset` Service + Independent Reference +
//         Drift Detection + Handoff Window Split + Unchanged BehaviorId
// ===========================================================================

#[test]
fn live_three_regime_seats_bitset_service_exact_reference_drift_and_handoff_split() {
    let dir = temp_dir("three_regime_seats");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(cas_root.clone());
    let profile_dir = dir.join("profiles");
    let kid = CoreKernelId::new(sha256(b"au_m2_three_regime_kid"));

    let (meta, manifest, receipt_id, target_id, plan_id, bid) =
        load_seats_bitset_fixture(&cas, kid);
    let expected_seats_bid_hex = "cd40097a2c7c90cb39940def93e0a2936b4bf1eb3fa35e15945b57265ceb3979";
    assert_eq!(
        bid.to_hex(),
        expected_seats_bid_hex,
        "seats_bitset BehaviorId must match pinned G4 canonical BehaviorId"
    );

    let policy = make_seats_policy(profile_dir.clone(), 5);
    let pin_v1 = ProfilePin {
        service_id: "seats-booking-svc".to_string(),
        activation_id: "act-seats-v1".to_string(),
        behavior_id: bid,
        realization_id: receipt_id,
        target_id,
        plan_id,
        host_class: "x86_64-linux-rv64".to_string(),
    };
    let mut observer = ProfileObserver::new(
        policy.clone(),
        pin_v1.clone(),
        SecretMask::new(),
        Some(cas_root.clone()),
        1_700_000_000,
    )
    .expect("valid seats opt-in policy");

    let clock = Arc::new(AtomicU64::new(1_700_000_010));
    let sidecar_sink = observer
        .make_sidecar_sink(204)
        .with_clock_handle(Arc::clone(&clock));
    let pin_handle = sidecar_sink.pin_handle();
    let recorded_events = Arc::new(Mutex::new(Vec::<SidecarEventFrame>::new()));

    let mut rt = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        make_serve_core_config(
            Some(dir.join("seats_state.json")),
            receipt_id,
            target_id,
            plan_id,
        ),
    )
    .expect("load real admitted seats_bitset ServeCoreRuntime");

    let static_cost_alu = rt.representative_cost().alu;
    rt.add_sidecar_sink(Box::new(sidecar_sink));
    rt.add_sidecar_sink(Box::new(RecordingSink::new(Arc::clone(&recorded_events))));
    rt.emit_run_start();

    // --- REGIME 1: Small-request / low-occupancy balanced workload (20 events) ---
    for _ in 0..10 {
        let r = rt
            .process_event(&parse_json(r#"{"handler":"reserve","args":[]}"#).unwrap())
            .unwrap();
        assert!(matches!(r, EventOutcome::Accepted { reply: 0, .. }));
        let rel = rt
            .process_event(&parse_json(r#"{"handler":"release","args":[0]}"#).unwrap())
            .unwrap();
        assert!(matches!(rel, EventOutcome::Accepted { reply: 0, .. }));
    }
    let reg1_events: Vec<SidecarEventFrame> = recorded_events.lock().unwrap().drain(..).collect();
    assert_eq!(reg1_events.len(), 20);
    let (art1_opt, drift1_opt) = observer
        .seal_window(1_700_000_020, WindowCloseReason::ScheduledRollover)
        .unwrap();
    let art1 = art1_opt.expect("regime 1 artifact");
    assert!(drift1_opt.is_none(), "first window has no prior baseline");
    assert_eq!(art1.window.profile_revision, 1);
    assert_eq!(art1.window.accepted_samples, 20);
    assert_eq!(art1.window.dropped_samples, 0);

    let (ref1_buckets, ref1_suppressed) =
        independent_reference_buckets(&reg1_events, 5, static_cost_alu, true);
    assert_eq!(
        art1.window.public_buckets, ref1_buckets,
        "Regime 1 buckets MUST match independent exact reference calculation"
    );
    assert_eq!(art1.window.suppressed_cohort_buckets, ref1_suppressed);
    assert_eq!(art1.window.public_buckets.get("handler:reserve"), Some(&10));
    assert_eq!(art1.window.public_buckets.get("handler:release"), Some(&10));
    assert_eq!(art1.window.public_buckets.get("size:1_4"), Some(&10));
    assert_eq!(art1.window.public_buckets.get("size:0"), Some(&10));
    assert_eq!(
        art1.window.public_buckets.get("opseq:reserve:release"),
        Some(&10)
    );
    assert_eq!(
        art1.window.public_buckets.get("opseq:release:reserve"),
        Some(&9)
    );

    // --- REGIME 2: High-occupancy burst workload (42 consecutive reserves -> 65.6% occupancy) ---
    clock.store(1_700_000_050, Ordering::Release);
    for expected_seat in 0..42u64 {
        let r = rt
            .process_event(&parse_json(r#"{"handler":"reserve","args":[]}"#).unwrap())
            .unwrap();
        assert!(matches!(
            r,
            EventOutcome::Accepted { reply, .. } if reply == expected_seat
        ));
    }
    let reg2_events: Vec<SidecarEventFrame> = recorded_events.lock().unwrap().drain(..).collect();
    assert_eq!(reg2_events.len(), 42);
    let (art2_opt, drift12_opt) = observer
        .seal_window(1_700_000_060, WindowCloseReason::ScheduledRollover)
        .unwrap();
    let art2 = art2_opt.expect("regime 2 artifact");
    let drift12 = drift12_opt.expect("regime 1 -> 2 drift report");
    assert_eq!(art2.window.profile_revision, 2);
    assert_eq!(art2.window.accepted_samples, 42);

    let (ref2_buckets, ref2_suppressed) =
        independent_reference_buckets(&reg2_events, 5, static_cost_alu, true);
    assert_eq!(
        art2.window.public_buckets, ref2_buckets,
        "Regime 2 buckets MUST match independent exact reference calculation"
    );
    assert_eq!(art2.window.suppressed_cohort_buckets, ref2_suppressed);
    assert_eq!(
        art2.window.suppressed_cohort_buckets, 2,
        "Regime 2 MUST suppress both size:1_4 (4<5) and complementarily size:5_16 (12) so residual=16>=5"
    );
    assert!(!art2.window.public_buckets.contains_key("size:1_4"));
    assert!(!art2.window.public_buckets.contains_key("size:5_16"));
    assert_eq!(art2.window.public_buckets.get("handler:reserve"), Some(&42));
    assert_eq!(
        art2.window.public_buckets.get("opseq:reserve:reserve"),
        Some(&41)
    );
    assert_eq!(art2.window.public_buckets.get("size:17_64"), Some(&26));
    assert_eq!(art2.window.public_buckets.get("occ:51_75pct"), Some(&10));
    assert!(
        drift12.drift_detected && drift12.invalidates_ranking,
        "Regime 1 -> 2 shift MUST trigger drift report: {drift12:?}"
    );
    assert!(!drift12.invalidates_proofs);
    assert!(!drift12.changes_behavior_id);
    assert_eq!(drift12.behavior_id, bid);
    assert!(drift12.max_tv_distance_ppm >= DEFAULT_DRIFT_THRESHOLD_PPM);

    // --- REGIME 3: Shifted handler-mix & rejection workload (18 releases + 6 rejected releases) ---
    clock.store(1_700_000_090, Ordering::Release);
    for seat in 0..18u64 {
        let rel = rt
            .process_event(
                &parse_json(&format!(r#"{{"handler":"release","args":[{seat}]}}"#)).unwrap(),
            )
            .unwrap();
        assert!(matches!(rel, EventOutcome::Accepted { reply, .. } if reply == seat));
    }
    // 6 invalid/already-free release rejections (seat 0..5 are already free!).
    for seat in 0..6u64 {
        let rej = rt
            .process_event(
                &parse_json(&format!(r#"{{"handler":"release","args":[{seat}]}}"#)).unwrap(),
            )
            .unwrap();
        assert!(matches!(rej, EventOutcome::Rejected { .. }));
    }
    let reg3_events: Vec<SidecarEventFrame> = recorded_events.lock().unwrap().drain(..).collect();
    assert_eq!(reg3_events.len(), 24);
    let (art3_opt, drift23_opt) = observer
        .seal_window(1_700_000_100, WindowCloseReason::ScheduledRollover)
        .unwrap();
    let art3 = art3_opt.expect("regime 3 artifact");
    let drift23 = drift23_opt.expect("regime 2 -> 3 drift report");
    assert_eq!(art3.window.profile_revision, 3);
    assert_eq!(art3.window.accepted_samples, 24);

    let (ref3_buckets, ref3_suppressed) =
        independent_reference_buckets(&reg3_events, 5, static_cost_alu, true);
    assert_eq!(
        art3.window.public_buckets, ref3_buckets,
        "Regime 3 buckets MUST match independent exact reference calculation"
    );
    assert_eq!(art3.window.suppressed_cohort_buckets, ref3_suppressed);
    assert_eq!(art3.window.public_buckets.get("handler:release"), Some(&24));
    assert_eq!(art3.window.public_buckets.get("decision:ok"), Some(&18));
    assert_eq!(art3.window.public_buckets.get("decision:reject"), Some(&6));
    assert_eq!(art3.window.public_buckets.get("delta:0"), Some(&6));
    assert_eq!(art3.window.public_buckets.get("delta:2_4"), Some(&18));
    assert!(
        drift23.drift_detected && drift23.invalidates_ranking,
        "Regime 2 -> 3 shift MUST trigger drift report: {drift23:?}"
    );
    assert_eq!(
        drift23.per_family_distances["handler"].tv_distance_ppm, PPM_SCALE,
        "100% reserve -> 100% release has exact TV distance = 1_000_000 ppm"
    );
    assert!(!drift23.invalidates_proofs);
    assert!(!drift23.changes_behavior_id);

    // --- HANDOFF BOUNDARY SPLIT: Incumbent (6 reserves) -> Incoming realization v2 (10 releases) ---
    clock.store(1_700_000_130, Ordering::Release);
    for _ in 0..6 {
        let r = rt
            .process_event(&parse_json(r#"{"handler":"reserve","args":[]}"#).unwrap())
            .unwrap();
        assert!(matches!(r, EventOutcome::Accepted { .. }));
    }

    // Flip sink pin to incoming realization v2 and emit 2 early incoming events BEFORE on_handoff
    // to verify strict ring partitioning at handoff boundaries.
    let incoming_realization_id = sha256(b"seats_sorted_set_wasm_realization_v2");
    let incoming_target_desc = TargetDescriptor::wasm_int_default();
    let incoming_target_id = incoming_target_desc.target_id();
    let incoming_plan_id = ExecutionPlanDescriptor::serial_for_target(
        &incoming_target_desc,
        incoming_realization_id,
        1,
    )
    .execution_plan_id();
    let pin_v2 = ProfilePin {
        service_id: "seats-booking-svc".to_string(),
        activation_id: "act-seats-v2".to_string(),
        behavior_id: bid,
        realization_id: incoming_realization_id,
        target_id: incoming_target_id,
        plan_id: incoming_plan_id,
        host_class: "x86_64-linux-wasm".to_string(),
    };
    *pin_handle.lock().unwrap() = pin_v2.clone();

    clock.store(1_700_000_140, Ordering::Release);
    for seat in 18..20u64 {
        let rel = rt
            .process_event(
                &parse_json(&format!(r#"{{"handler":"release","args":[{seat}]}}"#)).unwrap(),
            )
            .unwrap();
        assert!(matches!(rel, EventOutcome::Accepted { .. }));
    }

    let (handoff_incumbent_opt, _) = observer
        .on_handoff(pin_v2.clone(), 1_700_000_145)
        .expect("handoff split must succeed");
    let handoff_incumbent = handoff_incumbent_opt.expect("incumbent handoff artifact");
    assert_eq!(handoff_incumbent.window.profile_revision, 4);
    assert_eq!(handoff_incumbent.window.pin.activation_id, "act-seats-v1");
    assert_eq!(handoff_incumbent.window.pin.realization_id, receipt_id);
    assert_eq!(handoff_incumbent.window.accepted_samples, 6);
    assert_eq!(
        handoff_incumbent
            .window
            .public_buckets
            .get("handler:reserve"),
        Some(&6)
    );
    assert!(
        !handoff_incumbent
            .window
            .public_buckets
            .contains_key("handler:release"),
        "incoming release events MUST NOT contaminate incumbent handoff window"
    );
    assert_eq!(
        handoff_incumbent.window.close_reason,
        WindowCloseReason::HandoffBoundary {
            incoming_activation_id: "act-seats-v2".to_string(),
            incoming_realization_id,
            incoming_target_id,
            incoming_plan_id,
        }
    );

    // Emit 8 more incoming releases (total 10 incoming events on v2) + 1 stale-pin incumbent sample.
    clock.store(1_700_000_150, Ordering::Release);
    for seat in 20..28u64 {
        let rel = rt
            .process_event(
                &parse_json(&format!(r#"{{"handler":"release","args":[{seat}]}}"#)).unwrap(),
            )
            .unwrap();
        assert!(matches!(rel, EventOutcome::Accepted { .. }));
    }
    assert!(observer.try_enqueue_sample(PublicObservationSample {
        observed_unix_secs: 1_700_000_151,
        service_id: "seats-booking-svc".to_string(),
        activation_id: "act-seats-v1".to_string(),
        behavior_id: bid,
        realization_id: receipt_id,
        target_id,
        plan_id,
        host_class: "x86_64-linux-rv64".to_string(),
        handler_name: "reserve".to_string(),
        decision: PublicDecisionKind::Ok,
        public_size_units: 1,
        public_delta_words: 2,
        occupancy_ratio_ppm: Some(15_625),
        static_cost_alu,
        wall_latency_us: None,
    }));

    let (art5_opt, _) = observer
        .seal_window(1_700_000_160, WindowCloseReason::ManualFlush)
        .unwrap();
    let art5 = art5_opt.expect("incoming v2 window artifact");
    assert_eq!(art5.window.profile_revision, 5);
    assert_eq!(art5.window.pin.activation_id, "act-seats-v2");
    assert_eq!(art5.window.pin.realization_id, incoming_realization_id);
    assert_eq!(art5.window.pin.target_id, incoming_target_id);
    assert_eq!(art5.window.accepted_samples, 10);
    assert_eq!(art5.window.mismatched_pin_samples_rejected, 1);
    assert_eq!(art5.window.public_buckets.get("handler:release"), Some(&10));
    assert!(
        !art5.window.public_buckets.contains_key("handler:reserve"),
        "incumbent reserve work MUST NOT be credited to incoming realization v2"
    );
    assert!(
        !art5
            .window
            .public_buckets
            .contains_key("opseq:reserve:release"),
        "cross-handoff op-sequence bigram MUST NOT form across handoff boundary"
    );
    assert_eq!(
        art5.window.public_buckets.get("opseq:release:release"),
        Some(&9)
    );

    // Export WorkerProfileSnapshot (matching AU-O1 ProfileSnapshot JSON schema), Fleet, and Public.
    let worker_snap = observer
        .export_worker_snapshot(&art3.window, 1_700_000_120, None, true)
        .expect("fresh worker snapshot");
    assert_eq!(
        worker_snap.visibility_scope,
        WorkerProfileVisibility::PublicAggregatesOnly
    );
    let snap_json_text = worker_snap.to_json().to_canonical_string();
    let reparsed = WorkerProfileSnapshot::from_json(&parse_json(&snap_json_text).unwrap()).unwrap();
    assert_eq!(reparsed, worker_snap);
    assert_eq!(reparsed.snapshot_digest(), worker_snap.snapshot_digest());

    // When drift invalidates ranking, export_worker_snapshot degrades cleanly to NoProfile.
    let drift_suppressed_snap = observer
        .export_worker_snapshot(&art3.window, 1_700_000_120, Some(&drift23), false)
        .unwrap();
    assert_eq!(
        drift_suppressed_snap.visibility_scope,
        WorkerProfileVisibility::NoProfile
    );
    assert!(drift_suppressed_snap.feature_buckets.is_empty());

    let fleet_exp = observer
        .export_fleet_summary(&art3.window, 1_700_000_120, Some(&drift23))
        .unwrap();
    assert!(fleet_exp.drift_invalidates_ranking);
    assert_eq!(fleet_exp.behavior_id, bid);

    let pub_sum = observer
        .export_public_summary(&art3.window, 1_700_000_120, Some(&drift23))
        .unwrap();
    assert!(pub_sum.drift_detected);
    assert_eq!(pub_sum.behavior_id, bid);

    // Confirm BehaviorId from canonical spec check is 100% unchanged after profiling & drift!
    let spec_bytes_after = fs::read(repo_root().join("specs/machines/seats_bitset.wrela")).unwrap();
    let checked_after = check_canonical_bytes(&spec_bytes_after, DEFAULTS, &[]).unwrap();
    assert_eq!(
        checked_after.behavior_id.to_hex(),
        expected_seats_bid_hex,
        "profiling and drift MUST NEVER change BehaviorId"
    );

    // Confirm all persisted window files are strictly outside .cas/ and parse cleanly.
    let persisted_count = fs::read_dir(&profile_dir).unwrap().count();
    assert_eq!(persisted_count, 5);
    assert!(!cas_root.join("profiles").exists());

    println!(
        "AU_M2_3REGIME_METRICS={}",
        wrela_admit::json::JsonValue::object(vec![
            (
                "behavior_id",
                wrela_admit::json::JsonValue::Str(bid.to_hex())
            ),
            (
                "regime1_buckets",
                wrela_admit::json::JsonValue::Object(
                    art1.window
                        .public_buckets
                        .iter()
                        .map(|(k, &v)| (k.clone(), wrela_admit::json::JsonValue::Uint(v)))
                        .collect(),
                ),
            ),
            (
                "regime2_buckets",
                wrela_admit::json::JsonValue::Object(
                    art2.window
                        .public_buckets
                        .iter()
                        .map(|(k, &v)| (k.clone(), wrela_admit::json::JsonValue::Uint(v)))
                        .collect(),
                ),
            ),
            (
                "regime3_buckets",
                wrela_admit::json::JsonValue::Object(
                    art3.window
                        .public_buckets
                        .iter()
                        .map(|(k, &v)| (k.clone(), wrela_admit::json::JsonValue::Uint(v)))
                        .collect(),
                ),
            ),
            (
                "handoff_incumbent_rev",
                wrela_admit::json::JsonValue::Uint(handoff_incumbent.window.profile_revision),
            ),
            (
                "handoff_incoming_rev",
                wrela_admit::json::JsonValue::Uint(art5.window.profile_revision),
            ),
            ("drift_1_to_2", drift12.to_json()),
            ("drift_2_to_3", drift23.to_json()),
        ])
        .to_canonical_string()
    );

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 2: Profiling OFF by Default -> Zero Files, Zero Samples, Zero Exports
// ===========================================================================

#[test]
fn profiling_off_by_default_emits_zero_files_samples_and_exports() {
    let dir = temp_dir("profiling_off");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(cas_root.clone());
    let kid = CoreKernelId::new(sha256(b"au_m2_off_kid"));

    let (meta, manifest, receipt_id, target_id, plan_id, bid) =
        load_seats_bitset_fixture(&cas, kid);

    // Default policy MUST be disabled with destination = None and zero allowed features!
    let default_policy = ProfileOptInPolicy::default();
    assert!(!default_policy.enabled);
    assert_eq!(default_policy.destination, ProfileDestination::None);
    assert!(default_policy.allowed_features.is_empty());

    let pin = ProfilePin {
        service_id: "seats-booking-svc".to_string(),
        activation_id: "act-off".to_string(),
        behavior_id: bid,
        realization_id: receipt_id,
        target_id,
        plan_id,
        host_class: "x86_64-linux-rv64".to_string(),
    };
    let mut observer = ProfileObserver::new(
        default_policy,
        pin.clone(),
        SecretMask::new(),
        Some(cas_root),
        1_700_000_000,
    )
    .expect("disabled default policy must construct cleanly");

    let sink = observer.make_sidecar_sink(204);
    let mut rt = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        make_serve_core_config(None, receipt_id, target_id, plan_id),
    )
    .unwrap();
    rt.add_sidecar_sink(Box::new(sink));
    rt.emit_run_start();

    for _ in 0..8 {
        let out = rt
            .process_event(&parse_json(r#"{"handler":"reserve","args":[]}"#).unwrap())
            .unwrap();
        assert!(matches!(out, EventOutcome::Accepted { .. }));
    }
    rt.emit_run_end();

    assert_eq!(observer.ring().queued_len(), 0);
    assert_eq!(observer.ring().accepted_total(), 0);
    assert_eq!(observer.drain_ring(1_700_000_010), 0);
    let (art, drift) = observer
        .seal_window(1_700_000_020, WindowCloseReason::Shutdown)
        .unwrap();
    assert!(art.is_none());
    assert!(drift.is_none());
    assert!(observer.sealed_windows().is_empty());

    // Direct sample enqueue returns false and leaves ring empty.
    assert!(!observer.try_enqueue_sample(PublicObservationSample {
        observed_unix_secs: 1_700_000_021,
        service_id: "seats-booking-svc".into(),
        activation_id: "act-off".into(),
        behavior_id: bid,
        realization_id: receipt_id,
        target_id,
        plan_id,
        host_class: "x86_64-linux-rv64".into(),
        handler_name: "reserve".into(),
        decision: PublicDecisionKind::Ok,
        public_size_units: 1,
        public_delta_words: 2,
        occupancy_ratio_ppm: Some(15_625),
        static_cost_alu: 204,
        wall_latency_us: None,
    }));
    assert_eq!(observer.ring().queued_len(), 0);

    // Every export/authorization surface MUST fail closed with ProfilingDisabled.
    let dummy_win = ProfileWindowRecord {
        schema_kind: PROFILE_SCHEMA_KIND.into(),
        schema_version: PROFILE_SCHEMA_VERSION,
        profile_id: "dummy".into(),
        profile_revision: 1,
        window_seq: 1,
        pin,
        policy_digest: observer.policy_digest(),
        window_start_unix_secs: 1_700_000_000,
        window_end_unix_secs: 1_700_000_010,
        close_reason: WindowCloseReason::ManualFlush,
        total_observed_samples: 0,
        accepted_samples: 0,
        dropped_samples: 0,
        stale_samples_rejected: 0,
        mismatched_pin_samples_rejected: 0,
        suppressed_cohort_buckets: 0,
        public_buckets: BTreeMap::new(),
        window_digest: AdmitDigest([0u8; 32]),
    };
    assert_eq!(
        observer
            .export_worker_snapshot(&dummy_win, 1_700_000_015, None, false)
            .unwrap_err(),
        ProfileError::ProfilingDisabled
    );
    assert_eq!(
        observer
            .export_fleet_summary(&dummy_win, 1_700_000_015, None)
            .unwrap_err(),
        ProfileError::ProfilingDisabled
    );
    assert_eq!(
        observer
            .export_public_summary(&dummy_win, 1_700_000_015, None)
            .unwrap_err(),
        ProfileError::ProfilingDisabled
    );
    assert_eq!(ProfileError::ProfilingDisabled.boundary(), "opt_in_gate");

    // Verify zero profile files created anywhere in `dir` besides `.cas/`.
    let non_cas_entries: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| e.file_name() != ".cas")
        .collect();
    assert!(
        non_cas_entries.is_empty(),
        "disabled profiling must write ZERO files, found: {non_cas_entries:?}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 3: Saturation / Nonblocking Ring Drop Accounting (Primary Unblocked)
// ===========================================================================

#[test]
fn saturation_nonblocking_drop_accounting_never_blocks_primary() {
    let dir = temp_dir("saturation_drops");
    let cas_root = dir.join(".cas");
    let cas = CasStore::new(cas_root.clone());
    let kid = CoreKernelId::new(sha256(b"au_m2_sat_kid"));

    let (meta, manifest, receipt_id, target_id, plan_id, bid) =
        load_seats_bitset_fixture(&cas, kid);

    let mut policy = make_seats_policy(dir.join("profiles"), 2);
    policy.ring_capacity = 4; // Tiny ring to force guaranteed saturation!
    policy.min_samples_for_drift = 2;

    let pin = ProfilePin {
        service_id: "seats-booking-svc".to_string(),
        activation_id: "act-sat".to_string(),
        behavior_id: bid,
        realization_id: receipt_id,
        target_id,
        plan_id,
        host_class: "x86_64-linux-rv64".to_string(),
    };
    let mut observer = ProfileObserver::new(
        policy,
        pin,
        SecretMask::new(),
        Some(cas_root),
        1_700_000_000,
    )
    .unwrap();

    let clock = Arc::new(AtomicU64::new(1_700_000_010));
    let sink = observer
        .make_sidecar_sink(204)
        .with_clock_handle(Arc::clone(&clock));

    let mut rt = ServeCoreRuntime::load(
        meta,
        manifest,
        &cas,
        kid,
        make_serve_core_config(None, receipt_id, target_id, plan_id),
    )
    .unwrap();
    rt.add_sidecar_sink(Box::new(sink));

    // Fire 24 live RV64 events WITHOUT draining the 4-slot ring!
    // Primary execution MUST remain 100% unblocked and return exact seats 0..24.
    for expected_seat in 0..24u64 {
        let out = rt
            .process_event(&parse_json(r#"{"handler":"reserve","args":[]}"#).unwrap())
            .unwrap();
        assert!(matches!(
            out,
            EventOutcome::Accepted { reply, .. } if reply == expected_seat
        ));
    }
    assert_eq!(
        rt.state()[1],
        24,
        "primary service count must reach 24 unblocked"
    );
    assert_eq!(observer.ring().queued_len(), 4);
    assert_eq!(observer.ring().accepted_total(), 4);
    assert_eq!(observer.ring().dropped_total(), 20);
    assert_eq!(rt.sidecars().dropped_total(), 20);

    let (art_opt, _) = observer
        .seal_window(1_700_000_020, WindowCloseReason::ManualFlush)
        .unwrap();
    let art = art_opt.unwrap();
    assert_eq!(art.window.accepted_samples, 4);
    assert_eq!(art.window.dropped_samples, 20);
    assert_eq!(art.window.total_observed_samples, 24);
    assert_eq!(art.window.public_buckets.get("handler:reserve"), Some(&4));

    // Direct nonblocking ring sanity: bounded capacity + explicit record_drop accounting.
    let direct_ring = NonBlockingProfileRing::new(2);
    assert_eq!(direct_ring.capacity(), 2);
    direct_ring.record_drop();
    let (_, direct_drops) = direct_ring.drain_with_drops();
    assert_eq!(direct_drops, 1);

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 4: Stale Samples, Stale Windows (`stale = true`), and Retention Pruning
// ===========================================================================

#[test]
fn stale_samples_rejected_stale_windows_ineligible_and_retention_pruned() {
    let dir = temp_dir("staleness_retention");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let profile_dir = dir.join("profiles");

    let mut policy = make_seats_policy(profile_dir.clone(), 5);
    policy.max_staleness_secs = 60;
    policy.retention_secs = 300;
    policy.min_samples_for_drift = 5;

    let bid = AdmitBehaviorId::new(sha256(b"stale_test_bid"));
    let rid = sha256(b"stale_test_rid");
    let tdesc = TargetDescriptor::rv64im_default();
    let tid = tdesc.target_id();
    let pid = ExecutionPlanDescriptor::serial_for_target(&tdesc, rid, 1).execution_plan_id();
    let pin = ProfilePin {
        service_id: "seats-booking-svc".into(),
        activation_id: "act-stale".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
    };

    let mut observer = ProfileObserver::new(
        policy.clone(),
        pin,
        SecretMask::new(),
        Some(cas_root),
        1_700_000_000,
    )
    .unwrap();

    let mk_sample = |ts: u64, handler: &str| PublicObservationSample {
        observed_unix_secs: ts,
        service_id: "seats-booking-svc".into(),
        activation_id: "act-stale".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
        handler_name: handler.into(),
        decision: PublicDecisionKind::Ok,
        public_size_units: 2,
        public_delta_words: 2,
        occupancy_ratio_ppm: Some(50_000),
        static_cost_alu: 120,
        wall_latency_us: Some(500),
    };

    // 6 fresh samples at t=1_700_000_000, 3 stale samples (200s old), 1 future-skewed sample (+500s).
    for _ in 0..6 {
        assert!(observer.try_enqueue_sample(mk_sample(1_700_000_000, "reserve")));
    }
    for _ in 0..3 {
        assert!(observer.try_enqueue_sample(mk_sample(1_699_999_800, "release")));
    }
    assert!(observer.try_enqueue_sample(mk_sample(1_700_000_500, "release")));

    let (art_opt, _) = observer
        .seal_window(1_700_000_010, WindowCloseReason::ScheduledRollover)
        .unwrap();
    let art = art_opt.unwrap();
    assert_eq!(art.window.accepted_samples, 6);
    assert_eq!(art.window.stale_samples_rejected, 4);
    assert_eq!(art.window.public_buckets.get("handler:reserve"), Some(&6));
    assert!(
        !art.window.public_buckets.contains_key("handler:release"),
        "stale/future samples must never pollute fresh window buckets"
    );

    // At t=+30s (age 30 <= 60): fresh and eligible for ranking!
    let fresh = observer.assess_freshness(&art.window, 1_700_000_040, None);
    assert!(!fresh.stale);
    assert!(!fresh.expired);
    assert!(fresh.eligible_for_ranking);
    let snap_ok = observer
        .export_worker_snapshot(&art.window, 1_700_000_040, None, true)
        .expect("fresh window must export cleanly");
    assert_eq!(
        snap_ok.visibility_scope,
        WorkerProfileVisibility::PublicAggregatesOnly
    );

    // At t=+110s (age 110 > max_staleness_secs=60): flagged stale=true and ineligible for ranking!
    let stale_eval = observer.assess_freshness(&art.window, 1_700_000_120, None);
    assert!(stale_eval.stale);
    assert!(!stale_eval.expired);
    assert!(!stale_eval.eligible_for_ranking);
    let err = observer
        .export_worker_snapshot(&art.window, 1_700_000_120, None, true)
        .unwrap_err();
    assert_eq!(err.boundary(), "staleness_gate");
    assert!(matches!(err, ProfileError::StaleProfile { .. }));
    // Non-strict export falls back to NoProfile with empty buckets (never ranks with stale data!).
    let degraded = observer
        .export_worker_snapshot(&art.window, 1_700_000_120, None, false)
        .unwrap();
    assert_eq!(
        degraded.visibility_scope,
        WorkerProfileVisibility::NoProfile
    );
    assert!(degraded.feature_buckets.is_empty());

    // Fleet and public projections explicitly mark `stale = true`.
    let fleet_stale = observer
        .export_fleet_summary(&art.window, 1_700_000_120, None)
        .unwrap();
    assert!(fleet_stale.stale);
    let pub_stale = observer
        .export_public_summary(&art.window, 1_700_000_120, None)
        .unwrap();
    assert!(pub_stale.stale);

    // Retention pruning: at t=+490s (> retention_secs=300), persisted file is pruned cleanly!
    assert_eq!(fs::read_dir(&profile_dir).unwrap().count(), 1);
    let prune = observer.prune_expired_storage(1_700_000_500).unwrap();
    assert_eq!(prune.scanned_files, 1);
    assert_eq!(prune.deleted_expired, 1);
    assert_eq!(prune.retained_files, 0);
    assert_eq!(fs::read_dir(&profile_dir).unwrap().count(), 0);

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 5: Paired Secret-Bearing Live Executions (`secret_auction` +
//         `0xDEAD_BEEF_CAFE_BABE` `SECRET_STATE_BASE`) -> Byte-for-Byte
//         Identical Exports + Zero Canary Leaks Across All 4 Surfaces!
// ===========================================================================

fn make_secret_safe_policy(
    service_id: &str,
    profile_dir: PathBuf,
    allowed_handlers: &[&str],
) -> ProfileOptInPolicy {
    let mut allowed_features = BTreeSet::new();
    let mut release_rules = BTreeMap::new();
    for feat in [
        AllowedFeature::PublicSizeBuckets,
        AllowedFeature::HandlerFrequencies,
        AllowedFeature::DeltaBuckets,
        AllowedFeature::AllowedOpSequences,
        AllowedFeature::AggregateCostLatency,
    ] {
        allowed_features.insert(feat);
        let rule = if feat == AllowedFeature::AggregateCostLatency {
            // Timing channel suppressed on secret-bearing services!
            FeatureReleaseRule::secret_safe_constant_cost(format!("sec_rule_{}", feat.as_str()), 5)
        } else {
            FeatureReleaseRule::public_coarse(format!("sec_rule_{}", feat.as_str()), 5)
        };
        release_rules.insert(feat, rule);
    }

    ProfileOptInPolicy {
        enabled: true,
        service_id: service_id.to_string(),
        owner_id: "auction-ops".to_string(),
        purpose: ProfilePurpose::LocalSearchGuidance,
        allowed_features,
        release_rules,
        min_cohort_size: 5,
        retention_secs: 3600,
        max_staleness_secs: 600,
        destination: ProfileDestination::LocalDirectory(profile_dir),
        ring_capacity: 256,
        drift_threshold_ppm: DEFAULT_DRIFT_THRESHOLD_PPM,
        min_samples_for_drift: 5,
        public_occupancy_spec: None,
        public_size_spec: PublicSizeFieldSpec::PublicArgAndEffectCount,
        allowed_handlers: allowed_handlers.iter().map(|s| (*s).to_string()).collect(),
        clear_private_derivatives: false,
    }
}

#[test]
fn paired_secret_auction_runs_byte_identical_exports_and_zero_canary_leaks() {
    let dir = temp_dir("paired_secret_auction");

    // -----------------------------------------------------------------------
    // Part A: Real repo `specs/machines/secret_auction.wrela` + `secret_auction.bin`
    //         Under identical opt-in policy & public inputs, differing ONLY in secret bids!
    // -----------------------------------------------------------------------
    let shared_real_pdir = dir.join("real_shared_profiles");
    let run_real_secret_auction = |tag: &str, bids: [u64; 4]| -> (String, String, String, String) {
        let sub = dir.join(tag);
        let cas_root = sub.join(".cas");
        let cas = CasStore::new(cas_root.clone());
        let _ = fs::remove_dir_all(&shared_real_pdir);
        let pdir = shared_real_pdir.clone();
        let kid = CoreKernelId::new(sha256(b"au_m2_secret_auction_kid"));

        let (meta, manifest, receipt_id, target_id, plan_id) =
            load_secret_auction_fixture(&cas, kid);
        let pin = ProfilePin {
            service_id: "secret-auction-svc".into(),
            activation_id: "act-auction-v1".into(),
            behavior_id: meta.behavior_id,
            realization_id: receipt_id,
            target_id,
            plan_id,
            host_class: "x86_64-linux-rv64".into(),
        };
        let policy = make_secret_safe_policy(
            "secret-auction-svc",
            pdir,
            &["open", "submit_bid", "close", "reveal_winner"],
        );
        let mut observer = ProfileObserver::new(
            policy,
            pin,
            meta.secret_mask.clone(),
            Some(cas_root),
            1_700_000_000,
        )
        .unwrap();

        let clock = Arc::new(AtomicU64::new(1_700_000_010));
        let sink = observer
            .make_sidecar_sink(40)
            .with_clock_handle(Arc::clone(&clock));

        let mut rt = ServeCoreRuntime::load(
            meta,
            manifest,
            &cas,
            kid,
            make_serve_core_config(Some(sub.join("state.json")), receipt_id, target_id, plan_id),
        )
        .unwrap();
        rt.add_sidecar_sink(Box::new(sink));
        rt.emit_run_start();

        assert!(matches!(
            rt.process_event(&parse_json(r#"{"handler":"open","args":[]}"#).unwrap())
                .unwrap(),
            EventOutcome::Accepted { .. }
        ));
        // Submit 8 secret bids (2 rounds across bidders 0..3) so handler & opseq pass k=5!
        for _round in 0..2 {
            for (bidder, &secret_bid) in bids.iter().enumerate() {
                let ev = parse_json(&format!(
                    r#"{{"handler":"submit_bid","args":[{bidder},{secret_bid}]}}"#
                ))
                .unwrap();
                assert!(matches!(
                    rt.process_event(&ev).unwrap(),
                    EventOutcome::Accepted { .. }
                ));
            }
        }
        assert!(matches!(
            rt.process_event(&parse_json(r#"{"handler":"close","args":[]}"#).unwrap())
                .unwrap(),
            EventOutcome::Accepted { reply: 2, .. }
        ));
        assert!(matches!(
            rt.process_event(&parse_json(r#"{"handler":"reveal_winner","args":[]}"#).unwrap())
                .unwrap(),
            EventOutcome::Accepted { reply: 2, .. }
        ));

        let (art_opt, _) = observer
            .seal_window(1_700_000_020, WindowCloseReason::ManualFlush)
            .unwrap();
        let art = art_opt.unwrap();
        let stored_str = fs::read_to_string(art.path.as_ref().unwrap()).unwrap();
        let worker_str = observer
            .export_worker_snapshot(&art.window, 1_700_000_030, None, true)
            .unwrap()
            .to_json()
            .to_canonical_string();
        let fleet_str = observer
            .export_fleet_summary(&art.window, 1_700_000_030, None)
            .unwrap()
            .to_json()
            .to_canonical_string();
        let public_str = observer
            .export_public_summary(&art.window, 1_700_000_030, None)
            .unwrap()
            .to_json()
            .to_canonical_string();
        (stored_str, worker_str, fleet_str, public_str)
    };

    let bids_a = [111_222_333, 444_555_666, 900_000_000, 777_888_999];
    let bids_b = [12_345, 67_890, 900_000_000, 98_765];
    let (sa_a, wk_a, fl_a, pb_a) = run_real_secret_auction("real_a", bids_a);
    let mut scanner_a = SecretCanaryScanner::new();
    for (i, &b) in bids_a.iter().enumerate() {
        scanner_a.add_u64_canary(format!("secret_bid_{i}"), b);
    }
    assert!(scanner_a.audit_directory(&shared_real_pdir).unwrap().clean);

    let (sa_b, wk_b, fl_b, pb_b) = run_real_secret_auction("real_b", bids_b);

    assert_eq!(
        sa_a, sa_b,
        "real secret_auction stored artifacts MUST be byte-for-byte identical"
    );
    assert_eq!(
        wk_a, wk_b,
        "real secret_auction worker snapshots MUST be byte-for-byte identical"
    );
    assert_eq!(
        fl_a, fl_b,
        "real secret_auction fleet exports MUST be byte-for-byte identical"
    );
    assert_eq!(
        pb_a, pb_b,
        "real secret_auction public summaries MUST be byte-for-byte identical"
    );

    let audit_a = scanner_a
        .verify_no_canaries(&[
            (ExportSurface::StoredFile, sa_a.as_bytes()),
            (ExportSurface::WorkerInput, wk_a.as_bytes()),
            (ExportSurface::FleetExport, fl_a.as_bytes()),
            (ExportSurface::PublicSummary, pb_a.as_bytes()),
        ])
        .expect("real secret_auction exports must contain ZERO secret bid canaries");
    assert!(audit_a.clean);

    // -----------------------------------------------------------------------
    // Part B: Extended `PUBLIC_OUT_BASE` / `SECRET_STATE_BASE` secret auction
    //         carrying full 64-bit canary `0xDEAD_BEEF_CAFE_BABE`!
    // -----------------------------------------------------------------------
    const CANARY_AUCTION_SPEC: &str = r#"
machine sealed_bid_vault {
  state durable bid_secret : U64 secret = 0
  state durable bid_count : U64 = 0
  effect bid_audit(secret_val : U64 secret, pub_count : U64)

  on submit_secret_bid(bidder_slot : U64, secret_bid : U64 secret) -> Result<U64 secret, Reject> {
    require bidder_slot < 4
    next bid_count = bid_count + 1
    next bid_secret = secret_bid
    emit bid_audit(secret_bid, bid_count)
    reply ok(secret_bid)
  }

  budget steps <= 256
  budget effects <= 4
}
"#;
    let vault_words = vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(6, 10, 8),    // t1 = bid_count
        enc_addi(6, 6, 1),   // bid_count += 1
        enc_sd(25, 6, 0),    // PUBLIC_OUT_BASE[0] = bid_count
        enc_sd(26, 14, 0),   // SECRET_STATE_BASE[0] = secret_bid (a4)
        enc_sd(17, 0, 0),    // eff0.tag = 0
        enc_sd(17, 14, 8),   // eff0.arg0 = secret_bid (secret!)
        enc_sd(17, 6, 16),   // eff0.arg1 = bid_count (public)
        enc_addi(10, 0, 0),  // status = 0
        enc_addi(11, 14, 0), // reply = secret_bid (secret!)
        enc_addi(12, 0, 1),  // effect_count = 1
        RET,
    ];
    let vault_bin = encode_program_bytes(&vault_words);
    let vault_checked = check_bytes(CANARY_AUCTION_SPEC.as_bytes(), DEFAULTS).unwrap();
    assert_eq!(vault_checked.secret_word_indices(), &[0]);

    let shared_vault_pdir = dir.join("vault_shared_profiles");
    let run_canary_vault =
        |tag: &str, secret_bids: &[u64]| -> (String, String, String, String, PathBuf) {
            let sub = dir.join(tag);
            let cas_root = sub.join(".cas");
            let cas = CasStore::new(cas_root.clone());
            let _ = fs::remove_dir_all(&shared_vault_pdir);
            let pdir = shared_vault_pdir.clone();
            let kid = CoreKernelId::new(sha256(b"au_m2_canary_vault_kid"));
            let bid = AdmitBehaviorId::new(AdmitDigest::from_bytes(
                *vault_checked.behavior_id.digest().as_bytes(),
            ));
            let did = AdmitDeployId::new(AdmitDigest::from_bytes(
                *vault_checked.deploy_id.digest().as_bytes(),
            ));
            let (receipt_id, target_id, plan_id) = admit_rv64_bin_to_cas(
                &cas,
                bid,
                did,
                CANARY_AUCTION_SPEC.as_bytes(),
                &vault_bin,
                4,
                CostBound::from_linear(0, 64, 0, 16, 0, 8, 0, 0),
                kid,
            );

            let scrubber = wrela_sidecars::SecretScrubber::from_checked_spec(&vault_checked, None);
            let meta = wrela_sidecars::machine_meta_from_checked(&vault_checked, &scrubber);
            let manifest = CapabilityManifest::from_json(
                &parse_json(r#"{"allowed_effects":["bid_audit"]}"#).unwrap(),
            )
            .unwrap();

            let pin = ProfilePin {
                service_id: "sealed-bid-vault".into(),
                activation_id: "act-vault-v1".into(),
                behavior_id: bid,
                realization_id: receipt_id,
                target_id,
                plan_id,
                host_class: "x86_64-linux-rv64".into(),
            };
            let policy =
                make_secret_safe_policy("sealed-bid-vault", pdir.clone(), &["submit_secret_bid"]);
            let mut observer = ProfileObserver::new(
                policy,
                pin,
                meta.secret_mask.clone(),
                Some(cas_root),
                1_700_000_000,
            )
            .unwrap();

            let clock = Arc::new(AtomicU64::new(1_700_000_100));
            let sink = observer
                .make_sidecar_sink(16)
                .with_clock_handle(Arc::clone(&clock));

            let state_file = sub.join("vault_state.json");
            let mut rt = ServeCoreRuntime::load(
                meta,
                manifest,
                &cas,
                kid,
                make_serve_core_config(Some(state_file), receipt_id, target_id, plan_id),
            )
            .unwrap();
            rt.add_sidecar_sink(Box::new(sink));
            rt.emit_run_start();

            for (i, &sb) in secret_bids.iter().enumerate() {
                let ev = parse_json(&format!(
                    r#"{{"handler":"submit_secret_bid","args":[{},{sb}]}}"#,
                    i % 4
                ))
                .unwrap();
                assert!(matches!(
                    rt.process_event(&ev).unwrap(),
                    EventOutcome::Accepted { .. }
                ));
            }

            let secret_file = rt
                .secret_state_file()
                .expect("0600 SECRET_STATE_BASE file must exist")
                .to_path_buf();

            let (art_opt, _) = observer
                .seal_window(1_700_000_120, WindowCloseReason::ManualFlush)
                .unwrap();
            let art = art_opt.unwrap();
            let stored_str = fs::read_to_string(art.path.as_ref().unwrap()).unwrap();
            let worker_str = observer
                .export_worker_snapshot(&art.window, 1_700_000_130, None, true)
                .unwrap()
                .to_json()
                .to_canonical_string();
            let fleet_str = observer
                .export_fleet_summary(&art.window, 1_700_000_130, None)
                .unwrap()
                .to_json()
                .to_canonical_string();
            let public_str = observer
                .export_public_summary(&art.window, 1_700_000_130, None)
                .unwrap()
                .to_json()
                .to_canonical_string();
            (stored_str, worker_str, fleet_str, public_str, secret_file)
        };

    const CANARY_MAIN: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let secret_run_a = [
        0x5EC7_E700_1111_2222,
        0xCAFE_BABE_FEED_FACE,
        0xBADC_0FFE_E0DD_F00D,
        0x1337_C0DE_9999_8888,
        0x0123_4567_89AB_CDEF,
        CANARY_MAIN,
    ];
    let secret_run_b = [
        0x1111_2222_3333_4444,
        0x2222_3333_4444_5555,
        0x3333_4444_5555_6666,
        0x4444_5555_6666_7777,
        0x5555_6666_7777_8888,
        0x6666_7777_8888_9999,
    ];

    let (st_a, wk_a, fl_a, pb_a, sec_file_a) = run_canary_vault("vault_a", &secret_run_a);
    let mut scanner = SecretCanaryScanner::new();
    for (idx, &val) in secret_run_a.iter().enumerate() {
        scanner.add_u64_canary(format!("vault_canary_{idx}"), val);
    }
    scanner.add_str_canary("api_credential", "wrela_live_secret_token_998877");
    assert!(scanner.audit_directory(&shared_vault_pdir).unwrap().clean);

    let (st_b, wk_b, fl_b, pb_b, sec_file_b) = run_canary_vault("vault_b", &secret_run_b);

    // Non-vacuous check: prove the 0600 SECRET_STATE_BASE files ACTUALLY received distinct canaries!
    assert_eq!(fs::read(&sec_file_a).unwrap(), CANARY_MAIN.to_le_bytes());
    assert_eq!(
        fs::read(&sec_file_b).unwrap(),
        secret_run_b[5].to_le_bytes()
    );

    // Exported profile summaries MUST be 100% byte-for-byte identical!
    assert_eq!(
        st_a, st_b,
        "paired vault stored profiles MUST be byte-for-byte identical"
    );
    assert_eq!(
        wk_a, wk_b,
        "paired vault worker snapshots MUST be byte-for-byte identical"
    );
    assert_eq!(
        fl_a, fl_b,
        "paired vault fleet exports MUST be byte-for-byte identical"
    );
    assert_eq!(
        pb_a, pb_b,
        "paired vault public summaries MUST be byte-for-byte identical"
    );

    // Multi-surface secret canary audit MUST pass with 0 violations!
    let audit = scanner
        .verify_no_canaries(&[
            (ExportSurface::StoredFile, st_a.as_bytes()),
            (ExportSurface::WorkerInput, wk_a.as_bytes()),
            (ExportSurface::FleetExport, fl_a.as_bytes()),
            (ExportSurface::PublicSummary, pb_a.as_bytes()),
        ])
        .expect("all 4 export surfaces MUST contain ZERO secret canaries");
    assert!(audit.clean);
    assert_eq!(audit.canaries_checked, 7);

    println!(
        "AU_M2_CANARY_AUDIT={}",
        wrela_admit::json::JsonValue::object(vec![
            ("real_secret_auction_audit", audit_a.to_json()),
            ("vault_deadbeef_canary_audit", audit.to_json()),
            (
                "paired_real_bytes_identical",
                wrela_admit::json::JsonValue::Bool(true)
            ),
            (
                "paired_vault_bytes_identical",
                wrela_admit::json::JsonValue::Bool(true)
            ),
        ])
        .to_canonical_string()
    );

    // Negative self-test: SecretCanaryScanner MUST catch decimal, hex, grouped hex, LE, and BE leaks!
    let dec_leak = format!("bucket={CANARY_MAIN}");
    let hex_leak = format!("bucket=0x{CANARY_MAIN:X}");
    let grouped_leak = "bucket=DEAD_BEEF_CAFE_BABE";
    let le_leak = CANARY_MAIN.to_le_bytes();
    let be_leak = CANARY_MAIN.to_be_bytes();
    for (surface, payload) in [
        (ExportSurface::StoredFile, dec_leak.as_bytes()),
        (ExportSurface::WorkerInput, hex_leak.as_bytes()),
        (ExportSurface::FleetExport, grouped_leak.as_bytes()),
        (ExportSurface::PublicSummary, &le_leak[..]),
        (ExportSurface::PublicSummary, &be_leak[..]),
    ] {
        let err = scanner
            .verify_no_canaries(&[(surface, payload)])
            .expect_err("canary scanner MUST detect injected secret canary");
        assert_eq!(err.boundary(), "canary_audit");
    }

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 6: Small Cohort Suppression (k-Anonymity Fail-Closed)
// ===========================================================================

#[test]
fn small_cohort_suppression_fail_closed_across_all_surfaces() {
    let dir = temp_dir("cohort_suppression");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();

    // 1. min_cohort_size < 2 rejected fail-closed at policy validation!
    let mut bad_pol = make_seats_policy(dir.join("p_bad"), 1);
    bad_pol.min_samples_for_drift = 1;
    let err = bad_pol
        .validate(Some(&cas_root), None)
        .expect_err("min_cohort_size=1 must fail closed");
    assert_eq!(err.boundary(), "k_anonymity_suppression");

    // 2. Local policy with min_cohort_size=3 works locally but fails fleet/public export (requires >= 5)!
    let mut local_k3 = make_seats_policy(dir.join("p_k3"), 3);
    local_k3.min_samples_for_drift = 3;
    let bid = AdmitBehaviorId::new(sha256(b"cohort_bid"));
    let rid = sha256(b"cohort_rid");
    let tdesc = TargetDescriptor::rv64im_default();
    let tid = tdesc.target_id();
    let pid = ExecutionPlanDescriptor::serial_for_target(&tdesc, rid, 1).execution_plan_id();
    let pin = ProfilePin {
        service_id: "seats-booking-svc".into(),
        activation_id: "act-k3".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
    };
    let mut obs_k3 = ProfileObserver::new(
        local_k3,
        pin.clone(),
        SecretMask::new(),
        Some(cas_root.clone()),
        1_700_000_000,
    )
    .unwrap();
    for _ in 0..4 {
        assert!(obs_k3.try_enqueue_sample(PublicObservationSample {
            observed_unix_secs: 1_700_000_005,
            service_id: "seats-booking-svc".into(),
            activation_id: "act-k3".into(),
            behavior_id: bid,
            realization_id: rid,
            target_id: tid,
            plan_id: pid,
            host_class: "x86_64-linux-rv64".into(),
            handler_name: "reserve".into(),
            decision: PublicDecisionKind::Ok,
            public_size_units: 2,
            public_delta_words: 2,
            occupancy_ratio_ppm: Some(50_000),
            static_cost_alu: 100,
            wall_latency_us: None,
        }));
    }
    let (art_k3, _) = obs_k3
        .seal_window(1_700_000_010, WindowCloseReason::ManualFlush)
        .unwrap();
    let art_k3 = art_k3.unwrap();
    assert_eq!(
        art_k3.window.public_buckets.get("handler:reserve"),
        Some(&4)
    );
    assert_eq!(
        obs_k3
            .export_fleet_summary(&art_k3.window, 1_700_000_020, None)
            .unwrap_err()
            .boundary(),
        "k_anonymity_suppression"
    );
    assert_eq!(
        obs_k3
            .export_public_summary(&art_k3.window, 1_700_000_020, None)
            .unwrap_err()
            .boundary(),
        "k_anonymity_suppression"
    );

    // 3. Policy with min_cohort_size=5 suppresses rare cohorts (count 3 and count 2, residual=5>=5
    //    on handler/size/delta/occ, and count 1 with complementary suppression on decision) across ALL surfaces!
    let mut policy_k5 = make_seats_policy(dir.join("p_k5"), 5);
    policy_k5.allowed_handlers.insert("cancel".into());
    let mut obs_k5 = ProfileObserver::new(
        policy_k5,
        pin,
        SecretMask::new(),
        Some(cas_root),
        1_700_000_000,
    )
    .unwrap();
    // 6 reserve (survives >= 5 with suppressed residual 3+2=5 >= 5),
    // 3 release (suppressed < 5), 2 cancel (suppressed < 5; 1 of them Reject -> complementary
    // suppression suppresses decision:ok too because residual 1 < 5!).
    for _ in 0..6 {
        obs_k5.try_enqueue_sample(PublicObservationSample {
            observed_unix_secs: 1_700_000_005,
            service_id: "seats-booking-svc".into(),
            activation_id: "act-k3".into(),
            behavior_id: bid,
            realization_id: rid,
            target_id: tid,
            plan_id: pid,
            host_class: "x86_64-linux-rv64".into(),
            handler_name: "reserve".into(),
            decision: PublicDecisionKind::Ok,
            public_size_units: 2,
            public_delta_words: 2,
            occupancy_ratio_ppm: Some(50_000),
            static_cost_alu: 100,
            wall_latency_us: None,
        });
    }
    for _ in 0..3 {
        obs_k5.try_enqueue_sample(PublicObservationSample {
            observed_unix_secs: 1_700_000_006,
            service_id: "seats-booking-svc".into(),
            activation_id: "act-k3".into(),
            behavior_id: bid,
            realization_id: rid,
            target_id: tid,
            plan_id: pid,
            host_class: "x86_64-linux-rv64".into(),
            handler_name: "release".into(),
            decision: PublicDecisionKind::Ok,
            public_size_units: 10,
            public_delta_words: 1,
            occupancy_ratio_ppm: Some(300_000),
            static_cost_alu: 100,
            wall_latency_us: None,
        });
    }
    obs_k5.try_enqueue_sample(PublicObservationSample {
        observed_unix_secs: 1_700_000_007,
        service_id: "seats-booking-svc".into(),
        activation_id: "act-k3".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
        handler_name: "cancel".into(),
        decision: PublicDecisionKind::Ok,
        public_size_units: 99,
        public_delta_words: 0,
        occupancy_ratio_ppm: Some(900_000),
        static_cost_alu: 100,
        wall_latency_us: None,
    });
    obs_k5.try_enqueue_sample(PublicObservationSample {
        observed_unix_secs: 1_700_000_008,
        service_id: "seats-booking-svc".into(),
        activation_id: "act-k3".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
        handler_name: "cancel".into(),
        decision: PublicDecisionKind::Reject,
        public_size_units: 99,
        public_delta_words: 0,
        occupancy_ratio_ppm: Some(900_000),
        static_cost_alu: 100,
        wall_latency_us: None,
    });

    let (art_k5, _) = obs_k5
        .seal_window(1_700_000_010, WindowCloseReason::ManualFlush)
        .unwrap();
    let art_k5 = art_k5.unwrap();
    assert!(art_k5.window.suppressed_cohort_buckets >= 8);
    assert_eq!(
        art_k5.window.public_buckets.get("handler:reserve"),
        Some(&6)
    );
    assert!(!art_k5.window.public_buckets.contains_key("handler:release"));
    assert!(!art_k5.window.public_buckets.contains_key("handler:cancel"));
    // Singleton reject (1) triggers complementary suppression of decision:ok (10) -> both absent!
    assert!(!art_k5.window.public_buckets.contains_key("decision:reject"));
    assert!(!art_k5.window.public_buckets.contains_key("decision:ok"));
    assert!(!art_k5.window.public_buckets.contains_key("size:65_256"));
    assert!(!art_k5.window.public_buckets.contains_key("occ:76_100pct"));

    // All counts in worker, fleet, and public exports MUST satisfy >= 5!
    let wk = obs_k5
        .export_worker_snapshot(&art_k5.window, 1_700_000_020, None, true)
        .unwrap();
    assert!(wk.feature_buckets.values().all(|&c| c >= 5));
    let fl = obs_k5
        .export_fleet_summary(&art_k5.window, 1_700_000_020, None)
        .unwrap();
    assert!(fl.suppressed_any);
    assert!(fl.public_buckets.values().all(|&c| c >= 5));
    let pb = obs_k5
        .export_public_summary(&art_k5.window, 1_700_000_020, None)
        .unwrap();
    assert!(pb.suppressed_any);
    assert!(pb.public_buckets.values().all(|&c| c >= 5));

    // When ALL cohorts fall below min_cohort_size, window is ineligible for ranking!
    for _ in 0..3 {
        obs_k5.try_enqueue_sample(PublicObservationSample {
            observed_unix_secs: 1_700_000_030,
            service_id: "seats-booking-svc".into(),
            activation_id: "act-k3".into(),
            behavior_id: bid,
            realization_id: rid,
            target_id: tid,
            plan_id: pid,
            host_class: "x86_64-linux-rv64".into(),
            handler_name: "reserve".into(),
            decision: PublicDecisionKind::Ok,
            public_size_units: 2,
            public_delta_words: 2,
            occupancy_ratio_ppm: Some(50_000),
            static_cost_alu: 100,
            wall_latency_us: None,
        });
    }
    let (all_sup_art, _) = obs_k5
        .seal_window(1_700_000_040, WindowCloseReason::ManualFlush)
        .unwrap();
    let all_sup_art = all_sup_art.unwrap();
    assert!(all_sup_art.window.public_buckets.is_empty());
    let assess = obs_k5.assess_freshness(&all_sup_art.window, 1_700_000_045, None);
    assert!(!assess.eligible_for_ranking);
    let wk_empty = obs_k5
        .export_worker_snapshot(&all_sup_art.window, 1_700_000_045, None, false)
        .unwrap();
    assert_eq!(
        wk_empty.visibility_scope,
        WorkerProfileVisibility::NoProfile
    );
    assert!(wk_empty.feature_buckets.is_empty());

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 7: Unauthorized Derived Features & Policy Bypass Rejected Fail-Closed
// ===========================================================================

#[test]
fn unauthorized_derived_features_and_policy_bypass_rejected_fail_closed() {
    let dir = temp_dir("feature_auth_gate");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();

    let mut mask = SecretMask::new();
    mask.word_indices.insert(4); // bid0
    mask.handler_name_args.insert(("submit_bid".into(), 1));
    mask.secret_reply_handlers
        .insert("submit_secret_bid".into());

    let policy = make_secret_safe_policy(
        "secret-auction-svc",
        dir.join("profiles"),
        &["open", "submit_bid", "close"],
    );
    // Deliberately leave OccupancyBuckets OUT of allowed_features!
    assert!(
        !policy
            .allowed_features
            .contains(&AllowedFeature::OccupancyBuckets)
    );
    policy.validate(Some(&cas_root), Some(&mask)).unwrap();

    // Positive control: explicitly authorized public feature passes!
    let good_req = DerivedFeatureRequest {
        feature_id: "handler_freq_public".into(),
        feature_kind: "handler_frequencies".into(),
        source_fields: vec!["handler_name".into(), "decision".into()],
        source_word_indices: vec![0, 3], // status, bid_count (both public)
        source_handler_args: vec![],
        release_rule_id: Some("sec_rule_handler_frequencies".into()),
        cohort_key: None,
        is_private_derivative: false,
    };
    assert_eq!(
        FeatureAuthGate::authorize_request(&policy, &mask, &good_req, ExportSurface::FleetExport)
            .unwrap(),
        AllowedFeature::HandlerFrequencies
    );

    // 1. Unknown/raw feature kind ("raw_requests", "entropy_distribution") -> rejected!
    for bad_kind in [
        "raw_requests",
        "raw_replay",
        "entropy_distribution",
        "bid_histogram",
    ] {
        let req = DerivedFeatureRequest {
            feature_id: format!("req_{bad_kind}"),
            feature_kind: bad_kind.into(),
            source_fields: vec!["public_count".into()],
            source_word_indices: vec![],
            source_handler_args: vec![],
            release_rule_id: Some("sec_rule_handler_frequencies".into()),
            cohort_key: None,
            is_private_derivative: false,
        };
        let err =
            FeatureAuthGate::authorize_request(&policy, &mask, &req, ExportSurface::StoredFile)
                .unwrap_err();
        assert_eq!(err.boundary(), "feature_authorization");
        assert!(matches!(
            err,
            ProfileError::UnauthorizedFeatureKind(_) | ProfileError::SecretCorrelatedFeature { .. }
        ));
    }

    // 2. Per-bidder / identifying cohort key (even with public feature_kind!) -> rejected!
    let per_bidder = DerivedFeatureRequest {
        feature_id: "bidder_activity_bucket".into(),
        feature_kind: "handler_frequencies".into(),
        source_fields: vec!["handler_name".into()],
        source_word_indices: vec![],
        source_handler_args: vec![],
        release_rule_id: Some("sec_rule_handler_frequencies".into()),
        cohort_key: Some("per_bidder".into()),
        is_private_derivative: false,
    };
    assert!(matches!(
        FeatureAuthGate::authorize_request(&policy, &mask, &per_bidder, ExportSurface::StoredFile),
        Err(ProfileError::IdentifyingCohortKey { .. })
    ));

    // 3. Secret-correlated state word index (word 4 = bid0) EVEN WITH coarse public_size_buckets!
    let sec_word_bucket = DerivedFeatureRequest {
        feature_id: "coarse_size_proxy".into(),
        feature_kind: "public_size_buckets".into(),
        source_fields: vec!["word_len".into()],
        source_word_indices: vec![4], // secret word!
        source_handler_args: vec![],
        release_rule_id: Some("sec_rule_public_size_buckets".into()),
        cohort_key: None,
        is_private_derivative: false,
    };
    assert!(matches!(
        FeatureAuthGate::authorize_request(
            &policy,
            &mask,
            &sec_word_bucket,
            ExportSurface::StoredFile
        ),
        Err(ProfileError::SecretCorrelatedFeature { .. })
    ));

    // 4. Secret handler arg correlation (submit_bid arg 1) -> rejected!
    let sec_arg_bucket = DerivedFeatureRequest {
        feature_id: "arg_magnitude_bucket".into(),
        feature_kind: "public_size_buckets".into(),
        source_fields: vec!["arg_bucket".into()],
        source_word_indices: vec![],
        source_handler_args: vec![("submit_bid".into(), 1)],
        release_rule_id: Some("sec_rule_public_size_buckets".into()),
        cohort_key: None,
        is_private_derivative: false,
    };
    assert!(matches!(
        FeatureAuthGate::authorize_request(
            &policy,
            &mask,
            &sec_arg_bucket,
            ExportSurface::StoredFile
        ),
        Err(ProfileError::SecretCorrelatedFeature { .. })
    ));

    // 5. Known public feature NOT opted-in (occupancy_buckets) -> FeatureNotOptedIn!
    let not_opted_in = DerivedFeatureRequest {
        feature_id: "occ_unapproved".into(),
        feature_kind: "occupancy_buckets".into(),
        source_fields: vec!["count".into()],
        source_word_indices: vec![3],
        source_handler_args: vec![],
        release_rule_id: Some("rule_occ".into()),
        cohort_key: None,
        is_private_derivative: false,
    };
    assert!(matches!(
        FeatureAuthGate::authorize_request(
            &policy,
            &mask,
            &not_opted_in,
            ExportSurface::StoredFile
        ),
        Err(ProfileError::FeatureNotOptedIn(_))
    ));

    // 6. Missing or mismatched release_rule_id -> MissingReleaseRule!
    let no_rule = DerivedFeatureRequest {
        feature_id: "handler_no_rule".into(),
        feature_kind: "handler_frequencies".into(),
        source_fields: vec!["handler_name".into()],
        source_word_indices: vec![],
        source_handler_args: vec![],
        release_rule_id: None,
        cohort_key: None,
        is_private_derivative: false,
    };
    assert!(matches!(
        FeatureAuthGate::authorize_request(&policy, &mask, &no_rule, ExportSurface::StoredFile),
        Err(ProfileError::MissingReleaseRule(_))
    ));

    // 7. Unapproved private derivative (learned weights / proposed constants) -> rejected!
    let learned_weights = DerivedFeatureRequest {
        feature_id: "learned_ranker_weights".into(),
        feature_kind: "handler_frequencies".into(),
        source_fields: vec!["handler_name".into()],
        source_word_indices: vec![],
        source_handler_args: vec![],
        release_rule_id: Some("sec_rule_handler_frequencies".into()),
        cohort_key: None,
        is_private_derivative: true,
    };
    assert!(matches!(
        FeatureAuthGate::authorize_request(
            &policy,
            &mask,
            &learned_weights,
            ExportSurface::WorkerInput
        ),
        Err(ProfileError::UnapprovedPrivateDerivative(_))
    ));

    // 8. Secret-bearing service enabling wall-clock latency without timing clearance -> rejected!
    let mut bad_timing = policy.clone();
    bad_timing.release_rules.insert(
        AllowedFeature::AggregateCostLatency,
        FeatureReleaseRule::public_cost_and_latency("unsafe_wall_lat", 5),
    );
    assert!(matches!(
        bad_timing.validate(Some(&cas_root), Some(&mask)),
        Err(ProfileError::SecretTimingChannelNotCleared(_))
    ));

    // 9. Policy destination overlapping .cas/ -> UnsafeDestinationPath!
    let mut cas_overlap = policy.clone();
    cas_overlap.destination = ProfileDestination::LocalDirectory(cas_root.join("profiles"));
    assert!(matches!(
        cas_overlap.validate(Some(&cas_root), Some(&mask)),
        Err(ProfileError::UnsafeDestinationPath(_))
    ));

    // 10. Public occupancy spec pointing at secret word index 4 -> SecretCorrelatedFeature!
    let mut sec_occ = policy.clone();
    sec_occ.public_occupancy_spec = Some(PublicOccupancyFieldSpec {
        count_word_index: 4,
        capacity_source: CapacitySource::FixedMax(100),
    });
    assert!(matches!(
        sec_occ.validate(Some(&cas_root), Some(&mask)),
        Err(ProfileError::SecretCorrelatedFeature { .. })
    ));

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 8: Deterministic Float-Free Drift Math Properties
// ===========================================================================

#[test]
fn drift_detector_exact_integer_l1_tv_math_and_invariants() {
    let mut a = BTreeMap::new();
    a.insert("handler:reserve", 80u64);
    a.insert("handler:release", 20u64);
    let mut b = BTreeMap::new();
    b.insert("handler:reserve", 20u64);
    b.insert("handler:release", 80u64);

    // Exact 80/20 vs 20/80 => L1 = 1.20 (1_200_000 ppm), TV = 0.60 (600_000 ppm).
    assert_eq!(
        exact_integer_l1_tv_ppm(&a, 100, &b, 100),
        (1_200_000, 600_000)
    );
    assert_eq!(
        exact_integer_l1_tv_ppm(&b, 100, &a, 100),
        (1_200_000, 600_000)
    );
    assert_eq!(exact_integer_l1_tv_ppm(&a, 100, &a, 100), (0, 0));

    // Disjoint support => L1 = 2_000_000, TV = 1_000_000.
    let mut d1 = BTreeMap::new();
    d1.insert("size:1_4", 50u64);
    let mut d2 = BTreeMap::new();
    d2.insert("size:17_64", 30u64);
    assert_eq!(
        exact_integer_l1_tv_ppm(&d1, 50, &d2, 30),
        (2_000_000, 1_000_000)
    );

    // Subtle shift below threshold: 55/45 vs 50/50 => L1 = 100_000, TV = 50_000 < 200_000.
    let mut s1 = BTreeMap::new();
    s1.insert("handler:reserve", 55u64);
    s1.insert("handler:release", 45u64);
    let mut s2 = BTreeMap::new();
    s2.insert("handler:reserve", 50u64);
    s2.insert("handler:release", 50u64);
    assert_eq!(
        exact_integer_l1_tv_ppm(&s1, 100, &s2, 100),
        (100_000, 50_000)
    );

    // Verify family extraction coverage.
    assert_eq!(bucket_family_name("size:1_4"), Some("size"));
    assert_eq!(bucket_family_name("handler:reserve"), Some("handler"));
    assert_eq!(bucket_family_name("decision:ok"), Some("decision"));
    assert_eq!(bucket_family_name("occ:51_75pct"), Some("occ"));
    assert_eq!(bucket_family_name("delta:2_4"), Some("delta"));
    assert_eq!(bucket_family_name("opseq:reserve:release"), Some("opseq"));
    assert_eq!(bucket_family_name("cost_alu:65_256"), Some("cost_alu"));
    assert_eq!(bucket_family_name("lat_us:101_1000"), Some("lat_us"));
    assert_eq!(bucket_family_name("unknown:x"), None);

    // Cross-behavior drift detection MUST fail closed.
    let tdesc = TargetDescriptor::rv64im_default();
    let tid = tdesc.target_id();
    let pid =
        ExecutionPlanDescriptor::serial_for_target(&tdesc, sha256(b"real"), 1).execution_plan_id();
    let mk_win = |bid_seed: &[u8], rev: u64, reserve_cnt: u64, release_cnt: u64| {
        let mut buckets = BTreeMap::new();
        buckets.insert("handler:reserve".to_string(), reserve_cnt);
        buckets.insert("handler:release".to_string(), release_cnt);
        let mut w = ProfileWindowRecord {
            schema_kind: PROFILE_SCHEMA_KIND.into(),
            schema_version: PROFILE_SCHEMA_VERSION,
            profile_id: format!("svc:r{rev}"),
            profile_revision: rev,
            window_seq: rev,
            pin: ProfilePin {
                service_id: "svc".into(),
                activation_id: "act-1".into(),
                behavior_id: AdmitBehaviorId::new(sha256(bid_seed)),
                realization_id: sha256(b"real"),
                target_id: tid,
                plan_id: pid,
                host_class: "x86_64-linux-rv64".into(),
            },
            policy_digest: sha256(b"pol"),
            window_start_unix_secs: 1_700_000_000,
            window_end_unix_secs: 1_700_000_010,
            close_reason: WindowCloseReason::ScheduledRollover,
            total_observed_samples: reserve_cnt + release_cnt,
            accepted_samples: reserve_cnt + release_cnt,
            dropped_samples: 0,
            stale_samples_rejected: 0,
            mismatched_pin_samples_rejected: 0,
            suppressed_cohort_buckets: 0,
            public_buckets: buckets,
            window_digest: AdmitDigest([0u8; 32]),
        };
        w.window_digest = w.compute_digest();
        w
    };
    let w_a = mk_win(b"bid_a", 1, 80, 20);
    let w_b = mk_win(b"bid_b", 2, 20, 80);
    assert!(matches!(
        DriftReport::detect(&w_a, &w_b, DEFAULT_DRIFT_THRESHOLD_PPM, 10),
        Err(ProfileError::MalformedRecord(_))
    ));

    // Same behavior below threshold => drift_detected = false, invalidates_ranking = false.
    let w_s1 = mk_win(b"bid_same", 1, 55, 45);
    let w_s2 = mk_win(b"bid_same", 2, 50, 50);
    let dr_small = DriftReport::detect(&w_s1, &w_s2, DEFAULT_DRIFT_THRESHOLD_PPM, 10).unwrap();
    assert!(!dr_small.drift_detected);
    assert!(!dr_small.invalidates_ranking);
    assert!(!dr_small.invalidates_proofs);
    assert!(!dr_small.changes_behavior_id);
    assert_eq!(dr_small.max_tv_distance_ppm, 50_000);
}

// ===========================================================================
// TEST 9: Deterministic Vectors (`docs/unification/vectors/profile_privacy_vectors.json`)
// ===========================================================================

#[test]
fn profile_privacy_vectors_json_roundtrip_and_negative_rejection() {
    let vec_path = repo_root().join("docs/unification/vectors/profile_privacy_vectors.json");
    let raw = fs::read_to_string(&vec_path).expect("read profile_privacy_vectors.json");
    let doc = parse_json(&raw).expect("parse profile_privacy_vectors.json");
    assert_eq!(
        doc.req_str("schema_version").unwrap(),
        "wrela.au.profile_privacy_vectors.v1"
    );
    assert_eq!(doc.req_str("package_id").unwrap(), "AU-M2");

    // 1. Validate canonical opt-in policy positive vector + policy_digest.
    let pol_vec = doc.req_object("canonical_policy_vector").unwrap();
    let policy = ProfileOptInPolicy::from_json(pol_vec.req_object("policy").unwrap()).unwrap();
    policy.validate(None, None).unwrap();
    assert_eq!(
        policy.policy_digest().to_hex(),
        pol_vec.req_str("expected_policy_digest").unwrap()
    );

    // 2. Validate positive window + AU-O1 compatible WorkerProfileSnapshot vectors.
    let pos_windows = doc.req_array("positive_window_vectors").unwrap();
    assert!(pos_windows.len() >= 2);
    let mut parsed_windows = Vec::new();
    for entry in pos_windows {
        let win = ProfileWindowRecord::from_json(entry.req_object("window").unwrap()).unwrap();
        assert_eq!(
            win.window_digest.to_hex(),
            entry.req_str("expected_window_digest").unwrap()
        );
        let snap =
            WorkerProfileSnapshot::from_json(entry.req_object("expected_worker_snapshot").unwrap())
                .unwrap();
        assert_eq!(
            snap.snapshot_digest().to_hex(),
            entry.req_str("expected_worker_snapshot_digest").unwrap()
        );
        // Round-trip canonical JSON string strictly.
        let rt = ProfileWindowRecord::from_json(
            &parse_json(&win.to_json().to_canonical_string()).unwrap(),
        )
        .unwrap();
        assert_eq!(rt, win);
        parsed_windows.push(win);
    }

    // 3. Validate pinned drift vector between window 0 and window 1.
    let drift_vec = doc.req_object("drift_vector").unwrap();
    let drift = DriftReport::detect(
        &parsed_windows[0],
        &parsed_windows[1],
        drift_vec.req_u64("drift_threshold_ppm").unwrap(),
        drift_vec.req_u64("min_samples_for_drift").unwrap(),
    )
    .unwrap();
    assert_eq!(
        drift.max_l1_distance_ppm,
        drift_vec.req_u64("expected_max_l1_distance_ppm").unwrap()
    );
    assert_eq!(
        drift.max_tv_distance_ppm,
        drift_vec.req_u64("expected_max_tv_distance_ppm").unwrap()
    );
    assert_eq!(
        drift.drift_detected,
        drift_vec.req_bool("expected_drift_detected").unwrap()
    );
    assert!(!drift.invalidates_proofs);
    assert!(!drift.changes_behavior_id);
    assert_eq!(
        drift.report_digest.to_hex(),
        drift_vec.req_str("expected_report_digest").unwrap()
    );

    // 4. Validate ALL negative vectors fail closed at their exact expected boundary!
    let mut secret_mask = SecretMask::new();
    secret_mask.word_indices.insert(4);
    secret_mask
        .handler_name_args
        .insert(("submit_bid".into(), 1));

    let neg_vectors = doc.req_array("negative_vectors").unwrap();
    assert!(neg_vectors.len() >= 7);
    for neg in neg_vectors {
        let id = neg.req_str("id").unwrap();
        let kind = neg.req_str("kind").unwrap();
        let expected_boundary = neg.req_str("expected_boundary").unwrap();
        let expected_substr = neg.req_str("expected_error_substring").unwrap();

        let err: ProfileError = match kind {
            "policy" => match ProfileOptInPolicy::from_json(neg.req_object("payload").unwrap()) {
                Ok(p) => p
                    .validate(Some(Path::new("/tmp/fake_cas/.cas")), Some(&secret_mask))
                    .expect_err(&format!("negative policy vector '{id}' MUST fail")),
                Err(e) => e,
            },
            "feature_request" => {
                let req =
                    DerivedFeatureRequest::from_json(neg.req_object("payload").unwrap()).unwrap();
                let surf = match neg.req_str("surface").unwrap() {
                    "fleet_export" => ExportSurface::FleetExport,
                    "public_summary" => ExportSurface::PublicSummary,
                    "worker_input" => ExportSurface::WorkerInput,
                    _ => ExportSurface::StoredFile,
                };
                FeatureAuthGate::authorize_request(&policy, &secret_mask, &req, surf)
                    .expect_err(&format!("negative feature vector '{id}' MUST fail"))
            }
            "worker_snapshot" => {
                WorkerProfileSnapshot::from_json(neg.req_object("payload").unwrap())
                    .expect_err(&format!("negative worker_snapshot vector '{id}' MUST fail"))
            }
            "staleness" => {
                let win = &parsed_windows[0];
                let eval_ts = neg.req_u64("evaluate_at_unix_secs").unwrap();
                let assess = FreshnessAssessment::evaluate(win, eval_ts, &policy, false);
                assert!(assess.stale && !assess.eligible_for_ranking);
                ProfileError::StaleProfile {
                    age_secs: assess.age_secs,
                    max_staleness_secs: assess.max_staleness_secs,
                    reason: assess.reason.unwrap_or_default(),
                }
            }
            other => panic!("unexpected negative vector kind '{other}'"),
        };

        assert_eq!(
            err.boundary(),
            expected_boundary,
            "vector '{id}' rejected at wrong boundary: got '{}', expected '{}' ({err})",
            err.boundary(),
            expected_boundary
        );
        let msg = err.to_string();
        assert!(
            msg.contains(expected_substr),
            "vector '{id}' error '{msg}' did not contain expected substring '{expected_substr}'"
        );
    }

    // 5. Prove live `ProfileObserver` reproduces BOTH Regime 1 and Regime 2 pinned vectors 100%!
    let mut live_obs = ProfileObserver::new(
        policy.clone(),
        parsed_windows[0].pin.clone(),
        SecretMask::new(),
        None,
        1_700_000_000,
    )
    .unwrap();
    // Regime 1: 10 alternating (reserve, release) on seats_bitset (cap=64, alu=204)
    for i in 0..10u64 {
        assert!(live_obs.try_enqueue_sample(PublicObservationSample {
            observed_unix_secs: 1_700_000_001 + i * 2,
            service_id: parsed_windows[0].pin.service_id.clone(),
            activation_id: parsed_windows[0].pin.activation_id.clone(),
            behavior_id: parsed_windows[0].pin.behavior_id,
            realization_id: parsed_windows[0].pin.realization_id,
            target_id: parsed_windows[0].pin.target_id,
            plan_id: parsed_windows[0].pin.plan_id,
            host_class: parsed_windows[0].pin.host_class.clone(),
            handler_name: "reserve".into(),
            decision: PublicDecisionKind::Ok,
            public_size_units: 1,
            public_delta_words: 2,
            occupancy_ratio_ppm: compute_occupancy_ppm(1, 64),
            static_cost_alu: 204,
            wall_latency_us: None,
        }));
        assert!(live_obs.try_enqueue_sample(PublicObservationSample {
            observed_unix_secs: 1_700_000_002 + i * 2,
            service_id: parsed_windows[0].pin.service_id.clone(),
            activation_id: parsed_windows[0].pin.activation_id.clone(),
            behavior_id: parsed_windows[0].pin.behavior_id,
            realization_id: parsed_windows[0].pin.realization_id,
            target_id: parsed_windows[0].pin.target_id,
            plan_id: parsed_windows[0].pin.plan_id,
            host_class: parsed_windows[0].pin.host_class.clone(),
            handler_name: "release".into(),
            decision: PublicDecisionKind::Ok,
            public_size_units: 0,
            public_delta_words: 2,
            occupancy_ratio_ppm: compute_occupancy_ppm(0, 64),
            static_cost_alu: 204,
            wall_latency_us: None,
        }));
    }
    let (live_r1_art, _) = live_obs
        .seal_window(1_700_000_050, WindowCloseReason::ScheduledRollover)
        .unwrap();
    let live_r1 = live_r1_art.unwrap().window;
    assert_eq!(
        live_r1, parsed_windows[0],
        "live Regime 1 must match pinned vector"
    );

    // Regime 2: 42 consecutive reserves (count 1..=42 out of cap 64) ending at t=1700000060.
    for count in 1..=42u64 {
        let ts = if count == 42 {
            1_700_000_060
        } else {
            1_700_000_050
        };
        assert!(live_obs.try_enqueue_sample(PublicObservationSample {
            observed_unix_secs: ts,
            service_id: parsed_windows[1].pin.service_id.clone(),
            activation_id: parsed_windows[1].pin.activation_id.clone(),
            behavior_id: parsed_windows[1].pin.behavior_id,
            realization_id: parsed_windows[1].pin.realization_id,
            target_id: parsed_windows[1].pin.target_id,
            plan_id: parsed_windows[1].pin.plan_id,
            host_class: parsed_windows[1].pin.host_class.clone(),
            handler_name: "reserve".into(),
            decision: PublicDecisionKind::Ok,
            public_size_units: count,
            public_delta_words: 2,
            occupancy_ratio_ppm: compute_occupancy_ppm(count, 64),
            static_cost_alu: 204,
            wall_latency_us: None,
        }));
    }
    let (live_r2_art, live_drift_opt) = live_obs
        .seal_window(1_700_000_060, WindowCloseReason::ScheduledRollover)
        .unwrap();
    let live_r2 = live_r2_art.unwrap().window;
    let live_drift = live_drift_opt.unwrap();
    let live_r2_snap = live_obs
        .export_worker_snapshot(&live_r2, 1_700_000_065, None, true)
        .unwrap();
    let pinned_r2_snap = WorkerProfileSnapshot::from_json(
        pos_windows[1]
            .req_object("expected_worker_snapshot")
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        live_r2, parsed_windows[1],
        "live Regime 2 must match pinned vector"
    );
    assert_eq!(live_r2_snap, pinned_r2_snap);
    assert_eq!(
        live_r2_snap.snapshot_digest().to_hex(),
        pos_windows[1]
            .req_str("expected_worker_snapshot_digest")
            .unwrap()
    );
    assert_eq!(live_drift.report_digest, drift.report_digest);
}

// ===========================================================================
// TEST 10: Adversarial Complementary Suppression & `opseq`-`handler` Coupling
//          Across ALL 4 Export Surfaces
// ===========================================================================

fn assert_no_residual_leak_across_families(
    surface_name: &str,
    buckets: &BTreeMap<String, u64>,
    accepted_samples: u64,
    policy: &ProfileOptInPolicy,
    surface: ExportSurface,
) {
    let handler_enabled = policy
        .allowed_features
        .contains(&AllowedFeature::HandlerFrequencies);
    let handler_eff_min =
        policy.effective_min_cohort_size(AllowedFeature::HandlerFrequencies, surface);

    let mut by_fam: BTreeMap<&'static str, BTreeMap<&str, u64>> = BTreeMap::new();
    for (k, &v) in buckets {
        let fam = bucket_family_name(k).expect("valid family");
        by_fam.entry(fam).or_default().insert(k.as_str(), v);
    }

    let kept_handlers: BTreeSet<&str> = by_fam
        .get("handler")
        .into_iter()
        .flat_map(|m| m.keys())
        .filter_map(|k| k.strip_prefix("handler:"))
        .collect();

    for (fam, fam_map) in &by_fam {
        let eff_min = match *fam {
            "size" => policy.effective_min_cohort_size(AllowedFeature::PublicSizeBuckets, surface),
            "handler" | "decision" => handler_eff_min,
            "occ" => policy.effective_min_cohort_size(AllowedFeature::OccupancyBuckets, surface),
            "delta" => policy.effective_min_cohort_size(AllowedFeature::DeltaBuckets, surface),
            "opseq" => {
                let base =
                    policy.effective_min_cohort_size(AllowedFeature::AllowedOpSequences, surface);
                if handler_enabled {
                    base.max(handler_eff_min)
                } else {
                    base
                }
            }
            "cost_alu" | "lat_us" => {
                policy.effective_min_cohort_size(AllowedFeature::AggregateCostLatency, surface)
            }
            other => panic!("unexpected family '{other}' on {surface_name}"),
        };
        let fam_total = if *fam == "opseq" {
            accepted_samples.saturating_sub(1)
        } else {
            accepted_samples
        };
        let mut kept_sum = 0u64;
        for (k, &v) in fam_map {
            assert!(
                v >= eff_min,
                "{surface_name}: bucket '{k}'={v} violates eff_min={eff_min}"
            );
            kept_sum = kept_sum.saturating_add(v);
            if *fam == "opseq" && handler_enabled {
                let (h1, h2) = k
                    .strip_prefix("opseq:")
                    .and_then(|r| r.split_once(':'))
                    .expect("valid opseq key");
                assert!(
                    kept_handlers.contains(h1) && kept_handlers.contains(h2),
                    "{surface_name}: opseq '{k}' leaked suppressed handler (kept_handlers={kept_handlers:?})"
                );
            }
        }
        let residual = fam_total.saturating_sub(kept_sum);
        assert!(
            residual == 0 || residual >= eff_min,
            "{surface_name}: family '{fam}' leaks suppressed residual {residual} (0 < {residual} < eff_min={eff_min}, fam_total={fam_total}, kept_sum={kept_sum}, buckets={fam_map:?})"
        );
    }
}

#[test]
fn adversarial_complementary_suppression_and_opseq_handler_coupling_all_surfaces() {
    let dir = temp_dir("adv_comp_supp");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();

    let bid = AdmitBehaviorId::new(sha256(b"comp_supp_bid"));
    let rid = sha256(b"comp_supp_rid");
    let tdesc = TargetDescriptor::rv64im_default();
    let tid = tdesc.target_id();
    let pid = ExecutionPlanDescriptor::serial_for_target(&tdesc, rid, 1).execution_plan_id();
    let pin = ProfilePin {
        service_id: "seats-booking-svc".into(),
        activation_id: "act-cs".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
    };
    let mk = |ts: u64,
              handler: &str,
              decision: PublicDecisionKind,
              size: u64,
              delta: u64,
              occ: Option<u64>| PublicObservationSample {
        observed_unix_secs: ts,
        service_id: "seats-booking-svc".into(),
        activation_id: "act-cs".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
        handler_name: handler.into(),
        decision,
        public_size_units: size,
        public_delta_words: delta,
        occupancy_ratio_ppm: occ,
        static_cost_alu: 100,
        wall_latency_us: None,
    };

    // -----------------------------------------------------------------------
    // Attack A: 9 `reserve/Ok` + 1 singleton `release/Reject` (eff_min = 5)
    // -----------------------------------------------------------------------
    let policy_k5 = make_seats_policy(dir.join("p_attack_a"), 5);
    let mut obs_a = ProfileObserver::new(
        policy_k5.clone(),
        pin.clone(),
        SecretMask::new(),
        Some(cas_root.clone()),
        1_700_000_000,
    )
    .unwrap();
    for i in 0..9u64 {
        assert!(obs_a.try_enqueue_sample(mk(
            1_700_000_001 + i,
            "reserve",
            PublicDecisionKind::Ok,
            2,
            2,
            Some(50_000),
        )));
    }
    // Singleton outlier with `occ = None` to also exercise cross-family None-differencing!
    assert!(obs_a.try_enqueue_sample(mk(
        1_700_000_010,
        "release",
        PublicDecisionKind::Reject,
        99,
        0,
        None,
    )));
    let (art_a_opt, _) = obs_a
        .seal_window(1_700_000_020, WindowCloseReason::ManualFlush)
        .unwrap();
    let art_a = art_a_opt.unwrap();
    let wk_a = obs_a
        .export_worker_snapshot(&art_a.window, 1_700_000_025, None, true)
        .unwrap();
    let fl_a = obs_a
        .export_fleet_summary(&art_a.window, 1_700_000_025, None)
        .unwrap();
    let pb_a = obs_a
        .export_public_summary(&art_a.window, 1_700_000_025, None)
        .unwrap();

    for (name, buckets, surf) in [
        (
            "stored",
            &art_a.window.public_buckets,
            ExportSurface::StoredFile,
        ),
        ("worker", &wk_a.feature_buckets, ExportSurface::WorkerInput),
        ("fleet", &fl_a.public_buckets, ExportSurface::FleetExport),
        ("public", &pb_a.public_buckets, ExportSurface::PublicSummary),
    ] {
        assert_no_residual_leak_across_families(name, buckets, 10, &policy_k5, surf);
        assert!(
            !buckets.contains_key("handler:reserve"),
            "{name} must suppress handler:reserve"
        );
        assert!(
            !buckets.contains_key("handler:release"),
            "{name} must suppress handler:release"
        );
        assert!(
            !buckets.contains_key("decision:ok"),
            "{name} must suppress decision:ok"
        );
        assert!(
            !buckets.contains_key("decision:reject"),
            "{name} must suppress decision:reject"
        );
        assert!(
            !buckets.contains_key("size:1_4"),
            "{name} must suppress size:1_4"
        );
        assert!(
            !buckets.contains_key("delta:2_4"),
            "{name} must suppress delta:2_4"
        );
        assert!(
            !buckets.contains_key("occ:1_25pct"),
            "{name} must suppress occ:1_25pct (None remainder=1<5)"
        );
        assert!(
            !buckets.keys().any(|k| k.starts_with("opseq:")),
            "{name} must suppress all opseq buckets when handlers are suppressed"
        );
        // Only cost_alu:65_256 = 10 (residual = 0) survives cleanly without leaking anything!
        assert_eq!(buckets.get("cost_alu:65_256"), Some(&10));
    }

    // Exact-singleton window (accepted_samples = 1) -> empty across ALL 4 surfaces!
    assert!(obs_a.try_enqueue_sample(mk(
        1_700_000_030,
        "reserve",
        PublicDecisionKind::Ok,
        2,
        2,
        Some(50_000),
    )));
    let (single_art, _) = obs_a
        .seal_window(1_700_000_035, WindowCloseReason::ManualFlush)
        .unwrap();
    let single_art = single_art.unwrap();
    assert!(single_art.window.public_buckets.is_empty());
    let single_wk = obs_a
        .export_worker_snapshot(&single_art.window, 1_700_000_040, None, false)
        .unwrap();
    assert_eq!(
        single_wk.visibility_scope,
        WorkerProfileVisibility::NoProfile
    );
    assert!(single_wk.feature_buckets.is_empty());
    assert!(
        obs_a
            .export_fleet_summary(&single_art.window, 1_700_000_040, None)
            .unwrap()
            .public_buckets
            .is_empty()
    );
    assert!(
        obs_a
            .export_public_summary(&single_art.window, 1_700_000_040, None)
            .unwrap()
            .public_buckets
            .is_empty()
    );

    // -----------------------------------------------------------------------
    // Attack B: `handler min = 10` vs `opseq min = 5`
    // 15 reserve, 15 cancel, 6 release_a, 6 release_b (total = 42, transitions = 41).
    // `release_a` (6<10) and `release_b` (6<10) are suppressed in `handler` (R=12>=10),
    // so `reserve` (15) & `cancel` (15) survive, while `opseq:release_a:release_a` (5)
    // and `opseq:release_b:release_b` (5) MUST NOT leak via `opseq`!
    // -----------------------------------------------------------------------
    let mut policy_h10 = make_seats_policy(dir.join("p_attack_b"), 5);
    policy_h10.allowed_handlers.insert("cancel".into());
    policy_h10.allowed_handlers.insert("release_a".into());
    policy_h10.allowed_handlers.insert("release_b".into());
    policy_h10.release_rules.insert(
        AllowedFeature::HandlerFrequencies,
        FeatureReleaseRule::public_coarse("rule_handler_frequencies", 10),
    );
    policy_h10.release_rules.insert(
        AllowedFeature::AllowedOpSequences,
        FeatureReleaseRule::public_coarse("rule_allowed_op_sequences", 5),
    );
    let mut obs_b = ProfileObserver::new(
        policy_h10.clone(),
        pin.clone(),
        SecretMask::new(),
        Some(cas_root.clone()),
        1_700_000_000,
    )
    .unwrap();
    let mut ts = 1_700_000_001u64;
    for (h, cnt) in [
        ("reserve", 15u64),
        ("cancel", 15u64),
        ("release_a", 6u64),
        ("release_b", 6u64),
    ] {
        for _ in 0..cnt {
            assert!(obs_b.try_enqueue_sample(mk(
                ts,
                h,
                PublicDecisionKind::Ok,
                2,
                2,
                Some(50_000),
            )));
            ts += 1;
        }
    }
    let (art_b_opt, _) = obs_b
        .seal_window(1_700_000_100, WindowCloseReason::ManualFlush)
        .unwrap();
    let art_b = art_b_opt.unwrap();
    let wk_b = obs_b
        .export_worker_snapshot(&art_b.window, 1_700_000_105, None, true)
        .unwrap();
    let fl_b = obs_b
        .export_fleet_summary(&art_b.window, 1_700_000_105, None)
        .unwrap();
    let pb_b = obs_b
        .export_public_summary(&art_b.window, 1_700_000_105, None)
        .unwrap();

    for (name, buckets, surf) in [
        (
            "stored",
            &art_b.window.public_buckets,
            ExportSurface::StoredFile,
        ),
        ("worker", &wk_b.feature_buckets, ExportSurface::WorkerInput),
        ("fleet", &fl_b.public_buckets, ExportSurface::FleetExport),
        ("public", &pb_b.public_buckets, ExportSurface::PublicSummary),
    ] {
        assert_no_residual_leak_across_families(name, buckets, 42, &policy_h10, surf);
        assert_eq!(buckets.get("handler:reserve"), Some(&15));
        assert_eq!(buckets.get("handler:cancel"), Some(&15));
        assert!(!buckets.contains_key("handler:release_a"));
        assert!(!buckets.contains_key("handler:release_b"));
        assert!(
            !buckets
                .keys()
                .any(|k| k.contains("release_a") || k.contains("release_b")),
            "{name}: suppressed handler leaked via opseq: {buckets:?}"
        );
        assert_eq!(buckets.get("opseq:reserve:reserve"), Some(&14));
        assert_eq!(buckets.get("opseq:cancel:cancel"), Some(&14));
    }

    // Export-time complementary suppression: seal window at k=5 with 14 reserve + 6 release (total 20),
    // then export through stricter k=10 observer -> MUST suppress both handler:release AND handler:reserve
    // plus all opseq on worker/fleet/public!
    let mut obs_seal5 = ProfileObserver::new(
        policy_k5.clone(),
        pin.clone(),
        SecretMask::new(),
        Some(cas_root.clone()),
        1_700_000_000,
    )
    .unwrap();
    for i in 0..14u64 {
        obs_seal5.try_enqueue_sample(mk(
            1_700_000_001 + i,
            "reserve",
            PublicDecisionKind::Ok,
            2,
            2,
            Some(50_000),
        ));
    }
    for i in 0..6u64 {
        obs_seal5.try_enqueue_sample(mk(
            1_700_000_020 + i,
            "release",
            PublicDecisionKind::Ok,
            2,
            2,
            Some(50_000),
        ));
    }
    let (sealed_k5, _) = obs_seal5
        .seal_window(1_700_000_030, WindowCloseReason::ManualFlush)
        .unwrap();
    let sealed_k5 = sealed_k5.unwrap().window;
    assert_eq!(sealed_k5.public_buckets.get("handler:reserve"), Some(&14));
    assert_eq!(sealed_k5.public_buckets.get("handler:release"), Some(&6));

    let mut policy_k10 = make_seats_policy(dir.join("p_export_k10"), 10);
    policy_k10.min_samples_for_drift = 10;
    let obs_export10 = ProfileObserver::new(
        policy_k10.clone(),
        pin,
        SecretMask::new(),
        Some(cas_root),
        1_700_000_000,
    )
    .unwrap();
    let wk10 = obs_export10
        .export_worker_snapshot(&sealed_k5, 1_700_000_040, None, true)
        .unwrap();
    let fl10 = obs_export10
        .export_fleet_summary(&sealed_k5, 1_700_000_040, None)
        .unwrap();
    let pb10 = obs_export10
        .export_public_summary(&sealed_k5, 1_700_000_040, None)
        .unwrap();
    for (name, buckets, surf) in [
        (
            "export_k10_worker",
            &wk10.feature_buckets,
            ExportSurface::WorkerInput,
        ),
        (
            "export_k10_fleet",
            &fl10.public_buckets,
            ExportSurface::FleetExport,
        ),
        (
            "export_k10_public",
            &pb10.public_buckets,
            ExportSurface::PublicSummary,
        ),
    ] {
        assert_no_residual_leak_across_families(name, buckets, 20, &policy_k10, surf);
        assert!(!buckets.contains_key("handler:reserve"));
        assert!(!buckets.contains_key("handler:release"));
        assert!(!buckets.keys().any(|k| k.starts_with("opseq:")));
    }

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 11: Adversarial Closed-Allowlist `FeatureAuthGate` Bypass Regression
// ===========================================================================

#[test]
fn adversarial_feature_auth_gate_closed_allowlists_reject_all_bypasses() {
    let dir = temp_dir("adv_auth_gate");
    let mut secret_mask = SecretMask::new();
    secret_mask.word_indices.insert(4);
    secret_mask
        .handler_name_args
        .insert(("submit_bid".into(), 1));
    secret_mask.handler_args.insert((1, 1));

    let secret_policy = make_secret_safe_policy(
        "secret-auction-svc",
        dir.join("p_secret"),
        &["open", "submit_bid", "close"],
    );
    let public_policy = make_seats_policy(dir.join("p_public"), 5);

    // 1. ALL arbitrary cohort keys rejected fail-closed (`Some(...)` never allowed)!
    for ck in [
        "per-user",
        "customer_id",
        "tenant_id",
        "per_buyer",
        "wallet_addr",
        "uid",
        "shard_alpha",
    ] {
        let req = DerivedFeatureRequest {
            feature_id: "handler_counts".into(),
            feature_kind: "handler_frequencies".into(),
            source_fields: vec!["handler_name".into()],
            source_word_indices: vec![],
            source_handler_args: vec![],
            release_rule_id: Some("sec_rule_handler_frequencies".into()),
            cohort_key: Some(ck.into()),
            is_private_derivative: false,
        };
        let err = FeatureAuthGate::authorize_request(
            &secret_policy,
            &secret_mask,
            &req,
            ExportSurface::StoredFile,
        )
        .unwrap_err();
        assert!(
            matches!(err, ProfileError::IdentifyingCohortKey { .. }),
            "cohort_key '{ck}' MUST fail closed as IdentifyingCohortKey, got {err:?}"
        );
    }

    // 2. Non-allowlisted `source_fields`, empty `source_fields`, and uncleared timing fields rejected!
    for bad_fields in [
        vec![],
        vec!["bidder_hash".to_string()],
        vec!["custom_proxy".to_string()],
        vec!["public_size_units".to_string()], // wrong feature allowlist for handler_frequencies!
    ] {
        let req = DerivedFeatureRequest {
            feature_id: "handler_counts".into(),
            feature_kind: "handler_frequencies".into(),
            source_fields: bad_fields.clone(),
            source_word_indices: vec![],
            source_handler_args: vec![],
            release_rule_id: Some("sec_rule_handler_frequencies".into()),
            cohort_key: None,
            is_private_derivative: false,
        };
        let err = FeatureAuthGate::authorize_request(
            &secret_policy,
            &secret_mask,
            &req,
            ExportSurface::StoredFile,
        )
        .unwrap_err();
        assert!(
            matches!(err, ProfileError::SecretCorrelatedFeature { .. }),
            "source_fields {bad_fields:?} MUST fail closed, got {err:?}"
        );
    }

    for timing_field in [
        "wall_latency_us",
        "primary_exec_us",
        "total_latency_us",
        "fsync_us",
    ] {
        let req = DerivedFeatureRequest {
            feature_id: "cost_timing_probe".into(),
            feature_kind: "aggregate_cost_latency".into(),
            source_fields: vec![timing_field.into()],
            source_word_indices: vec![],
            source_handler_args: vec![],
            release_rule_id: Some("sec_rule_aggregate_cost_latency".into()),
            cohort_key: None,
            is_private_derivative: false,
        };
        let err = FeatureAuthGate::authorize_request(
            &secret_policy,
            &secret_mask,
            &req,
            ExportSurface::StoredFile,
        )
        .unwrap_err();
        assert!(
            matches!(err, ProfileError::SecretTimingChannelNotCleared(_)),
            "timing field '{timing_field}' on secret service MUST fail closed, got {err:?}"
        );

        // Also rejected when policy has allow_wall_latency=true on secret-bearing mask without clearance!
        let req_pub = DerivedFeatureRequest {
            feature_id: "cost_timing_probe".into(),
            feature_kind: "aggregate_cost_latency".into(),
            source_fields: vec![timing_field.into()],
            source_word_indices: vec![],
            source_handler_args: vec![],
            release_rule_id: Some("rule_aggregate_cost_latency".into()),
            cohort_key: None,
            is_private_derivative: false,
        };
        assert!(matches!(
            FeatureAuthGate::authorize_request(
                &public_policy,
                &secret_mask,
                &req_pub,
                ExportSurface::StoredFile,
            ),
            Err(ProfileError::SecretTimingChannelNotCleared(_))
        ));
        // Positive control: allowed on non-secret service with allow_wall_latency=true!
        assert_eq!(
            FeatureAuthGate::authorize_request(
                &public_policy,
                &SecretMask::new(),
                &req_pub,
                ExportSurface::StoredFile,
            )
            .unwrap(),
            AllowedFeature::AggregateCostLatency
        );
    }

    // 3. Normalized private-derivative screening catches obfuscated names even with is_private_derivative=false!
    for obfuscated in [
        "learnedWeights",
        "modelWeights",
        "proposed-constants",
        "tuned_constants",
        "rankerWeights",
        "Learned_Weight_V2",
    ] {
        let req = DerivedFeatureRequest {
            feature_id: obfuscated.into(),
            feature_kind: "handler_frequencies".into(),
            source_fields: vec!["handler_name".into()],
            source_word_indices: vec![],
            source_handler_args: vec![],
            release_rule_id: Some("sec_rule_handler_frequencies".into()),
            cohort_key: None,
            is_private_derivative: false,
        };
        let err = FeatureAuthGate::authorize_request(
            &secret_policy,
            &secret_mask,
            &req,
            ExportSurface::WorkerInput,
        )
        .unwrap_err();
        assert!(
            matches!(err, ProfileError::UnapprovedPrivateDerivative(_)),
            "obfuscated private derivative '{obfuscated}' MUST fail closed, got {err:?}"
        );
    }

    // 4. Case-insensitive secret handler arg check + total rejection of raw `source_handler_args`!
    for (hname, idx) in [("SUBMIT_BID", 1), ("Submit_Bid", 0), ("open", 0)] {
        let req = DerivedFeatureRequest {
            feature_id: "handler_arg_probe".into(),
            feature_kind: "public_size_buckets".into(),
            source_fields: vec!["public_size_units".into()],
            source_word_indices: vec![],
            source_handler_args: vec![(hname.into(), idx)],
            release_rule_id: Some("sec_rule_public_size_buckets".into()),
            cohort_key: None,
            is_private_derivative: false,
        };
        let err = FeatureAuthGate::authorize_request(
            &secret_policy,
            &secret_mask,
            &req,
            ExportSurface::StoredFile,
        )
        .unwrap_err();
        assert!(
            matches!(err, ProfileError::SecretCorrelatedFeature { .. }),
            "source_handler_args ({hname}, {idx}) MUST fail closed, got {err:?}"
        );
    }

    // 5. `validate_bucket_key` closed vocabularies, timing-channel gate, and `allowed_handlers` enforcement!
    assert!(matches!(
        FeatureAuthGate::validate_bucket_key(&secret_policy, &secret_mask, "lat_us:0_100"),
        Err(ProfileError::SecretTimingChannelNotCleared(_))
    ));
    assert!(matches!(
        FeatureAuthGate::validate_bucket_key(&public_policy, &secret_mask, "lat_us:0_100"),
        Err(ProfileError::SecretTimingChannelNotCleared(_))
    ));
    assert_eq!(
        FeatureAuthGate::validate_bucket_key(&public_policy, &SecretMask::new(), "lat_us:0_100")
            .unwrap(),
        AllowedFeature::AggregateCostLatency
    );

    for bad_bucket in [
        "size:bid_12345",
        "size:arbitrary",
        "occ:99pct",
        "delta:999",
        "decision:custom",
        "cost_alu:exact_42",
        "lat_us:exact_77",
        "handler:unlisted_admin",
        "opseq:foo:bar",
        "opseq:reserve:unlisted_admin",
        "opseq:reserve:unknown",
        "opseq:reserve:release:extra",
    ] {
        let err =
            FeatureAuthGate::validate_bucket_key(&public_policy, &SecretMask::new(), bad_bucket)
                .unwrap_err();
        assert_eq!(
            err.boundary(),
            "feature_authorization",
            "arbitrary/unlisted bucket key '{bad_bucket}' MUST fail closed at feature_authorization, got {err:?}"
        );
    }

    // Positive controls for closed bucket vocabularies!
    for good_bucket in [
        "size:0",
        "size:1_4",
        "occ:0pct",
        "occ:76_100pct",
        "delta:2_4",
        "decision:ok",
        "decision:capability_denied",
        "cost_alu:65_256",
        "lat_us:101_1000",
        "handler:reserve",
        "handler:unknown",
        "opseq:reserve:release",
    ] {
        FeatureAuthGate::validate_bucket_key(&public_policy, &SecretMask::new(), good_bucket)
            .unwrap_or_else(|e| panic!("valid bucket '{good_bucket}' should pass: {e}"));
    }

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 12: Overflow-Free Exact Integer Drift (`u64::MAX`, `2e16`) &
//          `min_samples_for_drift == 0` Fail-Closed Guard
// ===========================================================================

#[test]
fn adversarial_drift_overflow_free_u64_max_and_zero_min_samples_guard() {
    // 1. `u64::MAX` disjoint and identical histograms (zero overflow / panic!).
    let mut a_max = BTreeMap::new();
    a_max.insert("size:1_4", u64::MAX);
    let mut b_max = BTreeMap::new();
    b_max.insert("size:17_64", u64::MAX);
    assert_eq!(
        exact_integer_l1_tv_ppm(&a_max, u64::MAX, &b_max, u64::MAX),
        (2_000_000, 1_000_000)
    );
    assert_eq!(
        exact_integer_l1_tv_ppm(&a_max, u64::MAX, &a_max, u64::MAX),
        (0, 0)
    );

    // 2. `20_000_000_000_000_000` (2e16) previously panicked u128 multiplication!
    const BIG: u64 = 20_000_000_000_000_000;
    let mut a_big = BTreeMap::new();
    a_big.insert("handler:reserve", BIG);
    let mut b_big = BTreeMap::new();
    b_big.insert("handler:release", BIG);
    assert_eq!(
        exact_integer_l1_tv_ppm(&a_big, BIG, &b_big, BIG),
        (2_000_000, 1_000_000)
    );
    assert_eq!(exact_integer_l1_tv_ppm(&a_big, BIG, &a_big, BIG), (0, 0));

    // 80/20 vs 20/80 at 2e16 scale -> exact (1_200_000, 600_000) ppm!
    let mut s1 = BTreeMap::new();
    s1.insert("handler:reserve", 16_000_000_000_000_000u64);
    s1.insert("handler:release", 4_000_000_000_000_000u64);
    let mut s2 = BTreeMap::new();
    s2.insert("handler:reserve", 4_000_000_000_000_000u64);
    s2.insert("handler:release", 16_000_000_000_000_000u64);
    assert_eq!(
        exact_integer_l1_tv_ppm(&s1, BIG, &s2, BIG),
        (1_200_000, 600_000)
    );

    // 3. Multi-bucket u64::MAX sum exceeding u64::MAX (sum = 2 * u64::MAX in u128!).
    let mut a_multi = BTreeMap::new();
    a_multi.insert("size:1_4", u64::MAX);
    a_multi.insert("size:5_16", u64::MAX);
    let total_multi = u128::from(u64::MAX) * 2;
    assert_eq!(
        exact_integer_l1_tv_ppm_u128(&a_multi, total_multi, &b_max, u128::from(u64::MAX)),
        (2_000_000, 1_000_000)
    );
    assert_eq!(
        exact_integer_l1_tv_ppm_u128(&a_multi, total_multi, &a_multi, total_multi),
        (0, 0)
    );

    // 4. End-to-end `DriftReport::detect` with `u64::MAX` counts + `min_samples_for_drift == 0` guard!
    let tdesc = TargetDescriptor::rv64im_default();
    let tid = tdesc.target_id();
    let pid =
        ExecutionPlanDescriptor::serial_for_target(&tdesc, sha256(b"r"), 1).execution_plan_id();
    let bid = AdmitBehaviorId::new(sha256(b"overflow_drift_bid"));
    let mk_win = |rev: u64, buckets: BTreeMap<String, u64>| {
        let mut w = ProfileWindowRecord {
            schema_kind: PROFILE_SCHEMA_KIND.into(),
            schema_version: PROFILE_SCHEMA_VERSION,
            profile_id: format!("svc:r{rev}"),
            profile_revision: rev,
            window_seq: rev,
            pin: ProfilePin {
                service_id: "svc".into(),
                activation_id: "act-1".into(),
                behavior_id: bid,
                realization_id: sha256(b"r"),
                target_id: tid,
                plan_id: pid,
                host_class: "x86_64-linux-rv64".into(),
            },
            policy_digest: sha256(b"pol"),
            window_start_unix_secs: 1_700_000_000,
            window_end_unix_secs: 1_700_000_010,
            close_reason: WindowCloseReason::ScheduledRollover,
            total_observed_samples: u64::MAX,
            accepted_samples: u64::MAX,
            dropped_samples: 0,
            stale_samples_rejected: 0,
            mismatched_pin_samples_rejected: 0,
            suppressed_cohort_buckets: 0,
            public_buckets: buckets,
            window_digest: AdmitDigest([0u8; 32]),
        };
        w.window_digest = w.compute_digest();
        w
    };

    let mut wb1 = BTreeMap::new();
    wb1.insert("size:1_4".to_string(), u64::MAX);
    wb1.insert("size:5_16".to_string(), u64::MAX);
    wb1.insert("handler:reserve".to_string(), BIG);
    let mut wb2 = BTreeMap::new();
    wb2.insert("size:17_64".to_string(), u64::MAX);
    // Deliberately omit `handler` from wb2 to verify n_b == 0 -> comparable = false!

    let w1 = mk_win(1, wb1);
    let w2 = mk_win(2, wb2);

    // min_samples_for_drift == 0 MUST fail closed!
    let err = DriftReport::detect(&w1, &w2, DEFAULT_DRIFT_THRESHOLD_PPM, 0).unwrap_err();
    assert!(matches!(err, ProfileError::InvalidPolicy(_)));

    let dr = DriftReport::detect(&w1, &w2, DEFAULT_DRIFT_THRESHOLD_PPM, 10).unwrap();
    assert!(dr.drift_detected);
    assert_eq!(dr.per_family_distances["size"].l1_distance_ppm, 2_000_000);
    assert_eq!(dr.per_family_distances["size"].tv_distance_ppm, 1_000_000);
    assert!(!dr.per_family_distances["handler"].comparable);
    assert_eq!(dr.per_family_distances["handler"].tv_distance_ppm, 0);
}

// ===========================================================================
// TEST 13: Prevent Staleness & Retention Clock Laundering via Delayed Seal
// ===========================================================================

#[test]
fn adversarial_staleness_retention_clock_laundering_prevented() {
    let dir = temp_dir("clock_laundering");
    let cas_root = dir.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    let profile_dir = dir.join("profiles");

    let mut policy = make_seats_policy(profile_dir.clone(), 5);
    policy.max_staleness_secs = 60;
    policy.retention_secs = 300;
    policy.min_samples_for_drift = 5;

    let bid = AdmitBehaviorId::new(sha256(b"launder_bid"));
    let rid = sha256(b"launder_rid");
    let tdesc = TargetDescriptor::rv64im_default();
    let tid = tdesc.target_id();
    let pid = ExecutionPlanDescriptor::serial_for_target(&tdesc, rid, 1).execution_plan_id();
    let pin = ProfilePin {
        service_id: "seats-booking-svc".into(),
        activation_id: "act-launder".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
    };

    let mut observer = ProfileObserver::new(
        policy,
        pin,
        SecretMask::new(),
        Some(cas_root),
        1_700_000_000,
    )
    .unwrap();

    // Ingest 6 samples at t = 1_700_000_000 and drain immediately while fresh.
    for _ in 0..6 {
        assert!(observer.try_enqueue_sample(PublicObservationSample {
            observed_unix_secs: 1_700_000_000,
            service_id: "seats-booking-svc".into(),
            activation_id: "act-launder".into(),
            behavior_id: bid,
            realization_id: rid,
            target_id: tid,
            plan_id: pid,
            host_class: "x86_64-linux-rv64".into(),
            handler_name: "reserve".into(),
            decision: PublicDecisionKind::Ok,
            public_size_units: 2,
            public_delta_words: 2,
            occupancy_ratio_ppm: Some(50_000),
            static_cost_alu: 100,
            wall_latency_us: None,
        }));
    }
    assert_eq!(observer.drain_ring(1_700_000_005), 6);

    // Attempt clock laundering by sealing 500s later at t = 1_700_000_500!
    let (art_opt, _) = observer
        .seal_window(1_700_000_500, WindowCloseReason::ManualFlush)
        .unwrap();
    let art = art_opt.unwrap();
    assert_eq!(
        art.window.window_end_unix_secs, 1_700_000_000,
        "window_end MUST stay pinned to last_sample_unix_secs, never advanced to seal time"
    );

    // Evaluate at t = 1_700_000_510 -> MUST be stale=true, expired=true, eligible_for_ranking=false!
    let assess = observer.assess_freshness(&art.window, 1_700_000_510, None);
    assert!(assess.stale);
    assert!(assess.expired);
    assert!(!assess.eligible_for_ranking);
    assert_eq!(assess.age_secs, 510);

    let err = observer
        .export_worker_snapshot(&art.window, 1_700_000_510, None, true)
        .unwrap_err();
    assert_eq!(err.boundary(), "staleness_gate");
    assert!(matches!(err, ProfileError::StaleProfile { .. }));

    // Expired file MUST be immediately prunable at t = 1_700_000_510!
    let prune = observer.prune_expired_storage(1_700_000_510).unwrap();
    assert_eq!(prune.deleted_expired, 1);
    assert_eq!(prune.retained_files, 0);

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// TEST 14: `host_class` Handoff Split + Polish Invariants (Storage `.cas`,
//          Frame-Redacted Latency Gating, Export Integrity Verification)
// ===========================================================================

#[test]
fn regression_host_class_handoff_and_polish_invariants() {
    let dir = temp_dir("host_class_handoff");
    let custom_cas = dir.join("custom_verified_store");
    fs::create_dir_all(&custom_cas).unwrap();

    // Polish 1: Unconditional `.cas` component check STILL rejects `.cas` even with custom `cas_root`!
    let mut bad_cas_policy = make_seats_policy(dir.join("other/.cas/profiles"), 5);
    let err = bad_cas_policy
        .validate(Some(&custom_cas), None)
        .unwrap_err();
    assert_eq!(err.boundary(), "storage_isolation");
    bad_cas_policy.destination = ProfileDestination::LocalDirectory(dir.join("profiles"));
    bad_cas_policy.validate(Some(&custom_cas), None).unwrap();

    let bid = AdmitBehaviorId::new(sha256(b"host_handoff_bid"));
    let rid = sha256(b"host_handoff_rid");
    let tdesc = TargetDescriptor::rv64im_default();
    let tid = tdesc.target_id();
    let pid = ExecutionPlanDescriptor::serial_for_target(&tdesc, rid, 1).execution_plan_id();

    // Identical in ALL 6 other ProfilePin fields — differs ONLY in `host_class`!
    let pin_x86 = ProfilePin {
        service_id: "seats-booking-svc".into(),
        activation_id: "act-same".into(),
        behavior_id: bid,
        realization_id: rid,
        target_id: tid,
        plan_id: pid,
        host_class: "x86_64-linux-rv64".into(),
    };
    let pin_arm = ProfilePin {
        host_class: "aarch64-linux-rv64".into(),
        ..pin_x86.clone()
    };

    let mut obs = ProfileObserver::new(
        bad_cas_policy.clone(),
        pin_x86.clone(),
        SecretMask::new(),
        Some(custom_cas),
        1_700_000_000,
    )
    .unwrap();

    let mk_for_pin = |pin: &ProfilePin, ts: u64, handler: &str| PublicObservationSample {
        observed_unix_secs: ts,
        service_id: pin.service_id.clone(),
        activation_id: pin.activation_id.clone(),
        behavior_id: pin.behavior_id,
        realization_id: pin.realization_id,
        target_id: pin.target_id,
        plan_id: pin.plan_id,
        host_class: pin.host_class.clone(),
        handler_name: handler.into(),
        decision: PublicDecisionKind::Ok,
        public_size_units: 2,
        public_delta_words: 2,
        occupancy_ratio_ppm: Some(50_000),
        static_cost_alu: 100,
        wall_latency_us: None,
    };

    // Buffer 6 x86 incumbent samples + 2 early aarch64 incoming samples BEFORE `on_handoff`.
    for i in 0..6u64 {
        assert!(obs.try_enqueue_sample(mk_for_pin(&pin_x86, 1_700_000_001 + i, "reserve")));
    }
    for i in 0..2u64 {
        assert!(obs.try_enqueue_sample(mk_for_pin(&pin_arm, 1_700_000_010 + i, "release")));
    }

    let (inc_art_opt, _) = obs.on_handoff(pin_arm.clone(), 1_700_000_015).unwrap();
    let inc_art = inc_art_opt.unwrap();
    assert_eq!(inc_art.window.pin.host_class, "x86_64-linux-rv64");
    assert_eq!(inc_art.window.accepted_samples, 6);
    assert_eq!(
        inc_art.window.public_buckets.get("handler:reserve"),
        Some(&6)
    );
    assert!(
        !inc_art
            .window
            .public_buckets
            .contains_key("handler:release")
    );

    // Enqueue 4 more aarch64 samples (total 6) + 1 late stale-host_class sample + 1 wrong service_id sample!
    for i in 0..4u64 {
        assert!(obs.try_enqueue_sample(mk_for_pin(&pin_arm, 1_700_000_020 + i, "release")));
    }
    assert!(obs.try_enqueue_sample(mk_for_pin(&pin_x86, 1_700_000_025, "reserve")));
    let mut wrong_svc = mk_for_pin(&pin_arm, 1_700_000_026, "reserve");
    wrong_svc.service_id = "other-service".into();
    assert!(obs.try_enqueue_sample(wrong_svc));

    let (arm_art_opt, _) = obs
        .seal_window(1_700_000_030, WindowCloseReason::ManualFlush)
        .unwrap();
    let arm_art = arm_art_opt.unwrap();
    assert_eq!(arm_art.window.pin.host_class, "aarch64-linux-rv64");
    assert_eq!(arm_art.window.accepted_samples, 6);
    assert_eq!(arm_art.window.mismatched_pin_samples_rejected, 2);
    assert_eq!(
        arm_art.window.public_buckets.get("handler:release"),
        Some(&6)
    );
    assert!(
        !arm_art
            .window
            .public_buckets
            .contains_key("handler:reserve")
    );

    // Polish 3: Frame redaction flags suppress `wall_latency_us` even when `SecretMask` is empty!
    let base_frame = SidecarEventFrame {
        spec_name: "test".into(),
        behavior_id: bid,
        deploy_id: AdmitDeployId::new(sha256(b"dep")),
        receipt_id: rid,
        kernel_id: CoreKernelId::new(sha256(b"kid")),
        event_seq: 1,
        cmd: 0,
        handler_name: "reserve".into(),
        handler_by_name: None,
        handler_arity: 1,
        public_args: [0, 0, 0],
        redacted_arg_indices: vec![],
        explicit_entropy_seed: None,
        decision: "ok".into(),
        status: 0,
        reply: 0,
        reply_redacted: false,
        durable_seq: 1,
        public_pre_state: vec![0, 0, 64],
        public_post_state: vec![1, 1, 64],
        redacted_word_indices: vec![],
        effects: vec![],
        primary_exec_us: 250,
        total_latency_us: 300,
        fsync_us: 50,
    };
    let clean_sample = PublicObservationSample::from_sidecar_event(
        &base_frame,
        &pin_x86,
        &bad_cas_policy,
        &SecretMask::new(),
        100,
        1_700_000_001,
    );
    assert_eq!(clean_sample.wall_latency_us, Some(300));
    assert_eq!(clean_sample.service_id, pin_x86.service_id);
    assert_eq!(clean_sample.host_class, pin_x86.host_class);

    let mut f_word = base_frame.clone();
    f_word.redacted_word_indices = vec![0];
    assert_eq!(
        PublicObservationSample::from_sidecar_event(
            &f_word,
            &pin_x86,
            &bad_cas_policy,
            &SecretMask::new(),
            100,
            1_700_000_001,
        )
        .wall_latency_us,
        None
    );

    let mut f_arg = base_frame.clone();
    f_arg.redacted_arg_indices = vec![0];
    assert_eq!(
        PublicObservationSample::from_sidecar_event(
            &f_arg,
            &pin_x86,
            &bad_cas_policy,
            &SecretMask::new(),
            100,
            1_700_000_001,
        )
        .wall_latency_us,
        None
    );

    let mut f_reply = base_frame;
    f_reply.reply_redacted = true;
    assert_eq!(
        PublicObservationSample::from_sidecar_event(
            &f_reply,
            &pin_x86,
            &bad_cas_policy,
            &SecretMask::new(),
            100,
            1_700_000_001,
        )
        .wall_latency_us,
        None
    );

    // Polish 4: `export_*` verifies window integrity (tampered digest, inverted bounds, accepted > total)!
    let mut bad_digest = arm_art.window.clone();
    bad_digest.accepted_samples = 5; // breaks digest!
    assert_eq!(
        obs.export_worker_snapshot(&bad_digest, 1_700_000_035, None, true)
            .unwrap_err()
            .boundary(),
        "profile_schema"
    );
    assert_eq!(
        obs.export_fleet_summary(&bad_digest, 1_700_000_035, None)
            .unwrap_err()
            .boundary(),
        "profile_schema"
    );
    assert_eq!(
        obs.export_public_summary(&bad_digest, 1_700_000_035, None)
            .unwrap_err()
            .boundary(),
        "profile_schema"
    );

    let mut inverted_bounds = arm_art.window.clone();
    inverted_bounds.window_start_unix_secs = inverted_bounds.window_end_unix_secs + 10;
    inverted_bounds.window_digest = inverted_bounds.compute_digest();
    assert!(matches!(
        obs.export_worker_snapshot(&inverted_bounds, 1_700_000_035, None, true),
        Err(ProfileError::MalformedRecord(_))
    ));

    let mut accepted_gt_total = arm_art.window.clone();
    accepted_gt_total.total_observed_samples = accepted_gt_total.accepted_samples - 1;
    accepted_gt_total.window_digest = accepted_gt_total.compute_digest();
    assert!(matches!(
        obs.export_fleet_summary(&accepted_gt_total, 1_700_000_035, None),
        Err(ProfileError::MalformedRecord(_))
    ));

    let _ = fs::remove_dir_all(&dir);
}
