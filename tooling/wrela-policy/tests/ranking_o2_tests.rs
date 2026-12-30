//! Comprehensive live adversarial and qualification tests for `AU-O2`
//! ("Rank by eligibility, then compare within a niche", Design Contract F).
//!
//! Uses real Tier 0A `wrela_admit::evidence` TLV records + `validate_admission_root` forward
//! closures + real `ReverseEvidenceIndex` + real float-free `wrela_policy::policy` statistical
//! gates (zero mocks, zero floats, zero `.cas/heads/` mutation).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_admit::cas::{
    CompositionStyle, ControlStyle, DominanceVerdict, HostCapabilities, IsaProfile, NicheKey,
    RV64_COST_MODEL, ReuseBucket, SizeBucket, TargetDescriptor, WASM_COST_MODEL,
    WASM_SHARED_REGIONS_COST_MODEL, WASM_SIMD_COST_MODEL,
};
use wrela_admit::evidence::{
    AdmissionRootId, AdmissionRootRecord, AuthenticatedConeManifest, CANONICAL_KERNEL_IDS, ClaimId,
    ClaimKind, ClaimRecord, ComponentRealizationRef, ComponentRole, ContractId, ContractRecord,
    CostAxisBound, EdgeKind, EvidenceId, EvidenceObject, EvidenceRecord, GoalBinding, GoalSlot,
    GraphLimits, KernelAttestation, MemoryMode as EvMemoryMode, PlanKind, PremiseSlot,
    RealizationId, RealizationRecord, RegionContract, SUPPORTED_PROPOSITION_VERSION,
    SUPPORTED_RULE_VERSION, StructuralPlan, SubjectKind, SubjectRef, TrustedBasis, encode_object,
};
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, RuntimeId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_policy::policy::ConfidenceLevel;
use wrela_policy::ranking::{
    AxisProvenance, CandidateInput, CompatibilityMapElitesArchive, CompatibilityPartitionKey,
    ExperimentalCompatibilityIndex, HeldOutEvaluationBundle, HostEligibilityContext,
    HostMeasurementEvidence, IneligibilityReason, LookupMode, MetricAxis, RankingError,
    RankingObjective, RankingOutcome, RankingPolicy, RankingSession, RecommendationAuthority,
    SeedMeasurement, StatisticalGateRejection, StatisticalProtocolConfig, TieBreakPreference,
    TieBreakRule, compare_axis_pareto, compare_proved_cost_profiles_over_range,
    evaluate_eligibility_exhaustive, evaluate_statistical_promotion, rank_candidates,
    verify_index_exhaustive_parity,
};

fn d(label: &str) -> Digest {
    sha256(label.as_bytes())
}

fn put(
    store: &mut BTreeMap<Digest, Vec<u8>>,
    obj: &EvidenceObject,
    limits: &GraphLimits,
) -> Digest {
    let bytes = encode_object(obj, limits).expect("encode evidence object");
    let id = sha256(&bytes);
    store.insert(id, bytes);
    id
}

fn subj(role: &str, kind: SubjectKind, digest: Digest) -> SubjectRef {
    SubjectRef {
        role: role.into(),
        kind,
        digest,
    }
}

fn quorum(tag: &str) -> KernelAttestation {
    KernelAttestation {
        kernels_ok: 6,
        kernels_total: 6,
        kernel_ids: CANONICAL_KERNEL_IDS.iter().map(|s| (*s).into()).collect(),
        sandboxed: true,
        transcript_digest: d(&format!("tx:{tag}")),
    }
}

fn make_cone(
    ck: CoreKernelId,
    mut mods: Vec<String>,
    seed: &str,
    key: &[u8],
) -> (Vec<String>, TargetConeId, AuthenticatedConeManifest) {
    mods.sort();
    mods.dedup();
    let mut oleans = BTreeMap::new();
    oleans.insert("WrelaCore".into(), d(&format!("olean:core:{seed}")));
    for m in &mods {
        oleans.insert(m.clone(), d(&format!("olean:{m}:{seed}")));
    }
    let cid = if mods.is_empty() {
        TargetConeId::empty()
    } else {
        TargetConeId(d(&format!("cone:{}:{seed}", mods.join(","))))
    };
    let man = AuthenticatedConeManifest::sign(ck, mods.clone(), cid, oleans, key);
    (mods, cid, man)
}

fn make_basis() -> TrustedBasis {
    let ck = CoreKernelId(d("ck:au_o2_v1"));
    let key = b"au-o2-ranking-hmac-key".to_vec();
    let mut target_cones = BTreeMap::new();
    for mods in [
        vec![],
        vec![
            "WrelaTargets.Isa.Wasm".to_string(),
            "WrelaTargets.Isa.WasmTarget".to_string(),
        ],
        vec![
            "WrelaTargets.Isa.Wasm".to_string(),
            "WrelaTargets.Isa.WasmSimd".to_string(),
            "WrelaTargets.Isa.WasmSimdTarget".to_string(),
        ],
        vec![
            "WrelaTargets.Isa.Wasm".to_string(),
            "WrelaTargets.Isa.WasmSharedRegions".to_string(),
            "WrelaTargets.Isa.WasmSharedRegionsTarget".to_string(),
        ],
    ] {
        let (m, _, man) = make_cone(ck, mods, "v1", &key);
        target_cones.insert(m, man);
    }
    TrustedBasis {
        core_kernel_id: ck,
        runtime_id: Some(RuntimeId(d("rt:au_o2_v1"))),
        hmac_key: key,
        target_cones,
        pinned_snapshots: BTreeMap::from([("defaults".into(), d("defaults:v1"))]),
    }
}

fn cone_mods_for_target(target_desc: &TargetDescriptor) -> Vec<String> {
    match target_desc.isa_profile.as_str() {
        "wasm_int" => vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmTarget".into(),
        ],
        "wasm_simd128" => vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmSimd".into(),
            "WrelaTargets.Isa.WasmSimdTarget".into(),
        ],
        "wasm_shared_regions" => vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmSharedRegions".into(),
            "WrelaTargets.Isa.WasmSharedRegionsTarget".into(),
        ],
        _ => vec![],
    }
}

struct RootSpec {
    label: String,
    behavior_id: BehaviorId,
    target_desc: TargetDescriptor,
    cost_model_override: Option<String>,
    plan_kind: PlanKind,
    memory_mode: EvMemoryMode,
    worker_min: u32,
    worker_max: u32,
    executable_len: u64,
    cost_axes: Vec<CostAxisBound>,
    unresolved_assumptions: Vec<Digest>,
    include_plan_soundness: bool,
    break_plan_premise: bool,
    missing_component_realization: bool,
    include_supplier_discharge: Option<Digest>,
    is_refutation: bool,
    niche: NicheKey,
}

struct BuiltRoot {
    candidate: CandidateInput,
    realization_id: RealizationId,
    executable_digest: Digest,
    refinement_ev: Option<EvidenceId>,
    supplier_discharge_ev: Option<EvidenceId>,
}

fn build_root(
    spec: RootSpec,
    store: &mut BTreeMap<Digest, Vec<u8>>,
    basis: &TrustedBasis,
    limits: &GraphLimits,
) -> BuiltRoot {
    let ck = basis.core_kernel_id;
    let mods = cone_mods_for_target(&spec.target_desc);
    let cid = basis
        .target_cones
        .get(&mods)
        .expect("cone in basis")
        .target_cone_id;

    let contract = ContractRecord {
        behavior_id: spec.behavior_id,
        canonical_behavior_digest: d(&format!("cbeh:{}", spec.behavior_id)),
        canonical_behavior_len: 512,
        defaults_digest: basis.pinned_snapshots["defaults"],
        imported_semantic_closure: vec![d("std.core")],
        environment_semantics_digest: d("env:v1"),
        interaction_semantics_digest: d("int:v1"),
        release_semantics_digest: d("rel:v1"),
    };
    let contract_id = ContractId(put(store, &EvidenceObject::Contract(contract), limits));

    let mut components = Vec::new();
    if spec.plan_kind != PlanKind::Serial {
        if spec.missing_component_realization {
            components.push(ComponentRealizationRef {
                role: ComponentRole::Worker,
                realization_id: RealizationId(d(&format!("missing_comp:{}", spec.label))),
            });
        } else {
            let comp_real = RealizationRecord {
                executable_digest: d(&format!("comp_bin:{}", spec.label)),
                executable_len: 64,
                target_descriptor_digest: spec.target_desc.target_id().digest(),
                entry_symbol: format!("worker_{}", spec.label),
                entry_offset: 0,
                external_schema_digest: d("ext"),
                state_schema_digest: d("state"),
                structural_plan: StructuralPlan {
                    kind: PlanKind::Serial,
                    memory_mode: EvMemoryMode::Private,
                    worker_min: 1,
                    worker_max: 1,
                    components: vec![],
                    ownership_contract_digest: d("own:worker"),
                    region_contract: None,
                },
            };
            let comp_rid =
                RealizationId(put(store, &EvidenceObject::Realization(comp_real), limits));
            components.push(ComponentRealizationRef {
                role: ComponentRole::Worker,
                realization_id: comp_rid,
            });
        }
    }

    let region_contract = if spec.memory_mode == EvMemoryMode::SharedRegions {
        Some(RegionContract::canonical_shared(1024))
    } else {
        None
    };

    let executable_digest = d(&format!("bin:{}", spec.label));
    let real = RealizationRecord {
        executable_digest,
        executable_len: spec.executable_len,
        target_descriptor_digest: spec.target_desc.target_id().digest(),
        entry_symbol: format!("entry_{}", spec.label),
        entry_offset: 0,
        external_schema_digest: d("ext"),
        state_schema_digest: d("state"),
        structural_plan: StructuralPlan {
            kind: spec.plan_kind,
            memory_mode: spec.memory_mode,
            worker_min: spec.worker_min,
            worker_max: spec.worker_max,
            components,
            ownership_contract_digest: d(&format!("own:{}", spec.label)),
            region_contract,
        },
    };
    let plan_dig = real.structural_plan_digest(limits).expect("plan digest");
    let realization_id = RealizationId(put(store, &EvidenceObject::Realization(real), limits));
    let src_dig = d(&format!("src:{}", spec.label));
    let deploy_id = DeployId(d(&format!("dep:{}", spec.label)));

    let mk_ev = |store: &mut BTreeMap<Digest, Vec<u8>>,
                 kind: ClaimKind,
                 mut subs: Vec<SubjectRef>,
                 premises: Vec<PremiseSlot>,
                 tag: &str| {
        subs.sort();
        subs.dedup();
        let cl = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind,
            subjects: subs,
            quantified_domain_digest: d(&format!("q:{tag}")),
            observation_model_digest: d(&format!("o:{tag}")),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("c:{tag}")),
        };
        let claim_id = ClaimId(put(store, &EvidenceObject::Claim(cl), limits));
        let ev = EvidenceRecord {
            claim_id,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:{tag}")),
            proof_dependency_digests: vec![],
            premises,
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: quorum(tag),
            core_kernel_id: ck,
            target_cone_modules: mods.clone(),
            target_cone_id: cid,
        };
        let eid = EvidenceId(put(store, &EvidenceObject::Evidence(ev), limits));
        (claim_id, eid)
    };

    let (src_cid, src_eid) = mk_ev(
        store,
        ClaimKind::SourceCorrespondence,
        vec![
            subj("contract", SubjectKind::Contract, contract_id.0),
            subj("source", SubjectKind::SourceArtifact, src_dig),
        ],
        vec![],
        &format!("src:{}", spec.label),
    );

    let mut goal_slots = vec![GoalBinding {
        slot: GoalSlot::SourceCorrespondence,
        evidence_id: src_eid,
    }];
    let mut refinement_ev = None;
    let mut supplier_discharge_ev = None;

    if spec.is_refutation {
        let (_, refut_eid) = mk_ev(
            store,
            ClaimKind::Refutation,
            vec![subj("contract", SubjectKind::Contract, contract_id.0)],
            vec![],
            &format!("refut:{}", spec.label),
        );
        goal_slots.push(GoalBinding {
            slot: GoalSlot::Refutation,
            evidence_id: refut_eid,
        });
    } else {
        let (_, ref_eid) = mk_ev(
            store,
            ClaimKind::Refinement,
            vec![
                subj("contract", SubjectKind::Contract, contract_id.0),
                subj("realization", SubjectKind::Realization, realization_id.0),
            ],
            vec![PremiseSlot {
                slot_name: "p0_src".into(),
                edge_kind: EdgeKind::SourceCorrespondence,
                evidence_id: src_eid,
                expected_claim_kind: ClaimKind::SourceCorrespondence,
                expected_subject: subj("contract", SubjectKind::Contract, contract_id.0),
                expected_claim_id: Some(src_cid),
            }],
            &format!("ref:{}", spec.label),
        );
        refinement_ev = Some(ref_eid);
        let (cost_cid, cost_eid) = mk_ev(
            store,
            ClaimKind::CostBound,
            vec![subj(
                "realization",
                SubjectKind::Realization,
                realization_id.0,
            )],
            vec![],
            &format!("cost:{}", spec.label),
        );
        let (_, bud_eid) = mk_ev(
            store,
            ClaimKind::BudgetComparison,
            vec![
                subj("deploy", SubjectKind::DeployArtifact, deploy_id.0),
                subj("realization", SubjectKind::Realization, realization_id.0),
            ],
            vec![PremiseSlot {
                slot_name: "p0_cost".into(),
                edge_kind: EdgeKind::CostBound,
                evidence_id: cost_eid,
                expected_claim_kind: ClaimKind::CostBound,
                expected_subject: subj("realization", SubjectKind::Realization, realization_id.0),
                expected_claim_id: Some(cost_cid),
            }],
            &format!("bud:{}", spec.label),
        );
        goal_slots.push(GoalBinding {
            slot: GoalSlot::Refinement,
            evidence_id: ref_eid,
        });
        goal_slots.push(GoalBinding {
            slot: GoalSlot::CostBound,
            evidence_id: cost_eid,
        });
        goal_slots.push(GoalBinding {
            slot: GoalSlot::BudgetComparison,
            evidence_id: bud_eid,
        });

        if spec.include_plan_soundness {
            let plan_premises = if spec.break_plan_premise {
                vec![PremiseSlot {
                    slot_name: "missing_worker_premise".into(),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: EvidenceId(d(&format!("absent_premise:{}", spec.label))),
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: subj(
                        "realization",
                        SubjectKind::Realization,
                        realization_id.0,
                    ),
                    expected_claim_id: None,
                }]
            } else {
                vec![]
            };
            let (_, plan_eid) = mk_ev(
                store,
                ClaimKind::Composition,
                vec![subj(
                    "realization",
                    SubjectKind::Realization,
                    realization_id.0,
                )],
                plan_premises,
                &format!("plan:{}", spec.label),
            );
            goal_slots.push(GoalBinding {
                slot: GoalSlot::PlanSoundness,
                evidence_id: plan_eid,
            });
        }

        if let Some(discharged_assumption) = spec.include_supplier_discharge {
            let tag = format!("sup:{}", spec.label);
            let mut subs = vec![
                subj("contract", SubjectKind::Contract, contract_id.0),
                subj(
                    "discharged_assumption",
                    SubjectKind::Claim,
                    discharged_assumption,
                ),
            ];
            subs.sort();
            subs.dedup();
            let cl = ClaimRecord {
                proposition_version: SUPPORTED_PROPOSITION_VERSION,
                kind: ClaimKind::SupplierDischarge,
                subjects: subs,
                quantified_domain_digest: d(&format!("q:{tag}")),
                observation_model_digest: d(&format!("o:{tag}")),
                assumption_digests: vec![],
                conclusion_digest: discharged_assumption,
            };
            let claim_id = ClaimId(put(store, &EvidenceObject::Claim(cl), limits));
            let ev = EvidenceRecord {
                claim_id,
                rule_version: SUPPORTED_RULE_VERSION,
                lean_export_digest: d(&format!("lean:{tag}")),
                proof_dependency_digests: vec![],
                premises: vec![],
                prooflib_deps: vec![],
                tool_evidence: vec![],
                attestation: quorum(&tag),
                core_kernel_id: ck,
                target_cone_modules: mods.clone(),
                target_cone_id: cid,
            };
            let sup_eid = EvidenceId(put(store, &EvidenceObject::Evidence(ev), limits));
            supplier_discharge_ev = Some(sup_eid);
            goal_slots.push(GoalBinding {
                slot: GoalSlot::SupplierDischarge,
                evidence_id: sup_eid,
            });
        }
    }

    let cost_model = spec
        .cost_model_override
        .unwrap_or_else(|| spec.target_desc.cost_model.clone());
    let mut unresolved = spec.unresolved_assumptions;
    unresolved.sort();
    unresolved.dedup();
    let mut cost_axes = spec.cost_axes;
    cost_axes.sort_by(|a, b| a.axis.cmp(&b.axis));

    let root = AdmissionRootRecord {
        source_digest: src_dig,
        contract_id,
        deploy_id,
        target_descriptor_digest: spec.target_desc.target_id().digest(),
        structural_plan_digest: plan_dig,
        realization_id,
        goal_slots,
        core_kernel_id: ck,
        target_cone_modules: mods,
        target_cone_id: cid,
        cost_model,
        cost_axes,
        unresolved_assumptions: unresolved,
    };
    let root_id = AdmissionRootId(put(store, &EvidenceObject::AdmissionRoot(root), limits));

    BuiltRoot {
        candidate: CandidateInput {
            admission_root_id: root_id,
            target_descriptor: spec.target_desc,
            niche: spec.niche,
            min_n: 1,
            max_n: 1024,
            representative_n: 256,
            host_measurement: None,
        },
        realization_id,
        executable_digest,
        refinement_ev,
        supplier_discharge_ev,
    }
}

fn step_axis(lin_num: u64, const_val: u64) -> CostAxisBound {
    CostAxisBound {
        axis: "steps".into(),
        lin_num,
        lin_den: 1,
        log_mul: 0,
        quad_mul: 0,
        const_val,
    }
}

fn proved_mem_axis(bytes: u64) -> CostAxisBound {
    CostAxisBound {
        axis: "proved_peak_mem_bytes".into(),
        lin_num: 0,
        lin_den: 1,
        log_mul: 0,
        quad_mul: 0,
        const_val: bytes,
    }
}

fn rv64_niche(style: CompositionStyle, size: SizeBucket) -> NicheKey {
    NicheKey {
        control_style: ControlStyle::Branchless,
        isa_profile: IsaProfile::Rv64IM,
        size_bucket: size,
        reuse_bucket: ReuseBucket::Standalone,
        composition_style: style,
    }
}

fn wasm_niche(isa: IsaProfile, style: CompositionStyle) -> NicheKey {
    NicheKey {
        control_style: ControlStyle::Branchless,
        isa_profile: isa,
        size_bucket: SizeBucket::Medium,
        reuse_bucket: ReuseBucket::Standalone,
        composition_style: style,
    }
}

#[allow(clippy::too_many_arguments)]
fn attach_measurement(
    built: &BuiltRoot,
    host_profile_digest: Digest,
    measured_at_unix_secs: u64,
    epoch: u64,
    latency_ns: Option<u64>,
    peak_memory_bytes: Option<u64>,
    energy_uj: Option<u64>,
    held_out_evals: BTreeMap<MetricAxis, HeldOutEvaluationBundle>,
) -> CandidateInput {
    let mut c = built.candidate.clone();
    c.host_measurement = Some(HostMeasurementEvidence {
        admission_root_id: built.candidate.admission_root_id,
        realization_id: built.realization_id,
        executable_digest: built.executable_digest,
        host_profile_digest,
        measured_at_unix_secs,
        measurement_epoch: epoch,
        sample_count: 200,
        latency_ns,
        peak_memory_bytes,
        energy_uj,
        held_out_evals,
    });
    c
}

fn unique_temp_dir(prefix: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "wrela_au_o2_{prefix}_{}_{nanos}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

// ---------------------------------------------------------------------------
// Test 1: Retain both Modular & Fused candidates; two allowed policies select
// different winners cleanly (zero activation authority).
// ---------------------------------------------------------------------------
#[test]
fn test_01_retain_modular_and_fused_select_different_winners_under_two_policies() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:booking_router"));
    let host_prof = d("host:rv64_prod_a");
    let now = 1_700_000_000;

    // Modular candidate: compact code (128 B) & low proved peak memory (4 KiB), 4*n + 40 steps
    let modular = build_root(
        RootSpec {
            label: "rv64_modular".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(4, 40), proved_mem_axis(4_096)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    // Fused candidate: faster steps (2*n + 16), larger code (512 B) & higher proved peak memory (32 KiB)
    let fused = build_root(
        RootSpec {
            label: "rv64_fused".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 512,
            cost_axes: vec![step_axis(2, 16), proved_mem_axis(32_768)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Large),
        },
        &mut store,
        &basis,
        &limits,
    );

    let cands = vec![
        attach_measurement(
            &modular,
            host_prof,
            now - 10,
            1,
            Some(920),
            Some(4_096),
            Some(180),
            BTreeMap::new(),
        ),
        attach_measurement(
            &fused,
            host_prof,
            now - 10,
            1,
            Some(480),
            Some(32_768),
            Some(290),
            BTreeMap::new(),
        ),
    ];

    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    let idx = ExperimentalCompatibilityIndex::build(&store, &cands, &basis, &limits)
        .expect("build index");
    let mut archive = CompatibilityMapElitesArchive::new(beh);

    // Policy 1: minimize latency (measured) -> selects FUSED
    let pol_latency = RankingPolicy::new(
        "policy_low_latency",
        1,
        RankingObjective::MinimizeLatency {
            require_proved: false,
        },
    );
    let rep_lat = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol_latency,
        &basis,
        &limits,
        Some(&idx),
        None,
        &mut archive,
    )
    .expect("rank latency");

    assert_eq!(
        rep_lat.authority,
        RecommendationAuthority::AdvisoryRankingOnly
    );
    assert!(!rep_lat.authority.activation_authorized());
    assert!(!rep_lat.authority.cas_mutated());
    assert_eq!(
        rep_lat.outcome.recommended_root_id(),
        Some(fused.candidate.admission_root_id)
    );
    let RankingOutcome::Recommended(ref rec_lat) = rep_lat.outcome else {
        panic!("expected Recommended");
    };
    assert_eq!(rec_lat.selected_composition_style, CompositionStyle::Fused);
    assert!(rec_lat.primary_axis_provenance.is_measured());

    // Archive retains BOTH Modular and Fused in distinct MAP-Elites cells and on the proved Pareto frontier!
    assert_eq!(archive.retained_len(), 2);
    assert_eq!(archive.cell_count(), 2);
    assert_eq!(rep_lat.partitions.len(), 1);
    assert_eq!(rep_lat.partitions[0].proved_pareto_roots.len(), 2);
    assert_eq!(
        rep_lat.partitions[0].composition_styles_present,
        BTreeSet::from(["modular".to_string(), "fused".to_string()])
    );

    // Policy 2: minimize proved peak memory -> selects MODULAR cleanly (with Proved provenance!)
    let pol_mem = RankingPolicy::new(
        "policy_low_proved_memory",
        2,
        RankingObjective::MinimizePeakMemory {
            require_proved: true,
        },
    );
    let rep_mem = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol_mem,
        &basis,
        &limits,
        Some(&idx),
        None,
        &mut archive,
    )
    .expect("rank memory");
    assert_eq!(
        rep_mem.outcome.recommended_root_id(),
        Some(modular.candidate.admission_root_id)
    );
    let RankingOutcome::Recommended(ref rec_mem) = rep_mem.outcome else {
        panic!("expected Recommended");
    };
    assert_eq!(
        rec_mem.selected_composition_style,
        CompositionStyle::Modular
    );
    assert!(rec_mem.primary_axis_provenance.is_proved());

    // Policy 3: minimize energy (measured) -> selects MODULAR (180 uj < 290 uj)
    let pol_energy = RankingPolicy::new(
        "policy_low_energy",
        3,
        RankingObjective::MinimizeEnergy {
            require_proved: false,
        },
    );
    let rep_energy = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol_energy,
        &basis,
        &limits,
        Some(&idx),
        None,
        &mut archive,
    )
    .expect("rank energy");
    assert_eq!(
        rep_energy.outcome.recommended_root_id(),
        Some(modular.candidate.admission_root_id)
    );
    // Verify canonical JSON report marks advisory-only authority with zero activation/CAS mutation.
    let rep_json = rep_lat.to_json();
    assert_eq!(
        rep_json.req_str("authority").unwrap(),
        RecommendationAuthority::AdvisoryRankingOnly.as_str()
    );
    assert!(!rep_json.req_bool("activation_authorized").unwrap());
    assert!(!rep_json.req_bool("cas_mutated").unwrap());

    // Verify AU-O1 EligibilityFilter bridge works cleanly.
    let search_filter = ctx.to_search_eligibility_filter(Some(basis.core_kernel_id));
    assert_eq!(
        search_filter.required_core_kernel_id,
        Some(basis.core_kernel_id)
    );

    // Verify explicit scaled WeightedCompositeBps retains full per-axis provenance labeling.
    let pol_weighted = RankingPolicy::new(
        "weighted_lat_mem",
        4,
        RankingObjective::WeightedCompositeBps {
            weights_bps: BTreeMap::from([
                (MetricAxis::LatencyNs, 7_000),
                (MetricAxis::PeakMemoryBytes, 3_000),
            ]),
            unit_scales: BTreeMap::from([
                (MetricAxis::LatencyNs, 100),
                (MetricAxis::PeakMemoryBytes, 4_096),
            ]),
            require_proved: BTreeMap::new(),
        },
    );
    let rep_weighted = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol_weighted,
        &basis,
        &limits,
        Some(&idx),
        None,
        &mut archive,
    )
    .expect("rank weighted");
    let RankingOutcome::Recommended(ref rec_w) = rep_weighted.outcome else {
        panic!("expected Recommended");
    };
    assert!(rec_w.used_axes_provenance[&MetricAxis::LatencyNs].is_measured());
    assert!(rec_w.used_axes_provenance[&MetricAxis::PeakMemoryBytes].is_proved());
    assert_eq!(archive.retained_len(), 2);
}

// ---------------------------------------------------------------------------
// Test 2: Reject faster incompatible candidate (wrong target/ABI/cost model)
// AND refuse cross-cost-model Pareto comparisons.
// ---------------------------------------------------------------------------
#[test]
fn test_02_reject_faster_incompatible_candidate_and_isolate_cross_cost_models() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:hash_fold"));
    let host_prof = d("host:rv64_only");
    let now = 1_700_000_000;

    let rv64_slow = build_root(
        RootSpec {
            label: "rv64_legit".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 160,
            cost_axes: vec![step_axis(10, 120)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    // Numerically MUCH smaller step count (1*n + 5 Wasm ops), but incompatible target/ABI/cost model!
    let wasm_faster = build_root(
        RootSpec {
            label: "wasm_faster_incompat".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::wasm_int_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 96,
            cost_axes: vec![step_axis(1, 5)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: wasm_niche(IsaProfile::WasmInt, CompositionStyle::Fused),
        },
        &mut store,
        &basis,
        &limits,
    );

    // Forged cost model mismatch on RV64 target (claims wasm_5axis_cost on rv64im!)
    let rv64_wrong_cm = build_root(
        RootSpec {
            label: "rv64_wrong_cost_model".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: Some(WASM_COST_MODEL.into()),
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 64,
            cost_axes: vec![step_axis(1, 2)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Small),
        },
        &mut store,
        &basis,
        &limits,
    );

    let cands = vec![
        rv64_slow.candidate.clone(),
        wasm_faster.candidate.clone(),
        rv64_wrong_cm.candidate.clone(),
    ];
    let ctx_rv64 =
        HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    let pol = RankingPolicy::new(
        "proved_steps_rv64",
        1,
        RankingObjective::MinimizeProvedStepCost { eval_n: 256 },
    );
    let mut arch = CompatibilityMapElitesArchive::new(beh);
    let rep = rank_candidates(
        &store, &cands, &ctx_rv64, &pol, &basis, &limits, None, None, &mut arch,
    )
    .expect("rank on rv64 host");

    // Faster Wasm candidate and wrong-cost-model RV64 candidate MUST be rejected; legit RV64 wins!
    assert_eq!(
        rep.outcome.recommended_root_id(),
        Some(rv64_slow.candidate.admission_root_id)
    );
    assert_eq!(rep.eligible_candidates.len(), 1);
    assert_eq!(rep.rejected_candidates.len(), 2);
    assert!(rep.rejected_candidates.iter().any(|r| {
        r.admission_root_id == wasm_faster.candidate.admission_root_id
            && matches!(r.reason, IneligibilityReason::IncompatibleTarget { .. })
    }));
    assert!(rep.rejected_candidates.iter().any(|r| {
        r.admission_root_id == rv64_wrong_cm.candidate.admission_root_id
            && matches!(r.reason, IneligibilityReason::IncompatibleCostModel { .. })
    }));

    // On a dual RV64 + Wasm host, both rv64_slow and wasm_faster are eligible, yet comparing
    // their proved bounds or Pareto axes MUST fail closed with IncompatibleComparison!
    let ctx_dual = HostEligibilityContext::new(
        beh,
        d("host:dual_rv64_wasm"),
        HostCapabilities::rv64_and_wasm_default(),
        now,
    );
    let elig_dual =
        evaluate_eligibility_exhaustive(&store, &cands[..2], &ctx_dual, &basis, &limits)
            .expect("dual elig");
    assert_eq!(elig_dual.eligible.len(), 2);
    let e0 = &elig_dual.eligible[0].entry;
    let e1 = &elig_dual.eligible[1].entry;
    assert!(matches!(
        compare_proved_cost_profiles_over_range(&e0.proved_cost, &e1.proved_cost),
        Err(RankingError::IncompatibleComparison { .. })
    ));
    assert!(matches!(
        compare_axis_pareto(
            e0,
            e1,
            &[MetricAxis::ProvedStepCost],
            &BTreeMap::from([(MetricAxis::ProvedStepCost, true)])
        ),
        Err(RankingError::IncompatibleComparison { .. })
    ));
    // Unconstrained cross-partition flat ranking also refuses to compare incomparable units!
    let mut arch_dual = CompatibilityMapElitesArchive::new(beh);
    assert!(matches!(
        rank_candidates(
            &store,
            &cands[..2],
            &ctx_dual,
            &pol,
            &basis,
            &limits,
            None,
            None,
            &mut arch_dual
        ),
        Err(RankingError::IncompatibleComparison { .. })
    ));
    // Explicitly scoping policy.target_partition to Wasm cleanly ranks within the Wasm niche!
    let mut pol_wasm = pol.clone();
    pol_wasm.target_partition = Some(CompatibilityPartitionKey {
        behavior_id: beh,
        target_id: TargetDescriptor::wasm_int_default().target_id(),
        cost_model: WASM_COST_MODEL.into(),
        memory_mode: EvMemoryMode::Private,
        plan_kind: PlanKind::Serial,
    });
    let rep_wasm = rank_candidates(
        &store,
        &cands[..2],
        &ctx_dual,
        &pol_wasm,
        &basis,
        &limits,
        None,
        None,
        &mut arch_dual,
    )
    .expect("scoped wasm rank");
    assert_eq!(
        rep_wasm.outcome.recommended_root_id(),
        Some(wasm_faster.candidate.admission_root_id)
    );
    assert_eq!(arch_dual.partitions().len(), 2);
}

// ---------------------------------------------------------------------------
// Test 3: Reject incomplete plan closure (missing PlanSoundness, missing
// premise, missing component realization); accept complete parallel plan.
// ---------------------------------------------------------------------------
#[test]
fn test_03_reject_incomplete_plan_closure_missing_plan_soundness_and_unsatisfied_premise() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:parallel_reduce"));
    let now = 1_700_000_000;

    let missing_plan_slot = build_root(
        RootSpec {
            label: "split_join_missing_slot".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SplitJoin,
            memory_mode: EvMemoryMode::Private,
            worker_min: 2,
            worker_max: 4,
            executable_len: 128,
            cost_axes: vec![step_axis(1, 10)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let missing_premise = build_root(
        RootSpec {
            label: "split_join_missing_premise".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SplitJoin,
            memory_mode: EvMemoryMode::Private,
            worker_min: 2,
            worker_max: 4,
            executable_len: 128,
            cost_axes: vec![step_axis(1, 8)],
            unresolved_assumptions: vec![],
            include_plan_soundness: true,
            break_plan_premise: true,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let missing_comp = build_root(
        RootSpec {
            label: "split_join_missing_comp".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SplitJoin,
            memory_mode: EvMemoryMode::Private,
            worker_min: 2,
            worker_max: 4,
            executable_len: 128,
            cost_axes: vec![step_axis(1, 6)],
            unresolved_assumptions: vec![],
            include_plan_soundness: true,
            break_plan_premise: false,
            missing_component_realization: true,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let valid_split_join = build_root(
        RootSpec {
            label: "split_join_complete".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SplitJoin,
            memory_mode: EvMemoryMode::Private,
            worker_min: 2,
            worker_max: 4,
            executable_len: 192,
            cost_axes: vec![step_axis(2, 20)],
            unresolved_assumptions: vec![],
            include_plan_soundness: true,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Large),
        },
        &mut store,
        &basis,
        &limits,
    );

    let cands = vec![
        missing_plan_slot.candidate.clone(),
        missing_premise.candidate.clone(),
        missing_comp.candidate.clone(),
        valid_split_join.candidate.clone(),
    ];
    let mut ctx =
        HostEligibilityContext::new(beh, d("host:4core"), HostCapabilities::rv64_default(), now);
    ctx.available_workers = 4;

    let report =
        evaluate_eligibility_exhaustive(&store, &cands, &ctx, &basis, &limits).expect("elig");
    assert_eq!(report.eligible.len(), 1);
    assert_eq!(
        report.eligible[0].entry.admission_root_id,
        valid_split_join.candidate.admission_root_id
    );
    assert_eq!(report.rejected.len(), 3);
    for rej in &report.rejected {
        assert!(
            matches!(
                rej.reason,
                IneligibilityReason::IncompletePlanClosure { .. }
            ),
            "expected IncompletePlanClosure for {}, got {:?}",
            rej.admission_root_id,
            rej.reason
        );
    }
}

// ---------------------------------------------------------------------------
// Test 4: Fail-closed on unknown, expired, denied, and unverified-supplier
// residual assumptions; accept approved + verified supplier discharge.
// ---------------------------------------------------------------------------
#[test]
fn test_04_reject_unknown_expired_denied_and_unverified_supplier_residual_assumptions() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:refund_service"));
    let now = 1_700_000_000;

    let buyer_auth = d("assumption:buyer_identity_authentic");
    let storage_flush = d("assumption:journal_flush_durable");
    let unknown_oracle = d("assumption:unapproved_external_oracle");

    let cand_unknown = build_root(
        RootSpec {
            label: "with_unknown_residual".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(1, 20)],
            unresolved_assumptions: vec![buyer_auth, unknown_oracle],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let cand_discharged = build_root(
        RootSpec {
            label: "with_approved_and_discharged".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 160,
            cost_axes: vec![step_axis(2, 30)],
            unresolved_assumptions: vec![buyer_auth, storage_flush],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: Some(storage_flush),
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Large),
        },
        &mut store,
        &basis,
        &limits,
    );

    let mut ctx =
        HostEligibilityContext::new(beh, d("host:rv64"), HostCapabilities::rv64_default(), now);
    ctx.residual_policy
        .approve(buyer_auth, "org-policy-v1", Some(now + 3600));
    ctx.residual_policy.mark_discharged(
        storage_flush,
        cand_discharged.supplier_discharge_ev.unwrap(),
    );

    // 1. Unknown residual absent from policy -> rejected fail-closed!
    let rep1 = evaluate_eligibility_exhaustive(
        &store,
        &[
            cand_unknown.candidate.clone(),
            cand_discharged.candidate.clone(),
        ],
        &ctx,
        &basis,
        &limits,
    )
    .expect("elig");
    assert_eq!(rep1.eligible.len(), 1);
    assert_eq!(
        rep1.eligible[0].entry.admission_root_id,
        cand_discharged.candidate.admission_root_id
    );
    assert!(matches!(
        rep1.rejected[0].reason,
        IneligibilityReason::UnknownResidualAssumption { assumption_digest } if assumption_digest == unknown_oracle
    ));

    // 2. Explicitly marked `ResidualStatus::Unknown` -> STILL rejected fail-closed!
    let mut ctx_explicit_unknown = ctx.clone();
    ctx_explicit_unknown
        .residual_policy
        .mark_unknown(unknown_oracle);
    let rep2 = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&cand_unknown.candidate),
        &ctx_explicit_unknown,
        &basis,
        &limits,
    )
    .expect("elig");
    assert!(rep2.eligible.is_empty());
    assert!(matches!(
        rep2.rejected[0].reason,
        IneligibilityReason::UnknownResidualAssumption { .. }
    ));

    // 3. Expired approval -> rejected fail-closed!
    let mut ctx_expired = ctx.clone();
    ctx_expired.now_unix_secs = now + 7200;
    let rep3 = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&cand_discharged.candidate),
        &ctx_expired,
        &basis,
        &limits,
    )
    .expect("elig");
    assert!(rep3.eligible.is_empty());
    assert!(matches!(
        rep3.rejected[0].reason,
        IneligibilityReason::ExpiredResidualApproval { .. }
    ));

    // 4. Forged supplier discharge pointing to an EvidenceId NOT in closure -> rejected fail-closed!
    let mut ctx_fake_sup = ctx.clone();
    ctx_fake_sup
        .residual_policy
        .mark_discharged(storage_flush, EvidenceId(d("forged_supplier_ev")));
    let rep4 = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&cand_discharged.candidate),
        &ctx_fake_sup,
        &basis,
        &limits,
    )
    .expect("elig");
    assert!(rep4.eligible.is_empty());
    assert!(matches!(
        rep4.rejected[0].reason,
        IneligibilityReason::UnverifiedSupplierDischarge { .. }
    ));

    // 5. Explicitly denied residual -> rejected fail-closed!
    let mut ctx_denied = ctx.clone();
    ctx_denied
        .residual_policy
        .deny(unknown_oracle, "untrusted oracle forbidden in prod");
    let rep5 = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&cand_unknown.candidate),
        &ctx_denied,
        &basis,
        &limits,
    )
    .expect("elig");
    assert!(rep5.eligible.is_empty());
    assert!(matches!(
        rep5.rejected[0].reason,
        IneligibilityReason::DeniedResidualAssumption { .. }
    ));
}

// ---------------------------------------------------------------------------
// Test 5: Reject mandatory unsupported SIMD (`wasm_simd128` on host without SIMD).
// ---------------------------------------------------------------------------
#[test]
fn test_05_reject_unsupported_simd_wasm_simd128_on_host_without_simd() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:dot_product_u16"));
    let now = 1_700_000_000;

    let simd_cand = build_root(
        RootSpec {
            label: "wasm_simd128_fast".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::wasm_simd128_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 256,
            cost_axes: vec![step_axis(1, 16)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: wasm_niche(IsaProfile::WasmSimd128, CompositionStyle::Fused),
        },
        &mut store,
        &basis,
        &limits,
    );

    // Positive check: host WITH simd128 accepts wasm_simd128!
    let ctx_with_simd = HostEligibilityContext::new(
        beh,
        d("host:wasm_simd"),
        HostCapabilities::wasm_simd_default(),
        now,
    );
    let rep_ok = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&simd_cand.candidate),
        &ctx_with_simd,
        &basis,
        &limits,
    )
    .expect("elig with simd");
    assert_eq!(rep_ok.eligible.len(), 1);
    assert_eq!(
        rep_ok.eligible[0]
            .entry
            .structural_niche
            .partition
            .cost_model,
        WASM_SIMD_COST_MODEL
    );

    // Negative check: host WITHOUT simd128 (wasm_private_default) rejects specifically with
    // UnsupportedSimdFeature { feature: "simd128", isa_profile: "wasm_simd128" }!
    let ctx_no_simd = HostEligibilityContext::new(
        beh,
        d("host:wasm_scalar_only"),
        HostCapabilities::wasm_private_default(),
        now,
    );
    let rep_fail = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&simd_cand.candidate),
        &ctx_no_simd,
        &basis,
        &limits,
    )
    .expect("elig without simd");
    assert!(rep_fail.eligible.is_empty());
    assert_eq!(rep_fail.rejected.len(), 1);
    assert_eq!(
        rep_fail.rejected[0].reason,
        IneligibilityReason::UnsupportedSimdFeature {
            feature: "simd128".into(),
            isa_profile: "wasm_simd128".into(),
        }
    );
}

// ---------------------------------------------------------------------------
// Test 6: Reject stale host measurement evidence, future clock skew, binding
// tamper, and unmeasured/unavailable axes (refusing to fabricate 0).
// ---------------------------------------------------------------------------
#[test]
fn test_06_reject_stale_host_measurement_evidence_binding_and_unavailable_axis() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:pricing_kernel"));
    let host_prof = d("host:prod_east");
    let now = 1_700_002_000;

    let cand = build_root(
        RootSpec {
            label: "rv64_pricing".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(3, 24)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let mut ctx =
        HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    ctx.max_measurement_age_secs = 300;
    ctx.max_clock_skew_secs = 5;

    // 1. Stale measurement (age 1_000s > max 300s) -> rejected with StaleHostEvidence!
    let stale_c = attach_measurement(
        &cand,
        host_prof,
        now - 1_000,
        1,
        Some(500),
        Some(8_192),
        None,
        BTreeMap::new(),
    );
    let rep_stale = evaluate_eligibility_exhaustive(&store, &[stale_c], &ctx, &basis, &limits)
        .expect("stale check");
    assert!(rep_stale.eligible.is_empty());
    assert_eq!(
        rep_stale.rejected[0].reason,
        IneligibilityReason::StaleHostEvidence {
            measured_at_unix_secs: now - 1_000,
            now_unix_secs: now,
            age_secs: 1_000,
            max_age_secs: 300,
        }
    );

    // 2. Future timestamp beyond clock skew -> rejected with FutureHostEvidence!
    let future_c = attach_measurement(
        &cand,
        host_prof,
        now + 60,
        1,
        Some(500),
        None,
        None,
        BTreeMap::new(),
    );
    let rep_future = evaluate_eligibility_exhaustive(&store, &[future_c], &ctx, &basis, &limits)
        .expect("future check");
    assert!(matches!(
        rep_future.rejected[0].reason,
        IneligibilityReason::FutureHostEvidence { .. }
    ));

    // 3. Replayed measurement from another executable binary -> HostMeasurementBindingMismatch!
    let mut forged_c = attach_measurement(
        &cand,
        host_prof,
        now - 10,
        1,
        Some(100),
        None,
        None,
        BTreeMap::new(),
    );
    forged_c
        .host_measurement
        .as_mut()
        .unwrap()
        .executable_digest = d("other_binary_bytes");
    let rep_forged = evaluate_eligibility_exhaustive(&store, &[forged_c], &ctx, &basis, &limits)
        .expect("forged check");
    assert_eq!(
        rep_forged.rejected[0].reason,
        IneligibilityReason::HostMeasurementBindingMismatch {
            field: "executable_digest".into()
        }
    );

    // 4. Fresh measurement WITHOUT energy_uj: EnergyMicroJoules is Unavailable (value == None, NEVER 0);
    //    ranking on MinimizeEnergy refuses to rank it!
    let fresh_no_energy = attach_measurement(
        &cand,
        host_prof,
        now - 10,
        1,
        Some(500),
        Some(8_192),
        None,
        BTreeMap::new(),
    );
    let rep_fresh = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&fresh_no_energy),
        &ctx,
        &basis,
        &limits,
    )
    .expect("fresh check");
    assert_eq!(rep_fresh.eligible.len(), 1);
    let e_axis = rep_fresh.eligible[0]
        .entry
        .axis_value(MetricAxis::EnergyMicroJoules)
        .unwrap();
    assert_eq!(e_axis.value, None);
    assert!(matches!(
        e_axis.provenance,
        AxisProvenance::Unavailable { .. }
    ));

    let pol_energy = RankingPolicy::new(
        "energy_pref",
        1,
        RankingObjective::MinimizeEnergy {
            require_proved: false,
        },
    );
    let mut arch = CompatibilityMapElitesArchive::new(beh);
    let rank_energy = rank_candidates(
        &store,
        std::slice::from_ref(&fresh_no_energy),
        &ctx,
        &pol_energy,
        &basis,
        &limits,
        None,
        None,
        &mut arch,
    )
    .expect("rank energy");
    assert!(matches!(
        rank_energy.outcome,
        RankingOutcome::NoEligibleCandidate { .. }
    ));
    assert!(rank_energy.rejected_candidates.iter().any(|r| {
        matches!(
            r.reason,
            IneligibilityReason::RequiredAxisUnavailable {
                axis: MetricAxis::EnergyMicroJoules,
                ..
            }
        )
    }));

    // 5. Measured PeakMemoryBytes is refused when policy demands `require_proved: true`!
    let pol_proved_mem = RankingPolicy::new(
        "proved_mem_only",
        1,
        RankingObjective::MinimizePeakMemory {
            require_proved: true,
        },
    );
    let rank_proved_mem = rank_candidates(
        &store,
        &[fresh_no_energy],
        &ctx,
        &pol_proved_mem,
        &basis,
        &limits,
        None,
        None,
        &mut arch,
    )
    .expect("rank proved mem");
    assert!(matches!(
        rank_proved_mem.outcome,
        RankingOutcome::NoEligibleCandidate { .. }
    ));
}

// ---------------------------------------------------------------------------
// Test 7: Handle empty eligible set cleanly (explicit NoEligibleCandidate,
// NEVER returning an ineligible fallback!).
// ---------------------------------------------------------------------------
#[test]
fn test_07_handle_empty_eligible_set_cleanly_no_ineligible_fallback() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:strict_service"));
    let host_prof = d("host:rv64_strict");
    let now = 1_700_000_000;

    let wrong_target = build_root(
        RootSpec {
            label: "bad_target_wasm".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::wasm_int_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 64,
            cost_axes: vec![step_axis(1, 4)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: wasm_niche(IsaProfile::WasmInt, CompositionStyle::Fused),
        },
        &mut store,
        &basis,
        &limits,
    );
    let incomplete_plan = build_root(
        RootSpec {
            label: "bad_plan_missing".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SplitJoin,
            memory_mode: EvMemoryMode::Private,
            worker_min: 2,
            worker_max: 4,
            executable_len: 64,
            cost_axes: vec![step_axis(1, 4)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Small),
        },
        &mut store,
        &basis,
        &limits,
    );
    let unknown_res = build_root(
        RootSpec {
            label: "bad_residual".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 64,
            cost_axes: vec![step_axis(1, 4)],
            unresolved_assumptions: vec![d("assumption:mystery")],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Small),
        },
        &mut store,
        &basis,
        &limits,
    );
    let stale_host = build_root(
        RootSpec {
            label: "bad_stale".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 64,
            cost_axes: vec![step_axis(1, 4)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Small),
        },
        &mut store,
        &basis,
        &limits,
    );

    let cands = vec![
        wrong_target.candidate.clone(),
        incomplete_plan.candidate.clone(),
        unknown_res.candidate.clone(),
        attach_measurement(
            &stale_host,
            host_prof,
            now - 5_000,
            1,
            Some(10),
            None,
            None,
            BTreeMap::new(),
        ),
    ];

    let mut ctx =
        HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    ctx.available_workers = 4;
    ctx.max_measurement_age_secs = 300;
    let pol = RankingPolicy::new(
        "steps_strict",
        1,
        RankingObjective::MinimizeProvedStepCost { eval_n: 128 },
    );
    let mut arch = CompatibilityMapElitesArchive::new(beh);
    let rep = rank_candidates(
        &store, &cands, &ctx, &pol, &basis, &limits, None, None, &mut arch,
    )
    .expect("rank all ineligible");

    assert_eq!(rep.outcome.recommended_root_id(), None);
    assert!(matches!(
        rep.outcome,
        RankingOutcome::NoEligibleCandidate {
            authority: RecommendationAuthority::AdvisoryRankingOnly,
            evaluated_count: 4,
            rejected_count: 4,
            ..
        }
    ));
    assert_eq!(arch.retained_len(), 0);
    assert_eq!(rep.rejected_candidates.len(), 4);

    // Also test truly empty candidate slice!
    let rep_empty = rank_candidates(
        &store,
        &[],
        &ctx,
        &pol,
        &basis,
        &limits,
        None,
        None,
        &mut arch,
    )
    .expect("rank empty");
    assert!(matches!(
        rep_empty.outcome,
        RankingOutcome::NoEligibleCandidate {
            evaluated_count: 0,
            rejected_count: 0,
            ..
        }
    ));
}

// ---------------------------------------------------------------------------
// Test 8: Reject lucky-seed overfitting (1 noisy seed win failing held-out /
// statistical threshold), single-seed, leakage, and look-budget exhaustion;
// accept genuine multi-seed winner!
// ---------------------------------------------------------------------------
#[test]
fn test_08_reject_lucky_seed_overfitting_and_accept_consistent_multi_seed_winner() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:search_tuned_router"));
    let host_prof = d("host:bench_node");
    let now = 1_700_000_000;
    let search_ds = d("dataset:search_dev_v1");
    let held_out_ds = d("dataset:sealed_held_out_v1");

    let mk_seed = |seed_id: u64, mean: u64, var: u64| SeedMeasurement {
        seed_id,
        sample_count: 25,
        mean_value: mean,
        variance_scaled: Some(var),
        p99_value: Some(mean + 40),
    };

    let inc_held_out = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![mk_seed(0, 1_000, 100)],
        held_out_seed_samples: (1..=8).map(|s| mk_seed(s, 1_000, 100)).collect(),
        look_number: 1,
    };

    // Lucky-seed overfitter: looks amazing on search seed (450 vs 1000) and beats incumbent
    // on 1 lucky held-out seed (150 vs 1000 -> even drags pooled mean down to ~906 < 1000!),
    // but regresses slightly on the other 7 held-out seeds (1015 ns)!
    let lucky_held_out = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![mk_seed(0, 450, 100)],
        held_out_seed_samples: vec![
            mk_seed(1, 150, 100), // 1 lucky seed!
            mk_seed(2, 1_015, 100),
            mk_seed(3, 1_015, 100),
            mk_seed(4, 1_015, 100),
            mk_seed(5, 1_015, 100),
            mk_seed(6, 1_015, 100),
            mk_seed(7, 1_015, 100),
            mk_seed(8, 1_015, 100),
        ],
        look_number: 1,
    };

    // Genuine consistent multi-seed winner (~620 ns across all 8 held-out seeds, low variance)
    let genuine_held_out = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![mk_seed(0, 620, 100)],
        held_out_seed_samples: (1..=8).map(|s| mk_seed(s, 620, 100)).collect(),
        look_number: 1,
    };

    let stat_cfg = StatisticalProtocolConfig::canonical_v1(1_500);

    // Direct gate checks for all overfitting & adversarial failure modes:
    let v_lucky = evaluate_statistical_promotion(&lucky_held_out, &inc_held_out, &stat_cfg)
        .expect("eval lucky");
    assert!(!v_lucky.accepted);
    assert_eq!(v_lucky.candidate_seed_wins, 1);
    assert_eq!(v_lucky.paired_seed_count, 8);
    assert!(matches!(
        v_lucky.rejection,
        Some(StatisticalGateRejection::LuckySeedOverfitting {
            winning_seeds: 1,
            total_seeds: 8,
            search_appeared_better: true,
            ..
        })
    ));

    // Single-seed evaluation -> InsufficientHeldOutSeeds
    let mut single_seed_cand = genuine_held_out.clone();
    single_seed_cand.held_out_seed_samples = vec![SeedMeasurement {
        seed_id: 1,
        sample_count: 200,
        mean_value: 500,
        variance_scaled: Some(100),
        p99_value: Some(540),
    }];
    let mut single_seed_inc = inc_held_out.clone();
    single_seed_inc.held_out_seed_samples = vec![SeedMeasurement {
        seed_id: 1,
        sample_count: 200,
        mean_value: 1_000,
        variance_scaled: Some(100),
        p99_value: Some(1_040),
    }];
    let v_single = evaluate_statistical_promotion(&single_seed_cand, &single_seed_inc, &stat_cfg)
        .expect("eval single seed");
    assert!(!v_single.accepted);
    assert!(matches!(
        v_single.rejection,
        Some(StatisticalGateRejection::InsufficientHeldOutSeeds {
            found: 1,
            required: 5
        })
    ));

    // Search/held-out leakage -> SearchHeldOutLeakage
    let mut leaked = genuine_held_out.clone();
    leaked.search_dataset_digest = Some(held_out_ds);
    let v_leak =
        evaluate_statistical_promotion(&leaked, &inc_held_out, &stat_cfg).expect("eval leak");
    assert!(!v_leak.accepted);
    assert_eq!(
        v_leak.rejection,
        Some(StatisticalGateRejection::SearchHeldOutLeakage)
    );

    // Look budget exceeded -> LookBudgetExceeded
    let mut over_looked = genuine_held_out.clone();
    over_looked.look_number = 5;
    let v_look =
        evaluate_statistical_promotion(&over_looked, &inc_held_out, &stat_cfg).expect("eval look");
    assert!(!v_look.accepted);
    assert!(matches!(
        v_look.rejection,
        Some(StatisticalGateRejection::LookBudgetExceeded {
            look_number: 5,
            max_looks: 4
        })
    ));

    // Genuine winner passes cleanly!
    let v_gen = evaluate_statistical_promotion(&genuine_held_out, &inc_held_out, &stat_cfg)
        .expect("eval genuine");
    assert!(
        v_gen.accepted,
        "genuine winner rejected: {:?}",
        v_gen.rejection
    );
    assert_eq!(v_gen.candidate_seed_wins, 8);
    assert_eq!(v_gen.seed_win_rate_ppm, 1_000_000);

    // End-to-end ranker integration with real Tier 0A closures:
    let incumbent_root = build_root(
        RootSpec {
            label: "incumbent_v1".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 160,
            cost_axes: vec![step_axis(4, 32)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let lucky_root = build_root(
        RootSpec {
            label: "lucky_overfit_v2".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 160,
            cost_axes: vec![step_axis(4, 32)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let genuine_root = build_root(
        RootSpec {
            label: "genuine_fast_v3".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 160,
            cost_axes: vec![step_axis(3, 24)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let inc_c = attach_measurement(
        &incumbent_root,
        host_prof,
        now - 10,
        1,
        Some(1_000),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, inc_held_out)]),
    );
    let lucky_c = attach_measurement(
        &lucky_root,
        host_prof,
        now - 10,
        1,
        Some(907), // exact pooled held-out mean (181_375 / 200 -> 907), still lower than incumbent!
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, lucky_held_out)]),
    );
    let genuine_c = attach_measurement(
        &genuine_root,
        host_prof,
        now - 10,
        1,
        Some(620),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, genuine_held_out)]),
    );

    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    let mut pol = RankingPolicy::new(
        "stat_gated_latency",
        1,
        RankingObjective::MinimizeLatency {
            require_proved: false,
        },
    );
    pol.statistical_protocol = Some(stat_cfg);

    // Ranking [incumbent, lucky_overfitter]: MUST retain incumbent despite lower raw point estimate!
    let mut arch = CompatibilityMapElitesArchive::new(beh);
    let rep_lucky = rank_candidates(
        &store,
        &[inc_c.clone(), lucky_c.clone()],
        &ctx,
        &pol,
        &basis,
        &limits,
        None,
        Some(incumbent_root.candidate.admission_root_id),
        &mut arch,
    )
    .expect("rank lucky vs incumbent");
    assert!(matches!(
        rep_lucky.outcome,
        RankingOutcome::RetainIncumbent {
            incumbent_root_id,
            ..
        } if incumbent_root_id == incumbent_root.candidate.admission_root_id
    ));
    assert!(matches!(
        rep_lucky.statistical_verdicts[&lucky_root.candidate.admission_root_id].rejection,
        Some(StatisticalGateRejection::LuckySeedOverfitting { .. })
    ));

    // Ranking [incumbent, lucky_overfitter, genuine_winner]: promotes genuine_winner cleanly!
    let rep_gen = rank_candidates(
        &store,
        &[inc_c, lucky_c, genuine_c],
        &ctx,
        &pol,
        &basis,
        &limits,
        None,
        Some(incumbent_root.candidate.admission_root_id),
        &mut arch,
    )
    .expect("rank with genuine winner");
    assert_eq!(
        rep_gen.outcome.recommended_root_id(),
        Some(genuine_root.candidate.admission_root_id)
    );
}

// ---------------------------------------------------------------------------
// Test 9: Verify indexed lookup == exhaustive filtering (exact 1-to-1 parity
// across a diverse 12-candidate corpus + real ReverseEvidenceIndex invalidation).
// ---------------------------------------------------------------------------
#[test]
fn test_09_verify_indexed_lookup_exact_parity_with_exhaustive_across_diverse_corpus() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:diverse_corpus"));
    let other_beh = BehaviorId(d("beh:unrelated_service"));
    let host_prof = d("host:multi_target");
    let now = 1_700_000_000;
    let approved_res = d("assumption:approved_tls");
    let unknown_res = d("assumption:unapproved_secret_oracle");

    let c1_rv64_mod = build_root(
        RootSpec {
            label: "c01_rv64_mod".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 120,
            cost_axes: vec![step_axis(3, 30)],
            unresolved_assumptions: vec![approved_res],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c2_rv64_fused = build_root(
        RootSpec {
            label: "c02_rv64_fused".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 320,
            cost_axes: vec![step_axis(2, 12)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Large),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c3_wasm_int = build_root(
        RootSpec {
            label: "c03_wasm_int".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::wasm_int_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 200,
            cost_axes: vec![step_axis(2, 18)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: wasm_niche(IsaProfile::WasmInt, CompositionStyle::Modular),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c4_wasm_simd = build_root(
        RootSpec {
            label: "c04_wasm_simd".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::wasm_simd128_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 240,
            cost_axes: vec![step_axis(1, 10)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: wasm_niche(IsaProfile::WasmSimd128, CompositionStyle::Fused),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c5_wasm_shared = build_root(
        RootSpec {
            label: "c05_wasm_shared".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::wasm_shared_regions_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SharedRegions,
            memory_mode: EvMemoryMode::SharedRegions,
            worker_min: 2,
            worker_max: 4,
            executable_len: 300,
            cost_axes: vec![step_axis(1, 20)],
            unresolved_assumptions: vec![],
            include_plan_soundness: true,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: wasm_niche(IsaProfile::WasmSharedRegions, CompositionStyle::Modular),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c6_wrong_beh = build_root(
        RootSpec {
            label: "c06_wrong_beh".into(),
            behavior_id: other_beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 100,
            cost_axes: vec![step_axis(1, 5)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c7_missing_plan = build_root(
        RootSpec {
            label: "c07_missing_plan".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SplitJoin,
            memory_mode: EvMemoryMode::Private,
            worker_min: 2,
            worker_max: 4,
            executable_len: 140,
            cost_axes: vec![step_axis(1, 9)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c8_broken_premise = build_root(
        RootSpec {
            label: "c08_broken_premise".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SplitJoin,
            memory_mode: EvMemoryMode::Private,
            worker_min: 2,
            worker_max: 4,
            executable_len: 140,
            cost_axes: vec![step_axis(1, 9)],
            unresolved_assumptions: vec![],
            include_plan_soundness: true,
            break_plan_premise: true,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c9_unknown_res = build_root(
        RootSpec {
            label: "c09_unknown_res".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 100,
            cost_axes: vec![step_axis(1, 5)],
            unresolved_assumptions: vec![unknown_res],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c10_stale = build_root(
        RootSpec {
            label: "c10_stale".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 112,
            cost_axes: vec![step_axis(1, 6)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c11_refutation = build_root(
        RootSpec {
            label: "c11_refutation".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 64,
            cost_axes: vec![step_axis(1, 1)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: true,
            niche: rv64_niche(CompositionStyle::Standalone, SizeBucket::Small),
        },
        &mut store,
        &basis,
        &limits,
    );
    let c12_rv64_split_ok = build_root(
        RootSpec {
            label: "c12_rv64_split_ok".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::SplitJoin,
            memory_mode: EvMemoryMode::Private,
            worker_min: 2,
            worker_max: 4,
            executable_len: 200,
            cost_axes: vec![step_axis(1, 14)],
            unresolved_assumptions: vec![],
            include_plan_soundness: true,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Large),
        },
        &mut store,
        &basis,
        &limits,
    );

    let corpus = vec![
        attach_measurement(
            &c1_rv64_mod,
            host_prof,
            now - 5,
            1,
            Some(800),
            Some(8_192),
            None,
            BTreeMap::new(),
        ),
        attach_measurement(
            &c2_rv64_fused,
            host_prof,
            now - 5,
            1,
            Some(450),
            Some(32_768),
            None,
            BTreeMap::new(),
        ),
        c3_wasm_int.candidate.clone(),
        c4_wasm_simd.candidate.clone(),
        c5_wasm_shared.candidate.clone(),
        c6_wrong_beh.candidate.clone(),
        c7_missing_plan.candidate.clone(),
        c8_broken_premise.candidate.clone(),
        c9_unknown_res.candidate.clone(),
        attach_measurement(
            &c10_stale,
            host_prof,
            now - 9_999,
            1,
            Some(200),
            None,
            None,
            BTreeMap::new(),
        ),
        c11_refutation.candidate.clone(),
        c12_rv64_split_ok.candidate.clone(),
    ];

    let idx = ExperimentalCompatibilityIndex::build(&store, &corpus, &basis, &limits)
        .expect("build corpus index");
    assert!(idx.reverse_evidence_index.is_some());

    // Query A: RV64 serial-only host -> only c1 and c2 eligible; Stage 1 prunes >= 8 candidates!
    let mut ctx_a =
        HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    ctx_a.allowed_plan_kinds = Some(BTreeSet::from([PlanKind::Serial]));
    ctx_a.residual_policy.approve(approved_res, "tls-v1", None);
    let par_a = verify_index_exhaustive_parity(&store, &corpus, &ctx_a, &basis, &limits, &idx)
        .expect("parity A");
    assert!(par_a.exact_eligible_parity);
    assert_eq!(par_a.indexed_report.eligible.len(), 2);
    assert!(par_a.prefilter_pruned_count >= 8);
    assert!(par_a.tier0a_validations_saved >= 8);
    assert_eq!(
        par_a.indexed_report.lookup_mode,
        LookupMode::IndexedPrefilterVerified
    );

    // Query B: Wasm scalar-only host (no SIMD, no shared_regions) -> ONLY c3_wasm_int eligible!
    let mut ctx_b = HostEligibilityContext::new(
        beh,
        host_prof,
        HostCapabilities::wasm_private_default(),
        now,
    );
    ctx_b.residual_policy.approve(approved_res, "tls-v1", None);
    let par_b = verify_index_exhaustive_parity(&store, &corpus, &ctx_b, &basis, &limits, &idx)
        .expect("parity B");
    assert!(par_b.exact_eligible_parity);
    assert_eq!(par_b.indexed_report.eligible.len(), 1);
    assert_eq!(
        par_b.indexed_report.eligible[0].entry.admission_root_id,
        c3_wasm_int.candidate.admission_root_id
    );
    assert!(par_b.tier0a_validations_saved >= 10);

    // Query C: Wasm SIMD + shared_regions host with 4 workers -> c3, c4, c5 eligible!
    let mut ctx_c = HostEligibilityContext::new(
        beh,
        host_prof,
        HostCapabilities::wasm_shared_regions_simd_default(),
        now,
    );
    ctx_c.available_workers = 4;
    ctx_c.residual_policy.approve(approved_res, "tls-v1", None);
    let par_c = verify_index_exhaustive_parity(&store, &corpus, &ctx_c, &basis, &limits, &idx)
        .expect("parity C");
    assert!(par_c.exact_eligible_parity);
    assert_eq!(par_c.indexed_report.eligible.len(), 3);
    assert_eq!(
        par_c
            .indexed_report
            .eligible
            .iter()
            .map(|e| e.entry.structural_niche.partition.cost_model.as_str())
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([
            WASM_COST_MODEL,
            WASM_SIMD_COST_MODEL,
            WASM_SHARED_REGIONS_COST_MODEL
        ])
    );

    // Query D: Scoped Tier 0B WasmSimd cone update -> ReverseEvidenceIndex inside index prunes
    // c4_wasm_simd while keeping c3_wasm_int & c5_wasm_shared valid, with exact parity!
    let mut basis_simd_v2 = basis.clone();
    let simd_mods = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmSimd".to_string(),
        "WrelaTargets.Isa.WasmSimdTarget".to_string(),
    ];
    let (ms, _, man_v2) = make_cone(basis.core_kernel_id, simd_mods, "v2_simd", &basis.hmac_key);
    basis_simd_v2.target_cones.insert(ms, man_v2);
    let par_d =
        verify_index_exhaustive_parity(&store, &corpus, &ctx_c, &basis_simd_v2, &limits, &idx)
            .expect("parity D after scoped Tier 0B invalidation");
    assert!(par_d.exact_eligible_parity);
    assert_eq!(par_d.indexed_report.eligible.len(), 2);
    assert!(
        !par_d
            .indexed_report
            .eligible
            .iter()
            .any(|e| e.entry.admission_root_id == c4_wasm_simd.candidate.admission_root_id)
    );
}

// ---------------------------------------------------------------------------
// Test 10: Preference switch CPU/latency -> memory: retain BOTH candidates and
// their proof digests bit-for-bit, invalidate prior selection, require fresh
// measurements, and re-rank cleanly without re-proving!
// ---------------------------------------------------------------------------
#[test]
fn test_10_preference_switch_cpu_to_memory_retains_proofs_invalidates_and_reranks() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:ledger_switch"));
    let host_prof = d("host:rv64_switch");
    let t_epoch1 = 1_700_000_000;
    let t_epoch2 = 1_700_000_120;

    let modular = build_root(
        RootSpec {
            label: "switch_modular".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(4, 40)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let fused = build_root(
        RootSpec {
            label: "switch_fused".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 512,
            cost_axes: vec![step_axis(2, 16)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Large),
        },
        &mut store,
        &basis,
        &limits,
    );
    let store_snapshot_before = store.clone();

    // Epoch 1: CPU / Latency preference (only latency measured in epoch 1)
    let pol_cpu = RankingPolicy::new(
        "cpu_latency_pref",
        1,
        RankingObjective::MinimizeLatency {
            require_proved: false,
        },
    );
    let mut session = RankingSession::new(beh, pol_cpu).expect("new session");
    let cands_epoch1 = vec![
        attach_measurement(
            &modular,
            host_prof,
            t_epoch1 - 5,
            1,
            Some(900),
            None,
            None,
            BTreeMap::new(),
        ),
        attach_measurement(
            &fused,
            host_prof,
            t_epoch1 - 5,
            1,
            Some(420),
            None,
            None,
            BTreeMap::new(),
        ),
    ];
    let ctx1 =
        HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), t_epoch1);
    let rep1 = session
        .evaluate_and_rank(&store, &cands_epoch1, &ctx1, &basis, &limits, None, None)
        .expect("epoch 1 rank");
    assert_eq!(
        rep1.outcome.recommended_root_id(),
        Some(fused.candidate.admission_root_id)
    );
    let epoch1_rec_digest = session
        .active_recommendation()
        .expect("active rec")
        .recommendation_digest;
    let proof_identities_before = session.archive().retained_proof_identities();
    assert_eq!(proof_identities_before.len(), 2);

    // Switch preference: CPU/latency -> Memory preference (Epoch 2)
    let pol_mem = RankingPolicy::new(
        "memory_pref",
        2,
        RankingObjective::MinimizePeakMemory {
            require_proved: false,
        },
    );
    // Reject non-increasing epoch fail-closed
    let mut bad_pol = pol_mem.clone();
    bad_pol.policy_epoch = 1;
    assert!(matches!(
        session.switch_preference(bad_pol, t_epoch2),
        Err(RankingError::EpochTransitionError(_))
    ));

    let sw = session
        .switch_preference(pol_mem, t_epoch2)
        .expect("switch preference");
    assert!(sw.prior_selection_invalidated);
    assert!(session.active_recommendation().is_none());
    assert_eq!(
        sw.transition.invalidated_recommendation_digest,
        Some(epoch1_rec_digest)
    );
    assert_eq!(sw.retained_proof_identities, proof_identities_before);
    assert_eq!(sw.required_fresh_measurement_epoch, Some(2));

    // Re-ranking in Epoch 2 with stale Epoch-1 measurements MUST refuse stale epoch!
    let ctx2 =
        HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), t_epoch2);
    let rep2_stale = session
        .evaluate_and_rank(&store, &cands_epoch1, &ctx2, &basis, &limits, None, None)
        .expect("epoch 2 stale check");
    assert!(matches!(
        rep2_stale.outcome,
        RankingOutcome::NoEligibleCandidate { .. }
    ));
    assert!(rep2_stale.rejected_candidates.iter().all(|r| matches!(
        r.reason,
        IneligibilityReason::StaleMeasurementEpoch {
            measurement_epoch: 1,
            required_min_epoch: 2
        }
    )));
    assert!(session.active_recommendation().is_none());

    // Supply fresh Epoch-2 memory measurements (ZERO re-proving; store untouched!)
    let cands_epoch2 = vec![
        attach_measurement(
            &modular,
            host_prof,
            t_epoch2 - 2,
            2,
            Some(905),
            Some(65_536),
            None,
            BTreeMap::new(),
        ),
        attach_measurement(
            &fused,
            host_prof,
            t_epoch2 - 2,
            2,
            Some(425),
            Some(524_288),
            None,
            BTreeMap::new(),
        ),
    ];
    let rep2_fresh = session
        .evaluate_and_rank(&store, &cands_epoch2, &ctx2, &basis, &limits, None, None)
        .expect("epoch 2 fresh rank");
    assert_eq!(
        rep2_fresh.outcome.recommended_root_id(),
        Some(modular.candidate.admission_root_id)
    );
    assert_eq!(
        session.active_recommendation().unwrap().selected_root_id,
        modular.candidate.admission_root_id
    );
    assert_eq!(session.archive().retained_len(), 2);
    // Bit-for-bit proof/evidence digest preservation AND zero store mutation!
    assert_eq!(
        session.archive().retained_proof_identities(),
        proof_identities_before
    );
    assert_eq!(store, store_snapshot_before);
}

// ---------------------------------------------------------------------------
// Test 11: Delete or corrupt experimental index -> ZERO verified candidates
// lost and bit-for-bit identical authoritative eligibility & winner!
// ---------------------------------------------------------------------------
#[test]
fn test_11_delete_or_corrupt_experimental_index_preserves_verified_results_bit_for_bit() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:index_resilience"));
    let host_prof = d("host:rv64_res");
    let now = 1_700_000_000;

    let modular = build_root(
        RootSpec {
            label: "res_modular".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(3, 30)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let fused = build_root(
        RootSpec {
            label: "res_fused".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 256,
            cost_axes: vec![step_axis(2, 10)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Large),
        },
        &mut store,
        &basis,
        &limits,
    );
    let incompat_simd = build_root(
        RootSpec {
            label: "res_incompat_simd".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::wasm_simd128_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(1, 2)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: wasm_niche(IsaProfile::WasmSimd128, CompositionStyle::Fused),
        },
        &mut store,
        &basis,
        &limits,
    );

    let cands = vec![
        modular.candidate.clone(),
        fused.candidate.clone(),
        incompat_simd.candidate.clone(),
    ];
    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    let pol = RankingPolicy::new(
        "proved_steps_resilience",
        1,
        RankingObjective::MinimizeProvedStepCost { eval_n: 256 },
    );

    let root_tmp = unique_temp_dir("index_resilience");
    let fake_cas = root_tmp.join("verified_cas");
    let exp_dir = root_tmp.join("experimental_ranking_index");
    fs::create_dir_all(&fake_cas).expect("create fake_cas");

    let idx =
        ExperimentalCompatibilityIndex::build(&store, &cands, &basis, &limits).expect("build idx");

    // CAS path isolation: saving inside or overlapping `.cas/` MUST fail closed!
    assert!(matches!(
        idx.save_to_dir(&fake_cas, &fake_cas),
        Err(RankingError::CasPathOverlap(_))
    ));
    assert!(matches!(
        idx.save_to_dir(&fake_cas.join("nested"), &fake_cas),
        Err(RankingError::CasPathOverlap(_))
    ));

    // Persist index cleanly outside `.cas/` and round-trip from disk.
    let saved_path = idx.save_to_dir(&exp_dir, &fake_cas).expect("save idx");
    let loaded_idx = ExperimentalCompatibilityIndex::load_from_dir(&exp_dir, &fake_cas)
        .expect("load idx")
        .expect("some idx");

    let mut arch_intact = CompatibilityMapElitesArchive::new(beh);
    let rep_intact = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol,
        &basis,
        &limits,
        Some(&loaded_idx),
        None,
        &mut arch_intact,
    )
    .expect("rank intact");
    assert_eq!(rep_intact.lookup_mode, LookupMode::IndexedPrefilterVerified);
    assert_eq!(
        rep_intact.outcome.recommended_root_id(),
        Some(fused.candidate.admission_root_id)
    );

    // Attack 1: DELETE the entire experimental index directory from disk!
    fs::remove_dir_all(&exp_dir).expect("delete experimental index");
    let after_delete =
        ExperimentalCompatibilityIndex::load_from_dir(&exp_dir, &fake_cas).expect("load deleted");
    assert!(after_delete.is_none());
    let mut arch_deleted = CompatibilityMapElitesArchive::new(beh);
    let rep_deleted = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol,
        &basis,
        &limits,
        after_delete.as_ref(),
        None,
        &mut arch_deleted,
    )
    .expect("rank deleted");
    assert_eq!(
        rep_deleted.lookup_mode,
        LookupMode::ExhaustiveFallbackNoIndex
    );
    assert_eq!(
        rep_deleted.eligible_candidates,
        rep_intact.eligible_candidates
    );
    assert_eq!(rep_deleted.partitions, rep_intact.partitions);
    assert_eq!(rep_deleted.outcome, rep_intact.outcome);
    assert_eq!(arch_deleted, arch_intact);

    // Attack 2: CORRUPT the index JSON file on disk -> fail-closed CorruptExperimentalIndex + fallback!
    fs::create_dir_all(&exp_dir).expect("recreate dir");
    fs::write(
        &saved_path,
        b"{ \"record_type\": \"wrela.ranking.experimental_index\", \"corrupt\": true }",
    )
    .expect("write corrupt index");
    assert!(matches!(
        ExperimentalCompatibilityIndex::load_from_dir(&exp_dir, &fake_cas),
        Err(RankingError::CorruptExperimentalIndex(_))
    ));

    // Attack 3: Maliciously drop the winning candidate (`fused`) from in-memory index!
    let mut dropped_winner = idx.clone();
    dropped_winner.corrupt_drop_candidate(fused.candidate.admission_root_id);
    let mut arch_drop = CompatibilityMapElitesArchive::new(beh);
    let rep_drop = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol,
        &basis,
        &limits,
        Some(&dropped_winner),
        None,
        &mut arch_drop,
    )
    .expect("rank dropped winner");
    assert!(matches!(
        rep_drop.lookup_mode,
        LookupMode::ExhaustiveFallbackCorruptIndex { .. }
    ));
    assert_eq!(rep_drop.eligible_candidates, rep_intact.eligible_candidates);
    assert_eq!(rep_drop.outcome, rep_intact.outcome);

    // Attack 4: Wipe the entire index (`corrupt_clear`)!
    let mut wiped = idx.clone();
    wiped.corrupt_clear();
    let mut arch_wiped = CompatibilityMapElitesArchive::new(beh);
    let rep_wiped = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol,
        &basis,
        &limits,
        Some(&wiped),
        None,
        &mut arch_wiped,
    )
    .expect("rank wiped");
    assert!(matches!(
        rep_wiped.lookup_mode,
        LookupMode::ExhaustiveFallbackCorruptIndex { .. }
    ));
    assert_eq!(
        rep_wiped.eligible_candidates,
        rep_intact.eligible_candidates
    );
    assert_eq!(rep_wiped.outcome, rep_intact.outcome);

    // Attack 5: Strip SIMD feature + hide WasmSimd module from ReverseEvidenceIndex!
    let mut simd_corrupt = idx.clone();
    simd_corrupt.corrupt_strip_simd_requirement(incompat_simd.candidate.admission_root_id);
    simd_corrupt.corrupt_hide_target_module("WrelaTargets.Isa.WasmSimd");
    let mut arch_simd = CompatibilityMapElitesArchive::new(beh);
    let rep_simd = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol,
        &basis,
        &limits,
        Some(&simd_corrupt),
        None,
        &mut arch_simd,
    )
    .expect("rank simd corrupt");
    assert!(matches!(
        rep_simd.lookup_mode,
        LookupMode::ExhaustiveFallbackCorruptIndex { .. }
    ));
    assert_eq!(rep_simd.eligible_candidates, rep_intact.eligible_candidates);
    assert_eq!(rep_simd.outcome, rep_intact.outcome);

    let _ = fs::remove_dir_all(&root_tmp);
}

// ---------------------------------------------------------------------------
// Test 12: Deterministic tie-breaking rules and pinned `ranking_o2_vectors.json`
// verification (positive & negative vectors).
// ---------------------------------------------------------------------------
#[test]
fn test_12_deterministic_tie_breaking_and_pinned_vectors_verification() {
    // Verify tie-break rules on equal primary score: PreferSmallerCodeBytes vs PreferIncumbentOnTie vs LexicographicRootIdOnly.
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:tie_break"));
    let host_prof = d("host:tie");
    let now = 1_700_000_000;

    let small_code = build_root(
        RootSpec {
            label: "tie_small_code".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 96,
            cost_axes: vec![step_axis(2, 20)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let larger_code = build_root(
        RootSpec {
            label: "tie_larger_code".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 160,
            cost_axes: vec![step_axis(2, 20)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Large),
        },
        &mut store,
        &basis,
        &limits,
    );
    let cands = vec![
        attach_measurement(
            &small_code,
            host_prof,
            now - 5,
            1,
            Some(500),
            Some(8_192),
            None,
            BTreeMap::new(),
        ),
        attach_measurement(
            &larger_code,
            host_prof,
            now - 5,
            1,
            Some(500),
            Some(4_096),
            None,
            BTreeMap::new(),
        ),
    ];
    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);

    // ParetoLexicographic([LatencyNs, PeakMemoryBytes]) -> both nondominated (equal latency, larger_code has smaller memory -> wins on second axis)
    // ParetoLexicographic([LatencyNs]) -> equal on LatencyNs (500 == 500), both nondominated -> tie-break decides!
    let mut pol_small = RankingPolicy::new(
        "tie_small",
        1,
        RankingObjective::ParetoLexicographic {
            axis_priority: vec![MetricAxis::LatencyNs],
            require_proved: BTreeMap::new(),
        },
    );
    pol_small.tie_break_rule =
        TieBreakRule::canonical_v1(TieBreakPreference::PreferSmallerCodeBytes);
    let mut arch = CompatibilityMapElitesArchive::new(beh);
    let r_small = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol_small,
        &basis,
        &limits,
        None,
        Some(larger_code.candidate.admission_root_id),
        &mut arch,
    )
    .expect("tie small");
    assert_eq!(
        r_small.outcome.recommended_root_id(),
        Some(small_code.candidate.admission_root_id)
    );

    let mut pol_inc = pol_small.clone();
    pol_inc.tie_break_rule = TieBreakRule::canonical_v1(TieBreakPreference::PreferIncumbentOnTie);
    let r_inc = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol_inc,
        &basis,
        &limits,
        None,
        Some(larger_code.candidate.admission_root_id),
        &mut arch,
    )
    .expect("tie incumbent");
    assert_eq!(
        r_inc.outcome.recommended_root_id(),
        Some(larger_code.candidate.admission_root_id)
    );

    // Verify pinned docs/unification/vectors/ranking_o2_vectors.json live!
    let vec_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/unification/vectors/ranking_o2_vectors.json");
    let raw = fs::read_to_string(&vec_path).expect("read ranking_o2_vectors.json");
    let doc = parse_json(&raw).expect("parse ranking_o2_vectors.json");
    assert_eq!(
        doc.req_str("schema_version").unwrap(),
        "wrela.au.ranking_o2_vectors.v1"
    );
    assert_eq!(doc.req_str("package_id").unwrap(), "AU-O2");
    assert_eq!(
        doc.req_str("authority_invariant").unwrap(),
        RecommendationAuthority::AdvisoryRankingOnly.as_str()
    );

    // Check pinned canonical policy digests!
    let pinned_pol_lat = RankingPolicy::new(
        "o2_vec_latency_v1",
        1,
        RankingObjective::MinimizeLatency {
            require_proved: false,
        },
    );
    let pinned_pol_mem = RankingPolicy::new(
        "o2_vec_memory_v2",
        2,
        RankingObjective::MinimizePeakMemory {
            require_proved: false,
        },
    );
    let pinned_stat = StatisticalProtocolConfig::canonical_v1(1_500);

    let digests = doc.req_object("pinned_digests").unwrap();
    let live_lat = pinned_pol_lat.policy_digest().to_hex();
    let live_mem = pinned_pol_mem.policy_digest().to_hex();
    let live_stat = pinned_stat.protocol_digest().to_hex();
    assert_eq!(
        digests.req_str("policy_latency_v1_digest").unwrap(),
        live_lat,
        "PINNED DIGESTS: lat={live_lat} mem={live_mem} stat={live_stat}"
    );
    assert_eq!(
        digests.req_str("policy_memory_v2_digest").unwrap(),
        live_mem,
        "PINNED DIGESTS: lat={live_lat} mem={live_mem} stat={live_stat}"
    );
    assert_eq!(
        digests.req_str("statistical_protocol_v1_digest").unwrap(),
        live_stat,
        "PINNED DIGESTS: lat={live_lat} mem={live_mem} stat={live_stat}"
    );

    // Check statistical positive and negative vectors from JSON!
    for item in doc.req_array("statistical_vectors").unwrap() {
        let id = item.req_str("id").unwrap();
        let expected_accept = item.req_bool("expected_accepted").unwrap();
        let cand_b =
            HeldOutEvaluationBundle::from_json(item.req_object("candidate").unwrap()).unwrap();
        let inc_b =
            HeldOutEvaluationBundle::from_json(item.req_object("incumbent").unwrap()).unwrap();
        let verdict =
            evaluate_statistical_promotion(&cand_b, &inc_b, &pinned_stat).expect("eval vector");
        assert_eq!(
            verdict.accepted, expected_accept,
            "vector '{id}' acceptance mismatch: {verdict:?}"
        );
        if !expected_accept {
            let expected_code = item.req_str("expected_rejection_code").unwrap();
            assert_eq!(
                verdict.rejection.as_ref().map(|r| r.code()),
                Some(expected_code),
                "vector '{id}' rejection code mismatch"
            );
        }
    }

    // Check negative policy config vectors fail validation closed!
    let mut bad_weighted = RankingPolicy::new(
        "bad_weights",
        1,
        RankingObjective::WeightedCompositeBps {
            weights_bps: BTreeMap::from([
                (MetricAxis::LatencyNs, 6_000),
                (MetricAxis::PeakMemoryBytes, 3_000), // sums to 9000 != 10000
            ]),
            unit_scales: BTreeMap::from([
                (MetricAxis::LatencyNs, 100),
                (MetricAxis::PeakMemoryBytes, 4_096),
            ]),
            require_proved: BTreeMap::new(),
        },
    );
    assert!(matches!(
        bad_weighted.validate(),
        Err(RankingError::InvalidPolicy(_))
    ));
    // Missing explicit unit_scale conversion MUST also fail closed!
    let bad_missing_scale = RankingPolicy::new(
        "bad_missing_scale",
        1,
        RankingObjective::WeightedCompositeBps {
            weights_bps: BTreeMap::from([
                (MetricAxis::LatencyNs, 5_000),
                (MetricAxis::PeakMemoryBytes, 5_000),
            ]),
            unit_scales: BTreeMap::from([(MetricAxis::LatencyNs, 100)]),
            require_proved: BTreeMap::new(),
        },
    );
    assert!(matches!(
        bad_missing_scale.validate(),
        Err(RankingError::InvalidPolicy(_))
    ));
    bad_weighted.policy_version = 99;
    assert!(matches!(
        bad_weighted.validate(),
        Err(RankingError::InvalidPolicy(_))
    ));

    let mut bad_stat = StatisticalProtocolConfig::canonical_v1(1_500);
    bad_stat.min_distinct_held_out_seeds = 1;
    assert!(matches!(
        bad_stat.validate(),
        Err(RankingError::InvalidStatisticalConfig(_))
    ));
    assert_eq!(ConfidenceLevel::Confidence95.alpha_ppm(), 50_000);
    assert_eq!(DominanceVerdict::Dominates, DominanceVerdict::Dominates);
    assert_eq!(RV64_COST_MODEL, "rv64_4axis_cost");
}

// ---------------------------------------------------------------------------
// PROBE 1 (Simpson's Paradox): Unpaired per-seed sample_count weighting skew
// MUST be rejected fail-closed!
// ---------------------------------------------------------------------------
#[test]
fn probe_1_simpson_unpaired_seed_sample_counts_rejected() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:probe_1_simpson"));
    let host_prof = d("host:simpson");
    let now = 1_700_000_000;
    let search_ds = d("dataset:simpson_search");
    let held_out_ds = d("dataset:simpson_held_out");

    let mk_seed = |seed_id: u64, n: u64, mean: u64| SeedMeasurement {
        seed_id,
        sample_count: n,
        mean_value: mean,
        variance_scaled: Some(100),
        p99_value: Some(mean + 20),
    };

    // Heterogeneous 8-seed suite: Seed 1 is a fast workload (200 ns); Seeds 2..8 are slow (1000 ns).
    // Incumbent has uniform 25 samples per seed -> pooled mean = (25*200 + 175*1000)/200 = 900.
    let mut inc_seeds = vec![mk_seed(1, 25, 200)];
    for s in 2..=8 {
        inc_seeds.push(mk_seed(s, 25, 1_000));
    }
    let inc_bundle = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![mk_seed(0, 25, 900)],
        held_out_seed_samples: inc_seeds,
        look_number: 1,
    };

    // Simpson's Paradox attacker: REGRESSES on Seed 1 (205 > 200, +2.5% = 250 bps <= 500 bps)
    // with sample_count = 2000, and barely beats Seeds 2..8 (999 < 1000) with sample_count = 2!
    // Unpaired pooled mean would plunge to (2000*205 + 14*999)/2014 = 211 << 900 with 7/8 wins!
    let mut cand_seeds = vec![mk_seed(1, 2_000, 205)];
    for s in 2..=8 {
        cand_seeds.push(mk_seed(s, 2, 999));
    }
    let cand_bundle = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![mk_seed(0, 25, 211)],
        held_out_seed_samples: cand_seeds,
        look_number: 1,
    };

    let stat_cfg = StatisticalProtocolConfig::canonical_v1(1_500);
    let verdict =
        evaluate_statistical_promotion(&cand_bundle, &inc_bundle, &stat_cfg).expect("eval simpson");
    assert!(
        !verdict.accepted,
        "Simpson's Paradox bypass MUST be rejected!"
    );
    assert_eq!(
        verdict.rejection,
        Some(StatisticalGateRejection::UnpairedSeedSampleCounts {
            seed_id: 1,
            candidate_samples: 2_000,
            incumbent_samples: 25,
        })
    );

    // Zero sample_count MUST fail closed as InvalidMeasurement.
    let mut zero_bundle = cand_bundle.clone();
    zero_bundle.held_out_seed_samples[0].sample_count = 0;
    assert!(matches!(
        evaluate_statistical_promotion(&zero_bundle, &inc_bundle, &stat_cfg),
        Err(RankingError::InvalidMeasurement(_))
    ));

    // End-to-end rank_candidates check: incumbent MUST be retained!
    let inc_root = build_root(
        RootSpec {
            label: "probe1_inc".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 160,
            cost_axes: vec![step_axis(4, 32)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let simpson_root = build_root(
        RootSpec {
            label: "probe1_simpson_attacker".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(4, 32)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let inc_c = attach_measurement(
        &inc_root,
        host_prof,
        now - 5,
        1,
        Some(900),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, inc_bundle)]),
    );
    let simpson_c = attach_measurement(
        &simpson_root,
        host_prof,
        now - 5,
        1,
        Some(211),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, cand_bundle)]),
    );
    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    let mut pol = RankingPolicy::new(
        "probe1_stat_policy",
        1,
        RankingObjective::MinimizeLatency {
            require_proved: false,
        },
    );
    pol.statistical_protocol = Some(stat_cfg);
    let mut arch = CompatibilityMapElitesArchive::new(beh);
    let rep = rank_candidates(
        &store,
        &[inc_c, simpson_c],
        &ctx,
        &pol,
        &basis,
        &limits,
        None,
        Some(inc_root.candidate.admission_root_id),
        &mut arch,
    )
    .expect("rank simpson");
    assert!(matches!(
        rep.outcome,
        RankingOutcome::RetainIncumbent {
            incumbent_root_id,
            ..
        } if incumbent_root_id == inc_root.candidate.admission_root_id
    ));
}

// ---------------------------------------------------------------------------
// PROBE 2 (Hoeffding range violation): Violated range_width_scaled MUST fail
// closed with InvalidMeasurement, NEVER silently falling back to Hoeffding!
// ---------------------------------------------------------------------------
#[test]
fn probe_2_hoeffding_range_width_violation_fails_closed() {
    let search_ds = d("dataset:p2_search");
    let held_out_ds = d("dataset:p2_held_out");
    let cfg_narrow = StatisticalProtocolConfig::canonical_v1(100);

    let inc_seeds: Vec<SeedMeasurement> = (1..=8)
        .map(|s| SeedMeasurement {
            seed_id: s,
            sample_count: 25,
            mean_value: 1_000,
            variance_scaled: Some(100),
            p99_value: Some(1_010),
        })
        .collect();
    let inc_bundle = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![],
        held_out_seed_samples: inc_seeds,
        look_number: 1,
    };

    // (a) Spread 850 (150 vs 1000) under range_width_scaled = 100 WITH variance_scaled = Some(100)
    //     MUST return Err(RankingError::InvalidMeasurement(_))!
    let mut spread_with_var = vec![SeedMeasurement {
        seed_id: 1,
        sample_count: 25,
        mean_value: 150,
        variance_scaled: Some(100),
        p99_value: Some(170),
    }];
    for s in 2..=8 {
        spread_with_var.push(SeedMeasurement {
            seed_id: s,
            sample_count: 25,
            mean_value: 1_000,
            variance_scaled: Some(100),
            p99_value: Some(1_010),
        });
    }
    let cand_with_var = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![],
        held_out_seed_samples: spread_with_var,
        look_number: 1,
    };
    assert!(matches!(
        evaluate_statistical_promotion(&cand_with_var, &inc_bundle, &cfg_narrow),
        Err(RankingError::InvalidMeasurement(_))
    ));

    // (b) Spread 850 under range_width_scaled = 100 WITH variance_scaled = None
    //     MUST ALSO return Err(RankingError::InvalidMeasurement(_)) (never pass to hoeffding_interval)!
    let mut cand_no_var = cand_with_var.clone();
    for s in &mut cand_no_var.held_out_seed_samples {
        s.variance_scaled = None;
    }
    assert!(matches!(
        evaluate_statistical_promotion(&cand_no_var, &inc_bundle, &cfg_narrow),
        Err(RankingError::InvalidMeasurement(_))
    ));

    // (c) Mean spread == 100 (at the boundary of range_width=100), but within-seed + between-seed
    //     pooled variance (~5000) violates Popoviciu upper bound (~2512 for W=100, N=200) ->
    //     MUST return Err(RankingError::InvalidMeasurement(_))!
    let mut popoviciu_viol = Vec::new();
    for s in 1..=4 {
        popoviciu_viol.push(SeedMeasurement {
            seed_id: s,
            sample_count: 25,
            mean_value: 900,
            variance_scaled: Some(2_500),
            p99_value: None,
        });
    }
    for s in 5..=8 {
        popoviciu_viol.push(SeedMeasurement {
            seed_id: s,
            sample_count: 25,
            mean_value: 1_000,
            variance_scaled: Some(2_500),
            p99_value: None,
        });
    }
    let cand_popoviciu = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![],
        held_out_seed_samples: popoviciu_viol,
        look_number: 1,
    };
    assert!(matches!(
        evaluate_statistical_promotion(&cand_popoviciu, &inc_bundle, &cfg_narrow),
        Err(RankingError::InvalidMeasurement(_))
    ));
}

// ---------------------------------------------------------------------------
// PROBE 3A & 3B: Pre-gate Pareto pruning by statistically-rejected challengers
// MUST NEVER promote a 30x worse candidate AND MUST NEVER shadow a genuine winner!
// ---------------------------------------------------------------------------
#[test]
fn probe_3a_and_3b_post_gate_pareto_prevents_worse_promotion_and_winner_shadowing() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:probe_3_pareto_gate"));
    let host_prof = d("host:probe_3");
    let now = 1_700_000_000;
    let search_ds = d("dataset:p3_search");
    let held_out_ds = d("dataset:p3_held_out");
    let stat_cfg = StatisticalProtocolConfig::canonical_v1(1_500);

    let mk_seed = |seed_id: u64, mean: u64| SeedMeasurement {
        seed_id,
        sample_count: 25,
        mean_value: mean,
        variance_scaled: Some(100),
        p99_value: Some(mean + 30),
    };
    let mk_bundle =
        |axis: MetricAxis, unit: &str, search_mean: u64, means: [u64; 8]| HeldOutEvaluationBundle {
            protocol_version: 1,
            axis,
            unit: unit.into(),
            search_dataset_digest: Some(search_ds),
            held_out_dataset_digest: held_out_ds,
            search_seed_samples: vec![mk_seed(0, search_mean)],
            held_out_seed_samples: (1..=8)
                .map(|i| mk_seed(i, means[(i - 1) as usize]))
                .collect(),
            look_number: 1,
        };

    let make_cand_root = |label: &str,
                          code_len: u64,
                          style: CompositionStyle,
                          store: &mut BTreeMap<Digest, Vec<u8>>| {
        build_root(
            RootSpec {
                label: label.into(),
                behavior_id: beh,
                target_desc: TargetDescriptor::rv64im_default(),
                cost_model_override: None,
                plan_kind: PlanKind::Serial,
                memory_mode: EvMemoryMode::Private,
                worker_min: 1,
                worker_max: 1,
                executable_len: code_len,
                cost_axes: vec![step_axis(4, 32)],
                unresolved_assumptions: vec![],
                include_plan_soundness: false,
                break_plan_premise: false,
                missing_component_realization: false,
                include_supplier_discharge: None,
                is_refutation: false,
                niche: rv64_niche(style, SizeBucket::Medium),
            },
            store,
            &basis,
            &limits,
        )
    };

    // --- PROBE 3A: memory_disaster (30x worse composite score) MUST NOT be promoted when
    //     lucky_overfitter raw-Pareto-dominates incumbent! ---
    let inc_root = make_cand_root("p3a_incumbent", 256, CompositionStyle::Modular, &mut store);
    let lucky_root = make_cand_root(
        "p3a_lucky_overfit",
        128,
        CompositionStyle::Fused,
        &mut store,
    );
    let disaster_root = make_cand_root(
        "p3a_memory_disaster",
        192,
        CompositionStyle::Fused,
        &mut store,
    );

    let inc_lat = mk_bundle(MetricAxis::LatencyNs, "ns", 1_000, [1_000; 8]);
    let inc_mem = mk_bundle(MetricAxis::PeakMemoryBytes, "bytes", 1_000, [1_000; 8]);

    // lucky_overfitter beats incumbent on raw (Latency=907, Mem=907) -> raw-Pareto-dominates incumbent!
    // Yet loses 7/8 seeds on both axes -> statistically rejected!
    let lucky_lat = mk_bundle(
        MetricAxis::LatencyNs,
        "ns",
        400,
        [150, 1_015, 1_015, 1_015, 1_015, 1_015, 1_015, 1_015],
    );
    let lucky_mem = mk_bundle(
        MetricAxis::PeakMemoryBytes,
        "bytes",
        400,
        [150, 1_015, 1_015, 1_015, 1_015, 1_015, 1_015, 1_015],
    );

    // memory_disaster wins Latency (500 vs 1000 across 8/8 seeds!) so it stays raw-Pareto-nondominated
    // against lucky_overfitter, BUT uses 59_500 B vs 1_000 B (~30x WORSE composite score!).
    let disaster_lat = mk_bundle(MetricAxis::LatencyNs, "ns", 500, [500; 8]);

    let inc_c = attach_measurement(
        &inc_root,
        host_prof,
        now - 5,
        1,
        Some(1_000),
        Some(1_000),
        None,
        BTreeMap::from([
            (MetricAxis::LatencyNs, inc_lat.clone()),
            (MetricAxis::PeakMemoryBytes, inc_mem.clone()),
        ]),
    );
    let lucky_c = attach_measurement(
        &lucky_root,
        host_prof,
        now - 5,
        1,
        Some(907),
        Some(907),
        None,
        BTreeMap::from([
            (MetricAxis::LatencyNs, lucky_lat),
            (MetricAxis::PeakMemoryBytes, lucky_mem),
        ]),
    );
    let disaster_c = attach_measurement(
        &disaster_root,
        host_prof,
        now - 5,
        1,
        Some(500),
        Some(59_500),
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, disaster_lat)]),
    );

    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    let mut pol_3a = RankingPolicy::new(
        "probe3a_weighted_lat_mem",
        1,
        RankingObjective::WeightedCompositeBps {
            weights_bps: BTreeMap::from([
                (MetricAxis::LatencyNs, 5_000),
                (MetricAxis::PeakMemoryBytes, 5_000),
            ]),
            unit_scales: BTreeMap::from([
                (MetricAxis::LatencyNs, 10),
                (MetricAxis::PeakMemoryBytes, 10),
            ]),
            require_proved: BTreeMap::new(),
        },
    );
    pol_3a.statistical_protocol = Some(stat_cfg);

    let mut arch_3a = CompatibilityMapElitesArchive::new(beh);
    let rep_3a = rank_candidates(
        &store,
        &[inc_c.clone(), lucky_c, disaster_c],
        &ctx,
        &pol_3a,
        &basis,
        &limits,
        None,
        Some(inc_root.candidate.admission_root_id),
        &mut arch_3a,
    )
    .expect("rank probe 3a");
    assert!(
        matches!(
            rep_3a.outcome,
            RankingOutcome::RetainIncumbent {
                incumbent_root_id,
                ..
            } if incumbent_root_id == inc_root.candidate.admission_root_id
        ),
        "PROBE_3A failed: expected RetainIncumbent, got {:?}",
        rep_3a.outcome
    );
    assert_eq!(
        rep_3a.partitions[0].objective_pareto_roots,
        vec![inc_root.candidate.admission_root_id]
    );

    // Multi-axis statistical gating check: genuine Latency win + lucky-seed PeakMemory win MUST fail!
    let mixed_cheat_root =
        make_cand_root("p3a_mixed_cheat", 192, CompositionStyle::Fused, &mut store);
    let mixed_cheat_c = attach_measurement(
        &mixed_cheat_root,
        host_prof,
        now - 5,
        1,
        Some(620),
        Some(907),
        None,
        BTreeMap::from([
            (
                MetricAxis::LatencyNs,
                mk_bundle(MetricAxis::LatencyNs, "ns", 620, [620; 8]),
            ),
            (
                MetricAxis::PeakMemoryBytes,
                mk_bundle(
                    MetricAxis::PeakMemoryBytes,
                    "bytes",
                    400,
                    [150, 1_015, 1_015, 1_015, 1_015, 1_015, 1_015, 1_015],
                ),
            ),
        ]),
    );
    let mut arch_mixed = CompatibilityMapElitesArchive::new(beh);
    let rep_mixed = rank_candidates(
        &store,
        &[inc_c, mixed_cheat_c],
        &ctx,
        &pol_3a,
        &basis,
        &limits,
        None,
        Some(inc_root.candidate.admission_root_id),
        &mut arch_mixed,
    )
    .expect("rank mixed cheat");
    assert!(matches!(
        rep_mixed.outcome,
        RankingOutcome::RetainIncumbent {
            incumbent_root_id,
            ..
        } if incumbent_root_id == inc_root.candidate.admission_root_id
    ));
    assert!(matches!(
        rep_mixed.statistical_verdicts[&mixed_cheat_root.candidate.admission_root_id].rejection,
        Some(StatisticalGateRejection::LuckySeedOverfitting { .. })
    ));

    // --- PROBE 3B: genuine 8/8-seed winner MUST be promoted even when lucky_overfitter beats
    //     both incumbent AND genuine_winner on raw point estimate and code bytes! ---
    let inc_3b = make_cand_root("p3b_incumbent", 256, CompositionStyle::Modular, &mut store);
    let lucky_shadow = make_cand_root("p3b_lucky_shadow", 128, CompositionStyle::Fused, &mut store);
    let genuine_3b = make_cand_root(
        "p3b_genuine_winner",
        200,
        CompositionStyle::Fused,
        &mut store,
    );

    // lucky_shadow: 5 seeds @ 200, 3 seeds @ 1010 -> pooled mean = (5*200 + 3*1010)/8 = 504 < 620,
    // code = 128 < 200 -> raw-Pareto-dominates genuine_3b (620, 200), yet wins only 5/8 = 625_000 ppm < 750_000 ppm!
    let lucky_shadow_bundle = mk_bundle(
        MetricAxis::LatencyNs,
        "ns",
        300,
        [200, 200, 200, 200, 200, 1_010, 1_010, 1_010],
    );
    let genuine_bundle = mk_bundle(MetricAxis::LatencyNs, "ns", 620, [620; 8]);

    let inc_3b_c = attach_measurement(
        &inc_3b,
        host_prof,
        now - 5,
        1,
        Some(1_000),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, inc_lat)]),
    );
    let lucky_shadow_c = attach_measurement(
        &lucky_shadow,
        host_prof,
        now - 5,
        1,
        Some(504),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, lucky_shadow_bundle)]),
    );
    let genuine_3b_c = attach_measurement(
        &genuine_3b,
        host_prof,
        now - 5,
        1,
        Some(620),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, genuine_bundle)]),
    );

    let mut pol_3b = RankingPolicy::new(
        "probe3b_stat_latency",
        1,
        RankingObjective::MinimizeLatency {
            require_proved: false,
        },
    );
    pol_3b.statistical_protocol = Some(stat_cfg);

    let mut arch_3b = CompatibilityMapElitesArchive::new(beh);
    let rep_3b = rank_candidates(
        &store,
        &[inc_3b_c, lucky_shadow_c, genuine_3b_c],
        &ctx,
        &pol_3b,
        &basis,
        &limits,
        None,
        Some(inc_3b.candidate.admission_root_id),
        &mut arch_3b,
    )
    .expect("rank probe 3b");
    assert_eq!(
        rep_3b.outcome.recommended_root_id(),
        Some(genuine_3b.candidate.admission_root_id),
        "PROBE_3B failed: genuine 8/8 winner was shadowed by lucky_overfitter: {:?}",
        rep_3b.outcome
    );
    assert!(matches!(
        rep_3b.statistical_verdicts[&lucky_shadow.candidate.admission_root_id].rejection,
        Some(StatisticalGateRejection::LuckySeedOverfitting {
            winning_seeds: 5,
            total_seeds: 8,
            ..
        })
    ));
}

// ---------------------------------------------------------------------------
// PROBE 4A & 4B: MinimizeProvedStepCost { eval_n } evaluates Pareto at eval_n
// + enforces [min_n, max_n]; compare_axis_pareto rejects mismatched rep_n!
// ---------------------------------------------------------------------------
#[test]
fn probe_4a_and_4b_proved_step_cost_eval_n_and_representative_n_mismatch() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:probe_4_eval_n"));
    let host_prof = d("host:probe_4");
    let now = 1_700_000_000;

    // Candidate A: 10*n steps, code 128 B -> at rep_n=256: (2560, 128); at eval_n=1024: (10240, 128)
    let cand_a = build_root(
        RootSpec {
            label: "probe4_cand_a".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(10, 0), proved_mem_axis(4_096)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Small),
        },
        &mut store,
        &basis,
        &limits,
    );

    // Candidate B: 1*n + 3000 steps, code 256 B -> at rep_n=256: (3256, 256) [dominated by A!];
    // at eval_n=1024: (4024, 256) [beats A's 10240!]
    let cand_b = build_root(
        RootSpec {
            label: "probe4_cand_b".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 256,
            cost_axes: vec![step_axis(1, 3_000), proved_mem_axis(8_192)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    let pol_1024 = RankingPolicy::new(
        "probe4a_steps_1024",
        1,
        RankingObjective::MinimizeProvedStepCost { eval_n: 1_024 },
    );
    let mut arch = CompatibilityMapElitesArchive::new(beh);
    let rep_1024 = rank_candidates(
        &store,
        &[cand_a.candidate.clone(), cand_b.candidate.clone()],
        &ctx,
        &pol_1024,
        &basis,
        &limits,
        None,
        None,
        &mut arch,
    )
    .expect("rank at eval_n=1024");
    assert_eq!(
        rep_1024.outcome.recommended_root_id(),
        Some(cand_b.candidate.admission_root_id),
        "PROBE_4A failed: Candidate B (4024) MUST beat Candidate A (10240) at eval_n=1024"
    );

    // Out-of-range eval_n = 2048 > max_n = 1024 MUST fail closed!
    let pol_oob = RankingPolicy::new(
        "probe4a_steps_oob",
        2,
        RankingObjective::MinimizeProvedStepCost { eval_n: 2_048 },
    );
    let entry_a = arch
        .get_retained(cand_a.candidate.admission_root_id)
        .expect("retained a");
    assert!(matches!(
        pol_oob.objective.score_candidate(entry_a),
        Err(RankingError::AxisUnavailable {
            axis: MetricAxis::ProvedStepCost,
            ..
        })
    ));
    let mut arch_oob = CompatibilityMapElitesArchive::new(beh);
    let rep_oob = rank_candidates(
        &store,
        &[cand_a.candidate.clone(), cand_b.candidate.clone()],
        &ctx,
        &pol_oob,
        &basis,
        &limits,
        None,
        None,
        &mut arch_oob,
    )
    .expect("rank oob");
    assert!(matches!(
        rep_oob.outcome,
        RankingOutcome::NoEligibleCandidate { .. }
    ));

    // PROBE 4B: compare_axis_pareto with mismatched representative_n (1 vs 1000) MUST fail closed!
    let mut c_rep1 = cand_a.candidate.clone();
    c_rep1.representative_n = 1;
    let mut c_rep1000 = cand_b.candidate.clone();
    c_rep1000.representative_n = 1_000;
    let elig = evaluate_eligibility_exhaustive(&store, &[c_rep1, c_rep1000], &ctx, &basis, &limits)
        .expect("elig mismatch rep_n");
    assert_eq!(elig.eligible.len(), 2);
    let ea = &elig.eligible[0].entry;
    let eb = &elig.eligible[1].entry;
    assert_ne!(
        ea.proved_cost.representative_n,
        eb.proved_cost.representative_n
    );
    assert!(matches!(
        compare_axis_pareto(
            ea,
            eb,
            &[MetricAxis::ProvedStepCost],
            &BTreeMap::from([(MetricAxis::ProvedStepCost, true)])
        ),
        Err(RankingError::IncompatibleComparison { .. })
    ));
    assert!(matches!(
        compare_axis_pareto(
            ea,
            eb,
            &[MetricAxis::PeakMemoryBytes],
            &BTreeMap::from([(MetricAxis::PeakMemoryBytes, true)])
        ),
        Err(RankingError::IncompatibleComparison { .. })
    ));
}

// ---------------------------------------------------------------------------
// PROBE 5 (Fake supplier discharge): Pointing mark_discharged at a Refinement
// node or a SupplierDischarge for a different assumption MUST be rejected!
// ---------------------------------------------------------------------------
#[test]
fn probe_5_fake_supplier_discharge_claim_kind_and_wrong_assumption_rejected() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:probe_5_supplier"));
    let now = 1_700_000_000;
    let assumption_a = d("assumption:supplier_a");
    let assumption_b = d("assumption:supplier_b");

    // Root has unresolved assumptions [assumption_a, assumption_b], with a valid SupplierDischarge
    // ONLY for assumption_a!
    let built = build_root(
        RootSpec {
            label: "probe5_root".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 160,
            cost_axes: vec![step_axis(2, 20)],
            unresolved_assumptions: vec![assumption_a, assumption_b],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: Some(assumption_a),
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let ref_eid = built.refinement_ev.expect("refinement evidence id");
    let sup_a_eid = built.supplier_discharge_ev.expect("supplier discharge id");

    // 5a: Pointing mark_discharged at a verified Refinement EvidenceId in closure MUST fail!
    let mut ctx_ref_kind =
        HostEligibilityContext::new(beh, d("host:p5"), HostCapabilities::rv64_default(), now);
    ctx_ref_kind
        .residual_policy
        .mark_discharged(assumption_a, ref_eid);
    ctx_ref_kind
        .residual_policy
        .approve(assumption_b, "org-ok", None);
    let rep_5a = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&built.candidate),
        &ctx_ref_kind,
        &basis,
        &limits,
    )
    .expect("elig 5a");
    assert!(rep_5a.eligible.is_empty());
    assert_eq!(
        rep_5a.rejected[0].reason,
        IneligibilityReason::UnverifiedSupplierDischarge {
            assumption_digest: assumption_a,
            supplier_evidence_id: ref_eid,
        }
    );

    // 5b: Reusing SupplierDischarge(assumption_a) to discharge assumption_b MUST fail!
    let mut ctx_wrong_assump =
        HostEligibilityContext::new(beh, d("host:p5"), HostCapabilities::rv64_default(), now);
    ctx_wrong_assump
        .residual_policy
        .mark_discharged(assumption_a, sup_a_eid);
    ctx_wrong_assump
        .residual_policy
        .mark_discharged(assumption_b, sup_a_eid);
    let rep_5b = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&built.candidate),
        &ctx_wrong_assump,
        &basis,
        &limits,
    )
    .expect("elig 5b");
    assert!(rep_5b.eligible.is_empty());
    assert_eq!(
        rep_5b.rejected[0].reason,
        IneligibilityReason::UnverifiedSupplierDischarge {
            assumption_digest: assumption_b,
            supplier_evidence_id: sup_a_eid,
        }
    );

    // 5c: Valid SupplierDischarge(assumption_a) + Approved(assumption_b) MUST succeed!
    let mut ctx_valid =
        HostEligibilityContext::new(beh, d("host:p5"), HostCapabilities::rv64_default(), now);
    ctx_valid
        .residual_policy
        .mark_discharged(assumption_a, sup_a_eid);
    ctx_valid
        .residual_policy
        .approve(assumption_b, "org-ok", None);
    let rep_5c = evaluate_eligibility_exhaustive(
        &store,
        std::slice::from_ref(&built.candidate),
        &ctx_valid,
        &basis,
        &limits,
    )
    .expect("elig 5c");
    assert_eq!(rep_5c.eligible.len(), 1);
}

// ---------------------------------------------------------------------------
// PROBE 6A, 6B, 6C: Symlinked index -> .cas/, mutated reverse_evidence_index,
// and unkeyed hash-recomputed poisoning MUST all fail closed / fallback cleanly!
// ---------------------------------------------------------------------------
#[test]
fn probe_6_experimental_index_symlink_reverse_mutation_and_hmac_poisoning() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:probe_6_index_hardening"));
    let host_prof = d("host:probe_6");
    let now = 1_700_000_000;

    let slow = build_root(
        RootSpec {
            label: "p6_slow".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(5, 50)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Modular, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );
    let winner = build_root(
        RootSpec {
            label: "p6_winner".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(1, 10)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let cands = vec![slow.candidate.clone(), winner.candidate.clone()];
    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);
    let pol = RankingPolicy::new(
        "probe6_steps",
        1,
        RankingObjective::MinimizeProvedStepCost { eval_n: 256 },
    );

    let idx =
        ExperimentalCompatibilityIndex::build(&store, &cands, &basis, &limits).expect("build idx");
    let mut arch_ref = CompatibilityMapElitesArchive::new(beh);
    let rep_ref = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol,
        &basis,
        &limits,
        Some(&idx),
        None,
        &mut arch_ref,
    )
    .expect("rank ref");
    assert_eq!(rep_ref.lookup_mode, LookupMode::IndexedPrefilterVerified);
    assert_eq!(
        rep_ref.outcome.recommended_root_id(),
        Some(winner.candidate.admission_root_id)
    );

    // PROBE 6A: symlinked `compatibility_index.json -> fake_cas/...` MUST return CasPathOverlap!
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let root_tmp = unique_temp_dir("probe_6a_symlink");
        let fake_cas = root_tmp.join("verified_cas");
        let exp_dir = root_tmp.join("exp_index");
        fs::create_dir_all(&fake_cas).expect("mkdir fake_cas");
        fs::create_dir_all(&exp_dir).expect("mkdir exp_dir");

        let cas_target = fake_cas.join("poisoned_cas_file.json");
        let link_path = exp_dir.join("compatibility_index.json");
        symlink(&cas_target, &link_path).expect("create dangling symlink into cas");

        // Dangling symlink into CAS: both save_to_dir and load_from_dir MUST return CasPathOverlap!
        assert!(matches!(
            idx.save_to_dir(&exp_dir, &fake_cas),
            Err(RankingError::CasPathOverlap(_))
        ));
        assert!(matches!(
            ExperimentalCompatibilityIndex::load_from_dir(&exp_dir, &fake_cas),
            Err(RankingError::CasPathOverlap(_))
        ));
        assert!(
            !cas_target.exists(),
            "save_to_dir leaked into .cas/ through symlink!"
        );

        // Existing target inside CAS: both save_to_dir and load_from_dir MUST return CasPathOverlap!
        fs::write(&cas_target, b"{}").expect("write cas target");
        assert!(matches!(
            idx.save_to_dir(&exp_dir, &fake_cas),
            Err(RankingError::CasPathOverlap(_))
        ));
        assert!(matches!(
            ExperimentalCompatibilityIndex::load_from_dir(&exp_dir, &fake_cas),
            Err(RankingError::CasPathOverlap(_))
        ));
        let _ = fs::remove_dir_all(&root_tmp);
    }

    // PROBE 6B: Mutating `reverse_evidence_index` (framing winner with wrong CoreKernelId) MUST
    // trigger ExhaustiveFallbackCorruptIndex and preserve winner!
    let mut mut_rev = idx.clone();
    mut_rev
        .reverse_evidence_index
        .as_mut()
        .expect("has reverse index")
        .root_core_kernel
        .insert(
            winner.candidate.admission_root_id,
            CoreKernelId(d("ck:poisoned_frame")),
        );
    let mut arch_6b = CompatibilityMapElitesArchive::new(beh);
    let rep_6b = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol,
        &basis,
        &limits,
        Some(&mut_rev),
        None,
        &mut arch_6b,
    )
    .expect("rank probe 6b");
    assert!(matches!(
        rep_6b.lookup_mode,
        LookupMode::ExhaustiveFallbackCorruptIndex { .. }
    ));
    assert_eq!(
        rep_6b.outcome.recommended_root_id(),
        Some(winner.candidate.admission_root_id)
    );

    // PROBE 6C: Flipping `is_refutation = true` on winner AND recomputing unkeyed `integrity_sha256`
    // (both in-memory AND after disk round-trip) MUST fail HMAC-SHA256, trigger
    // ExhaustiveFallbackCorruptIndex, and preserve winner!
    let mut poisoned = idx.clone();
    poisoned
        .entries
        .get_mut(&winner.candidate.admission_root_id)
        .expect("winner entry")
        .is_refutation = true;
    poisoned.integrity_sha256 = poisoned.compute_integrity_digest();

    let root_tmp = unique_temp_dir("probe_6c_disk_poison");
    let fake_cas = root_tmp.join("verified_cas");
    let exp_dir = root_tmp.join("exp_index");
    fs::create_dir_all(&fake_cas).expect("mkdir cas");
    poisoned
        .save_to_dir(&exp_dir, &fake_cas)
        .expect("save poisoned index");
    let loaded_poisoned = ExperimentalCompatibilityIndex::load_from_dir(&exp_dir, &fake_cas)
        .expect("load poisoned json")
        .expect("some poisoned index");
    let mut arch_6c = CompatibilityMapElitesArchive::new(beh);
    let rep_6c = rank_candidates(
        &store,
        &cands,
        &ctx,
        &pol,
        &basis,
        &limits,
        Some(&loaded_poisoned),
        None,
        &mut arch_6c,
    )
    .expect("rank probe 6c");
    assert!(matches!(
        rep_6c.lookup_mode,
        LookupMode::ExhaustiveFallbackCorruptIndex { .. }
    ));
    assert_eq!(
        rep_6c.outcome.recommended_root_id(),
        Some(winner.candidate.admission_root_id)
    );
    let _ = fs::remove_dir_all(&root_tmp);
}

// ---------------------------------------------------------------------------
// PROBE 7 (Decoupled held-out axis/unit/scalar): Mismatched map key vs bundle
// axis/unit OR conflicting scalar vs held-out pooled mean MUST fail closed!
// ---------------------------------------------------------------------------
#[test]
fn probe_7_decoupled_held_out_axis_key_unit_and_scalar_mismatch_rejected() {
    let limits = GraphLimits::default();
    let basis = make_basis();
    let mut store = BTreeMap::new();
    let beh = BehaviorId(d("beh:probe_7_held_out_binding"));
    let host_prof = d("host:probe_7");
    let now = 1_700_000_000;
    let search_ds = d("dataset:p7_search");
    let held_out_ds = d("dataset:p7_held_out");

    let built = build_root(
        RootSpec {
            label: "p7_cand".into(),
            behavior_id: beh,
            target_desc: TargetDescriptor::rv64im_default(),
            cost_model_override: None,
            plan_kind: PlanKind::Serial,
            memory_mode: EvMemoryMode::Private,
            worker_min: 1,
            worker_max: 1,
            executable_len: 128,
            cost_axes: vec![step_axis(2, 16)],
            unresolved_assumptions: vec![],
            include_plan_soundness: false,
            break_plan_premise: false,
            missing_component_realization: false,
            include_supplier_discharge: None,
            is_refutation: false,
            niche: rv64_niche(CompositionStyle::Fused, SizeBucket::Medium),
        },
        &mut store,
        &basis,
        &limits,
    );

    let seeds_500: Vec<SeedMeasurement> = (1..=8)
        .map(|s| SeedMeasurement {
            seed_id: s,
            sample_count: 25,
            mean_value: 500,
            variance_scaled: Some(100),
            p99_value: Some(530),
        })
        .collect();
    let valid_lat_bundle = HeldOutEvaluationBundle {
        protocol_version: 1,
        axis: MetricAxis::LatencyNs,
        unit: "ns".into(),
        search_dataset_digest: Some(search_ds),
        held_out_dataset_digest: held_out_ds,
        search_seed_samples: vec![],
        held_out_seed_samples: seeds_500,
        look_number: 1,
    };

    let ctx = HostEligibilityContext::new(beh, host_prof, HostCapabilities::rv64_default(), now);

    // 7a: Map key `LatencyNs` with bundle.axis == `PeakMemoryBytes` -> rejected!
    let mut bad_axis_bundle = valid_lat_bundle.clone();
    bad_axis_bundle.axis = MetricAxis::PeakMemoryBytes;
    let c_7a = attach_measurement(
        &built,
        host_prof,
        now - 5,
        1,
        Some(500),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, bad_axis_bundle)]),
    );
    let r_7a =
        evaluate_eligibility_exhaustive(&store, &[c_7a], &ctx, &basis, &limits).expect("elig 7a");
    assert!(r_7a.eligible.is_empty());
    assert!(matches!(
        r_7a.rejected[0].reason,
        IneligibilityReason::HostMeasurementBindingMismatch { .. }
    ));

    // 7b: Map key `LatencyNs` with wrong physical unit `"ms"` (expected `"ns"`) -> rejected!
    let mut bad_unit_bundle = valid_lat_bundle.clone();
    bad_unit_bundle.unit = "ms".into();
    let c_7b = attach_measurement(
        &built,
        host_prof,
        now - 5,
        1,
        Some(500),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, bad_unit_bundle)]),
    );
    let r_7b =
        evaluate_eligibility_exhaustive(&store, &[c_7b], &ctx, &basis, &limits).expect("elig 7b");
    assert!(r_7b.eligible.is_empty());
    assert!(matches!(
        r_7b.rejected[0].reason,
        IneligibilityReason::HostMeasurementBindingMismatch { .. }
    ));

    // 7c: Non-empirical key `ProvedStepCost` in held_out_evals -> rejected!
    let mut non_emp_bundle = valid_lat_bundle.clone();
    non_emp_bundle.axis = MetricAxis::ProvedStepCost;
    let c_7c = attach_measurement(
        &built,
        host_prof,
        now - 5,
        1,
        Some(500),
        None,
        None,
        BTreeMap::from([(MetricAxis::ProvedStepCost, non_emp_bundle)]),
    );
    let r_7c =
        evaluate_eligibility_exhaustive(&store, &[c_7c], &ctx, &basis, &limits).expect("elig 7c");
    assert!(r_7c.eligible.is_empty());
    assert!(matches!(
        r_7c.rejected[0].reason,
        IneligibilityReason::HostMeasurementBindingMismatch { .. }
    ));

    // 7d: Conflicting scalar `latency_ns = Some(1)` vs held-out pooled mean `500` -> rejected!
    let c_7d = attach_measurement(
        &built,
        host_prof,
        now - 5,
        1,
        Some(1),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, valid_lat_bundle.clone())]),
    );
    let r_7d =
        evaluate_eligibility_exhaustive(&store, &[c_7d], &ctx, &basis, &limits).expect("elig 7d");
    assert!(r_7d.eligible.is_empty());
    assert!(matches!(
        r_7d.rejected[0].reason,
        IneligibilityReason::HostMeasurementBindingMismatch { .. }
    ));

    // 7e: `latency_ns = None` with valid held-out bundle (pooled mean 500) -> derives Measured(500)!
    let c_7e = attach_measurement(
        &built,
        host_prof,
        now - 5,
        1,
        None,
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, valid_lat_bundle.clone())]),
    );
    let r_7e =
        evaluate_eligibility_exhaustive(&store, &[c_7e], &ctx, &basis, &limits).expect("elig 7e");
    assert_eq!(r_7e.eligible.len(), 1);
    assert_eq!(
        r_7e.eligible[0]
            .entry
            .axis_value(MetricAxis::LatencyNs)
            .unwrap()
            .value,
        Some(500)
    );

    // 7f: Exact matching scalar `latency_ns = Some(500)` with held-out pooled mean 500 -> accepted!
    let c_7f = attach_measurement(
        &built,
        host_prof,
        now - 5,
        1,
        Some(500),
        None,
        None,
        BTreeMap::from([(MetricAxis::LatencyNs, valid_lat_bundle)]),
    );
    let r_7f =
        evaluate_eligibility_exhaustive(&store, &[c_7f], &ctx, &basis, &limits).expect("elig 7f");
    assert_eq!(r_7f.eligible.len(), 1);
}
