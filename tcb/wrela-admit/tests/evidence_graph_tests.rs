//! Comprehensive tests for AU-E1 (canonical graph records, codecs, structural identity,
//! deterministic pinned vectors) and AU-E2 (bounded forward closure validation, diamond scaling,
//! exact limit boundaries, scoped Tier 0B invalidation, and global CoreKernelId invalidation).

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use wrela_admit::evidence::{
    ActivationId, ActivationRecord, AdmissionRootId, AdmissionRootRecord,
    AuthenticatedConeManifest, CANONICAL_KERNEL_IDS, ClaimId, ClaimKind, ClaimRecord,
    ComponentRealizationRef, ComponentRole, ContractId, ContractRecord, CostAxisBound,
    DOMAIN_ACTIVATION, DOMAIN_ADMISSION_ROOT, DOMAIN_CLAIM, DOMAIN_CONTRACT, DOMAIN_EVIDENCE,
    DOMAIN_REALIZATION, EVIDENCE_TLV_MAGIC, EVIDENCE_TLV_VERSION, EdgeKind, EvidenceError,
    EvidenceId, EvidenceObject, EvidenceRecord, GoalBinding, GoalSlot, GraphLimits, HARD_LIMITS,
    KernelAttestation, LimitKind, MemoryMode, PlanKind, PremiseSlot, ProoflibDepRef,
    REGION_FLAGS_CANONICAL, RealizationId, RealizationRecord, RecordKind, RegionContract,
    SUPPORTED_PROPOSITION_VERSION, SUPPORTED_RULE_VERSION, StructuralPlan, SubjectKind, SubjectRef,
    ToolEvidenceRef, ToolKind, TrustedBasis, decode_object, encode_object, validate_activation,
    validate_admission_root, validate_evidence_node, verify_and_decode_object,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, RuntimeId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

fn d(label: &str) -> Digest {
    sha256(label.as_bytes())
}

fn to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn from_hex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2), "odd hex length");
    let bs = s.as_bytes();
    let mut out = Vec::with_capacity(bs.len() / 2);
    for &[hi_b, lo_b] in bs.as_chunks::<2>().0 {
        let hi = (hi_b as char).to_digit(16).expect("hex") as u8;
        let lo = (lo_b as char).to_digit(16).expect("hex") as u8;
        out.push((hi << 4) | lo);
    }
    out
}

fn put_obj(
    store: &mut BTreeMap<Digest, Vec<u8>>,
    obj: &EvidenceObject,
    limits: &GraphLimits,
) -> (Digest, Vec<u8>) {
    let bytes = encode_object(obj, limits).expect("encode fixture object");
    let digest = sha256(&bytes);
    store.insert(digest, bytes.clone());
    (digest, bytes)
}

fn subj(role: &str, kind: SubjectKind, digest: Digest) -> SubjectRef {
    SubjectRef {
        role: role.into(),
        kind,
        digest,
    }
}

fn canonical_subjects(mut xs: Vec<SubjectRef>) -> Vec<SubjectRef> {
    xs.sort();
    xs.dedup();
    xs
}

fn canonical_kernel_ids() -> Vec<String> {
    CANONICAL_KERNEL_IDS.iter().map(|s| (*s).into()).collect()
}

fn full_quorum(tag: &str) -> KernelAttestation {
    KernelAttestation {
        kernels_ok: 6,
        kernels_total: 6,
        kernel_ids: canonical_kernel_ids(),
        sandboxed: true,
        transcript_digest: d(&format!("transcript:{tag}")),
    }
}

fn make_cone_manifest(
    ck: CoreKernelId,
    mut mods: Vec<String>,
    seed: &str,
    hmac_key: &[u8],
) -> (Vec<String>, TargetConeId, AuthenticatedConeManifest) {
    mods.sort();
    mods.dedup();
    let mut oleans = BTreeMap::new();
    oleans.insert("WrelaCore".into(), d(&format!("olean:WrelaCore:{seed}")));
    for m in &mods {
        oleans.insert(m.clone(), d(&format!("olean:{m}:{seed}")));
    }
    let cone_id = if mods.is_empty() {
        TargetConeId::empty()
    } else {
        TargetConeId(d(&format!("cone:{}:{seed}", mods.join(","))))
    };
    let manifest = AuthenticatedConeManifest::sign(ck, mods.clone(), cone_id, oleans, hmac_key);
    (mods, cone_id, manifest)
}

struct FullFixture {
    store: BTreeMap<Digest, Vec<u8>>,
    basis: TrustedBasis,
    contract: ContractRecord,
    contract_id: ContractId,
    realization: RealizationRecord,
    realization_id: RealizationId,
    refinement_claim: ClaimRecord,
    refinement_claim_id: ClaimId,
    refinement_evidence: EvidenceRecord,
    refinement_evidence_id: EvidenceId,
    root: AdmissionRootRecord,
    root_id: AdmissionRootId,
    activation: ActivationRecord,
    activation_id: ActivationId,
}

#[allow(clippy::too_many_arguments)]
fn build_fixture(
    label: &str,
    plan: StructuralPlan,
    cone_mods: Vec<String>,
    prooflib_mod: Option<(&str, Vec<String>)>,
    tool_kind: Option<ToolKind>,
    store: &mut BTreeMap<Digest, Vec<u8>>,
    basis: &mut TrustedBasis,
    limits: &GraphLimits,
) -> FullFixture {
    let ck = basis.core_kernel_id;
    let hmac_key = basis.hmac_key.clone();
    let (mut sorted_mods, cone_id, manifest) =
        make_cone_manifest(ck, cone_mods.clone(), "v1", &hmac_key);
    basis
        .target_cones
        .entry(sorted_mods.clone())
        .or_insert(manifest);

    let defaults_digest = *basis
        .pinned_snapshots
        .entry("defaults".into())
        .or_insert_with(|| d("defaults.wrela.v1"));

    let contract = ContractRecord {
        behavior_id: BehaviorId(d(&format!("behavior:{label}"))),
        canonical_behavior_digest: d(&format!("canon_behavior:{label}")),
        canonical_behavior_len: 512,
        defaults_digest,
        imported_semantic_closure: {
            let mut v = vec![d("std.core.v1"), d("std.u64.v1")];
            v.sort();
            v
        },
        environment_semantics_digest: d(&format!("env:{label}")),
        interaction_semantics_digest: d(&format!("inter:{label}")),
        release_semantics_digest: d(&format!("rel:{label}")),
    };
    let contract_id =
        ContractId(put_obj(store, &EvidenceObject::Contract(contract.clone()), limits).0);

    let target_desc = d(&format!("target_desc:{label}"));
    let realization = RealizationRecord {
        executable_digest: d(&format!("exe:{label}")),
        executable_len: 4096,
        target_descriptor_digest: target_desc,
        entry_symbol: format!("wrela_entry_{label}"),
        entry_offset: 0,
        external_schema_digest: d(&format!("ext_schema:{label}")),
        state_schema_digest: d(&format!("state_schema:{label}")),
        structural_plan: plan.clone(),
    };
    let realization_id = RealizationId(
        put_obj(
            store,
            &EvidenceObject::Realization(realization.clone()),
            limits,
        )
        .0,
    );
    let plan_digest = realization.structural_plan_digest(limits).unwrap();

    let source_digest = d(&format!("source:{label}"));
    let deploy_id = DeployId(d(&format!("deploy:{label}")));

    // Optional prooflib dependency node (possibly using its own Tier 0B cone).
    let mut prooflib_deps = Vec::new();
    if let Some((pl_name, pl_mods)) = prooflib_mod {
        let (pl_sorted, pl_cone_id, pl_manifest) = make_cone_manifest(ck, pl_mods, "v1", &hmac_key);
        basis
            .target_cones
            .entry(pl_sorted.clone())
            .or_insert(pl_manifest);
        for m in &pl_sorted {
            if !sorted_mods.contains(m) {
                sorted_mods.push(m.clone());
            }
        }
        sorted_mods.sort();
        sorted_mods.dedup();
        let pl_digest = d(&format!("prooflib_mod:{pl_name}"));
        let pl_claim = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::Composition,
            subjects: canonical_subjects(vec![subj(
                "prooflib",
                SubjectKind::ProoflibModule,
                pl_digest,
            )]),
            quantified_domain_digest: d("dom:prooflib"),
            observation_model_digest: d("obs:prooflib"),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("conc:prooflib:{pl_name}")),
        };
        let pl_cid = ClaimId(put_obj(store, &EvidenceObject::Claim(pl_claim), limits).0);
        let pl_ev = EvidenceRecord {
            claim_id: pl_cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:prooflib:{pl_name}")),
            proof_dependency_digests: vec![d("lean:dep:core")],
            premises: vec![],
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(&format!("pl:{pl_name}")),
            core_kernel_id: ck,
            target_cone_modules: pl_sorted,
            target_cone_id: pl_cone_id,
        };
        let pl_eid = EvidenceId(put_obj(store, &EvidenceObject::Evidence(pl_ev), limits).0);
        prooflib_deps.push(ProoflibDepRef {
            module_name: pl_name.into(),
            module_digest: pl_digest,
            evidence_id: pl_eid,
        });
    }

    // Recompute root cone manifest if prooflib expanded target modules.
    let (root_mods, root_cone_id, root_manifest) =
        make_cone_manifest(ck, sorted_mods, "v1", &hmac_key);
    basis
        .target_cones
        .entry(root_mods.clone())
        .or_insert(root_manifest);

    // Optional tool evidence node (`K1.bin` / `C.bin`).
    let mut tool_evidence = Vec::new();
    if let Some(tk) = tool_kind {
        let tool_dig = d(&format!("tool_bin:{tk:?}:{label}"));
        let tool_claim = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::ToolSoundness,
            subjects: canonical_subjects(vec![subj("tool", SubjectKind::ToolArtifact, tool_dig)]),
            quantified_domain_digest: d("dom:tool"),
            observation_model_digest: d("obs:tool"),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("conc:tool:{tk:?}:{label}")),
        };
        let t_cid = ClaimId(put_obj(store, &EvidenceObject::Claim(tool_claim), limits).0);
        let t_ev = EvidenceRecord {
            claim_id: t_cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:tool:{tk:?}:{label}")),
            proof_dependency_digests: vec![],
            premises: vec![],
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(&format!("tool:{tk:?}:{label}")),
            core_kernel_id: ck,
            target_cone_modules: cone_mods.clone(),
            target_cone_id: cone_id,
        };
        let t_eid = EvidenceId(put_obj(store, &EvidenceObject::Evidence(t_ev), limits).0);
        tool_evidence.push(ToolEvidenceRef {
            tool_kind: tk,
            tool_artifact_digest: tool_dig,
            evidence_id: t_eid,
        });
    }

    let make_goal_ev = |store: &mut BTreeMap<Digest, Vec<u8>>,
                        kind: ClaimKind,
                        subjects: Vec<SubjectRef>,
                        premises: Vec<PremiseSlot>,
                        pl: Vec<ProoflibDepRef>,
                        tl: Vec<ToolEvidenceRef>,
                        tag: &str|
     -> (ClaimRecord, ClaimId, EvidenceRecord, EvidenceId) {
        let claim = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind,
            subjects: canonical_subjects(subjects),
            quantified_domain_digest: d(&format!("qdom:{tag}")),
            observation_model_digest: d(&format!("obs:{tag}")),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("conc:{tag}")),
        };
        let cid = ClaimId(put_obj(store, &EvidenceObject::Claim(claim.clone()), limits).0);
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:{tag}")),
            proof_dependency_digests: vec![d("lean:WrelaCore")],
            premises,
            prooflib_deps: pl,
            tool_evidence: tl,
            attestation: full_quorum(tag),
            core_kernel_id: ck,
            target_cone_modules: cone_mods.clone(),
            target_cone_id: cone_id,
        };
        let eid = EvidenceId(put_obj(store, &EvidenceObject::Evidence(ev.clone()), limits).0);
        (claim, cid, ev, eid)
    };

    let (_, src_cid, _, src_eid) = make_goal_ev(
        store,
        ClaimKind::SourceCorrespondence,
        vec![
            subj("contract", SubjectKind::Contract, contract_id.0),
            subj("source", SubjectKind::SourceArtifact, source_digest),
        ],
        vec![],
        vec![],
        vec![],
        &format!("src:{label}"),
    );

    let (ref_claim, ref_cid, ref_ev, ref_eid) = make_goal_ev(
        store,
        ClaimKind::Refinement,
        vec![
            subj("contract", SubjectKind::Contract, contract_id.0),
            subj("realization", SubjectKind::Realization, realization_id.0),
        ],
        vec![PremiseSlot {
            slot_name: "p0_source".into(),
            edge_kind: EdgeKind::SourceCorrespondence,
            evidence_id: src_eid,
            expected_claim_kind: ClaimKind::SourceCorrespondence,
            expected_subject: subj("contract", SubjectKind::Contract, contract_id.0),
            expected_claim_id: Some(src_cid),
        }],
        prooflib_deps,
        tool_evidence,
        &format!("ref:{label}"),
    );

    let (_, cost_cid, _, cost_eid) = make_goal_ev(
        store,
        ClaimKind::CostBound,
        vec![subj(
            "realization",
            SubjectKind::Realization,
            realization_id.0,
        )],
        vec![],
        vec![],
        vec![],
        &format!("cost:{label}"),
    );

    let (_, _, _, budget_eid) = make_goal_ev(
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
        vec![],
        vec![],
        &format!("budget:{label}"),
    );

    let mut goal_slots = vec![
        GoalBinding {
            slot: GoalSlot::SourceCorrespondence,
            evidence_id: src_eid,
        },
        GoalBinding {
            slot: GoalSlot::Refinement,
            evidence_id: ref_eid,
        },
        GoalBinding {
            slot: GoalSlot::CostBound,
            evidence_id: cost_eid,
        },
        GoalBinding {
            slot: GoalSlot::BudgetComparison,
            evidence_id: budget_eid,
        },
    ];

    if plan.kind != PlanKind::Serial {
        let (_, _, _, comp_eid) = make_goal_ev(
            store,
            ClaimKind::Composition,
            vec![subj(
                "realization",
                SubjectKind::Realization,
                realization_id.0,
            )],
            vec![PremiseSlot {
                slot_name: "p0_ref".into(),
                edge_kind: EdgeKind::Refinement,
                evidence_id: ref_eid,
                expected_claim_kind: ClaimKind::Refinement,
                expected_subject: subj("realization", SubjectKind::Realization, realization_id.0),
                expected_claim_id: Some(ref_cid),
            }],
            vec![],
            vec![],
            &format!("plan:{label}"),
        );
        goal_slots.push(GoalBinding {
            slot: GoalSlot::PlanSoundness,
            evidence_id: comp_eid,
        });
    }

    let root = AdmissionRootRecord {
        source_digest,
        contract_id,
        deploy_id,
        target_descriptor_digest: target_desc,
        structural_plan_digest: plan_digest,
        realization_id,
        goal_slots,
        core_kernel_id: ck,
        target_cone_modules: root_mods,
        target_cone_id: root_cone_id,
        cost_model: "exact_step_mem_v1".into(),
        cost_axes: vec![
            CostAxisBound {
                axis: "mem_bytes".into(),
                lin_num: 0,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 4096,
            },
            CostAxisBound {
                axis: "steps".into(),
                lin_num: 3,
                lin_den: 2,
                log_mul: 0,
                quad_mul: 0,
                const_val: 16,
            },
        ],
        unresolved_assumptions: vec![],
    };
    let root_id =
        AdmissionRootId(put_obj(store, &EvidenceObject::AdmissionRoot(root.clone()), limits).0);

    let (_, _, _, handoff_eid) = make_goal_ev(
        store,
        ClaimKind::Handoff,
        vec![subj(
            "realization",
            SubjectKind::Realization,
            realization_id.0,
        )],
        vec![],
        vec![],
        vec![],
        &format!("handoff:{label}"),
    );

    let activation = ActivationRecord {
        admission_root_id: root_id,
        parent_activation_id: None,
        host_engine_digest: d("host_engine:wasmtime_29"),
        runtime_id: basis.runtime_id.unwrap_or(RuntimeId(d("runtime_id:v1"))),
        accepted_residual_policy_digest: d("residual_policy:strict"),
        capability_scope_digest: d(&format!("caps:{label}")),
        handoff_judgment_id: Some(handoff_eid),
        schema_digest: d(&format!("state_schema:{label}")),
        owner_epoch: 1,
        sequence: 1,
        snapshot_version: 1,
    };
    let activation_id = ActivationId(
        put_obj(
            store,
            &EvidenceObject::Activation(activation.clone()),
            limits,
        )
        .0,
    );

    FullFixture {
        store: store.clone(),
        basis: basis.clone(),
        contract,
        contract_id,
        realization,
        realization_id,
        refinement_claim: ref_claim,
        refinement_claim_id: ref_cid,
        refinement_evidence: ref_ev,
        refinement_evidence_id: ref_eid,
        root,
        root_id,
        activation,
        activation_id,
    }
}

fn default_basis() -> TrustedBasis {
    TrustedBasis {
        core_kernel_id: CoreKernelId(d("core_kernel_id:au_e_v1")),
        runtime_id: Some(RuntimeId(d("runtime_id:au_e_v1"))),
        hmac_key: b"wrela-au-e-olean-manifest-hmac-key-v1".to_vec(),
        target_cones: BTreeMap::new(),
        pinned_snapshots: BTreeMap::from([("defaults".into(), d("defaults.wrela.v1"))]),
    }
}

fn serial_plan() -> StructuralPlan {
    StructuralPlan {
        kind: PlanKind::Serial,
        memory_mode: MemoryMode::Private,
        worker_min: 1,
        worker_max: 1,
        components: vec![],
        ownership_contract_digest: d("own:serial"),
        region_contract: None,
    }
}

fn make_component_realization(
    label: &str,
    store: &mut BTreeMap<Digest, Vec<u8>>,
    limits: &GraphLimits,
) -> RealizationId {
    let rec = RealizationRecord {
        executable_digest: d(&format!("comp_exe:{label}")),
        executable_len: 1024,
        target_descriptor_digest: d("target_desc:component"),
        entry_symbol: format!("comp_{label}"),
        entry_offset: 0,
        external_schema_digest: d("ext:comp"),
        state_schema_digest: d("state:comp"),
        structural_plan: serial_plan(),
    };
    RealizationId(put_obj(store, &EvidenceObject::Realization(rec), limits).0)
}

fn build_all_canonical_fixtures() -> (FullFixture, FullFixture, FullFixture) {
    let limits = GraphLimits::default();
    let mut store = BTreeMap::new();
    let mut basis = default_basis();

    let serial = build_fixture(
        "serial_rv64",
        serial_plan(),
        vec![],
        None,
        Some(ToolKind::CheckerK1),
        &mut store,
        &mut basis,
        &limits,
    );

    let mapper_id = make_component_realization("mapper", &mut store, &limits);
    let reducer_id = make_component_realization("reducer", &mut store, &limits);
    let joiner_id = make_component_realization("joiner", &mut store, &limits);
    let mut comps = vec![
        ComponentRealizationRef {
            role: ComponentRole::Mapper,
            realization_id: mapper_id,
        },
        ComponentRealizationRef {
            role: ComponentRole::Reducer,
            realization_id: reducer_id,
        },
        ComponentRealizationRef {
            role: ComponentRole::Joiner,
            realization_id: joiner_id,
        },
    ];
    comps.sort();
    let split_join_plan = StructuralPlan {
        kind: PlanKind::SplitJoin,
        memory_mode: MemoryMode::Private,
        worker_min: 1,
        worker_max: 8,
        components: comps,
        ownership_contract_digest: d("own:split_join"),
        region_contract: None,
    };
    let parallel = build_fixture(
        "private_parallel_wasm",
        split_join_plan,
        vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmTarget".into(),
        ],
        None,
        Some(ToolKind::CompilerC),
        &mut store,
        &mut basis,
        &limits,
    );

    let worker_id = make_component_realization("shared_worker", &mut store, &limits);
    let shared_plan = StructuralPlan {
        kind: PlanKind::SharedRegions,
        memory_mode: MemoryMode::SharedRegions,
        worker_min: 1,
        worker_max: 4,
        components: vec![ComponentRealizationRef {
            role: ComponentRole::Worker,
            realization_id: worker_id,
        }],
        ownership_contract_digest: d("own:shared_regions"),
        region_contract: Some(RegionContract::canonical_shared(64)),
    };
    let shared = build_fixture(
        "shared_regions_wasm",
        shared_plan,
        vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmSharedRegions".into(),
            "WrelaTargets.Isa.WasmSharedRegionsTarget".into(),
        ],
        Some((
            "SharedRegionsProofLib",
            vec!["WrelaTargets.Isa.WasmSharedRegions".into()],
        )),
        None,
        &mut store,
        &mut basis,
        &limits,
    );

    (serial, parallel, shared)
}

#[test]
fn roundtrip_serial_private_parallel_and_shared_regions_fixtures() {
    let limits = GraphLimits::default();
    let (serial, parallel, shared) = build_all_canonical_fixtures();

    for (name, fx) in [
        ("serial_rv64", &serial),
        ("private_parallel_wasm", &parallel),
        ("shared_regions_wasm", &shared),
    ] {
        let objects = [
            (
                RecordKind::Contract,
                fx.contract_id.0,
                EvidenceObject::Contract(fx.contract.clone()),
            ),
            (
                RecordKind::Realization,
                fx.realization_id.0,
                EvidenceObject::Realization(fx.realization.clone()),
            ),
            (
                RecordKind::Claim,
                fx.refinement_claim_id.0,
                EvidenceObject::Claim(fx.refinement_claim.clone()),
            ),
            (
                RecordKind::Evidence,
                fx.refinement_evidence_id.0,
                EvidenceObject::Evidence(fx.refinement_evidence.clone()),
            ),
            (
                RecordKind::AdmissionRoot,
                fx.root_id.0,
                EvidenceObject::AdmissionRoot(fx.root.clone()),
            ),
            (
                RecordKind::Activation,
                fx.activation_id.0,
                EvidenceObject::Activation(fx.activation.clone()),
            ),
        ];

        for (kind, expected_id, obj) in objects {
            let encoded = encode_object(&obj, &limits).expect("encode");
            assert_eq!(sha256(&encoded), expected_id, "{name}:{kind:?} digest");
            let decoded = verify_and_decode_object(expected_id, kind, &encoded, &limits)
                .expect("verify_and_decode");
            assert_eq!(decoded, obj, "{name}:{kind:?} round-trip");
            let re_encoded = encode_object(&decoded, &limits).expect("re-encode");
            assert_eq!(re_encoded, encoded, "{name}:{kind:?} byte determinism");
            eprintln!(
                "NODE_SIZE fixture={name} kind={kind:?} bytes={} id={}",
                encoded.len(),
                expected_id
            );
        }

        // Validate full root AND activation closures for all three fixtures.
        let root_closure =
            validate_admission_root(&fx.store, fx.root_id, &limits, &fx.basis).expect("root valid");
        assert_eq!(root_closure.root_id, Some(fx.root_id));
        assert_eq!(root_closure.contract_id, Some(fx.contract_id));
        assert_eq!(root_closure.realization_id, Some(fx.realization_id));

        let act_closure = validate_activation(&fx.store, fx.activation_id, &limits, &fx.basis)
            .expect("activation valid");
        assert_eq!(act_closure.root_id, Some(fx.root_id));
    }
}

#[test]
fn realization_structural_identity_invariance_and_sensitivity() {
    let limits = GraphLimits::default();
    let (_, _, shared) = build_all_canonical_fixtures();

    // Proof derivation / author changes live strictly in EvidenceRecord, NEVER in RealizationRecord.
    let base_real = shared.realization.clone();
    let base_id = base_real.id(&limits).unwrap();

    // Two completely different proofs (different Lean export, proof deps, transcript) for the SAME realization.
    let mut ev_author_a = shared.refinement_evidence.clone();
    ev_author_a.lean_export_digest = d("author_alice_proof_v1");
    ev_author_a.proof_dependency_digests = vec![d("alice_lemma_1")];
    let mut ev_author_b = shared.refinement_evidence.clone();
    ev_author_b.lean_export_digest = d("author_bob_proof_v99");
    ev_author_b.proof_dependency_digests = vec![d("bob_lemma_a"), d("bob_lemma_b")];
    ev_author_b.proof_dependency_digests.sort();

    assert_ne!(
        ev_author_a.id(&limits).unwrap(),
        ev_author_b.id(&limits).unwrap()
    );
    assert_eq!(
        base_real.id(&limits).unwrap(),
        base_id,
        "RealizationId MUST remain bit-for-bit identical when proof author/derivation changes"
    );

    // Every structural / executable / plan / limit change MUST change RealizationId.
    let mutations: Vec<(&str, RealizationRecord)> = vec![
        ("executable_digest", {
            let mut r = base_real.clone();
            r.executable_digest = d("different_binary_bytes");
            r
        }),
        ("executable_len", {
            let mut r = base_real.clone();
            r.executable_len += 4;
            r
        }),
        ("target_descriptor_digest", {
            let mut r = base_real.clone();
            r.target_descriptor_digest = d("different_target");
            r
        }),
        ("entry_symbol", {
            let mut r = base_real.clone();
            r.entry_symbol = "alt_entry".into();
            r
        }),
        ("entry_offset", {
            let mut r = base_real.clone();
            r.entry_offset = 16;
            r
        }),
        ("external_schema_digest", {
            let mut r = base_real.clone();
            r.external_schema_digest = d("alt_ext_schema");
            r
        }),
        ("state_schema_digest", {
            let mut r = base_real.clone();
            r.state_schema_digest = d("alt_state_schema");
            r
        }),
        ("worker_min", {
            let mut r = base_real.clone();
            r.structural_plan.worker_min = 2;
            r
        }),
        ("worker_max", {
            let mut r = base_real.clone();
            r.structural_plan.worker_max = 8;
            r
        }),
        ("ownership_contract_digest", {
            let mut r = base_real.clone();
            r.structural_plan.ownership_contract_digest = d("alt_ownership");
            r
        }),
        ("region_shared_pages", {
            let mut r = base_real.clone();
            r.structural_plan
                .region_contract
                .as_mut()
                .unwrap()
                .shared_pages = 128;
            r
        }),
        ("region_entry_arity", {
            let mut r = base_real.clone();
            r.structural_plan
                .region_contract
                .as_mut()
                .unwrap()
                .entry_arity = 8;
            r
        }),
    ];

    let mut seen_ids = BTreeSet::from([base_id]);
    for (field, mutated) in mutations {
        let mid = mutated.id(&limits).expect(field);
        assert_ne!(mid, base_id, "changing {field} MUST change RealizationId");
        assert!(
            seen_ids.insert(mid),
            "changing {field} collided with another mutated RealizationId"
        );
    }
}

/// Build raw malformed TLV bytes with explicit field `(tag, payload)` list for adversarial tests.
fn craft_raw_tlv(
    magic: &[u8],
    version: u16,
    kind: u8,
    domain: &str,
    fields: &[(u16, Vec<u8>)],
    trailing: &[u8],
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(magic);
    out.extend_from_slice(&version.to_be_bytes());
    out.push(kind);
    out.extend_from_slice(&(domain.len() as u32).to_be_bytes());
    out.extend_from_slice(domain.as_bytes());
    out.extend_from_slice(&(fields.len() as u16).to_be_bytes());
    for (tag, payload) in fields {
        out.extend_from_slice(&tag.to_be_bytes());
        out.extend_from_slice(&(payload.len() as u32).to_be_bytes());
        out.extend_from_slice(payload);
    }
    out.extend_from_slice(trailing);
    out
}

fn activation_raw_fields(a: &ActivationRecord) -> Vec<(u16, Vec<u8>)> {
    let mut f = Vec::new();
    f.push((1, a.admission_root_id.0.as_bytes().to_vec()));
    f.push((
        2,
        match a.parent_activation_id {
            None => vec![0],
            Some(p) => {
                let mut v = vec![1];
                v.extend_from_slice(p.0.as_bytes());
                v
            }
        },
    ));
    f.push((3, a.host_engine_digest.as_bytes().to_vec()));
    f.push((4, a.runtime_id.0.as_bytes().to_vec()));
    f.push((5, a.accepted_residual_policy_digest.as_bytes().to_vec()));
    f.push((6, a.capability_scope_digest.as_bytes().to_vec()));
    f.push((
        7,
        match a.handoff_judgment_id {
            None => vec![0],
            Some(h) => {
                let mut v = vec![1];
                v.extend_from_slice(h.0.as_bytes());
                v
            }
        },
    ));
    f.push((8, a.schema_digest.as_bytes().to_vec()));
    f.push((9, a.owner_epoch.to_be_bytes().to_vec()));
    f.push((10, a.sequence.to_be_bytes().to_vec()));
    f.push((11, a.snapshot_version.to_be_bytes().to_vec()));
    f
}

fn build_negative_tlv_vectors(
    act: &ActivationRecord,
) -> Vec<(&'static str, Vec<u8>, &'static str)> {
    let base = activation_raw_fields(act);
    let mut dup_adj = base.clone();
    dup_adj.insert(0, base[0].clone());

    let mut dup_non_adj = base.clone();
    dup_non_adj.push(base[0].clone());

    let mut out_of_order = base.clone();
    out_of_order.swap(0, 1);

    let mut unknown_tag = base.clone();
    unknown_tag.push((99, vec![1, 2, 3]));

    let mut missing_field = base.clone();
    missing_field.pop();

    let mut field_trailing = base.clone();
    field_trailing[8].1.push(0xAA);

    let mut bad_opt = base.clone();
    bad_opt[1].1 = vec![2];

    let valid_bytes = craft_raw_tlv(
        EVIDENCE_TLV_MAGIC,
        EVIDENCE_TLV_VERSION,
        RecordKind::Activation as u8,
        DOMAIN_ACTIVATION,
        &base,
        &[],
    );
    let truncated = valid_bytes[..valid_bytes.len() - 5].to_vec();

    vec![
        (
            "bad_magic",
            craft_raw_tlv(
                b"BADMAG",
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &base,
                &[],
            ),
            "MalformedEncoding",
        ),
        (
            "unknown_version_2",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                2,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &base,
                &[],
            ),
            "UnsupportedVersion",
        ),
        (
            "unknown_record_kind_99",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                99,
                DOMAIN_ACTIVATION,
                &base,
                &[],
            ),
            "UnknownRecordKind",
        ),
        (
            "domain_mismatch",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_CONTRACT,
                &base,
                &[],
            ),
            "DomainMismatch",
        ),
        (
            "duplicate_field_adjacent",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &dup_adj,
                &[],
            ),
            "DuplicateField",
        ),
        (
            "duplicate_field_non_adjacent",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &dup_non_adj,
                &[],
            ),
            "DuplicateField",
        ),
        (
            "non_canonical_field_order",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &out_of_order,
                &[],
            ),
            "NonCanonicalFieldOrder",
        ),
        (
            "unknown_field_tag",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &unknown_tag,
                &[],
            ),
            "UnknownField",
        ),
        (
            "missing_required_field",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &missing_field,
                &[],
            ),
            "MissingField",
        ),
        ("truncated_payload", truncated, "MalformedEncoding"),
        (
            "trailing_record_bytes",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &base,
                &[0xDE, 0xAD],
            ),
            "TrailingBytes",
        ),
        (
            "trailing_field_bytes",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &field_trailing,
                &[],
            ),
            "TrailingBytes",
        ),
        (
            "non_canonical_option_tag",
            craft_raw_tlv(
                EVIDENCE_TLV_MAGIC,
                EVIDENCE_TLV_VERSION,
                RecordKind::Activation as u8,
                DOMAIN_ACTIVATION,
                &bad_opt,
                &[],
            ),
            "MalformedEncoding",
        ),
    ]
}

fn error_variant_name(e: &EvidenceError) -> &'static str {
    match e {
        EvidenceError::InvalidLimits(_) => "InvalidLimits",
        EvidenceError::LimitExceeded(_, _, _, _) => "LimitExceeded",
        EvidenceError::MalformedEncoding(_) => "MalformedEncoding",
        EvidenceError::UnsupportedVersion(_, _) => "UnsupportedVersion",
        EvidenceError::UnknownRecordKind(_) => "UnknownRecordKind",
        EvidenceError::DomainMismatch(_, _) => "DomainMismatch",
        EvidenceError::DuplicateField(_) => "DuplicateField",
        EvidenceError::NonCanonicalFieldOrder(_, _) => "NonCanonicalFieldOrder",
        EvidenceError::UnknownField(_) => "UnknownField",
        EvidenceError::MissingField(_) => "MissingField",
        EvidenceError::TrailingBytes(_, _) => "TrailingBytes",
        EvidenceError::NonCanonicalOrder(_) => "NonCanonicalOrder",
        EvidenceError::InvalidRecord(_) => "InvalidRecord",
        EvidenceError::RecordKindMismatch(_, _) => "RecordKindMismatch",
        EvidenceError::DigestMismatch(_, _) => "DigestMismatch",
        EvidenceError::MissingObject(_, _) => "MissingObject",
        EvidenceError::StoreIo(_, _) => "StoreIo",
        EvidenceError::CycleDetected(_) => "CycleDetected",
        EvidenceError::CoreKernelMismatch(_, _, _) => "CoreKernelMismatch",
        EvidenceError::RuntimeIdMismatch(_, _) => "RuntimeIdMismatch",
        EvidenceError::UnknownTargetCone(_, _) => "UnknownTargetCone",
        EvidenceError::InvalidOleanManifest(_, _) => "InvalidOleanManifest",
        EvidenceError::TargetConeMismatch(_, _, _, _) => "TargetConeMismatch",
        EvidenceError::UndeclaredTargetModule(_, _) => "UndeclaredTargetModule",
        EvidenceError::InsufficientQuorum(_, _, _, _) => "InsufficientQuorum",
        EvidenceError::UnsupportedRuleVersion(_, _) => "UnsupportedRuleVersion",
        EvidenceError::UnsupportedPropositionVersion(_, _) => "UnsupportedPropositionVersion",
        EvidenceError::PremiseClaimKindMismatch(_, _, _, _) => "PremiseClaimKindMismatch",
        EvidenceError::PremiseClaimIdMismatch(_, _, _, _) => "PremiseClaimIdMismatch",
        EvidenceError::PremiseSubjectMismatch(_, _, _) => "PremiseSubjectMismatch",
        EvidenceError::MissingGoalSlot(_, _) => "MissingGoalSlot",
        EvidenceError::RootBindingMismatch(_, _) => "RootBindingMismatch",
        EvidenceError::SnapshotPinMismatch(_, _, _) => "SnapshotPinMismatch",
    }
}

#[test]
fn malformed_tlv_and_canonical_invariant_rejections() {
    let limits = GraphLimits::default();
    let (serial, parallel, shared) = build_all_canonical_fixtures();

    for (name, raw, expected) in build_negative_tlv_vectors(&serial.activation) {
        let err = decode_object(&raw, &limits).expect_err(name);
        assert_eq!(
            error_variant_name(&err),
            expected,
            "vector {name} returned {err:?}"
        );
    }

    // Pre-decode digest verification MUST fail before decoding bad magic/version.
    let corrupted_bytes = b"NOT_EVEN_VALID_TLV_MAGIC".to_vec();
    let err = verify_and_decode_object(
        serial.activation_id.0,
        RecordKind::Activation,
        &corrupted_bytes,
        &limits,
    )
    .unwrap_err();
    assert!(
        matches!(err, EvidenceError::DigestMismatch(_, _)),
        "{err:?}"
    );

    // Non-canonical orderings across collections MUST fail closed.
    let mut bad_contract = serial.contract.clone();
    bad_contract.imported_semantic_closure.reverse();
    assert!(matches!(
        bad_contract.encode(&limits),
        Err(EvidenceError::NonCanonicalOrder(_))
    ));

    let mut bad_parallel = parallel.realization.clone();
    bad_parallel.structural_plan.components.reverse();
    assert!(matches!(
        bad_parallel.encode(&limits),
        Err(EvidenceError::NonCanonicalOrder(_))
    ));

    let mut bad_claim = serial.refinement_claim.clone();
    bad_claim.subjects.reverse();
    assert!(matches!(
        bad_claim.encode(&limits),
        Err(EvidenceError::NonCanonicalOrder(_))
    ));

    let mut bad_root = serial.root.clone();
    bad_root.goal_slots.reverse();
    assert!(matches!(
        bad_root.encode(&limits),
        Err(EvidenceError::NonCanonicalOrder("goal_slots"))
    ));

    let mut bad_axes = serial.root.clone();
    bad_axes.cost_axes.reverse();
    assert!(matches!(
        bad_axes.encode(&limits),
        Err(EvidenceError::NonCanonicalOrder("cost_axes"))
    ));

    let mut bad_mods = shared.root.clone();
    bad_mods.target_cone_modules.reverse();
    assert!(matches!(
        bad_mods.encode(&limits),
        Err(EvidenceError::NonCanonicalOrder("target_cone_modules"))
    ));

    // Non-normalized rationals rejected (0/2, 2/4, 1/0).
    for (num, den) in [(0, 2), (2, 4), (1, 0)] {
        let mut r = serial.root.clone();
        r.cost_axes[0].lin_num = num;
        r.cost_axes[0].lin_den = den;
        assert!(matches!(
            r.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));
    }

    // Incompatible EdgeKind vs ClaimKind rejected.
    let mut bad_ev = serial.refinement_evidence.clone();
    bad_ev.premises[0].edge_kind = EdgeKind::CostBound;
    assert!(matches!(
        bad_ev.encode(&limits),
        Err(EvidenceError::InvalidRecord(_))
    ));

    // Invalid StructuralPlan invariants (serial with workers=2, shared_regions with bad pages/flags).
    let mut bad_serial = serial.realization.clone();
    bad_serial.structural_plan.worker_max = 2;
    assert!(matches!(
        bad_serial.encode(&limits),
        Err(EvidenceError::InvalidRecord(_))
    ));

    let mut bad_shared = shared.realization.clone();
    bad_shared
        .structural_plan
        .region_contract
        .as_mut()
        .unwrap()
        .shared_pages = 1201;
    assert!(matches!(
        bad_shared.encode(&limits),
        Err(EvidenceError::InvalidRecord(_))
    ));

    let mut bad_flags = shared.realization.clone();
    bad_flags
        .structural_plan
        .region_contract
        .as_mut()
        .unwrap()
        .flags = REGION_FLAGS_CANONICAL ^ 1;
    assert!(matches!(
        bad_flags.encode(&limits),
        Err(EvidenceError::InvalidRecord(_))
    ));

    // Invalid target module name and cone emptiness mismatch rejected.
    let mut bad_mod_name = shared.root.clone();
    bad_mod_name.target_cone_modules = vec!["WrelaCore.Isa.Rv64".into()];
    assert!(matches!(
        bad_mod_name.encode(&limits),
        Err(EvidenceError::InvalidRecord(_))
    ));

    let mut bad_cone_empty = shared.root.clone();
    bad_cone_empty.target_cone_id = TargetConeId::empty();
    assert!(matches!(
        bad_cone_empty.encode(&limits),
        Err(EvidenceError::InvalidRecord(_))
    ));

    // Invalid GraphLimits rejected (0 or > HARD_LIMITS).
    let zero_lim = GraphLimits {
        max_nodes: 0,
        ..limits
    };
    assert!(matches!(
        zero_lim.validate(),
        Err(EvidenceError::InvalidLimits(_))
    ));
    let over_hard = GraphLimits {
        max_record_bytes: HARD_LIMITS.max_record_bytes + 1,
        ..limits
    };
    assert!(matches!(
        over_hard.validate(),
        Err(EvidenceError::InvalidLimits(_))
    ));

    // Encode/decode RecordBytes and Fanout limits enforced.
    let encoded_root = serial.root.encode(&limits).unwrap();
    let tight_bytes = GraphLimits {
        max_record_bytes: encoded_root.len() - 1,
        ..limits
    };
    assert!(matches!(
        serial.root.encode(&tight_bytes),
        Err(EvidenceError::LimitExceeded(
            LimitKind::RecordBytes,
            _,
            _,
            None
        ))
    ));
    assert!(matches!(
        decode_object(&encoded_root, &tight_bytes),
        Err(EvidenceError::LimitExceeded(
            LimitKind::RecordBytes,
            _,
            _,
            None
        ))
    ));

    let tight_fanout = GraphLimits {
        max_fanout: 2,
        ..limits
    };
    assert!(matches!(
        serial.root.encode(&tight_fanout),
        Err(EvidenceError::LimitExceeded(LimitKind::Fanout, 2, 4, None))
    ));
}

#[test]
fn pinned_deterministic_vectors_json_roundtrip_and_negatives() {
    let limits = GraphLimits::default();
    let (serial, parallel, shared) = build_all_canonical_fixtures();

    let pos_entries: Vec<(&str, RecordKind, EvidenceObject)> = vec![
        (
            "serial_contract",
            RecordKind::Contract,
            EvidenceObject::Contract(serial.contract.clone()),
        ),
        (
            "serial_realization",
            RecordKind::Realization,
            EvidenceObject::Realization(serial.realization.clone()),
        ),
        (
            "private_parallel_realization",
            RecordKind::Realization,
            EvidenceObject::Realization(parallel.realization.clone()),
        ),
        (
            "shared_regions_realization",
            RecordKind::Realization,
            EvidenceObject::Realization(shared.realization.clone()),
        ),
        (
            "serial_refinement_claim",
            RecordKind::Claim,
            EvidenceObject::Claim(serial.refinement_claim.clone()),
        ),
        (
            "shared_regions_refinement_evidence",
            RecordKind::Evidence,
            EvidenceObject::Evidence(shared.refinement_evidence.clone()),
        ),
        (
            "shared_regions_admission_root",
            RecordKind::AdmissionRoot,
            EvidenceObject::AdmissionRoot(shared.root.clone()),
        ),
        (
            "serial_activation",
            RecordKind::Activation,
            EvidenceObject::Activation(serial.activation.clone()),
        ),
    ];

    let neg_entries = build_negative_tlv_vectors(&serial.activation);

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let vectors_path = repo_root.join("docs/unification/vectors/evidence_graph_vectors.json");

    if std::env::var_os("WRELA_UPDATE_EVIDENCE_VECTORS").is_some() {
        let pos_json: Vec<JsonValue> = pos_entries
            .iter()
            .map(|(id, kind, obj)| {
                let bytes = encode_object(obj, &limits).unwrap();
                let dig = sha256(&bytes);
                JsonValue::object(vec![
                    ("id", JsonValue::from(*id)),
                    ("record_kind", JsonValue::from(format!("{kind:?}"))),
                    ("domain", JsonValue::from(kind.domain())),
                    ("byte_len", JsonValue::from(bytes.len())),
                    ("content_id_sha256", JsonValue::from(dig.to_hex())),
                    ("tlv_hex", JsonValue::from(to_hex(&bytes))),
                ])
            })
            .collect();
        let neg_json: Vec<JsonValue> = neg_entries
            .iter()
            .map(|(id, raw, expected)| {
                JsonValue::object(vec![
                    ("id", JsonValue::from(*id)),
                    ("expected_error", JsonValue::from(*expected)),
                    ("byte_len", JsonValue::from(raw.len())),
                    ("tlv_hex", JsonValue::from(to_hex(raw))),
                ])
            })
            .collect();
        let doc = JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from("wrela.au.evidence_graph_vectors.v1"),
            ),
            (
                "tlv_version",
                JsonValue::from(u64::from(EVIDENCE_TLV_VERSION)),
            ),
            (
                "domains",
                JsonValue::object(vec![
                    ("contract", JsonValue::from(DOMAIN_CONTRACT)),
                    ("realization", JsonValue::from(DOMAIN_REALIZATION)),
                    ("claim", JsonValue::from(DOMAIN_CLAIM)),
                    ("evidence", JsonValue::from(DOMAIN_EVIDENCE)),
                    ("admission_root", JsonValue::from(DOMAIN_ADMISSION_ROOT)),
                    ("activation", JsonValue::from(DOMAIN_ACTIVATION)),
                ]),
            ),
            ("positive_vectors", JsonValue::Array(pos_json)),
            ("negative_vectors", JsonValue::Array(neg_json)),
        ]);
        std::fs::create_dir_all(vectors_path.parent().unwrap()).unwrap();
        std::fs::write(&vectors_path, format!("{}\n", doc.to_pretty_string())).unwrap();
    }

    let raw_json = std::fs::read_to_string(&vectors_path)
        .expect("docs/unification/vectors/evidence_graph_vectors.json must exist");
    let parsed = parse_json(&raw_json).expect("valid vectors JSON");
    assert_eq!(
        parsed.req_str("schema_version").unwrap(),
        "wrela.au.evidence_graph_vectors.v1"
    );

    let pos_arr = parsed.req_array("positive_vectors").unwrap();
    assert_eq!(pos_arr.len(), pos_entries.len());
    for (entry, (expected_name, kind, expected_obj)) in pos_arr.iter().zip(pos_entries.iter()) {
        assert_eq!(entry.req_str("id").unwrap(), *expected_name);
        let hex = entry.req_str("tlv_hex").unwrap();
        let pinned_bytes = from_hex(hex);
        let pinned_id = Digest::from_hex(entry.req_str("content_id_sha256").unwrap()).unwrap();
        assert_eq!(
            pinned_bytes.len() as u64,
            entry.req_u64("byte_len").unwrap()
        );
        let decoded = verify_and_decode_object(pinned_id, *kind, &pinned_bytes, &limits)
            .expect("pinned positive vector must verify and decode");
        assert_eq!(&decoded, expected_obj);
        let re_encoded = encode_object(&decoded, &limits).unwrap();
        assert_eq!(
            re_encoded, pinned_bytes,
            "re-encoded bytes must match pinned hex bit-for-bit"
        );
    }

    let neg_arr = parsed.req_array("negative_vectors").unwrap();
    assert_eq!(neg_arr.len(), neg_entries.len());
    for entry in neg_arr {
        let name = entry.req_str("id").unwrap();
        let expected_err = entry.req_str("expected_error").unwrap();
        let bytes = from_hex(entry.req_str("tlv_hex").unwrap());
        let err = decode_object(&bytes, &limits).expect_err(name);
        assert_eq!(
            error_variant_name(&err),
            expected_err,
            "negative vector {name} returned {err:?}"
        );
    }
}

fn build_chain_dag(
    n: usize,
    limits: &GraphLimits,
) -> (
    BTreeMap<Digest, Vec<u8>>,
    TrustedBasis,
    EvidenceId,
    Vec<EvidenceId>,
) {
    let mut basis = default_basis();
    let ck = basis.core_kernel_id;
    let (_, cone_id, manifest) = make_cone_manifest(ck, vec![], "v1", &basis.hmac_key);
    basis.target_cones.insert(vec![], manifest);

    let mut store = BTreeMap::new();
    let shared_subj = subj("contract", SubjectKind::Contract, d("chain_contract"));
    let claim = ClaimRecord {
        proposition_version: SUPPORTED_PROPOSITION_VERSION,
        kind: ClaimKind::Refinement,
        subjects: vec![shared_subj.clone()],
        quantified_domain_digest: d("dom:chain"),
        observation_model_digest: d("obs:chain"),
        assumption_digests: vec![],
        conclusion_digest: d("conc:chain"),
    };
    let cid = ClaimId(put_obj(&mut store, &EvidenceObject::Claim(claim), limits).0);

    let mut ids = Vec::with_capacity(n);
    let mut prev: Option<EvidenceId> = None;
    for i in 0..n {
        let premises = prev
            .map(|pid| {
                vec![PremiseSlot {
                    slot_name: "p0".into(),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: pid,
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: shared_subj.clone(),
                    expected_claim_id: Some(cid),
                }]
            })
            .unwrap_or_default();
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("chain_node:{i}")),
            proof_dependency_digests: vec![],
            premises,
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(&format!("chain:{i}")),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: cone_id,
        };
        let eid = EvidenceId(put_obj(&mut store, &EvidenceObject::Evidence(ev), limits).0);
        ids.push(eid);
        prev = Some(eid);
    }
    let top = *ids.last().unwrap();
    (store, basis, top, ids)
}

/// Build an exact `n`-node diamond DAG (`n = 3*layers + 1`, so 16=5*3+1, 256=85*3+1, 4096=1365*3+1).
/// Each layer adds two parallel branches joining on the previous join node, yielding `2^layers`
/// distinct root-to-leaf paths (at 4,096 nodes: `2^1365` paths!) while visiting each node ONCE.
fn build_diamond_dag(
    n: usize,
    limits: &GraphLimits,
) -> (
    BTreeMap<Digest, Vec<u8>>,
    TrustedBasis,
    EvidenceId,
    usize,
    usize,
) {
    assert_eq!((n - 1) % 3, 0, "n must be 3*layers + 1");
    let layers = (n - 1) / 3;
    let mut basis = default_basis();
    let ck = basis.core_kernel_id;
    let (_, cone_id, manifest) = make_cone_manifest(ck, vec![], "v1", &basis.hmac_key);
    basis.target_cones.insert(vec![], manifest);

    let mut store = BTreeMap::new();
    let shared_subj = subj("contract", SubjectKind::Contract, d("diamond_contract"));
    let claim = ClaimRecord {
        proposition_version: SUPPORTED_PROPOSITION_VERSION,
        kind: ClaimKind::Refinement,
        subjects: vec![shared_subj.clone()],
        quantified_domain_digest: d("dom:diamond"),
        observation_model_digest: d("obs:diamond"),
        assumption_digests: vec![],
        conclusion_digest: d("conc:diamond"),
    };
    let cid = ClaimId(put_obj(&mut store, &EvidenceObject::Claim(claim), limits).0);

    let make_ev = |store: &mut BTreeMap<Digest, Vec<u8>>, tag: String, prems: Vec<PremiseSlot>| {
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&tag),
            proof_dependency_digests: vec![],
            premises: prems,
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(&tag),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: cone_id,
        };
        EvidenceId(put_obj(store, &EvidenceObject::Evidence(ev), limits).0)
    };
    let slot = |name: &str, target: EvidenceId| PremiseSlot {
        slot_name: name.into(),
        edge_kind: EdgeKind::Refinement,
        evidence_id: target,
        expected_claim_kind: ClaimKind::Refinement,
        expected_subject: shared_subj.clone(),
        expected_claim_id: Some(cid),
    };

    let mut join = make_ev(&mut store, "diamond_leaf".into(), vec![]);
    for layer in 0..layers {
        let left = make_ev(
            &mut store,
            format!("diamond_L:{layer}"),
            vec![slot("p0", join)],
        );
        let right = make_ev(
            &mut store,
            format!("diamond_R:{layer}"),
            vec![slot("p0", join)],
        );
        join = make_ev(
            &mut store,
            format!("diamond_J:{layer}"),
            vec![slot("p0_left", left), slot("p1_right", right)],
        );
    }

    let expected_edges = layers * 4;
    let expected_depth = layers * 2;
    (store, basis, join, expected_edges, expected_depth)
}

#[test]
fn diamond_and_chain_scaling_16_256_4096_single_visit_per_node() {
    let limits = GraphLimits {
        max_nodes: 4_096,
        max_depth: 4_096,
        ..GraphLimits::default()
    };

    for n in [16usize, 256, 4_096] {
        // 1) Chain of size N.
        let (store, basis, top, ids) = build_chain_dag(n, &limits);
        let closure = validate_evidence_node(&store, top, &limits, &basis).expect("chain valid");
        assert_eq!(closure.metrics.evidence_nodes_visited, n);
        assert_eq!(closure.metrics.edge_checks, n - 1);
        assert_eq!(closure.metrics.max_depth_observed, n - 1);
        assert_eq!(closure.topological_evidence_order, ids);
        eprintln!(
            "SCALE kind=chain n={n} visited={} edges={} depth={} decoded_bytes={} peak_stack={} peak_ws_bytes={}",
            closure.metrics.evidence_nodes_visited,
            closure.metrics.edge_checks,
            closure.metrics.max_depth_observed,
            closure.metrics.total_decoded_bytes,
            closure.metrics.peak_stack_depth,
            closure.metrics.peak_working_set_bytes,
        );

        // 2) Exponential-path diamond DAG of size N (2^((N-1)/3) paths!).
        let (dstore, dbasis, dtop, exp_edges, exp_depth) = build_diamond_dag(n, &limits);
        let dclosure =
            validate_evidence_node(&dstore, dtop, &limits, &dbasis).expect("diamond valid");
        assert_eq!(
            dclosure.metrics.evidence_nodes_visited, n,
            "every diamond node MUST be visited exactly once"
        );
        assert_eq!(dclosure.metrics.edge_checks, exp_edges);
        assert_eq!(dclosure.metrics.max_depth_observed, exp_depth);
        assert_eq!(dclosure.topological_evidence_order.len(), n);
        // Verify topological order: every premise appears strictly before its consumer.
        let pos: BTreeMap<EvidenceId, usize> = dclosure
            .topological_evidence_order
            .iter()
            .enumerate()
            .map(|(i, &id)| (id, i))
            .collect();
        for (&ev_id, &ev_pos) in &pos {
            let EvidenceObject::Evidence(ev) = decode_object(&dstore[&ev_id.0], &limits).unwrap()
            else {
                unreachable!();
            };
            for p in &ev.premises {
                assert!(
                    pos[&p.evidence_id] < ev_pos,
                    "premise must precede dependent in topological order"
                );
            }
        }
        eprintln!(
            "SCALE kind=diamond n={n} visited={} edges={} depth={} decoded_bytes={} peak_stack={} peak_ws_bytes={}",
            dclosure.metrics.evidence_nodes_visited,
            dclosure.metrics.edge_checks,
            dclosure.metrics.max_depth_observed,
            dclosure.metrics.total_decoded_bytes,
            dclosure.metrics.peak_stack_depth,
            dclosure.metrics.peak_working_set_bytes,
        );
    }
}

#[test]
fn exact_first_record_limit_boundaries() {
    let base_limits = GraphLimits::default();
    let (store, basis, top, ids) = build_chain_dag(8, &base_limits);
    let ok = validate_evidence_node(&store, top, &base_limits, &basis).unwrap();

    // 1) NodeCount: exact 8 succeeds; max_nodes=7 fails cleanly at the 8th node (ids[0], leaf).
    let lim_nodes_ok = GraphLimits {
        max_nodes: 8,
        ..base_limits
    };
    assert!(validate_evidence_node(&store, top, &lim_nodes_ok, &basis).is_ok());
    let lim_nodes_fail = GraphLimits {
        max_nodes: 7,
        ..base_limits
    };
    assert_eq!(
        validate_evidence_node(&store, top, &lim_nodes_fail, &basis),
        Err(EvidenceError::LimitExceeded(
            LimitKind::NodeCount,
            7,
            8,
            Some(ids[0].0),
        ))
    );

    // 2) Depth on chain: exact 7 succeeds; max_depth=6 fails cleanly at the 8th node (depth 7).
    let lim_depth_ok = GraphLimits {
        max_depth: 7,
        ..base_limits
    };
    assert!(validate_evidence_node(&store, top, &lim_depth_ok, &basis).is_ok());
    let lim_depth_fail = GraphLimits {
        max_depth: 6,
        ..base_limits
    };
    assert_eq!(
        validate_evidence_node(&store, top, &lim_depth_fail, &basis),
        Err(EvidenceError::LimitExceeded(
            LimitKind::Depth,
            6,
            7,
            Some(ids[0].0),
        ))
    );

    // 2b) Depth on asymmetric diamond: short path visits shared tail FIRST (depth 2 + height 2 = 4),
    // long path revisits shared tail at depth 3 -> 3 + 2 = 5 MUST be rejected when max_depth = 4!
    {
        let ck = basis.core_kernel_id;
        let mut dstore = store.clone();
        let shared_subj = subj("contract", SubjectKind::Contract, d("chain_contract"));
        let EvidenceObject::Evidence(e0) = decode_object(&dstore[&ids[0].0], &base_limits).unwrap()
        else {
            unreachable!()
        };
        let cid = e0.claim_id;
        let mk = |st: &mut BTreeMap<Digest, Vec<u8>>, tag: &str, prems: Vec<PremiseSlot>| {
            let ev = EvidenceRecord {
                claim_id: cid,
                rule_version: SUPPORTED_RULE_VERSION,
                lean_export_digest: d(tag),
                proof_dependency_digests: vec![],
                premises: prems,
                prooflib_deps: vec![],
                tool_evidence: vec![],
                attestation: full_quorum(tag),
                core_kernel_id: ck,
                target_cone_modules: vec![],
                target_cone_id: TargetConeId::empty(),
            };
            EvidenceId(put_obj(st, &EvidenceObject::Evidence(ev), &base_limits).0)
        };
        let sl = |name: &str, target: EvidenceId| PremiseSlot {
            slot_name: name.into(),
            edge_kind: EdgeKind::Refinement,
            evidence_id: target,
            expected_claim_kind: ClaimKind::Refinement,
            expected_subject: shared_subj.clone(),
            expected_claim_id: Some(cid),
        };
        // ids[2] has height 2 (ids[2] -> ids[1] -> ids[0]).
        let short_branch = mk(&mut dstore, "asym_short", vec![sl("p0", ids[2])]);
        let long_mid = mk(&mut dstore, "asym_long_mid", vec![sl("p0", ids[2])]);
        let long_branch = mk(&mut dstore, "asym_long_top", vec![sl("p0", long_mid)]);
        let root_ev = mk(
            &mut dstore,
            "asym_root",
            vec![
                sl("p0_short", short_branch), // visited FIRST: depth 1 -> ids[2] depth 2 (+h=2 => 4)
                sl("p1_long", long_branch), // visited SECOND: depth 1 -> long_mid depth 2 -> ids[2] depth 3 (+h=2 => 5!)
            ],
        );
        let lim_4 = GraphLimits {
            max_depth: 4,
            ..base_limits
        };
        let lim_5 = GraphLimits {
            max_depth: 5,
            ..base_limits
        };
        assert!(validate_evidence_node(&dstore, root_ev, &lim_5, &basis).is_ok());
        assert_eq!(
            validate_evidence_node(&dstore, root_ev, &lim_4, &basis),
            Err(EvidenceError::LimitExceeded(
                LimitKind::Depth,
                4,
                5,
                Some(ids[2].0),
            ))
        );
    }

    // 3) RecordBytes: exact max record length succeeds; 1 byte below fails at the first oversize record.
    let top_len = store[&top.0].len();
    let lim_rec_fail = GraphLimits {
        max_record_bytes: top_len - 1,
        ..base_limits
    };
    assert_eq!(
        validate_evidence_node(&store, top, &lim_rec_fail, &basis),
        Err(EvidenceError::LimitExceeded(
            LimitKind::RecordBytes,
            top_len - 1,
            top_len,
            Some(top.0),
        ))
    );

    // 4) TotalDecodedBytes: exact total succeeds; 1 byte below fails cleanly at the last loaded record (ids[0]).
    let exact_bytes = ok.metrics.total_decoded_bytes;
    let lim_bytes_ok = GraphLimits {
        max_total_decoded_bytes: exact_bytes,
        ..base_limits
    };
    assert!(validate_evidence_node(&store, top, &lim_bytes_ok, &basis).is_ok());
    let lim_bytes_fail = GraphLimits {
        max_total_decoded_bytes: exact_bytes - 1,
        ..base_limits
    };
    assert_eq!(
        validate_evidence_node(&store, top, &lim_bytes_fail, &basis),
        Err(EvidenceError::LimitExceeded(
            LimitKind::TotalDecodedBytes,
            exact_bytes - 1,
            exact_bytes,
            Some(ids[0].0),
        ))
    );

    // 5) Fanout: 3 premises succeeds with max_fanout=3 and fails with max_fanout=2.
    let ck = basis.core_kernel_id;
    let mut fstore = store.clone();
    let EvidenceObject::Evidence(e0) = decode_object(&fstore[&ids[0].0], &base_limits).unwrap()
    else {
        unreachable!()
    };
    let cid = e0.claim_id;
    let shared_subj = subj("contract", SubjectKind::Contract, d("chain_contract"));
    let wide = EvidenceRecord {
        claim_id: cid,
        rule_version: SUPPORTED_RULE_VERSION,
        lean_export_digest: d("wide_node"),
        proof_dependency_digests: vec![],
        premises: (0..3)
            .map(|i| PremiseSlot {
                slot_name: format!("p{i}"),
                edge_kind: EdgeKind::Refinement,
                evidence_id: ids[i],
                expected_claim_kind: ClaimKind::Refinement,
                expected_subject: shared_subj.clone(),
                expected_claim_id: Some(cid),
            })
            .collect(),
        prooflib_deps: vec![],
        tool_evidence: vec![],
        attestation: full_quorum("wide"),
        core_kernel_id: ck,
        target_cone_modules: vec![],
        target_cone_id: TargetConeId::empty(),
    };
    let wide_id = EvidenceId(put_obj(&mut fstore, &EvidenceObject::Evidence(wide), &base_limits).0);
    let lim_fan_ok = GraphLimits {
        max_fanout: 3,
        ..base_limits
    };
    assert!(validate_evidence_node(&fstore, wide_id, &lim_fan_ok, &basis).is_ok());
    let lim_fan_fail = GraphLimits {
        max_fanout: 2,
        ..base_limits
    };
    assert!(matches!(
        validate_evidence_node(&fstore, wide_id, &lim_fan_fail, &basis),
        Err(EvidenceError::LimitExceeded(LimitKind::Fanout, 2, 3, _))
    ));
}

#[test]
fn adversarial_tamper_premises_quorum_prooflib_tools_manifests_and_activations() {
    let limits = GraphLimits::default();
    let (serial, _, shared) = build_all_canonical_fixtures();

    // 1) Attempting to inject a cycle by mutating bytes under an existing CAS ID fails BEFORE decode.
    {
        let mut s = serial.store.clone();
        let mut tampered_ev = serial.refinement_evidence.clone();
        tampered_ev.premises[0].evidence_id = serial.refinement_evidence_id;
        let bad_bytes = tampered_ev.encode(&limits).unwrap();
        s.insert(serial.refinement_evidence_id.0, bad_bytes);
        assert!(matches!(
            validate_admission_root(&s, serial.root_id, &limits, &serial.basis),
            Err(EvidenceError::DigestMismatch(_, _))
        ));
    }

    // 2) Missing premise object fails closed.
    {
        let mut s = serial.store.clone();
        let prem_id = serial.refinement_evidence.premises[0].evidence_id;
        s.remove(&prem_id.0);
        assert_eq!(
            validate_admission_root(&s, serial.root_id, &limits, &serial.basis),
            Err(EvidenceError::MissingObject(
                prem_id.0,
                RecordKind::Evidence
            ))
        );
    }

    // 3) Wrong claim with MATCHING ClaimKind in a premise slot (wrong subject OR wrong claim_id).
    {
        let mut s = serial.store.clone();
        let mut wrong_subj_ev = serial.refinement_evidence.clone();
        wrong_subj_ev.premises[0].expected_subject =
            subj("contract", SubjectKind::Contract, d("unrelated_contract"));
        let eid = EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(wrong_subj_ev), &limits).0);
        assert!(matches!(
            validate_evidence_node(&s, eid, &limits, &serial.basis),
            Err(EvidenceError::PremiseSubjectMismatch(_, _, _))
        ));

        let mut wrong_cid_ev = serial.refinement_evidence.clone();
        wrong_cid_ev.premises[0].expected_claim_id = Some(ClaimId(d("different_claim_id")));
        let eid2 = EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(wrong_cid_ev), &limits).0);
        assert!(matches!(
            validate_evidence_node(&s, eid2, &limits, &serial.basis),
            Err(EvidenceError::PremiseClaimIdMismatch(_, _, _, _))
        ));
    }

    // 4) Stale tool receipt (old CoreKernelId on tool evidence node).
    {
        let mut s = serial.store.clone();
        let old_tool_id = serial.refinement_evidence.tool_evidence[0].evidence_id;
        let EvidenceObject::Evidence(mut stale_tool) =
            decode_object(&s[&old_tool_id.0], &limits).unwrap()
        else {
            unreachable!()
        };
        stale_tool.core_kernel_id = CoreKernelId(d("stale_kernel_v0"));
        let stale_tid =
            EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(stale_tool), &limits).0);
        let mut ev = serial.refinement_evidence.clone();
        ev.tool_evidence[0].evidence_id = stale_tid;
        let eid = EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(ev), &limits).0);
        assert!(matches!(
            validate_evidence_node(&s, eid, &limits, &serial.basis),
            Err(EvidenceError::CoreKernelMismatch(id, _, _)) if id == stale_tid.0
        ));
    }

    // 5) Indirect Tier 0B dependency reached through `prooflib` omitted from root declaration -> UndeclaredTargetModule.
    {
        let mut s = shared.store.clone();
        let mut b = shared.basis.clone();
        let (empty_m, empty_c, empty_man) =
            make_cone_manifest(b.core_kernel_id, vec![], "v1", &b.hmac_key);
        b.target_cones.insert(empty_m.clone(), empty_man);
        // Build a root declaring [] (pure RV64) whose goal points to an evidence node importing
        // a prooflib that uses WrelaTargets.Isa.WasmSharedRegions!
        let pl_dep = shared.refinement_evidence.prooflib_deps[0].clone();
        let mut ev = serial.refinement_evidence.clone();
        ev.prooflib_deps = vec![pl_dep];
        let ev_id = EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(ev), &limits).0);
        let mut root = serial.root.clone();
        root.target_cone_modules = empty_m;
        root.target_cone_id = empty_c;
        for g in &mut root.goal_slots {
            if g.slot == GoalSlot::Refinement {
                g.evidence_id = ev_id;
            }
        }
        // Copy serial's records into s.
        s.extend(serial.store.clone());
        let rid = AdmissionRootId(put_obj(&mut s, &EvidenceObject::AdmissionRoot(root), &limits).0);
        assert_eq!(
            validate_admission_root(&s, rid, &limits, &b),
            Err(EvidenceError::UndeclaredTargetModule(
                rid,
                "WrelaTargets.Isa.WasmSharedRegions".into(),
            ))
        );
    }

    // 6) Tampered HMAC `.olean` manifest & empty hmac_key rejected.
    {
        let mut bad_basis = serial.basis.clone();
        bad_basis
            .target_cones
            .get_mut(&vec![])
            .unwrap()
            .hmac_sha256
            .0[0] ^= 0xFF;
        assert!(matches!(
            validate_admission_root(&serial.store, serial.root_id, &limits, &bad_basis),
            Err(EvidenceError::InvalidOleanManifest(_, _))
        ));

        let mut empty_key_basis = serial.basis.clone();
        empty_key_basis.hmac_key.clear();
        assert!(matches!(
            validate_admission_root(&serial.store, serial.root_id, &limits, &empty_key_basis),
            Err(EvidenceError::InvalidOleanManifest(_, _))
        ));

        // Wrong manifest placed under key.
        let mut mismatched_key_basis = shared.basis.clone();
        let wrong_man = mismatched_key_basis.target_cones[&vec![]].clone();
        mismatched_key_basis
            .target_cones
            .insert(shared.root.target_cone_modules.clone(), wrong_man);
        assert!(matches!(
            validate_admission_root(
                &shared.store,
                shared.root_id,
                &limits,
                &mismatched_key_basis
            ),
            Err(EvidenceError::InvalidOleanManifest(_, _))
        ));
    }

    // 7) Insufficient quorum (<6 kernels or unsandboxed).
    for (ok, tot, sb) in [(5, 6, true), (5, 5, true), (6, 6, false)] {
        let mut s = serial.store.clone();
        let mut ev = serial.refinement_evidence.clone();
        ev.attestation = KernelAttestation {
            kernels_ok: ok,
            kernels_total: tot,
            kernel_ids: CANONICAL_KERNEL_IDS[..usize::from(tot)]
                .iter()
                .map(|k| (*k).into())
                .collect(),
            sandboxed: sb,
            transcript_digest: d("tx:bad_q"),
        };
        let eid = EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(ev), &limits).0);
        assert_eq!(
            validate_evidence_node(&s, eid, &limits, &serial.basis),
            Err(EvidenceError::InsufficientQuorum(eid.0, ok, tot, sb))
        );
    }

    // 8) Unsupported rule_version and proposition_version rejected.
    {
        let mut s = serial.store.clone();
        let mut ev = serial.refinement_evidence.clone();
        ev.rule_version = 2;
        let eid = EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(ev), &limits).0);
        assert_eq!(
            validate_evidence_node(&s, eid, &limits, &serial.basis),
            Err(EvidenceError::UnsupportedRuleVersion(eid.0, 2))
        );

        let mut cl = serial.refinement_claim.clone();
        cl.proposition_version = 2;
        let cid = ClaimId(put_obj(&mut s, &EvidenceObject::Claim(cl), &limits).0);
        let mut ev2 = serial.refinement_evidence.clone();
        ev2.claim_id = cid;
        let eid2 = EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(ev2), &limits).0);
        assert_eq!(
            validate_evidence_node(&s, eid2, &limits, &serial.basis),
            Err(EvidenceError::UnsupportedPropositionVersion(cid, 2))
        );
    }

    // 9) Missing mandatory GoalSlot (PlanSoundness on SharedRegions; Refinement on Serial).
    {
        let mut s = shared.store.clone();
        let mut r = shared.root.clone();
        r.goal_slots.retain(|g| g.slot != GoalSlot::PlanSoundness);
        let rid = AdmissionRootId(put_obj(&mut s, &EvidenceObject::AdmissionRoot(r), &limits).0);
        assert_eq!(
            validate_admission_root(&s, rid, &limits, &shared.basis),
            Err(EvidenceError::MissingGoalSlot(rid, GoalSlot::PlanSoundness))
        );
    }

    // 10) Snapshot pin mismatch (`defaults`) & Activation `runtime_id` mismatch.
    {
        let mut pin_basis = serial.basis.clone();
        pin_basis
            .pinned_snapshots
            .insert("defaults".into(), d("defaults.wrela.v2"));
        assert!(matches!(
            validate_admission_root(&serial.store, serial.root_id, &limits, &pin_basis),
            Err(EvidenceError::SnapshotPinMismatch(ref k, _, _)) if k == "defaults"
        ));

        let mut rt_basis = serial.basis.clone();
        rt_basis.runtime_id = Some(RuntimeId(d("runtime_id:v2")));
        assert!(matches!(
            validate_activation(&serial.store, serial.activation_id, &limits, &rt_basis),
            Err(EvidenceError::RuntimeIdMismatch(_, _))
        ));
    }
}

#[test]
fn scoped_tier0b_invalidation_and_global_core_kernel_invalidation() {
    let limits = GraphLimits::default();
    let mut store = BTreeMap::new();
    let mut basis = default_basis();

    // 1) Pure RV64IM root (empty target cone).
    let rv64 = build_fixture(
        "corpus_rv64",
        serial_plan(),
        vec![],
        None,
        None,
        &mut store,
        &mut basis,
        &limits,
    );
    // 2) Wasm integer root (Wasm + WasmTarget only).
    let wasm_int = build_fixture(
        "corpus_wasm_int",
        serial_plan(),
        vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmTarget".into(),
        ],
        None,
        None,
        &mut store,
        &mut basis,
        &limits,
    );
    // 3) Wasm SIMD128 direct root.
    let simd_direct = build_fixture(
        "corpus_wasm_simd_direct",
        serial_plan(),
        vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmSimd".into(),
            "WrelaTargets.Isa.WasmSimdTarget".into(),
        ],
        None,
        None,
        &mut store,
        &mut basis,
        &limits,
    );
    // 4) Wasm SIMD128 indirect root: main evidence uses Wasm only, but imports a `prooflib`
    // (`DotProductSimdProof`) that depends on `WrelaTargets.Isa.WasmSimd`.
    let simd_indirect = build_fixture(
        "corpus_wasm_simd_prooflib",
        serial_plan(),
        vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmTarget".into(),
        ],
        Some((
            "DotProductSimdProof",
            vec!["WrelaTargets.Isa.WasmSimd".into()],
        )),
        None,
        &mut store,
        &mut basis,
        &limits,
    );

    // Baseline: all 4 roots are valid under initial TrustedBasis.
    for (name, rid) in [
        ("rv64", rv64.root_id),
        ("wasm_int", wasm_int.root_id),
        ("simd_direct", simd_direct.root_id),
        ("simd_indirect", simd_indirect.root_id),
    ] {
        validate_admission_root(&store, rid, &limits, &basis)
            .unwrap_or_else(|e| panic!("baseline {name} should pass: {e:?}"));
    }

    // Scoped Tier 0B change: update every cone containing `WrelaTargets.Isa.WasmSimd` to "v2".
    let mut simd_changed_basis = basis.clone();
    let keys_with_simd: Vec<Vec<String>> = simd_changed_basis
        .target_cones
        .keys()
        .filter(|ms| ms.iter().any(|m| m == "WrelaTargets.Isa.WasmSimd"))
        .cloned()
        .collect();
    assert!(!keys_with_simd.is_empty());
    for key in keys_with_simd {
        let (ms, _, man) = make_cone_manifest(
            simd_changed_basis.core_kernel_id,
            key,
            "v2_simd_changed",
            &simd_changed_basis.hmac_key,
        );
        simd_changed_basis.target_cones.insert(ms, man);
    }

    // Disjoint RV64IM and wasm_int derivations MUST remain valid!
    assert!(validate_admission_root(&store, rv64.root_id, &limits, &simd_changed_basis).is_ok());
    assert!(
        validate_admission_root(&store, wasm_int.root_id, &limits, &simd_changed_basis).is_ok()
    );
    // Both direct AND indirect-via-prooflib SIMD roots MUST be invalidated!
    assert!(matches!(
        validate_admission_root(&store, simd_direct.root_id, &limits, &simd_changed_basis),
        Err(EvidenceError::TargetConeMismatch(_, _, _, _))
    ));
    assert!(matches!(
        validate_admission_root(&store, simd_indirect.root_id, &limits, &simd_changed_basis),
        Err(EvidenceError::TargetConeMismatch(_, _, _, _))
    ));

    // Global CoreKernelId change: rotate CoreKernelId and re-sign all manifests under new kernel.
    let mut global_changed_basis = basis.clone();
    let new_ck = CoreKernelId(d("core_kernel_id:au_e_v2_global"));
    global_changed_basis.core_kernel_id = new_ck;
    let all_keys: Vec<Vec<String>> = global_changed_basis.target_cones.keys().cloned().collect();
    for key in all_keys {
        let (ms, _, man) = make_cone_manifest(new_ck, key, "v1", &global_changed_basis.hmac_key);
        global_changed_basis.target_cones.insert(ms, man);
    }

    // EVERY root MUST fail closed globally on CoreKernelId change.
    for rid in [
        rv64.root_id,
        wasm_int.root_id,
        simd_direct.root_id,
        simd_indirect.root_id,
    ] {
        assert!(matches!(
            validate_admission_root(&store, rid, &limits, &global_changed_basis),
            Err(EvidenceError::CoreKernelMismatch(_, exp, _)) if exp == new_ck
        ));
    }
}

#[test]
fn exploit_regressions_refutation_activation_schema_runtime_quorum_limits_bindings_and_manifests() {
    let limits = GraphLimits::default();
    let (serial, _, shared) = build_all_canonical_fixtures();
    let ck = serial.basis.core_kernel_id;

    // -------------------------------------------------------------------------
    // EXPLOIT_1A & EXPLOIT_1B: Refutation root unproved-binary activation bypass,
    // mixed refutation goals, and ValidatedClosure.realization_id == None.
    // -------------------------------------------------------------------------
    {
        let mut s = serial.store.clone();
        let unproved_real = RealizationRecord {
            executable_digest: d("unproved_hostile_binary"),
            executable_len: 1024,
            target_descriptor_digest: serial.realization.target_descriptor_digest,
            entry_symbol: "evil_entry".into(),
            entry_offset: 0,
            external_schema_digest: d("evil_ext"),
            state_schema_digest: d("evil_state"),
            structural_plan: serial_plan(),
        };
        let unproved_real_id = RealizationId(
            put_obj(
                &mut s,
                &EvidenceObject::Realization(unproved_real.clone()),
                &limits,
            )
            .0,
        );
        let plan_digest = unproved_real.structural_plan_digest(&limits).unwrap();

        let src_eid = serial
            .root
            .goal_slots
            .iter()
            .find(|g| g.slot == GoalSlot::SourceCorrespondence)
            .unwrap()
            .evidence_id;
        let ref_eid = serial.refinement_evidence_id;

        let refut_claim = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::Refutation,
            subjects: vec![subj(
                "contract",
                SubjectKind::Contract,
                serial.contract_id.0,
            )],
            quantified_domain_digest: d("q:refut"),
            observation_model_digest: d("o:refut"),
            assumption_digests: vec![],
            conclusion_digest: d("c:refut_impossible"),
        };
        let refut_cid = ClaimId(put_obj(&mut s, &EvidenceObject::Claim(refut_claim), &limits).0);
        let refut_ev = EvidenceRecord {
            claim_id: refut_cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d("lean:refut"),
            proof_dependency_digests: vec![],
            premises: vec![],
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum("refut"),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: TargetConeId::empty(),
        };
        let refut_eid = EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(refut_ev), &limits).0);

        // Valid refutation root: ONLY {SourceCorrespondence, Refutation}.
        let refut_root = AdmissionRootRecord {
            source_digest: serial.root.source_digest,
            contract_id: serial.contract_id,
            deploy_id: serial.root.deploy_id,
            target_descriptor_digest: unproved_real.target_descriptor_digest,
            structural_plan_digest: plan_digest,
            realization_id: unproved_real_id,
            goal_slots: vec![
                GoalBinding {
                    slot: GoalSlot::SourceCorrespondence,
                    evidence_id: src_eid,
                },
                GoalBinding {
                    slot: GoalSlot::Refutation,
                    evidence_id: refut_eid,
                },
            ],
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: TargetConeId::empty(),
            cost_model: "exact_step_mem_v1".into(),
            cost_axes: serial.root.cost_axes.clone(),
            unresolved_assumptions: vec![],
        };
        let refut_root_id = AdmissionRootId(
            put_obj(
                &mut s,
                &EvidenceObject::AdmissionRoot(refut_root.clone()),
                &limits,
            )
            .0,
        );

        // Valid refutation root passes validate_admission_root, but NEVER exposes an unproved realization_id!
        let refut_closure = validate_admission_root(&s, refut_root_id, &limits, &serial.basis)
            .expect("valid refutation root should validate");
        assert_eq!(refut_closure.root_id, Some(refut_root_id));
        assert_eq!(refut_closure.contract_id, Some(serial.contract_id));
        assert_eq!(
            refut_closure.realization_id, None,
            "refutation closure MUST NOT expose an unproved executable realization_id"
        );

        // EXPLOIT_1A: Attempting to activate a refutation root MUST fail closed!
        let refut_act = ActivationRecord {
            admission_root_id: refut_root_id,
            parent_activation_id: None,
            host_engine_digest: serial.activation.host_engine_digest,
            runtime_id: serial.basis.runtime_id.unwrap(),
            accepted_residual_policy_digest: serial.activation.accepted_residual_policy_digest,
            capability_scope_digest: serial.activation.capability_scope_digest,
            handoff_judgment_id: None,
            schema_digest: unproved_real.state_schema_digest,
            owner_epoch: 1,
            sequence: 1,
            snapshot_version: 1,
        };
        let refut_act_id =
            ActivationId(put_obj(&mut s, &EvidenceObject::Activation(refut_act), &limits).0);
        assert_eq!(
            validate_activation(&s, refut_act_id, &limits, &serial.basis),
            Err(EvidenceError::RootBindingMismatch(
                refut_root_id,
                "refutation_root"
            ))
        );

        // EXPLOIT_1B: Contradictory mixed refutation root [SourceCorrespondence, Refinement, Refutation] MUST fail!
        let mut mixed_root = serial.root.clone();
        mixed_root.goal_slots = vec![
            GoalBinding {
                slot: GoalSlot::SourceCorrespondence,
                evidence_id: src_eid,
            },
            GoalBinding {
                slot: GoalSlot::Refinement,
                evidence_id: ref_eid,
            },
            GoalBinding {
                slot: GoalSlot::Refutation,
                evidence_id: refut_eid,
            },
        ];
        let mixed_root_id =
            AdmissionRootId(put_obj(&mut s, &EvidenceObject::AdmissionRoot(mixed_root), &limits).0);
        assert_eq!(
            validate_admission_root(&s, mixed_root_id, &limits, &serial.basis),
            Err(EvidenceError::RootBindingMismatch(
                mixed_root_id,
                "mixed_refutation_goals"
            ))
        );
    }

    // -------------------------------------------------------------------------
    // EXPLOIT_2A & EXPLOIT_2B: Mixed-schema bypass & optional runtime_id bypass.
    // -------------------------------------------------------------------------
    {
        // EXPLOIT_2A: act.schema_digest != real.state_schema_digest MUST fail closed!
        let mut s = serial.store.clone();
        let mut bad_schema_act = serial.activation.clone();
        bad_schema_act.schema_digest = d("mismatched_state_schema_v99");
        let bad_schema_act_id =
            ActivationId(put_obj(&mut s, &EvidenceObject::Activation(bad_schema_act), &limits).0);
        assert_eq!(
            validate_activation(&s, bad_schema_act_id, &limits, &serial.basis),
            Err(EvidenceError::RootBindingMismatch(
                serial.root_id,
                "schema_digest"
            ))
        );

        // EXPLOIT_2B: TrustedBasis { runtime_id: None, .. } MUST fail closed in validate_activation!
        let mut no_rt_basis = serial.basis.clone();
        no_rt_basis.runtime_id = None;
        assert!(matches!(
            validate_activation(&serial.store, serial.activation_id, &limits, &no_rt_basis),
            Err(EvidenceError::InvalidRecord(ref msg)) if msg.contains("runtime_id")
        ));
    }

    // -------------------------------------------------------------------------
    // Issue 3: KernelAttestation canonical sorted unique recognized kernel_ids.
    // -------------------------------------------------------------------------
    {
        // Duplicate kernel IDs (6x "lean4lean") rejected.
        let mut dup_ev = serial.refinement_evidence.clone();
        dup_ev.attestation.kernel_ids = vec!["lean4lean".into(); 6];
        assert_eq!(
            dup_ev.encode(&limits),
            Err(EvidenceError::NonCanonicalOrder("attestation.kernel_ids"))
        );

        // Unsorted canonical kernel IDs rejected.
        let mut unsorted_ev = serial.refinement_evidence.clone();
        unsorted_ev.attestation.kernel_ids.reverse();
        assert_eq!(
            unsorted_ev.encode(&limits),
            Err(EvidenceError::NonCanonicalOrder("attestation.kernel_ids"))
        );

        // Empty kernel_ids (both 0/0 and 6/6) and empty string inside kernel_ids rejected.
        let mut empty0 = serial.refinement_evidence.clone();
        empty0.attestation.kernels_ok = 0;
        empty0.attestation.kernels_total = 0;
        empty0.attestation.kernel_ids = vec![];
        assert!(matches!(
            empty0.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));

        let mut empty6 = serial.refinement_evidence.clone();
        empty6.attestation.kernel_ids = vec![];
        assert!(matches!(
            empty6.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));

        let mut empty_str = serial.refinement_evidence.clone();
        empty_str.attestation.kernels_ok = 1;
        empty_str.attestation.kernels_total = 1;
        empty_str.attestation.kernel_ids = vec![String::new()];
        assert!(matches!(
            empty_str.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));

        // Unrecognized kernel ID rejected (even if sorted and len 6).
        let mut unknown_k = serial.refinement_evidence.clone();
        unknown_k.attestation.kernel_ids = vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "bogus-kernel".into(),
            "con-leche".into(),
            "con-ron".into(),
            "lean4lean".into(),
        ];
        assert!(matches!(
            unknown_k.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));

        // Count mismatch (5 IDs with kernels_total=6, and 6 IDs with kernels_total=5) rejected.
        let mut mismatch_low = serial.refinement_evidence.clone();
        mismatch_low.attestation.kernel_ids.pop();
        assert!(matches!(
            mismatch_low.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));

        let mut mismatch_high = serial.refinement_evidence.clone();
        mismatch_high.attestation.kernels_ok = 5;
        mismatch_high.attestation.kernels_total = 5;
        assert!(matches!(
            mismatch_high.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));

        // Crafted raw TLV EvidenceRecord with 6x duplicate "lean4lean" MUST fail decode_object too!
        let valid_ev_bytes = serial.refinement_evidence.encode(&limits).unwrap();
        let needle = b"Lean default";
        let pos = valid_ev_bytes
            .windows(needle.len())
            .position(|w| w == needle)
            .expect("encoded evidence must contain canonical kernel id");
        // Replace "Lean default" (len 12) with "Lean bogus!!" (len 12, stays strictly sorted) to forge an unrecognized kernel ID in raw TLV.
        let mut forged_unknown = valid_ev_bytes.clone();
        forged_unknown[pos..pos + needle.len()].copy_from_slice(b"Lean bogus!!");
        assert!(matches!(
            decode_object(&forged_unknown, &limits),
            Err(EvidenceError::InvalidRecord(_))
        ));
        // Replace "con-ron" (len 7) with "nanoda!" or replace "con-leche" (len 9) with "lean4lean" (len 9) -> duplicate!
        let needle_cl = b"con-leche";
        let pos_cl = valid_ev_bytes
            .windows(needle_cl.len())
            .position(|w| w == needle_cl)
            .expect("encoded evidence must contain con-leche");
        let mut forged_dup = valid_ev_bytes;
        forged_dup[pos_cl..pos_cl + needle_cl.len()].copy_from_slice(b"lean4lean");
        assert_eq!(
            decode_object(&forged_dup, &limits),
            Err(EvidenceError::NonCanonicalOrder("attestation.kernel_ids"))
        );
    }

    // -------------------------------------------------------------------------
    // EXPLOIT_3: Parent activation chain MUST enforce GraphLimits::max_nodes.
    // -------------------------------------------------------------------------
    {
        let mut s = serial.store.clone();
        let mut chain_ids = vec![serial.activation_id];
        let mut prev = serial.activation_id;
        for seq in 2..=5u64 {
            let mut next = serial.activation.clone();
            next.parent_activation_id = Some(prev);
            next.sequence = seq;
            next.snapshot_version = seq;
            let nid = ActivationId(put_obj(&mut s, &EvidenceObject::Activation(next), &limits).0);
            chain_ids.push(nid);
            prev = nid;
        }
        let head_act = *chain_ids.last().unwrap();
        // Succeeds under ample limits.
        assert!(validate_activation(&s, head_act, &limits, &serial.basis).is_ok());

        // With max_depth=100 and max_nodes=3, the 4th activation in the parent walk (chain_ids[1]) MUST fail!
        let tight_nodes = GraphLimits {
            max_nodes: 3,
            max_depth: 100,
            ..limits
        };
        assert_eq!(
            validate_activation(&s, head_act, &tight_nodes, &serial.basis),
            Err(EvidenceError::LimitExceeded(
                LimitKind::NodeCount,
                3,
                4,
                Some(chain_ids[1].0)
            ))
        );
    }

    // -------------------------------------------------------------------------
    // EXPLOIT_4: Oversize target_cone_module name MUST fail encode_object too!
    // -------------------------------------------------------------------------
    {
        let huge_mod = format!("WrelaTargets.{}", "A".repeat(4_100));
        let mut bad_ev = shared.refinement_evidence.clone();
        bad_ev.target_cone_modules = vec![huge_mod.clone()];
        assert!(matches!(
            bad_ev.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));

        let mut bad_root = shared.root.clone();
        bad_root.target_cone_modules = vec![huge_mod];
        assert!(matches!(
            bad_root.encode(&limits),
            Err(EvidenceError::InvalidRecord(_))
        ));
    }

    // -------------------------------------------------------------------------
    // EXPLOIT_5: Duplicate tool_artifact_digest in one record & conflicting cross-node bindings.
    // -------------------------------------------------------------------------
    {
        let tool_dig = serial.refinement_evidence.tool_evidence[0].tool_artifact_digest;
        let tool_ev_1 = serial.refinement_evidence.tool_evidence[0].evidence_id;

        // 5a) Single record duplicate tool_artifact_digest (different ToolKind/evidence_id) rejected by codec.
        let mut dup_tool_ev = serial.refinement_evidence.clone();
        dup_tool_ev.tool_evidence = vec![
            ToolEvidenceRef {
                tool_kind: ToolKind::CheckerK1,
                tool_artifact_digest: tool_dig,
                evidence_id: tool_ev_1,
            },
            ToolEvidenceRef {
                tool_kind: ToolKind::CompilerC,
                tool_artifact_digest: tool_dig,
                evidence_id: EvidenceId(d("alt_tool_ev")),
            },
        ];
        assert_eq!(
            dup_tool_ev.encode(&limits),
            Err(EvidenceError::NonCanonicalOrder("tool_evidence"))
        );

        // 5b) Cross-node conflicting tool_artifact_digest -> evidence_id rejected by validator;
        //     same tool_artifact_digest -> same evidence_id across nodes succeeds!
        let mut s = serial.store.clone();
        let EvidenceObject::Evidence(mut alt_tool_rec) =
            decode_object(&s[&tool_ev_1.0], &limits).unwrap()
        else {
            unreachable!()
        };
        alt_tool_rec.lean_export_digest = d("lean:alt_tool_derivation_v2");
        let tool_ev_2 =
            EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(alt_tool_rec), &limits).0);
        assert_ne!(tool_ev_1, tool_ev_2);

        let src_eid = serial.refinement_evidence.premises[0].evidence_id;
        let EvidenceObject::Evidence(src_base) = decode_object(&s[&src_eid.0], &limits).unwrap()
        else {
            unreachable!()
        };

        // Positive: premise and consumer bind tool_dig -> SAME tool_ev_1.
        let mut src_same = src_base.clone();
        src_same.tool_evidence = vec![ToolEvidenceRef {
            tool_kind: ToolKind::CheckerK1,
            tool_artifact_digest: tool_dig,
            evidence_id: tool_ev_1,
        }];
        let src_same_id =
            EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(src_same), &limits).0);
        let mut consumer_same = serial.refinement_evidence.clone();
        consumer_same.premises[0].evidence_id = src_same_id;
        let consumer_same_id =
            EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(consumer_same), &limits).0);
        let ok_closure = validate_evidence_node(&s, consumer_same_id, &limits, &serial.basis)
            .expect("matching cross-node tool binding should succeed");
        assert_eq!(ok_closure.tool_artifacts.get(&tool_dig), Some(&tool_ev_1));

        // Negative (EXPLOIT_5): premise binds tool_dig -> tool_ev_2 while consumer binds tool_dig -> tool_ev_1!
        let mut src_conflict = src_base;
        src_conflict.tool_evidence = vec![ToolEvidenceRef {
            tool_kind: ToolKind::CheckerK1,
            tool_artifact_digest: tool_dig,
            evidence_id: tool_ev_2,
        }];
        let src_conflict_id =
            EvidenceId(put_obj(&mut s, &EvidenceObject::Evidence(src_conflict), &limits).0);
        let mut consumer_conflict = serial.refinement_evidence.clone();
        consumer_conflict.premises[0].evidence_id = src_conflict_id;
        let consumer_conflict_id = EvidenceId(
            put_obj(
                &mut s,
                &EvidenceObject::Evidence(consumer_conflict),
                &limits,
            )
            .0,
        );
        assert!(matches!(
            validate_evidence_node(&s, consumer_conflict_id, &limits, &serial.basis),
            Err(EvidenceError::InvalidRecord(ref msg)) if msg.contains("conflicting tool_evidence")
        ));
    }

    // -------------------------------------------------------------------------
    // EXPLOIT_6: EdgeKind::ProoflibDependency MUST be rejected inside PremiseSlot.
    // -------------------------------------------------------------------------
    {
        for ck_kind in [
            ClaimKind::Refinement,
            ClaimKind::Composition,
            ClaimKind::CostBound,
            ClaimKind::ToolSoundness,
        ] {
            let mut smuggled = serial.refinement_evidence.clone();
            smuggled.premises[0].edge_kind = EdgeKind::ProoflibDependency;
            smuggled.premises[0].expected_claim_kind = ck_kind;
            assert!(
                matches!(
                    smuggled.encode(&limits),
                    Err(EvidenceError::InvalidRecord(_))
                ),
                "EdgeKind::ProoflibDependency with {ck_kind:?} in PremiseSlot MUST fail"
            );
        }
    }

    // -------------------------------------------------------------------------
    // EXPLOIT_7A & EXPLOIT_7B: AuthenticatedConeManifest::verify tightening.
    // -------------------------------------------------------------------------
    {
        let key = &serial.basis.hmac_key;

        // EXPLOIT_7A: Properly signed manifest omitting "WrelaCore" MUST fail!
        let mods_a = vec!["WrelaTargets.Isa.Wasm".into()];
        let cone_a = TargetConeId(d("cone:wasm_no_core"));
        let mut oleans_a = BTreeMap::new();
        oleans_a.insert("WrelaTargets.Isa.Wasm".into(), d("olean:wasm"));
        let man_no_core =
            AuthenticatedConeManifest::sign(ck, mods_a.clone(), cone_a, oleans_a, key);
        assert!(matches!(
            man_no_core.verify(key),
            Err(EvidenceError::InvalidOleanManifest(_, _))
        ));
        let mut bad_basis_a = shared.basis.clone();
        let mut oleans_shared_no_core = BTreeMap::new();
        for m in &shared.root.target_cone_modules {
            oleans_shared_no_core.insert(m.clone(), d(&format!("olean:{m}:nocore")));
        }
        let man_shared_no_core = AuthenticatedConeManifest::sign(
            ck,
            shared.root.target_cone_modules.clone(),
            shared.root.target_cone_id,
            oleans_shared_no_core,
            key,
        );
        bad_basis_a
            .target_cones
            .insert(shared.root.target_cone_modules.clone(), man_shared_no_core);
        assert!(matches!(
            validate_admission_root(&shared.store, shared.root_id, &limits, &bad_basis_a),
            Err(EvidenceError::InvalidOleanManifest(_, _))
        ));

        // EXPLOIT_7B: Properly signed manifest with undeclared extra "WrelaTargets.Isa.WasmSimd" MUST fail!
        let mut oleans_b = BTreeMap::new();
        oleans_b.insert("WrelaCore".into(), d("olean:core"));
        oleans_b.insert("WrelaTargets.Isa.WasmSimd".into(), d("olean:extra_simd"));
        let man_extra_target =
            AuthenticatedConeManifest::sign(ck, vec![], TargetConeId::empty(), oleans_b, key);
        assert!(matches!(
            man_extra_target.verify(key),
            Err(EvidenceError::InvalidOleanManifest(_, _))
        ));
        let mut bad_basis_b = serial.basis.clone();
        bad_basis_b.target_cones.insert(vec![], man_extra_target);
        assert!(matches!(
            validate_admission_root(&serial.store, serial.root_id, &limits, &bad_basis_b),
            Err(EvidenceError::InvalidOleanManifest(_, _))
        ));

        // Positive control: WrelaCore + WrelaCore.* + declared target module passes!
        let mut oleans_ok = BTreeMap::new();
        oleans_ok.insert("WrelaCore".into(), d("olean:core"));
        oleans_ok.insert("WrelaCore.Isa.Rv64".into(), d("olean:core_rv64"));
        oleans_ok.insert("WrelaTargets.Isa.Wasm".into(), d("olean:wasm"));
        let man_ok = AuthenticatedConeManifest::sign(ck, mods_a, cone_a, oleans_ok, key);
        assert!(man_ok.verify(key).is_ok());
    }
}
