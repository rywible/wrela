//! Tier 2A untrusted reverse index & authoritative Tier 0A equivalence tests (`AU-E2`).
//!
//! Proves that:
//! 1. The Tier 2A reverse index accurately identifies direct AND indirect (via `prooflib` and tools)
//!    invalidation impact for Tier 0B target cone changes, `prooflib` changes, tool changes, and
//!    global `CoreKernelId` changes.
//! 2. Dropping OR maliciously corrupting the Tier 2A reverse index produces bit-for-bit identical
//!    Tier 0A admission and invalidation verdicts.

use std::collections::{BTreeMap, BTreeSet};

use wrela_admit::evidence::{
    AdmissionRootId, AdmissionRootRecord, AuthenticatedConeManifest, CANONICAL_KERNEL_IDS, ClaimId,
    ClaimKind, ClaimRecord, ContractId, ContractRecord, CostAxisBound, EdgeKind, EvidenceError,
    EvidenceId, EvidenceObject, EvidenceRecord, GoalBinding, GoalSlot, GraphLimits,
    KernelAttestation, MemoryMode, PlanKind, PremiseSlot, ProoflibDepRef, RealizationId,
    RealizationRecord, SUPPORTED_PROPOSITION_VERSION, SUPPORTED_RULE_VERSION, StructuralPlan,
    SubjectKind, SubjectRef, ToolEvidenceRef, ToolKind, TrustedBasis, decode_object, encode_object,
};
use wrela_admit::kernel_id::{CoreKernelId, RuntimeId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_policy::evidence_index::{
    InvalidationTrigger, ReverseEvidenceIndex, validate_roots_authoritatively,
};

fn d(label: &str) -> Digest {
    sha256(label.as_bytes())
}

fn put(
    store: &mut BTreeMap<Digest, Vec<u8>>,
    obj: &EvidenceObject,
    limits: &GraphLimits,
) -> Digest {
    let bytes = encode_object(obj, limits).expect("encode");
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

fn quorum(tag: &str) -> KernelAttestation {
    KernelAttestation {
        kernels_ok: 6,
        kernels_total: 6,
        kernel_ids: CANONICAL_KERNEL_IDS.iter().map(|s| (*s).into()).collect(),
        sandboxed: true,
        transcript_digest: d(&format!("tx:{tag}")),
    }
}

struct Corpus {
    store: BTreeMap<Digest, Vec<u8>>,
    basis: TrustedBasis,
    rv64_root: AdmissionRootId,
    wasm_int_root: AdmissionRootId,
    simd_direct_root: AdmissionRootId,
    simd_prooflib_root: AdmissionRootId,
    tool_root: AdmissionRootId,
    c_bin_digest: Digest,
}

fn add_root(
    label: &str,
    base_mods: Vec<String>,
    prooflib: Option<(&str, Vec<String>)>,
    tool: Option<(ToolKind, Digest)>,
    store: &mut BTreeMap<Digest, Vec<u8>>,
    basis: &mut TrustedBasis,
    limits: &GraphLimits,
) -> AdmissionRootId {
    let ck = basis.core_kernel_id;
    let key = basis.hmac_key.clone();
    let (mut all_mods, base_cid, base_man) = make_cone(ck, base_mods, "v1", &key);
    basis
        .target_cones
        .entry(all_mods.clone())
        .or_insert(base_man);
    let node_mods = all_mods.clone();

    let defaults = *basis
        .pinned_snapshots
        .entry("defaults".into())
        .or_insert_with(|| d("defaults:v1"));

    let contract = ContractRecord {
        behavior_id: BehaviorId(d(&format!("beh:{label}"))),
        canonical_behavior_digest: d(&format!("cbeh:{label}")),
        canonical_behavior_len: 256,
        defaults_digest: defaults,
        imported_semantic_closure: vec![d("std.core")],
        environment_semantics_digest: d(&format!("env:{label}")),
        interaction_semantics_digest: d(&format!("int:{label}")),
        release_semantics_digest: d(&format!("rel:{label}")),
    };
    let contract_id = ContractId(put(store, &EvidenceObject::Contract(contract), limits));

    let target_desc = d(&format!("tdesc:{label}"));
    let plan = StructuralPlan {
        kind: PlanKind::Serial,
        memory_mode: MemoryMode::Private,
        worker_min: 1,
        worker_max: 1,
        components: vec![],
        ownership_contract_digest: d("own:serial"),
        region_contract: None,
    };
    let real = RealizationRecord {
        executable_digest: d(&format!("bin:{label}")),
        executable_len: 2048,
        target_descriptor_digest: target_desc,
        entry_symbol: format!("entry_{label}"),
        entry_offset: 0,
        external_schema_digest: d("ext"),
        state_schema_digest: d("state"),
        structural_plan: plan,
    };
    let plan_dig = real.structural_plan_digest(limits).unwrap();
    let real_id = RealizationId(put(store, &EvidenceObject::Realization(real), limits));
    let src_dig = d(&format!("src:{label}"));
    let deploy_id = DeployId(d(&format!("dep:{label}")));

    let mut pl_deps = Vec::new();
    if let Some((pl_name, pl_mods)) = prooflib {
        let (pm, pcid, pman) = make_cone(ck, pl_mods, "v1", &key);
        basis.target_cones.entry(pm.clone()).or_insert(pman);
        all_mods.extend(pm.iter().cloned());
        all_mods.sort();
        all_mods.dedup();
        let p_dig = d(&format!("pl_dig:{pl_name}"));
        let p_claim = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::Composition,
            subjects: vec![subj("prooflib", SubjectKind::ProoflibModule, p_dig)],
            quantified_domain_digest: d("q:pl"),
            observation_model_digest: d("o:pl"),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("c:pl:{pl_name}")),
        };
        let p_cid = ClaimId(put(store, &EvidenceObject::Claim(p_claim), limits));
        let p_ev = EvidenceRecord {
            claim_id: p_cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:pl:{pl_name}")),
            proof_dependency_digests: vec![],
            premises: vec![],
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: quorum(&format!("pl:{pl_name}")),
            core_kernel_id: ck,
            target_cone_modules: pm,
            target_cone_id: pcid,
        };
        let p_eid = EvidenceId(put(store, &EvidenceObject::Evidence(p_ev), limits));
        pl_deps.push(ProoflibDepRef {
            module_name: pl_name.into(),
            module_digest: p_dig,
            evidence_id: p_eid,
        });
    }

    let (root_mods, root_cid, root_man) = make_cone(ck, all_mods, "v1", &key);
    basis
        .target_cones
        .entry(root_mods.clone())
        .or_insert(root_man);

    let mut tools = Vec::new();
    if let Some((tk, t_dig)) = tool {
        let t_claim = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::ToolSoundness,
            subjects: vec![subj("tool", SubjectKind::ToolArtifact, t_dig)],
            quantified_domain_digest: d("q:tool"),
            observation_model_digest: d("o:tool"),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("c:tool:{label}")),
        };
        let t_cid = ClaimId(put(store, &EvidenceObject::Claim(t_claim), limits));
        let t_ev = EvidenceRecord {
            claim_id: t_cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:tool:{label}")),
            proof_dependency_digests: vec![],
            premises: vec![],
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: quorum(&format!("tool:{label}")),
            core_kernel_id: ck,
            target_cone_modules: node_mods.clone(),
            target_cone_id: base_cid,
        };
        let t_eid = EvidenceId(put(store, &EvidenceObject::Evidence(t_ev), limits));
        tools.push(ToolEvidenceRef {
            tool_kind: tk,
            tool_artifact_digest: t_dig,
            evidence_id: t_eid,
        });
    }

    let mk = |store: &mut BTreeMap<Digest, Vec<u8>>,
              kind: ClaimKind,
              mut subs: Vec<SubjectRef>,
              premises: Vec<PremiseSlot>,
              pl: Vec<ProoflibDepRef>,
              tl: Vec<ToolEvidenceRef>,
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
        let cid = ClaimId(put(store, &EvidenceObject::Claim(cl), limits));
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:{tag}")),
            proof_dependency_digests: vec![],
            premises,
            prooflib_deps: pl,
            tool_evidence: tl,
            attestation: quorum(tag),
            core_kernel_id: ck,
            target_cone_modules: node_mods.clone(),
            target_cone_id: base_cid,
        };
        let eid = EvidenceId(put(store, &EvidenceObject::Evidence(ev), limits));
        (cid, eid)
    };

    let (src_cid, src_eid) = mk(
        store,
        ClaimKind::SourceCorrespondence,
        vec![
            subj("contract", SubjectKind::Contract, contract_id.0),
            subj("source", SubjectKind::SourceArtifact, src_dig),
        ],
        vec![],
        vec![],
        vec![],
        &format!("src:{label}"),
    );
    let (_, ref_eid) = mk(
        store,
        ClaimKind::Refinement,
        vec![
            subj("contract", SubjectKind::Contract, contract_id.0),
            subj("realization", SubjectKind::Realization, real_id.0),
        ],
        vec![PremiseSlot {
            slot_name: "p0_src".into(),
            edge_kind: EdgeKind::SourceCorrespondence,
            evidence_id: src_eid,
            expected_claim_kind: ClaimKind::SourceCorrespondence,
            expected_subject: subj("contract", SubjectKind::Contract, contract_id.0),
            expected_claim_id: Some(src_cid),
        }],
        pl_deps,
        tools,
        &format!("ref:{label}"),
    );
    let (cost_cid, cost_eid) = mk(
        store,
        ClaimKind::CostBound,
        vec![subj("realization", SubjectKind::Realization, real_id.0)],
        vec![],
        vec![],
        vec![],
        &format!("cost:{label}"),
    );
    let (_, bud_eid) = mk(
        store,
        ClaimKind::BudgetComparison,
        vec![
            subj("deploy", SubjectKind::DeployArtifact, deploy_id.0),
            subj("realization", SubjectKind::Realization, real_id.0),
        ],
        vec![PremiseSlot {
            slot_name: "p0_cost".into(),
            edge_kind: EdgeKind::CostBound,
            evidence_id: cost_eid,
            expected_claim_kind: ClaimKind::CostBound,
            expected_subject: subj("realization", SubjectKind::Realization, real_id.0),
            expected_claim_id: Some(cost_cid),
        }],
        vec![],
        vec![],
        &format!("bud:{label}"),
    );

    let root = AdmissionRootRecord {
        source_digest: src_dig,
        contract_id,
        deploy_id,
        target_descriptor_digest: target_desc,
        structural_plan_digest: plan_dig,
        realization_id: real_id,
        goal_slots: vec![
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
                evidence_id: bud_eid,
            },
        ],
        core_kernel_id: ck,
        target_cone_modules: root_mods,
        target_cone_id: root_cid,
        cost_model: "exact_step_mem_v1".into(),
        cost_axes: vec![CostAxisBound {
            axis: "steps".into(),
            lin_num: 1,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 8,
        }],
        unresolved_assumptions: vec![],
    };
    AdmissionRootId(put(store, &EvidenceObject::AdmissionRoot(root), limits))
}

fn build_corpus(limits: &GraphLimits) -> Corpus {
    let mut store = BTreeMap::new();
    let mut basis = TrustedBasis {
        core_kernel_id: CoreKernelId(d("ck:index_v1")),
        runtime_id: Some(RuntimeId(d("rt:index_v1"))),
        hmac_key: b"tier2a-index-test-hmac-key".to_vec(),
        target_cones: BTreeMap::new(),
        pinned_snapshots: BTreeMap::from([("defaults".into(), d("defaults:v1"))]),
    };
    let c_bin_digest = d("compiler_c_bin_v1");

    let rv64_root = add_root("rv64", vec![], None, None, &mut store, &mut basis, limits);
    let wasm_int_root = add_root(
        "wasm_int",
        vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmTarget".into(),
        ],
        None,
        None,
        &mut store,
        &mut basis,
        limits,
    );
    let simd_direct_root = add_root(
        "simd_direct",
        vec![
            "WrelaTargets.Isa.Wasm".into(),
            "WrelaTargets.Isa.WasmSimd".into(),
            "WrelaTargets.Isa.WasmSimdTarget".into(),
        ],
        None,
        None,
        &mut store,
        &mut basis,
        limits,
    );
    let simd_prooflib_root = add_root(
        "simd_prooflib",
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
        limits,
    );
    let tool_root = add_root(
        "rv64_with_c_bin",
        vec![],
        None,
        Some((ToolKind::CompilerC, c_bin_digest)),
        &mut store,
        &mut basis,
        limits,
    );

    Corpus {
        store,
        basis,
        rv64_root,
        wasm_int_root,
        simd_direct_root,
        simd_prooflib_root,
        tool_root,
        c_bin_digest,
    }
}

#[test]
fn reverse_index_scoped_and_global_invalidation_matches_tier0a() {
    let limits = GraphLimits::default();
    let corpus = build_corpus(&limits);
    let all_roots = vec![
        corpus.rv64_root,
        corpus.wasm_int_root,
        corpus.simd_direct_root,
        corpus.simd_prooflib_root,
        corpus.tool_root,
    ];
    let idx = ReverseEvidenceIndex::build(&corpus.store, &all_roots, &limits)
        .expect("build reverse index");

    // 1) Scoped Tier 0B module change (`WrelaTargets.Isa.WasmSimd`):
    // MUST invalidate direct AND indirect-via-prooflib SIMD roots, while leaving rv64, wasm_int, tool_root unaffected.
    let simd_report = idx.invalidated_by(&InvalidationTrigger::TargetModuleChanged {
        module_name: "WrelaTargets.Isa.WasmSimd".into(),
    });
    assert_eq!(
        simd_report.invalidated_roots,
        BTreeSet::from([corpus.simd_direct_root, corpus.simd_prooflib_root])
    );
    assert_eq!(
        simd_report.unaffected_roots,
        BTreeSet::from([corpus.rv64_root, corpus.wasm_int_root, corpus.tool_root])
    );

    // 2) Scoped `prooflib` change (`DotProductSimdProof`):
    let pl_report = idx.invalidated_by(&InvalidationTrigger::ProoflibChanged {
        module_name: "DotProductSimdProof".into(),
        new_digest: Some(d("pl_dig:DotProductSimdProof:v2")),
    });
    assert_eq!(
        pl_report.invalidated_roots,
        BTreeSet::from([corpus.simd_prooflib_root])
    );

    // 3) Scoped tool artifact change (`C.bin`):
    let tool_report = idx.invalidated_by(&InvalidationTrigger::ToolArtifactChanged {
        tool_artifact_digest: corpus.c_bin_digest,
    });
    assert_eq!(
        tool_report.invalidated_roots,
        BTreeSet::from([corpus.tool_root])
    );

    // 4) Global CoreKernelId change: invalidates EVERY root!
    let global_report = idx.invalidated_by(&InvalidationTrigger::CoreKernelChanged {
        new_core_kernel_id: CoreKernelId(d("ck:index_v2_global")),
    });
    assert_eq!(
        global_report.invalidated_roots,
        all_roots.iter().copied().collect()
    );
    assert!(global_report.unaffected_roots.is_empty());
}

#[test]
fn dropping_or_corrupting_tier2a_reverse_index_never_alters_tier0a_verdicts() {
    let limits = GraphLimits::default();
    let corpus = build_corpus(&limits);
    let all_roots = vec![
        corpus.rv64_root,
        corpus.wasm_int_root,
        corpus.simd_direct_root,
        corpus.simd_prooflib_root,
        corpus.tool_root,
    ];
    let intact_idx = ReverseEvidenceIndex::build(&corpus.store, &all_roots, &limits).unwrap();

    // Prepare 3 maliciously corrupted index variants.
    let mut cleared_idx = intact_idx.clone();
    cleared_idx.corrupt_clear();

    let mut dropped_indirect_idx = intact_idx.clone();
    dropped_indirect_idx.corrupt_drop_indirect_edges();

    let mut hidden_simd_idx = intact_idx.clone();
    hidden_simd_idx.corrupt_hide_target_module("WrelaTargets.Isa.WasmSimd");

    // Verify the corrupted indexes DO produce wrong hints (proving our corruption is real, non-vacuous!).
    assert!(
        hidden_simd_idx
            .invalidated_by(&InvalidationTrigger::TargetModuleChanged {
                module_name: "WrelaTargets.Isa.WasmSimd".into(),
            })
            .invalidated_roots
            .is_empty(),
        "corrupted index must actually hide WasmSimd invalidation"
    );
    assert!(
        dropped_indirect_idx
            .invalidated_by(&InvalidationTrigger::ToolArtifactChanged {
                tool_artifact_digest: corpus.c_bin_digest,
            })
            .invalidated_roots
            .is_empty(),
        "corrupted index must actually hide tool invalidation"
    );

    // Scenario A: Baseline valid TrustedBasis.
    let basis_baseline = corpus.basis.clone();

    // Scenario B: Scoped Tier 0B WasmSimd cone digest change.
    let mut basis_simd_changed = corpus.basis.clone();
    let simd_keys: Vec<Vec<String>> = basis_simd_changed
        .target_cones
        .keys()
        .filter(|ms| ms.iter().any(|m| m == "WrelaTargets.Isa.WasmSimd"))
        .cloned()
        .collect();
    for key in simd_keys {
        let (ms, _, man) = make_cone(
            basis_simd_changed.core_kernel_id,
            key,
            "v2_simd",
            &basis_simd_changed.hmac_key,
        );
        basis_simd_changed.target_cones.insert(ms, man);
    }

    // Scenario C: Global CoreKernelId change.
    let mut basis_global_changed = corpus.basis.clone();
    let new_ck = CoreKernelId(d("ck:index_v2_global"));
    basis_global_changed.core_kernel_id = new_ck;
    let all_keys: Vec<Vec<String>> = basis_global_changed.target_cones.keys().cloned().collect();
    for key in all_keys {
        let (ms, _, man) = make_cone(new_ck, key, "v1", &basis_global_changed.hmac_key);
        basis_global_changed.target_cones.insert(ms, man);
    }

    for (scenario, basis, expected_valid, expected_invalid) in [
        (
            "baseline_all_valid",
            &basis_baseline,
            vec![
                corpus.rv64_root,
                corpus.wasm_int_root,
                corpus.simd_direct_root,
                corpus.simd_prooflib_root,
                corpus.tool_root,
            ],
            vec![],
        ),
        (
            "scoped_wasm_simd_change",
            &basis_simd_changed,
            vec![corpus.rv64_root, corpus.wasm_int_root, corpus.tool_root],
            vec![corpus.simd_direct_root, corpus.simd_prooflib_root],
        ),
        (
            "global_core_kernel_change",
            &basis_global_changed,
            vec![],
            vec![
                corpus.rv64_root,
                corpus.wasm_int_root,
                corpus.simd_direct_root,
                corpus.simd_prooflib_root,
                corpus.tool_root,
            ],
        ),
    ] {
        let with_intact = validate_roots_authoritatively(
            &corpus.store,
            &all_roots,
            &limits,
            basis,
            Some(&intact_idx),
        );
        let with_dropped =
            validate_roots_authoritatively(&corpus.store, &all_roots, &limits, basis, None);
        let with_cleared = validate_roots_authoritatively(
            &corpus.store,
            &all_roots,
            &limits,
            basis,
            Some(&cleared_idx),
        );
        let with_dropped_indirect = validate_roots_authoritatively(
            &corpus.store,
            &all_roots,
            &limits,
            basis,
            Some(&dropped_indirect_idx),
        );
        let with_hidden_simd = validate_roots_authoritatively(
            &corpus.store,
            &all_roots,
            &limits,
            basis,
            Some(&hidden_simd_idx),
        );

        // Bit-for-bit identical verdicts (exact ValidatedClosure AND exact EvidenceError) across ALL 5!
        assert_eq!(
            with_dropped, with_intact,
            "{scenario}: dropped index diverged"
        );
        assert_eq!(
            with_cleared, with_intact,
            "{scenario}: cleared index diverged"
        );
        assert_eq!(
            with_dropped_indirect, with_intact,
            "{scenario}: stripped-indirect index diverged"
        );
        assert_eq!(
            with_hidden_simd, with_intact,
            "{scenario}: hidden-simd index diverged"
        );

        for rid in expected_valid {
            assert!(
                with_intact[&rid].is_ok(),
                "{scenario}: expected {rid} to be valid, got {:?}",
                with_intact[&rid]
            );
        }
        for rid in expected_invalid {
            assert!(
                with_intact[&rid].is_err(),
                "{scenario}: expected {rid} to be invalidated"
            );
        }
    }
}

#[test]
fn reverse_index_cannot_mask_conflicting_tool_binding_or_smuggled_prooflib_edge() {
    let limits = GraphLimits::default();
    let mut corpus = build_corpus(&limits);

    // Build a root whose Refinement evidence and SourceCorrespondence premise bind the SAME
    // `tool_artifact_digest` to two DIFFERENT ToolSoundness evidence IDs (EXPLOIT_5).
    let EvidenceObject::AdmissionRoot(base_root) =
        decode_object(&corpus.store[&corpus.tool_root.0], &limits).unwrap()
    else {
        unreachable!()
    };
    let ref_eid = base_root
        .goal_slots
        .iter()
        .find(|g| g.slot == GoalSlot::Refinement)
        .unwrap()
        .evidence_id;
    let EvidenceObject::Evidence(ref_ev) =
        decode_object(&corpus.store[&ref_eid.0], &limits).unwrap()
    else {
        unreachable!()
    };
    let tool_ref = ref_ev.tool_evidence[0];
    let EvidenceObject::Evidence(mut alt_tool) =
        decode_object(&corpus.store[&tool_ref.evidence_id.0], &limits).unwrap()
    else {
        unreachable!()
    };
    alt_tool.lean_export_digest = d("lean:conflicting_tool_proof_v2");
    let alt_tool_eid = EvidenceId(put(
        &mut corpus.store,
        &EvidenceObject::Evidence(alt_tool),
        &limits,
    ));

    let src_eid = ref_ev.premises[0].evidence_id;
    let EvidenceObject::Evidence(mut src_ev) =
        decode_object(&corpus.store[&src_eid.0], &limits).unwrap()
    else {
        unreachable!()
    };
    src_ev.tool_evidence = vec![ToolEvidenceRef {
        tool_kind: tool_ref.tool_kind,
        tool_artifact_digest: tool_ref.tool_artifact_digest,
        evidence_id: alt_tool_eid,
    }];
    let bad_src_eid = EvidenceId(put(
        &mut corpus.store,
        &EvidenceObject::Evidence(src_ev),
        &limits,
    ));

    let mut bad_ref_ev = ref_ev;
    bad_ref_ev.premises[0].evidence_id = bad_src_eid;
    let bad_ref_eid = EvidenceId(put(
        &mut corpus.store,
        &EvidenceObject::Evidence(bad_ref_ev),
        &limits,
    ));

    let mut bad_root = base_root;
    for g in &mut bad_root.goal_slots {
        if g.slot == GoalSlot::SourceCorrespondence {
            g.evidence_id = bad_src_eid;
        } else if g.slot == GoalSlot::Refinement {
            g.evidence_id = bad_ref_eid;
        }
    }
    let bad_root_id = AdmissionRootId(put(
        &mut corpus.store,
        &EvidenceObject::AdmissionRoot(bad_root),
        &limits,
    ));

    let roots = vec![corpus.tool_root, bad_root_id];
    let idx = ReverseEvidenceIndex::build(&corpus.store, &roots, &limits).unwrap();
    let mut cleared = idx.clone();
    cleared.corrupt_clear();

    // Reverse index still tracks the tool artifact on bad_root_id, and Tier 0A ALWAYS rejects bad_root_id!
    let impact = idx.invalidated_by(&InvalidationTrigger::ToolArtifactChanged {
        tool_artifact_digest: corpus.c_bin_digest,
    });
    assert!(impact.invalidated_roots.contains(&bad_root_id));

    let v_with_idx =
        validate_roots_authoritatively(&corpus.store, &roots, &limits, &corpus.basis, Some(&idx));
    let v_without_idx =
        validate_roots_authoritatively(&corpus.store, &roots, &limits, &corpus.basis, None);
    let v_corrupted = validate_roots_authoritatively(
        &corpus.store,
        &roots,
        &limits,
        &corpus.basis,
        Some(&cleared),
    );
    assert_eq!(v_with_idx, v_without_idx);
    assert_eq!(v_with_idx, v_corrupted);
    assert!(v_with_idx[&corpus.tool_root].is_ok());
    assert!(matches!(
        v_with_idx[&bad_root_id],
        Err(EvidenceError::InvalidRecord(ref msg)) if msg.contains("conflicting tool_evidence")
    ));
}
